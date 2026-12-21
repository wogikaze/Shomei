# Shomei

Lean 4（v4.36.0）の厳密なサブセットを高速に検査する、Rust 製のツールチェーンである。
仕様は [`wogikaze/Shomei-spec`](https://github.com/wogikaze/Shomei-spec) にあり、このリポジトリはその実装である。
開発規約は [AGENTS.md](AGENTS.md) にある。

## クレート

| クレート | 役割 |
|---|---|
| `shomei-aitp` | 同梱する独立 kernel（AITP）。コマンド版（`shomei-aitp-cli`）と、環境を保持したまま宣言単位で検査する同梱 API（`embed`）を持つ |
| `shomei-store` | 名前、universe レベル、項を最大共有で持つ 3 層の格納先（永続層、作業層、証明状態の領域）。kernel の宣言、lean4export NDJSON の読み書き、補助情報の型、宣言の突き合わせ（S2）を含む |
| `shomei-syntax` | 字句解析と、依存ライブラリのソースから構文拡張の宣言を拾う走査 |
| `shomei-host` | ホストアダプタ。公式の Lean または Leap にプロジェクトをビルドさせ、宣言と補助情報を書き出させる。書き出しを行うホストツール（Lean のプログラム）を `lean/` に持つ |
| `shomei-elab` | パーサと、ファイル全体を先に読むフロントエンド（構文拡張のコマンドと名前空間の追跡、テンプレートのマクロの衛生的な展開）。Lean のパーサ定義を評価するパーサ本体と構文拡張のコマンドは `leap-elab` からの移植（[NOTICE](NOTICE)）。エラボレータはここに加える |
| `shomei-build` | 環境パックの作成（依存ライブラリのソースを読んでマクロを収める）、プロジェクトの検査（モジュールの段のフォールバック）、ソースの並列読み取り、検査済みの環境の書き出し、環境の差分検査、計測ハーネス |
| `shomei-cli` | 検査 CLI（`shomei`）。`check`、`env build`、`env status`、`export`、`report`、`diff` |

以降の部分（エラボレータ、タクティク、サーバ）は、仕様のマイルストーンの順に加える。
Rust のツールチェーンは `rust-toolchain.toml` で固定している（移植したコードが 1.95 以降の構文を使う）。

## 使い方

```sh
cargo build --release -p shomei-cli
cd <Lake プロジェクト>              # lean-toolchain が v4.36.0 であること
shomei env build                    # 依存ライブラリの環境パックを作る（初回だけ。Mathlib で 20 分程度）
shomei check                        # プロジェクトを検査する
shomei check --report json          # 宣言ごとの結果を JSON で出す
shomei export -o env.ndjson         # 検査済みの環境を lean4export の NDJSON で書き出す（.susz なら susz）
shomei report                       # 直前の実行の内訳
```

現在の版は、どのモジュールも自力ではエラボレートせず、ホスト（Leap、無ければ公式の Lean）が作った宣言を同梱の kernel で検査する。

## 検査

```sh
cargo test --workspace        # 毎回のコミット前に通す
scripts/gate.sh M0.2          # サブ目標（M0.1、M0.2、…）のゲート。時間のかかる検査と、外部の資材を使う検査を含む
```

ゲートが使う外部の資材と、各サブ目標の結果は [docs/gates.md](docs/gates.md) に記録する。

## ライセンス

Apache-2.0。
