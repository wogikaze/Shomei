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
| `shomei-elab` | パーサと、ファイル全体を先に読むフロントエンド（構文拡張のコマンドと名前空間の追跡、テンプレートのマクロの衛生的な展開）、項のエラボレータ（名前の解決、暗黙引数、型強制、型クラスの解決、単一化と簡約、スコープ操作のコマンド）。パーサ本体、構文拡張のコマンド、エラボレータとそのメタ層は `leap-elab` からの移植で（[NOTICE](NOTICE)）、Lean のコードを呼んでいた箇所は、コードを実行しない経路に置き換えてある |
| `shomei-build` | 環境パックの作成（依存ライブラリのソースを読んでマクロを収め、エラボレーションに使うデータを添える）、プロジェクトの検査（証明本体の段、宣言の段、モジュールの段のフォールバックと、モジュールごとの成果物による再実行の判定）、ソースの並列読み取り、検査済みの環境の書き出し、環境の差分検査、計測ハーネス、言明の検査（定理の言明を Shomei がエラボレートし、ホストのものと突き合わせる）と拒否の検査、証明のスタブ化 |
| `shomei-cli` | 検査 CLI（`shomei`）。`check`、`env build`、`env status`、`export`、`report`、`diff` |

以降の部分（項の表示とサーバ、タクティク、定義と帰納型）は、仕様のマイルストーンの順に加える。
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

現在の版が自力で作るのは、定理の言明である。
ホストが公式の Lean（`--host lean`）のとき、`shomei check` はモジュールを 1 つずつ処理し、言明を自力で作れた定理は証明だけを（証明本体の段）、それ以外の宣言は宣言ごと（宣言の段）ホストから受け取って、同梱の kernel で検査する。
ホストが Leap のときは、どのモジュールもまるごとホストから受け取る（モジュールの段）。
モジュールごとの結果は `.lake/shomei/modules/` に残り、ソースと上流のインターフェースが同じモジュールは処理し直さない。

## 検査

```sh
cargo test --workspace        # 毎回のコミット前に通す
scripts/gate.sh M0.2          # サブ目標（M0.1、M0.2、…）のゲート。時間のかかる検査と、外部の資材を使う検査を含む
```

ゲートが使う外部の資材と、各サブ目標の結果は [docs/gates.md](docs/gates.md) に記録する。

## ライセンス

Apache-2.0。
