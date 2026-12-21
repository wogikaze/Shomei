# サブ目標のゲートの記録

仕様の [roadmap/milestones.md](https://github.com/wogikaze/Shomei-spec/blob/main/roadmap/milestones.md) が各サブ目標にあてがうテストについて、実行の方法、使う外部の資材、結果を記録する。
数値は、記載した日付に開発機（Linux x86-64、12 論理コア、メモリ 23 GiB）で測ったものである。

## 実行の方法

```sh
cargo test --workspace     # 数十秒で終わる検査。コミットのたびに通す
scripts/gate.sh <サブ目標>  # そのサブ目標の全検査。分単位の検査と外部の資材を使う検査を含む
```

外部の資材が見つからないとき、`cargo test --workspace` の該当テストは「NOT RUN」と表示して通る。
`scripts/gate.sh` は `SHOMEI_REQUIRE_GATES=1` を設定するので、資材が無ければ失敗する。

| 環境変数 | 資材 | 既定の場所 |
|---|---|---|
| `SHOMEI_ARENA` | Lean Kernel Arena のチェックアウト。`_build/tests` にテストのビルド結果があること | `~/wgkz/lean-kernel-arena` |
| `SHOMEI_LEAN_HOME` | 公式の Lean 4.36.0 のツールチェーン | elan が入れたもの（`~/.elan/toolchains/leanprover--lean4---v4.36.0`） |
| `SHOMEI_LEAP` | Leap の実行ファイル | `PATH` 上の `leap`、または `~/.leap/bin/leap`。`scripts/gate.sh` は開発機の配布物（4.36-0.10）を既定にする |
| `SHOMEI_CACHE_DIR` | ホストツールのビルド結果などの置き場所 | `~/.cache/shomei` |

## M0.1：3 層の格納先と AITP の統合

状態：合格（2026-12-21）。

### 格納先の単体検査

`cargo test -p shomei-store` で実行する。

| 確かめること | テスト |
|---|---|
| 同じ構造の項が同じ識別子になる | `tiers::same_structure_has_the_same_index` |
| 識別子がソース位置に左右されない。項を作る入口は構造だけを受け取り、位置や診断を渡す引数が無い | `tiers::an_index_does_not_depend_on_where_the_term_was_written` |
| 作業層の切り詰めが永続層の項を壊さない | `tiers::truncating_the_scratch_tier_keeps_persistent_terms` |
| 証明状態の分岐と解放が永続層の項を壊さず、分岐どうしが互いの項を見ない | `tiers::proof_states_branch_and_release_without_touching_persistent_terms` |
| 証明状態を 1,000 回重ねても領域の鎖が対数の長さに収まる | `tiers::region_chains_stay_short_over_many_steps` |
| 複数スレッドからの永続層への登録が同じ識別子に落ちる | `tiers::promotion_from_many_threads_agrees` |
| 名前、レベル、項のハッシュと `Expr.Data` が Lean 4.36.0 の実値と一致する | `tiers::hashes_and_data_match_lean` ほか |
| 代入と抽象化が Lean の `instantiate`、`abstract`、`liftLooseBVars` と同じ結果になる | `tiers::substitution_follows_lean` |
| lean4export NDJSON の読み書きが宣言の全フィールドを保つ。読み取りは未知のフィールドや未定義の添字を拒否する | `ndjson_roundtrip::*` |

### Lean Kernel Arena 全件検査

`cargo test -p shomei-aitp --test arena_suite` で実行する。
大きなライブラリの書き出しは `-- --include-ignored` を付けたときだけ走る（`scripts/gate.sh M0.1` が付ける）。

各ケースを、次の 3 つの経路で検査し、互いの結果と、Arena が定める期待結果（受理または拒否）との一致を確かめる。

1. コマンド版（`shomei-aitp-cli`）を別プロセスで起動する。
2. 同じプロセスの中で、一括検査（`scheduler::check_file`）を呼ぶ。
3. 同梱 API を使う。書き出しを格納先に読み込み、宣言を 1 つずつ自己完結したレコードの束に書き直して、環境を持ち回るセッションに検査させる。

経路 3 で受理した環境は、NDJSON と susz に書き戻し、コマンド版でもう一度検査する。

| 対象 | ケース数 | 結果 |
|---|---:|---|
| `bugs`、`corner-cases`、`other`、`tutorial`、`perf`、`init-prelude`、`reachability` | 238（うち拒否すべきもの 97） | 3 経路が全件一致。誤受理 0 件。書き戻しも全件受理 |
| `init`、`std`、`cedar` | 3 | 3 経路が一致。書き戻しも受理 |
| `mathlib`（721,845 宣言、約 1 億 700 万項） | 1 | 3 経路が一致。約 480 秒、最大メモリ 9.5 GiB。経路 3 だけなら 442 秒で、宣言 1 つあたり約 0.6 ミリ秒 |

`perf/ite-taken-branch-bad` は、拒否に至るまでの計算が極端に長くなるように作られており、コマンド版の検査手順でも対象から外している。
2 GiB を超える書き出し（`mathlib`）は、検査だけを行い、書き戻しは省く。
書き戻しに使う添字の表が、kernel と同じプロセスのメモリに収まらないためである。
Arena には `con-leche`、`cslib`、`navier-stokes-euler` の定義もあるが、開発機にビルド結果が無いので対象に入っていない。

### 同梱 API の性質

`shomei-aitp` の `embed` モジュールが、仕様の [architecture/trust-and-kernel.md](https://github.com/wogikaze/Shomei-spec/blob/main/architecture/trust-and-kernel.md) が AITP に求める呼び出し方を提供する。

| 求める呼び出し方 | 実現 | テスト |
|---|---|---|
| 環境を保持したまま宣言を 1 つずつ追加して検査する | `Session::check` | Arena 全件検査の経路 3 |
| スナップショットを安価に分岐する | `Snapshot` は基底と受理済みの束の不変リストで、複製と延長は定数時間 | `snapshots_branch_and_sessions_follow` |
| 複数の宣言を並列に検査する | スレッドごとにセッションを持ち、同じスナップショットの列を共有する | `sessions_check_in_parallel_on_shared_snapshots` |
| 計算量の上限に達したら判定保留を返す | `Session::set_fuel` と `Verdict::Undecided` | `an_exhausted_budget_is_undecided` |
| 直列化を挟まずに項を受け取る | 未対応。宣言は lean4export のレコードの束として渡す（L10） | |

スナップショットは、受理した束の文面ではなく、その束をもう一度登録するためのレコードの出どころ（`Replay`）を持つ。
格納先から必要なときに書き直せば、スナップショットは文面を抱えずに済む。
Mathlib では、文面を保持した場合に 15 GiB を超えたメモリが、この形で 8.7 GiB に収まった。

セッションは、自分の位置を延長したスナップショットへは、差分の束を検査なしで登録して追従する。
延長でないスナップショットへ移るときと、束の検査が途中で失敗したあとは、基底から作り直す。
定理、公理、`opaque` を 1 つだけ含む束は、環境に登録せずに検査できるので、同じスナップショットに対する候補を続けて検査しても作り直しは起きない。

### 確かめた前提

- **V6**（AITP を、環境を保持したまま宣言単位で呼べるように作り替えられる。スナップショットの分岐も安価にできる）：成り立つ。上の同梱 API がその実現である。

## M0.2：ホストアダプタとエクスポータ

状態：合格（2026-12-21）。

`cargo test -p shomei-host` で実行する。
公式の Lean 4.36.0 が要る。
`SHOMEI_LEAP` を設定すると、Leap との突き合わせも走る。

### 書き出しの決定性と公開範囲の小規模検査

検査用の Lake プロジェクト（`crates/shomei-host/tests/fixtures/visibility`）を、ホストにビルドさせて書き出す。
`module` のファイル、`private` の宣言、`@[expose]` の有無、大域と `scoped` と `local` の instance、名前つき `simp` 集合、モジュールシステムを使わないファイルを含む。

| 確かめること | テスト |
|---|---|
| `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` からプロジェクトを解決する。`lakefile.lean` はホストに TOML へ直させて同じ結果になる。v4.36.0 以外は検査を始めずにエラーにする | `the_project_is_resolved_from_its_configuration` |
| 2 回の書き出しで、宣言の NDJSON、モジュールの一覧、補助情報（下流から見える範囲と `import all` で見える範囲）がバイト単位で一致する | `exports_are_deterministic_and_carry_visibility_and_scope` |
| 非公開の宣言が下流から見える範囲に無い。`@[expose]` の無い定義と定理は、下流からは公理として見える | 同上 |
| 大域の instance は優先順位つきで、`scoped` の instance は名前空間つきで登録され、`local` の instance は登録されない | 同上 |
| 名前つき `simp` 集合と既定の `simp` 集合が別々に書き出される。非公開の定理の登録は `import all` で見える範囲にだけ現れる | 同上 |
| 宣言名を指定すると、その依存閉包だけが決定的に書き出され、それだけで AITP が受理する環境になる | `chosen_declarations_are_exported_with_their_dependencies` |
| Leap が同じプロジェクトをビルドし、同じホストツールを動かして、公式の Lean と同じ宣言（S2 の比較）と同じ補助情報を書き出す | `leap_exports_what_lean_exports` |

### ホストの使い分け

| ホスト | ビルド | 書き出し |
|---|---|---|
| 公式の Lean | `lake build` | ホストツールを 1 回だけネイティブにコンパイルして実行する。下流から見える範囲と `import all` で見える範囲の両方を読める |
| Leap 4.36-0.10 | `leap build` | Leap はビルド結果を独自形式で持つので、ホストツールのソースを書き出し対象の import と一緒に 1 つのファイルにして、Leap 自身にエラボレートさせる。読めるのは `import all` で見える範囲だけである。1 回あたり約 8 秒かかる |

### 確かめた前提

- **V1**（`leap export` で宣言名を指定して依存閉包つきの NDJSON を書き出せる。出力は決定的である）：配布版の Leap 4.36-0.10 には `leap export` が無い（開発中の main にはある）。同じことは、ホストツールで、公式の Lean と Leap のどちらの上でもできる。出力は決定的である。
- **V2**（Lean で書いたエクスポータを Leap の上で実行できる）：成り立つ。Leap は `run_cmd` の中のエクスポータを実行でき、モジュールごとの定数の一覧と環境拡張の登録を Lean の API から読める。
- **V3**（補助情報を Lean の API からすべて取り出せる）：Lean core が定義する拡張（instance、既定の instance、`simp` 集合、簡約可能性、クラス、構造体、`protected`、別名）については成り立つ。名前空間の登録簿は Lean の内部に閉じた拡張で、公式の Lean では保存名を指定して読めるが、Leap では読めない。Leap をホストにするときは、宣言名の接頭辞から導く。ライブラリが定義する拡張（`gcongr`、`fun_prop`、`aesop` など）は、それを読むタクティクを実装する M4 で確かめる。
- **V13**（モジュールシステムでの見え方をホストから取り出せる）：成り立つ。公式の Lean で、環境を下流から見える水準と `import all` で見える水準の 2 通りに読み込み、定数の有無と種別を比べる。

Lean 4.36.0 で確かめた、見え方の規則は次のとおりである。

- 見え方は、import する側のファイルで決まる。`module` で始まるファイルは、import 先の下流向けの範囲だけを見る。モジュールシステムを使わないファイルは、import 先のすべて（非公開の宣言と、公開されていない本体を含む）を見る。
- `module` のファイルは、モジュールシステムを使わないファイルを import できない。
- 公開される定理の証明が、本体を公開していない定義の展開に頼っていると、Lean はその証明を拒否する。

公式の Lean が、`module` のファイルでエラーを報告したあと終了しない場合があった。
ホストの起動には必ず時間の上限を付ける。
