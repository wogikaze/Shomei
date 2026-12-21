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
