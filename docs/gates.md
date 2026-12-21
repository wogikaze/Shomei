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

## M0.3：構文表の走査と環境パック

状態：合格（2026-12-21）。

`scripts/gate.sh M0.3` で実行する。
公式の Lean 4.36.0 と、基準リビジョン `fc4f59e577fe` の Mathlib をビルド済みのチェックアウト（`SHOMEI_MATHLIB`、既定は `~/wgkz/lean-kernel-arena/_build/tests/work/mathlib/src`）が要る。

### 環境パックの作り方

`shomei_build::build_pack` が、仕様の [architecture/environment-import.md](https://github.com/wogikaze/Shomei-spec/blob/main/architecture/environment-import.md) の手順でパックを作る。

1. ホストに、根のモジュールの import 閉包の宣言を、本体つきで書き出させる。あわせて、各定数が依存する公理の一覧を書き出させる。
2. ホストに、同じ宣言を、定理の証明を除いた形でもう一度書き出させる。パックに入れるのはこちらである。
3. ホストツールに、補助情報を、`import all` で見える範囲と下流から見える範囲の 2 通りで書き出させる。
4. 本体つきの書き出しを、同梱の kernel に全件検査させる。受理されたら、そのファイルの SHA-256 を記録する。
5. メタプログラムとしてだけ使われる定数を除く（D25）。`meta` の付いた定数のうち、残す宣言から参照されないものが該当する。`unsafe` と `partial` の定数は、ホストツールが書き出さない。除いた名前は、パックの中に「メタ用」の印だけを残す。
6. 依存ライブラリのソースを走査して、構文拡張のコマンド（`notation`、`infix` の類、`syntax`、`macro`、`macro_rules`、`elab` など）を拾い、構文表にする。走査は字句解析と行頭のコマンド境界の判定だけで行い、エラボレーションの結果に依存しない。
7. 名前、universe レベル、項、定数、モジュール、補助情報の表と、instance および `simp` 補題の識別木を、ページ境界に揃えた節として 1 つのファイルに書く。表のハッシュ表も構築済みで収めるので、開く側は写像するだけでよい。

Lean は、等式補題、合同補題（`congr_simp`）、展開の原理のような補助定数を、参照されたときに初めて作る。
作るのは参照したモジュールごとなので、同じ定数を複数のモジュールが持つ（Mathlib では 624 個の定数が 2 つ以上のモジュールにある）。
ホストの書き出しは宣言を 1 回だけ書くので、パックは、その定数を持つすべてのモジュールに定数の行を置き、同じ宣言を指させる。
こうしないと、2 つ目以降のモジュールだけを import したファイルから、その定数が見えなくなる。

パックに入る定理は言明だけである。
証明は、検査が済んだ本体つきの書き出しに残る。
検査済みの環境を書き出すとき（M0.4）は、そのファイルを SHA-256 で照合して使う。

パックの識別子は、入力（Lean の版、Shomei とホストツールの版、根のモジュール、根を持つパッケージとその依存のリビジョン、各書き出しのハッシュ）から計算する。
同じ入力からは、バイト単位で同じパックができる。

### import 閉包の隔離検査

| 確かめること | テスト |
|---|---|
| 表だけで作った環境で、ファイルが見るのは import 閉包の宣言、instance、`simp` 補題、属性だけである。`module` のファイルは下流向けの範囲だけを見て、`import all` はすべてを見る | `shomei-store` の `pack::a_view_is_limited_to_its_import_closure` |
| パックに書いて開き直した環境が、元の環境と同じ問い合わせ結果を返す | `shomei-store` の `pack::a_pack_holds_the_same_environment` |
| 互いに import しない 2 つのモジュール（`Left`、`Right`）をホストにビルドさせてパックにし、片方だけを import したファイルから、もう片方の宣言、instance（識別木を引いた結果）、`simp` 補題が見えない。両方が import する `Common` と `Init` は見える | `shomei-build` の `pack_gate::a_file_sees_only_its_import_closure_of_a_pack` |
| 同じ書き出しから作り直したパックが、バイト単位で一致する | 同上 |
| 構文表に、各モジュールの記法が、大域か `scoped` か、どの名前空間かの区別つきで入る | 同上 |

### Mathlib 環境パックの検査と起動時間計測

`pack_gate::the_mathlib_pack_is_checked_and_opens_in_100_ms` で実行する。

| 項目 | 値 |
|---|---:|
| モジュール | 11,125 |
| 定数 | 788,297（複数のモジュールが持つ補助定数の重複分 1,022 を含む。ほかにメタ用として除いたもの 19,790） |
| 項 | 32,530,115 |
| instance | 45,024 |
| `simp` の登録 | 107,031 |
| 構文表の項目 | 4,090 |
| パックの大きさ | 1,610 MiB |
| 同梱の kernel による全宣言の検査 | 合格。22.0 秒（12 スレッド） |
| パックを開いて最初の要求に答えるまで | 中央値 3.6 ミリ秒、最大 3.9 ミリ秒（9 回、ファイルがメモリに載っている状態） |

最初の要求は、`module` で始まり `Mathlib` を import するファイルの見える範囲を計算し、定数（`add_comm`、`Real`）とクラスの印（`Monoid`）を引き、識別木から `Add ℕ` の instance を引くことである。
目標の 100 ミリ秒に対して、約 28 分の 1 である。

パックを作る時間の内訳は次のとおりである。
ホストの書き出しが大半を占める。

| 段 | 時間 |
|---|---:|
| ホスト：本体つきの宣言の書き出し（6.6 GB） | 446 秒 |
| ホスト：言明だけの宣言の書き出し（2.2 GB） | 180 秒 |
| ホスト：補助情報の書き出し | 13 秒 |
| kernel：全宣言の検査 | 22 秒 |
| 書き出しの読み込み | 40 秒 |
| メタ用の定数の選別、表の構築、構文の走査 | 11 秒 |
| パックの書き込み | 9 秒 |

上の時間は、ほかに負荷の無い状態での 1 回の計測である。
同じ開発機でほかのジョブがメモリを取り合っている状態では、言明の書き出しが 414 秒、kernel の検査が 51 秒、開いて最初の要求に答えるまでが中央値 6.4 ミリ秒（最大 7.4 ミリ秒）だった。
本体つきの書き出しは、スワップが起きると 30 分を超えることがある。

このパックは、`Mathlib` を根とする依存を持つプロジェクトが既定で探す場所（`~/.cache/shomei/packs/`）に作る。
パックの場所は、根のモジュールと、根を持つパッケージおよびその依存のリビジョンから決まるので、Mathlib 自身のチェックアウトから作っても、Mathlib に依存するプロジェクトから作っても、同じ場所になる。

本体つきの書き出しのあいだ、ホストツールの常駐メモリは最大で約 13 GiB になる。

## M0.4：モジュールの段のフォールバック、CLI、差分検査と計測の基盤

状態：実装済み。小規模プロジェクトでの検査は合格（2026-12-21）。コーパスの通過と Leap との突き合わせは実行中で、結果はこの節に追記する。

`scripts/gate.sh M0.4` で実行する。
M0.3 の資材に加えて、コーパスのチェックアウト（`scripts/corpus.sh` が作る）、Leap、Shomei の外にある kernel が要る。

| 環境変数 | 資材 | 既定の場所 |
|---|---|---|
| `SHOMEI_MATHLIB` | 基準リビジョンの Mathlib をビルド済みのチェックアウト。コーパスは Mathlib とその依存パッケージをここからリンクし、ビルドし直さない | `~/wgkz/lean-kernel-arena/_build/tests/work/mathlib/src` |
| `SHOMEI_CORPORA` | コーパスのチェックアウトの置き場所 | `~/.cache/shomei/corpora` |
| `SHOMEI_EXTERNAL_KERNELS` | 書き出した環境を渡す、Shomei の外の kernel。1 行に 1 つ `名前=コマンド` と書き、コマンドの中の `{}` がファイルを指す。終了コード 0 を受理とみなす | `scripts/gate.sh` が、公式の kernel（`leanchecker --from-export`）と nanoda（Arena の `_build/checkers/nanoda`）を設定する |

### 作ったもの

| もの | 場所 | 内容 |
|---|---|---|
| モジュールの段のフォールバック | `shomei_build::project::check_project` | ホストにプロジェクトをビルドさせ、プロジェクト自身のモジュールの宣言と補助情報を書き出させる。モジュールを import の順にたどり、宣言を 1 つずつ同梱の kernel に検査させてから、依存ライブラリのパックの上にモジュールとして加える。下流のモジュールは、加えたモジュールを依存ライブラリと同じように見る |
| kernel への橋渡し | `shomei_build::kernel::Checker` | 依存ライブラリの宣言は、検査する宣言が触れたものだけを、触れた時点で kernel に登録する（パックの作成時に検査済みなので、検査はしない）。`module` のファイルから見た定数は、下流に見える形（本体の無い定義と定理は公理）で登録する |
| 検査済みの環境の書き出し | `shomei_build::export::write_environment` | 依存ライブラリの宣言（パックの検査に使った、本体つきの書き出し。SHA-256 がパックの記録と一致することを確かめる）に続けて、プロジェクトの宣言を書く。プロジェクトの部分は、依存ライブラリの部分が定義した名前と universe レベルを同じ添字で参照し、項の添字を続きから振る。NDJSON と susz |
| 差分検査器 | `shomei_build::diff` | 2 つの書き出しを、モジュールと宣言名で対応づけて、S2 の基準（名前、種別、universe パラメータ、型は構造として一致。定義の値は証明の部分を除いて一致。定理の証明は比べない）で比べる。補助情報は登録を 1 件ずつ比べる |
| 計測ハーネス | `shomei_build::measure` | 段ごとに、壁時計の時間、CPU 時間（待ち合わせた子プロセスを含む）、ユーザーモードで実行した命令数（プロセッサのカウンタ。ホストのプロセスの分を含む。使えない環境では記録しない）を取る。宣言ごとの kernel の時間も記録する |
| CLI | `shomei`（`shomei-cli`） | `check`、`env build`、`env status`、`export`、`report`、`diff`。終了コードは仕様の [toolchain/cli.md](https://github.com/wogikaze/Shomei-spec/blob/main/toolchain/cli.md) のとおり（0 検査済み、1 誤り、2 判定保留、64 以上は使い方や入出力の失敗） |

宣言の状態は、kernel の合否と、依存する公理で決まる。

| 状態 | 意味 | 環境に入るか |
|---|---|---|
| `checked` | kernel が受理し、許可された公理だけに依存する | 入る |
| `incomplete` | kernel が受理したが、`sorryAx` に依存する | 入る |
| `disallowed` | kernel が受理したが、許可されていない公理（プロジェクトの `axiom`、コンパイラを信頼する公理）に依存する。`--axioms` で許可すれば `checked` になる | 入る |
| `failed` | kernel が拒否した。または、そうなった宣言に依存する | 入らない |
| `undecided` | kernel が計算量の上限の中で合否を決められなかった | 入らない |
| `unverified` | `--kernel none` で、kernel に検査させなかった | 入る |

依存する公理は、ホストが書き出した依存ライブラリの定数ごとの一覧と、プロジェクトの宣言が触れる定数から計算する。
表示の順序は、Lean の `#print axioms` と同じである。

この段階の Shomei は、どのモジュールも自力ではエラボレートしない。
`--fallback none` を指定すると、すべてのモジュールが判定保留（終了コード 2）になる。
`--kernel end` は、すべての宣言がホストからまとめて届くこの段階では、`--kernel decl` と同じ動きになる。
`--jobs` は受け付けるが、モジュールの段の検査は 1 スレッドで行う。

### 小規模プロジェクトでの検査

`shomei-build` の `project_gate::a_project_is_checked_through_the_module_stage` と、`shomei-cli` の `cli::the_commands_check_export_and_report` で実行する（`cargo test --workspace` に含まれる）。
検査用のプロジェクト（`crates/shomei-build/tests/fixtures/project`）は、構造体、帰納型、再帰関数、instance、タクティクによる証明、`sorry`、プロジェクトの `axiom`、`native_decide` を含む。

| 確かめること |
|---|
| すべての宣言が同梱の kernel に受理され、依存する公理に応じて `checked`、`incomplete`、`disallowed` に分かれる。公理を許可すると `disallowed` が `checked` になり、`sorry` は `incomplete` のまま残る |
| ソースが変わらなければ、2 回目の実行はホストを起動せず、前回の書き出しを使う |
| モジュールを指定すると、そのモジュールと、それが import するプロジェクトのモジュールだけを検査する |
| 書き出した環境（NDJSON と susz）を、同梱の kernel が全体として受理する。書き出しは決定的で、2 回の書き出しがバイト単位で一致する |
| Shomei の外の kernel（公式の kernel、nanoda）が、書き出した環境を受理する（`SHOMEI_EXTERNAL_KERNELS` を設定したとき） |
| ホストが渡した証明が証明になっていないとき（書き出しの定理の値を、型の項に差し替える）、kernel がその宣言を拒否し、それに依存する宣言も失敗になる。ほかの宣言は影響を受けず、失敗した宣言は書き出す環境に入らない |
| CLI の各コマンドが、仕様の終了コードを返す。`lean-toolchain` が v4.36.0 でなければ、検査を始めずにエラーにする |
| 差分検査器が、同じ書き出しどうしを一致と判定し、言明の中のリテラルを 1 つ変えた書き出しを、型の不一致として報告する |
