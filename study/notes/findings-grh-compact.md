# 調査の要約：grh-compact（2026-11-27）

書いたのは Claude。数字は `study/data/grh-compact/` の機械の集計から写した。解釈は、Lean のソースの主張と docstring を読んだ範囲のもので、証明の中身の検証ではない。

## 主定理と、その上の包み

- 議論の主定理は `New.grh`（`src/New/Main.lean`）：どの法のどのディリクレ指標 χ についても、Re s > 1/2 で L(s, χ) ≠ 0（主指標の s = 1 を除く）。
- `src/Main.lean` の五つの定理は、`New.grh` と、関数等式による言い換え `New.zeros_on_line`・`New.zeta_zeros_on_line` から一行で出る包み。閉包の差は 1〜2 宣言。
- ファイルの依存の根は `Main`（どこからも import されない唯一のファイル）。`Main` → `New.Main` → `Statements`・`New.Data.DataExist`・`New.Endgame.LongForms`。

## 背骨：閉包の入れ子

| 宣言 | 閉包 | その段で新しく加わるもの |
|---|---:|---|
| `New.grh` | 12,324 | 16：二次のひねりの零点密度（ポリヤ–ヴィノグラードフ、テータの関数等式）と Landau の補題 `IsPolar.landau` |
| `eventually_primeError_le_rpow` | 12,307 | 41：誤差項 `primeError`、窓の補題 `IsPolar.exists_window_sub_mul_le`、ガウス型テータのメリン変換、データの存在 `exists_data` |
| `star_inequality` | 12,265 | 残り全部 |

- `star_inequality` より上は、60 宣言ほどの古典的な解析的整数論。新しい議論は全部 `star_inequality` の中にある。
- `star_inequality`：許容データ D ごとに m·rem ≤ (log b)²·𝓑。rem は tops での非分解素数の重み付き和から期待値を引いた誤差、𝓑 = f·a·(log b)³。同じ格子の余体積を、上から定理 A・B（`exists_family_covolumeSq_le`）、下から定理 C（`integral_forms_long`）で評価し、主項 h_main = m·k·𝖴 が消えて残る不等式。
- `eventually_primeError_le_rpow`：片側の評価 R_{N₀}(x) ≤ x^(8ε−1/2)。`New.grh`：これと Landau の補題で、Re s > 1/2 の零点を否定する。

## 一番重い道

閉包の一番大きい子をたどると 40 段：主定理 → 定理 C → 比較形式 → filling → 行の次元 → よい形式とラベル → 固有形式のガロア表現 → 志村多様体からのガロア表現 → p 進比較 → 周期写像 → エタール・コホモロジーの比較。依存の重さの大半は、ガロア表現を志村多様体と p 進ホッジ理論から作る部分にある。支配木ではないので、途中の宣言が下を独占するわけではない。

## Lib と New

- Lib は New を一度も使わない（import も宣言も 0）。New の下は必ず Lib（と Mathlib）。
- ディレクトリの輪は、Lib の 16 フォルダの中と、New の 18 フォルダの中で、別々に閉じている。

## 三つの水準の依存

- 宣言の依存は import の推移閉包にほぼ全部収まる（例外 1：同名の private 定義による）。
- 直接の import の 74% は宣言を直接使い、17% は経由で要る。10%（138 本）は宣言の依存からは要らない候補。
- import の推移閉包のうち、宣言で実際に使われるモジュールの組は 16%。
- フォルダは層になっていない。並びを工夫しても、逆向きの辺が Lib で 6.2%、New で 5.4% 残り、逆向きの辺を持つファイルは Lib 162 / 573、New 62 / 219（近似）。

## 引用数

- New の定理（instance を除く）の多くは少数回だけ使われる：1 回が 564、2〜4 回が 1,024。
- よく使われる New の補題は、スケールの大小の補題（`Data.c_ge`、`Data.scale`、`Data.r_add` など、`New.Data.Magnitudes`）。

## 気をつけること

- 自動で作られる補助の定理（`_simp_1`、`eq_1` など）は、最初に作ったモジュールに属して表に出る。外の定数のものは数えず、本体のものは親に寄せた。最初の集計はこれを数えていて、宣言の数・閉包の割合が少しずれていた。
- 概念の木の New の分類はエージェントの判断で、答えを見せない一致率はまだ測っていない。Lib はまだ読んでいない。

## star_inequality から Lib まで（New の中の構造）

- `star_inequality` から New の中だけをたどると、New の宣言 3,018。New の中での深さは 72 段。
- Lib を直接使う New の宣言は 84%。Lib との境は下の端ではなく、全体に広がっている。New は各段で Lib の結果を使いながら積み上がる。
- `star_inequality` が直接使うのは二つの枝だけ：C（`integral_forms_long`、794 宣言）と A＋B（`exists_family_covolumeSq_le`、257 宣言）。
- 道具の枝（A・B・C の二つ以上から使われる）：filling（`ramifiedColumns_fill_rows`、310。B の `enough_forms` と C 側の `finrank_rows_ne_zero` が使う）、シーソー恒等式（110。A の `short_forms` と B の `enough_forms`）、ベッセルの系（60。filling とシーソーから）、交換恒等式（43。filling の下）、ラプラス法（21。ベッセルの系の下）。
- 共有の部分 1,429：大半が四〜五本の枝から同時に使われる土台（許容データとスケール、体 E、大きさとゲージ、ユニタリ群の格子と合同部分群、レベル、U(1) のひねり、補助対）。
- C は Lib の p 進ホッジ理論・類体論・アデールに、filling とベッセルの系は Lib の離散系列・一般論に、シーソーと交換恒等式は Lib のヴェイユ表現に、主に出ていく。

## 両方から使われる道具の枝の正体

- シーソー恒等式とベッセルの系は、C の証明の中身ではなく、定義（`scaledInclusion`、`poincare`、`filling`）が存在定理を `choose` で埋め込むことで、C の主張から依存している。定義の中身 → 定理の辺を外すと、C からシーソー恒等式に届かない。
- C が filling に入る入口は `finrank_rows_ne_zero`（行の次元 ≠ 0。filling 定理による背理法）だけ。これも外すと、filling とシーソーは A＋B だけの枝になり、C が本当に使う道具は交換恒等式とラプラス法になる。
- 整理の案（実施しない）：`study/notes/refactor-ideas.md`。

## 辺の種類で見直した構造（edge-kinds.md）

- 定義の値の中で本体の定理が `choose` で選ばれる所は、New で 15 本の辺（Lean の環境から拾った）。主なもの：`Data.spaceY`（`exists_spaceY`）、`Data.filling`（`exists_besselSystem`）、`Data.scaledInclusion`（`seesaw`）、`Parameters.c`（`exists_isJetConjugate_generator`）、`Filling.Fits.poincareMap`（`tsum_cutBessel_le`）。
- 交換恒等式とラプラス法は、C と A＋B の両方が証明で使う（C だけではない）。交換恒等式は両方とも `exists_isTriangle` → `one_square` から、ラプラス法は C が `crude_rows` の側、A＋B が filling → ベッセルの系の側から。
- 存在の辺を除くと、C はシーソー恒等式に届かない。C から filling とベッセルの系へ残る道は、`finrank_rows_ne_zero` を通るものだけ。
- 整理の案 1（存在の辺）と案 2（`finrank_rows_ne_zero`）を仮に当てると、`star_inequality` の直下は A＋B 1,212（filling・シーソー・ベッセルの系を含む）、C 791、交換恒等式 42、ラプラス法 20、枝の外 928 になる。C と A＋B が本当に共有する道具は、交換恒等式とラプラス法だけ。

## 大きい枝の中（star-structure.md の 6 節）

- 「A＋B」の枝は、Lean で A と B を一つの定理 `exists_family_covolumeSq_le` にまとめているために一つの枝になっている。全部の辺の見方では、中身はほぼ A（`short_forms` 252 → `exists_indexDvd_Bmu_divisible` 224：素数ごとの局所的な整除性）。B の `enough_forms` 自身は 2 宣言しか支配せず、B の材料（filling・シーソー）は C からも届くので枝の外に出る。
- C（793）は三つに分かれる：ひねりの族の存在 `exists_isFitFamily` 394（セルマー群の分母の評価 236、m 重ひねり 66）、体積の比の高さ `heightLe_volume_ratio_sq` 208（`heightLe_liftVolume_ratio` 207）、行の体積の高さ `heightLe_volume_rows` 110（`crude_rows` 107）。直下の小さい子 73（計 80）。
- filling（309）は、ほぼ一つの抽象的な定理 `Filling.Fits.exists_translate_finrank_comap_le` 299（ユニタリ表現の平行移動で次元を抑える）。その下に粗いエネルギーの評価 148 と、正値型の和の評価 57。

## 枝の宣言の配置（branch-layout.md）

- ファイルは、枝に対してほぼ純粋：New の 219 ファイルのうち、宣言が全部一つの枝（か共有）に入るものが 142、80% 以上が 169、50% 未満は 2。ファイルは読む単位として使える。
- フォルダは混ざる：Lift（157 全部 C）、TwistedHecke（96 全部 A＋B）、Patching（10 全部 C）は一つの枝に揃う。Selmer（C 235／共有 31）、Rows（C 193／共有 51）もほぼ C。一方、Filling（filling 281／共有 302）、Seesaw（シーソー 103／A＋B 50／C 21／共有 183）、Exchange（C 138／交換 42／A＋B 14／共有 146）、RealPlace（共有 240／ベッセル 37／filling 23）は、枝の中身と共有の土台が同じフォルダに入っている。
- 枝の広がり：C は 97 ファイル・17 フォルダ、filling は 34 ファイル・4 フォルダ、A＋B は 26 ファイル・9 フォルダ。

## 2026-11-28 までの追加の知見（両版で調べたもの）

- **証明の軸は CM テータ関数の jet。** 上界（A）と下界（C）の主項 main は、同じ jet（K による CM を持つ楕円曲線のテータ関数の積のテイラー係数）の大きさと整除性から出る。二つの導出の依存の合流点は、jet のアルキメデス的な評価 `Parameters.norm_jet_le_of_isAdmissibleComb`、標準データの持ち上げの付値 `Parameters.mem_raises_of_standardData`、非分解素数での正規形 `Parameters.thetaProducts_normal_form`。上界は「大きさ ≤ s_∞、付値 ≥ s_fin」、下界は「大きさ ＝ s_∞（`Data.Pair.log_norm_map_norm_sq_trivialLift`）、付値 ≤ s_fin（鋭さ `Data.depth_indicator_jet`）」と反対向きに使う（`main-term-frontier.md`）。
- **rem は上界にだけ入る。** `Data.remainder` は A の閉包にだけあり、C には主項 `Data.mainHeight` だけが入る。rem が出るのは tops（a-place）の長い行で、レベル N の選び方（`Data.heightPerRow_le`）が大きさを期待値 `Data.mainAsk` にそろえるため。
- **数論幾何の入口は二つ。** 良いひねりの存在 `exists_isFitFamily`（合同数を小さくするひねり：Ribet の方法、Selmer 群、クリスタリンの条件）と、ラベルの剛性 `Data.occurringLabels_subsingleton`（B と C のトレースの比較 `finrank_rows_eq_finrank_goodForms` で使う）。二つを除くと、ガロア表現・p 進ホッジ・p 進比較・エタールには一般的な補題しか届かない（`lib-arith-reach.txt`）。grh は後者を試験関数と簡単な跡公式で避ける。
- **部とステップ。** 主不等式の閉包の New を大枠の文書の部に振り分けると、逆向きの辺は 0.6%（`study/data/parts/parts-grh-compact.md`）。ステップ固有の宣言 1,402、共通の土台 1,563（`steps-grh-compact-def.md`）。定理 B の機構（`Filling`、`RealPlace`）がシーソーとも共有される（ポアンカレ級数の定義と性質が B のフォルダにあるため）。
- **choose。** New の choose 47 か所。値に choose を含む構成 7、取り出した値から構成 5 など（`study/data/choose/witness-summary.md`）。
- **grh との関係。** 独立した書き直しで、Lib も中身まで同じファイルは無い。同じ名前の Lib の宣言の約 7 割は主張が同じ（修飾とインスタンスを除けば）。Cohomology と PadicComparison は別の形式化（`study/data/editions/fingerprints-compare.md`）。
