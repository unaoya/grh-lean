# 調査の要約：grh（2026-11-28）

書いたのは Claude。数字は `study/data/grh/` などの機械の集計から写した。解釈は、Lean のソースの主張・docstring と、一部の証明を読んだ範囲のもので、証明の中身の検証ではない。数学の説明は `study/notes/endgame-grh.pdf`（主不等式から GRH まで）、`study/notes/mainineq-grh.pdf`（主不等式の仕組み）、`study/notes/outline-jet.pdf`（jet の評価を軸にした大枠）。

## 主定理と骨格

- 議論の主定理は `New.grh`（`src/New/Reduction/OneSidedBound.lean`）。`src/Main.lean` の五つの定理はその包み。
- `New.grh` ← 片側の評価 `eventually_primeRemainder_le_rpow` ← … ← `Data.primeRemainder_le` ← 主不等式 `New.star_inequality`（`Reduction/MainInequality.lean:87`）。主不等式は定理 A（`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`）、B（`enough_forms`）、C（`integral_forms_long`）を組み合わせる。
- 規模：宣言 26,626（自動生成を親に寄せた後）、`New.grh` の閉包 25,654、`star_inequality` の下の New 9,824。docstring は 89%。

## 証明の軸：CM テータ関数の jet

- 上界（A）と下界（C）の主項 main は、同じ jet（K による CM を持つ楕円曲線のテータ関数の積のテイラー係数）の大きさ s_∞ と整除性 s_fin から出る。二つの導出の合流点は `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（大きさ）、`omega_mem_raises_of_schurJet_le`（持ち上げの付値）、`exists_hasNormalForm`（非分解素数での正規形）（`main-term-frontier.md`）。
- 上界は「大きさ ≤ s_∞（コーシー型）、付値 ≥ s_fin（`Derivatives/Vacuum/Divisibility`）」、下界は「大きさ ＝ s_∞（L 値の等式 `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`）、付値 ≤ s_fin（鋭さ `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`）」。評価が両向きとも鋭いので main が消える。
- jet に結びつける手続きは違う：上界はシーソー恒等式（`seesaw_identity`）、下界は交換恒等式・比較作用素・Rallis の内積公式。
- rem（誤差項の和）は上界にだけ入る（`totalRemainder` は A の閉包にだけある）。a-place の長い行で、レベル N の選び方（`card_aPlaces_mul_excess_le`）が大きさを期待値 `mainPrimeSum` にそろえるため。

## 数論幾何の役割

- ガロア表現・p 進ホッジ・p 進比較・スキームのコホモロジー・円分体・志村多様体（整モデル）には、良いひねりの存在 `exists_isRegularFamily` からしか届かない（`lib-arith-reach.txt`）。良いひねり＝合同数（持ち上げへの射影の分母）の少ない U(1) の反円分的なヘッケ指標で、Ribet の方法・Selmer 群・クリスタリンの条件で存在を示す。主項の計算には入らない。
- B の次元の等式（`targetDim_eq_finrank_goodForms_spaceW`）は、試験関数と簡単な跡公式で示し、ガロア表現を使わない（compact はラベルの剛性を使う）。

## 部とステップ（コードの構造）

- 主不等式の閉包の New を大枠の文書の部に振り分けると、逆向きの辺は 0.2%（`study/data/parts/parts-grh.md`）。量は定理 B が約 3 割で最大、次が良いひねり。
- ステップ固有の宣言 6,557、共通の土台 3,119（`steps-grh-def.md`）。土台：ポアンカレ級数とベッセル関数の機構、持ち上げの鎖と形式の空間、データ・CM 体・素点、jet の土台など。
- 定理 B と「目標の空間は 0 でない」（`finrank_targetForms_ne_zero`）は同じ機構で示されている（compact の `finrank_rows_ne_zero` と同じ。`refactor-ideas.md` 案 2）。
- 逆向きの辺で目立つのは、②（L 値の大きさ）が下界の橋（L 値を持ち上げのノルムとして書く部分）を使うこと。②は橋の後に来る主張。

## choose

- New の choose 59 か所。依存を膨らませていた定義（`besselForm`・`besselPoint`・`twistFactor`・`divisibilityError`・`filling`）は、どれも値そのものは具体的に作られていて、重いのは性質の証明（`study/data/choose/witness-summary.md`）。書き換えの案は `refactor-ideas.md` 案 1（記録だけ）。

## compact との関係

- 独立した書き直し。Lib も中身まで同じファイルは無い。同じ名前の Lib の宣言の約 7 割は主張が同じ（修飾とインスタンスを除けば）。Cohomology と PadicComparison は別の形式化（`study/data/editions/fingerprints-compare.md`）。比較の要約は `study/notes/editions-overview.md`。
