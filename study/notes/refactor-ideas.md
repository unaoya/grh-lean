# Lean のコードの整理の案（記録だけ。実施しない）

書いたのは Claude。2026-11-27 時点の `grh-compact`（コミット 72fead1）の調査から。**ユーザーの決定（2026-11-27）：当面、Lean のコードは整理しない。案を記録するにとどめる。** 元の `grh/`・`grh-compact/` は書き換えない。

各案には、根拠（どの集計・どのソース）、期待する効果、危ない所、受け入れの条件を書く。整理の型の番号は `background/lessons-2026-11-27/part_refactoring.md` 3 章。

---

## 案 1　存在定理を `choose` して作る定義を、データと性質に分ける（型 12）

**根拠**
- `Data.scaledInclusion := D.seesaw.choose.1 • D.ramifiedColumns.subtype`（`New/Endgame/ShortAndEnough.lean`）。シーソー恒等式 `Data.seesaw` は「0 でない c が存在して…」の存在定理で、その c を `choose` で取り出して定義に埋め込んでいる。
- `Data.filling`（`New/Filling/FillingData.lean`）は `D.exists_besselSystem · |>.choose` で作られ、ポアンカレ級数 `Data.poincare := D.filling_fits.poincareMap.1 ∘ₗ D.columnCoords`（`New/Filling/FillingTheorem.lean`）はその上にある。
- その結果、定理 C（`Data.integral_forms_long`）の主張に現れる `IndexLe` → `integralRamified` → `scaledInclusion` → `poincare` が、依存グラフの上でシーソー恒等式とベッセルの系の証明の全体に依存する。
- 定義の中身から定理への辺を外して測ると、C からシーソー恒等式へは届かなくなる（`star_structure` の追加の集計、会話の記録）。

**案**
- `Data.seesawConst : ℂ`（シーソーの定数）を定義にし、`Data.seesawConst_ne_zero` と、恒等式そのもの `Data.seesaw_eq` を定理にする。`scaledInclusion` は `seesawConst` で書く。
- ベッセルの系を、データの構造体（`BesselSystem` など）と、その存在定理に分ける。`Data.filling` は、選んだデータを引数に取るか、データを返す定義の上に作る。ポアンカレ級数は、データの上の定義にする。

**候補の一覧**：`study/data/grh-compact/edge-kinds.md` の 2 節（Lean の環境から拾った、定義の値の中で `choose` される本体の定理。New で 15 本）。

**期待する効果**：主張の閉包（定義の中身はたどり、定理の証明はたどらない）から、シーソー恒等式とベッセルの系の証明が外れる。支配木で、シーソー恒等式が A＋B だけの枝になる。

**危ない所**
- `Data.poincare` は多くの主張に現れる。作り直した後、使う側の `rfl`・定義的な計算が落ちうる（失敗 3）。
- 存在の証明は残るので、全体の閉包の大きさはほとんど変わらない。変わるのは辺の向きと、主張の閉包。

**受け入れの条件**：五つの定理と `New.grh` の主張と公理が不変。枝の頂点（`integral_forms_long`、`exists_family_covolumeSq_le`、`short_forms`、`enough_forms`）の主張が不変。整理の後、定義の中身 → 定理の辺を外さなくても、C からシーソー恒等式に届かない。

---

### 案 1 への追記：書き換えられるかの調査（2026-11-28）

`study/data/choose/witness-summary.md`（道具 `study/tools/choose_witness.lean`）。grh の New の choose 59 か所のうち、
「構成的」4 と「任意の元（Nonempty）」8 はそのまま書き換えられる見込み（値を定義にする、`default` などを使う）。
「取り出した値から構成」24 は、取り出し元の存在定理から順に値を定義に起こしていけば書き換えられる見込みだが、鎖が深いもの（`Rows.firstFactorScale` は 6 段以上）がある。
Mathlib の存在定理に行き着くもの（巡回群の生成元、コンパクト集合の有界性、位数を持つ指標）は、その Mathlib の事実だけを choose し、残りを補題にする形にできる。
依存を膨らませていた定義（`besselForm`・`besselPoint`・`twistFactor`・`divisibilityError`・`filling`）は、どれも値そのものは具体的に作られていた。
compact は道具の改良が要る（`match` の補助関数）。どちらも推測を含み、書き換えはしていない。

### 案 1 への追記 2：定理の主張が「存在する」の形のもの（正規形の一変数、2026-11-28、grh）

choose で作る定義（上の一覧）とは別に、**定理の主張が ∃ の形で、証明の中では値をほぼ具体的に作っているもの**がある。定義の中で choose されないので、上の集計（`decls.choose.tsv`）には出ない。使う側は `obtain` で取り出すだけ。整理するなら、値を定義にして性質を定理にする（型 12）候補。ソースを読んで調べた（道具は使っていない）。

**例：`New.CMLattice.exists_exponent_tsum`**（`New/Derivatives/FormalGroup/Exponent.lean:702`、`normalform.tex` の命題（一つの曲線））。主張は「ϖ、Ξ、W、λ_{ej} が存在して、θ(ϖz) = W exp(c_ϖ Ξ)、Ξ ≡ Σ λ_{ej}(z^{p^e} z)^{p^j} (mod π_p)、…」。それぞれの値の出どころ：

| 値 | 出どころ | 決まり方 |
|---|---|---|
| ϖ | Lib `exists_scaled_formalParam`（`Lib/CM/FormalGroup/FormalParameter.lean:224`）の ∃ | **本当の選択**。T(π_p z) = π_p T + b₁ T^{q_p} + ⋯ の b₁ について、ϖ^{q_p−1} = −π_p/b₁ の根を `IsAlgClosed.exists_pow_nat_eq` で一つ取る。q_p − 1 乗根の分だけ任意 |
| Y | 同じ補題の ∃ | ϖ から決まる：Y = T(ϖz)/ϖ |
| Ξ | 定義 `exponentSeries ϖ` = −g^♭(ϖz)/c_ϖ を、`seriesToCp` で 𝒪 係数に戻したもの | ϖ から決まる（`seriesToCp` は単射） |
| W | `rescale_mem_range_seriesToCp`（∃ の形）で取り出す | ϖ から決まる：W = exp(g^♭ − g)(ϖz) |
| λ_{ej} | 惰性：一つの λ。`exists_functional_equation_exponentSeries` の ∃ | ϖ から決まる：λ = u·λ′、λ′ は (q_p g(z) − g(π_p z))/π_p を T の級数に書いたときの T^{i₀} の係数、u = −π_p ϖ^{i₀}/(q_p c_ϖ)（惰性では u = −1）。分岐は λ/2、λ、2λ に振り分け |

つまり、値は全部 ϖ の取り方一つから式で決まるが、主張と途中の補題（`exists_rescale_theta_eq_mul_expSubst`、`exists_smul_negLogThetaPart_sub_rescale_eq`、`exists_functional_equation_exponentSeries`、`exists_seriesToCp_eq_exponentSeries_of_inert` など）は全部 ∃ の形で、式が主張に出ていない。上に、多変数の `Parameters.exists_hasNormalForm`（`ThetaProducts.lean:443`）、③ の `exists_hasNormalForm_jetSeries`（`Vacuum/Divisibility.lean:170`）、④ の `exists_hasNormalForm_resolutionForms`（`Sharpness/Cases.lean:245`）が、同じく ∃ の形で積み重なる。

**案（記録だけ）**：`CMLattice.varpi`（ϖ を一つ選ぶ定義。選択はここだけ）、`exponentSeries`（既に定義）、`exponentLambda`（λ の式）を定義にし、性質を定理にする。そうすると、λ が「−1 × T^{p+1} の係数」のように主張から読める。**危ない所**：ϖ は q_p − 1 乗根の分だけ任意なので、定義にすると choose が一つ入る（今は ∃ の中に隠れている）。正規形は ϖ の取り方によらない（`HasNormalForm.exists_of_norm_eq`）ので、使う側には影響しないはず（推測）。

### 案 1 への追記 3：整な真空の尺度 `vacuumScale`（辞書の閉包を膨らませている、2026-11-28、grh と compact）

**どこにあるか**：grh `New.Parameters.vacuumScale`（`New/Derivatives/Vacuum/IntegralVacuum.lean:311`）と `vacuumBoundConst`（同 56 行目付近）。どちらも `exists_mul_vacElem_integral_bounded`（同 225 行）を choose する。compact は `Parameters.vacuumScale`（`New/Curve/IntegralVacuum.lean:43`）で、`exists_isJetConjugate_generator` を choose する。どちらも上の一覧（`study/data/choose/witness-summary.md`）には既に入っている。

**何が問題か**：整な真空 `intVacuum`（= `vacuumScale ^ n • vacElem`）と標準データ `standardData` は、③・③′・上界の持ち上げの核で使われる基本の定義である。grh では `intVacuum` を直接使う宣言が 39、`vacuumScale` を直接使う宣言が 50 ある。定義が choose を含むので、存在定理の証明全体が定義の閉包に入る。辞書 `exists_jetSeries_map_eq_thetaProd_pow_mul` の調べ（`study/data/grh/dictionary-structure.md`、道具 `study/tools/dictionary_structure.py`）では、`intVacuum` の閉包は全部の辺で New 145・Lib 2336、定義の中の定理への辺を除くと New 32・Lib 338 だった。

**値の作られ方**：grh の証明では、ζ^k/q₁ のフレームに沿った CM 楕円曲線のテータ関数の積のベクトル F（`exists_isThetaProduct_cmCurve`）を取り、フーリエ反転の式 c·vacElem = Σ（F の平行移動）（`IsThetaProduct.exists_smul_vacElem_eq_sum`）の定数 c を取り出している。つまり「取り出した値から構成」で、値そのものは F とフーリエ反転から具体的に決まる。

**案（記録だけ。今は実施しない）**：c を与える式（または F とフーリエ反転の定数）を定義に起こし、「値が整」「共役が有界」を定理にする（型 12）。辞書は真空の展開の部品でも同じ θ の積（`exists_isResolutionProduct_of_isTightFrame`）を使うので、二つを共通の定義にまとめられるかも見る。**危ない所**：`vacuumBoundConst`（共役の上界の定数）は s によらない一つの定数として choose されている。定義に起こすときは、s ごとの c と、s によらない上界とを分けて扱う必要がある（推測）。

### 案 1 への追記 4：`divisibilityError`（A(a) が ③ に依存して見える原因、2026-11-28、grh）

**どこにあるか**：`New.Data.divisibilityError`（`New/Reduction/ShortAndEnough.lean:39`）は、`exists_err_gaugeLe_compositeLift`（`New/UpperBound/Divisibility/LocalDivisibility.lean:482`、合成持ち上げの整除性）を choose した err_p。そこから c_B の指数 `gainExponent`、c_B `invGainFactor`、正規化したポアンカレ写像 `normalizedPoincare` を作る。

**何が問題か**：上界の三つの定理 A(a)・A(b)・B のうち、③（標準データの jet の評価）の中身（整除性、定理の性質 (d)）を使うのは A(b) だけ。A(a) は c_B の大きさ（`log_invGainFactor_le`）で err_p ≥ 0 と Σ err_p log p ≤ fa(log b)³（性質 (a)(c)）しか使わず、B は定義の中の c_B を経由するだけ。それでも err が定理全体から choose されるので、依存の上では A(a) と B も ③ に届く（`study/data/grh/upper-to-e3.md`、`study/notes/upperbound.pdf`）。

**値の作られ方**：`exists_err_gaugeLe_compositeLift` の証明は err として明示的な定義 `allowedLoss`（`New/UpperBound/Size/Estimates.lean:316`。分解しない p < x₁ で 2·loss p、レベル N で 2mfb、ほかで 0）を与えている（`refine ⟨D.allowedLoss, D.allowedLoss_nonneg, …, D.sum_allowedLoss_mul_log_le, …⟩`、注釈「The errors are the allowed losses」）。性質 (a)(c) は `allowedLoss_nonneg`・`sum_allowedLoss_mul_log_le`（同じファイル 322・342 行）で、③ を使わない。

**案（記録だけ。今は実施しない）**：`divisibilityError` を `allowedLoss` に置き換える（定義の choose をやめる）。定理は「err = allowedLoss で (d) が成り立つ」形に書き直す。そうすると、A(a) と B の依存から ③（とその下の正規形・辞書・勘定）が外れ、「① は A(a)、③ は A(b)、B はどちらも使わない」が依存グラフでも見えるはず（推測。書き換えていない）。

## 案 2　`Data.finrank_rows_ne_zero` を、filling 定理を使わずに証明する

**根拠**
- `Data.finrank_rows_ne_zero : finrank ℂ D.rows ≠ 0`（`New/Filling/FillingTheorem.lean`）は、filling 定理 `Data.ramifiedColumns_fill_rows` を F = ⊤ に当てた背理法で証明されている。
- C が filling の枝に入る入口は、これ一つ（`star_structure` の追加の集計）。`star_inequality` も直接使う（行の次元で割る所）。

**案**：行の空間が 0 でないことを、より軽い議論で示せるかを調べる（例えば、具体的な良い形式を一つ作る）。示せなければ、今の形のまま、filling の枝の外に「行は 0 でない」を名前で立てて、依存の理由を docstring に書く。

**期待する効果**：C が filling の枝に依存しなくなる。filling は B（`enough_forms`）だけの道具になる。案 1 と合わせて仮に当てた集計（`study/data/grh-compact/edge-kinds.md` の「仮に整理の案 2 も」）では、C から filling・シーソー恒等式・ベッセルの系に届かなくなり、`star_inequality` の直下は A＋B 1,212、C 791、交換恒等式 42、ラプラス法 20 になる。

**危ない所**：軽い証明があるかは未確認。無いなら、効果は docstring だけ。**grh でも同じ形**：`New.Data.finrank_targetForms_ne_zero`（目標の形式の空間 ≠ 0）を、ポアンカレ級数のほぼ等長性（二次モーメント）から示していて、C が Spanning の道具に入る道は全部これを通る（2026-11-27 の集計）。二つの独立した書き直しが同じ形を採っているので、行の空間が 0 でないこと（与えられたレベルと重みのカスプ形式の存在）は、ポアンカレ級数が消えないことから示す古典的な手法による、本当に重い事実かもしれない（推測。filling の節の参考文献に Muić 2010 が在る）。その場合、この案は「依存の理由を名前と docstring で明示する」に縮む。

**受け入れの条件**：`finrank_rows_ne_zero` の主張と公理が不変。整理の後、C から `ramifiedColumns_fill_rows` に届かない。

---

## 案 3　フォルダを層にする（ファイルの移動、型 16・17）

**根拠**
- Lib の 16 フォルダ、New の 18 フォルダが、import でも宣言でも、それぞれ一つの輪（`deps-levels.md`）。
- フォルダを一列に並べると、逆向きの辺の重みは Lib 6.2%、New 5.4%。逆向きの辺を持つファイルは Lib 162 / 573、New 62 / 219（`folder-order.md`。近似）。
- Lib は New を使わない（import も宣言も 0）。New と Lib は別々に整えられる。

**案**：ファイルを動かすだけ（`git mv` と import の書き換え。名前空間と主張は変えない）で、フォルダを一方向に並べる。New は、議論の枝（A＋B、C、filling、シーソー、交換恒等式、ベッセル・ラプラス）と共有の土台（データ・スケール・体 E・レベル・ひねり・格子）で切る案。Lib は、ユーザーの方針で当面触らない。

**期待する効果**：フォルダが読む単位になる。

**危ない所**：モジュール名が変わると、使う側が全部建て直し（compact の全体のビルドは 3 時間 44 分）。ファイルの中で層が混ざっている所は、ファイルの移動だけでは解けず、宣言の移動（型 18）が要る。

**受け入れの条件**：全宣言の名前・型・公理が不変（`dump_decls.lean` に型のハッシュを足して前後を比べる）。フォルダの間の輪が無い。

---

## 案 4　要らない import を外す（型 19）

**根拠**：直接の import 1,398 本のうち、宣言の依存からは要らない候補が 138 本（`deps-levels.md`）。

**案**：`lake shake` で確かめてから外す。

**期待する効果**：ファイルの依存が、宣言の依存に近づく。フォルダの輪には効かない（輪は宣言の水準で本物）。

**危ない所**：記法・属性・`simp` の集合・インスタンスのための import を誤って外す。古い成果物での誤検出（SerrePositivity2 で取り込みを三回止めた）。

---

## 案 5　compact：B の次元の等式を、ガロア表現を通さずに示す（記録のみ、2026-11-27）

- 観察（`study/tools/bound_composition.py`、`study/data/grh-compact/bound-composition-hyp.md`）：compact の B（`Data.enough_forms`）の閉包には、エタール 788・p 進ホッジ 555・比較定理 337・ガロア表現 245 が入る。道は `finrank_rows_le_mass` → `finrank_rows_eq_finrank_goodForms`（`New/Trace/GoodFormTransfer`）→ `hasRigidLabels_spaceW` → `occurringLabels_subsingleton`（ラベルの剛性）。
- grh の同じ形の等式 `targetDim_eq_finrank_goodForms_spaceW`（`New/Spanning/Multiplicities/EqualMultiplicities.lean:406`）は、トレースの比較から示し、閉包にガロア表現は 48、p 進ホッジ・エタールは 0。
- 案：compact の等式を grh の議論に置き換えるか、B が使う不等号の向き（目標の次元 ≤ 主レベルの形式の次元）だけを直接示す。上界と下界の依存が分かれ、「数論幾何は C だけ」が compact でも依存で見えるようになる。
- 注意：B で本当に不等号だけで足りるかは未確認（推測）。

## 共通の注意

- 実施するなら、元のフォルダではなく git の別の枝か作業木で。一つの案ごとに一つのまとまり。
- 受け入れは、主張と公理の機械の指紋で（part_refactoring 5.5）。「ロジックは変わっていない」の主張では受け入れない。
- 実施の前に、ユーザーの承認を取る。

---

## 手がかり：接点が一つの所（2026-11-28 の調査）

**考え方**：宣言の数で測ると、ある主張が大きな塊（何千もの宣言）に依存しているように見えても、実際には補題一つ、定義一つ、定理一つを通して、その塊の全体が依存に入っているだけのことがある。そういう「接点が一つ」の所は、コードを整理するときの切り口になる。接点の主張を仮定に取れば、その上の議論は塊と独立に読めるし、コードの上でも分けられる。人間の著者（2026-11-28）：これは整理の重要な手がかりになる。

**調べ方**：`study/tools/key_map.py` の「入口」の集計（HTML の節「概念と、鍵となる主張」の小節「大きな塊は、どこから入るか」）。概念の外の宣言が直接使う、概念の中の宣言を入口と呼び、一番大きい入口から、閉包の中のその概念の宣言の何割に届くかを見る。対象は grh。

| 主張 | 大きな塊 | 閉包の中の、塊の宣言 | 接点 | 接点から届く割合 | 種類 |
|---|---|---:|---|---:|---|
| 下界 C | 張る理論（`New.Spanning`） | 2,570 | `Data.finrank_targetForms_ne_zero`（目標の保型形式の空間は 0 でない） | 97% | 補題一つ。下界は「0 でない」という事実だけを使う（上の案 2） |
| 一本の持ち上げの体積の比 | 張る理論 | 2,547 | 同じ補題（`twistFactor_ne_zero` から） | 98% | 同上 |
| A(a) | 張る理論 | 1,130 | `Data.goodPoincare`（ポアンカレ写像の定義。点と一次形式を存在定理から選ぶ） | 100% | 定義一つ（choose。上の案 1 と同じ種類） |
| B | 張る理論 | 2,929 | `Data.isSpread_goodPoincare`（定理 B の本体） | 99% | 本物の依存 |
| 下界 C | ガロア表現と数論幾何 | 6,487 | `exists_isRegularFamily`（良いひねりの族の存在） | 100% | 定理一つ。数学として本物の依存だが、接点は一つ |
| シーソー恒等式 | ベッセル周期と周期の移り方（`Lib.Weil.Periods`） | 291 | 一番大きい入口でも 49%（入口は 118 個） | — | 接点は一つではない。本当に使っている |

**ここから言えること**
- 張る理論は、数学としては定理 B だけの道具である。下界 C と A(a) がそれに依存して見えるのは、補題一つ（空間が 0 でない）と定義一つ（ポアンカレ写像の選び方）のため。
- L 値と内積公式（内積公式と階数 1 の持ち上げに絞って数えたもの）は、上界の主張と jet の評価 ①・③・④ には一つも入らない。② と下界にだけ入る。
- ガロア表現と数論幾何は、良いひねりの族の存在定理一つを通してだけ入る。その定理を仮定に取れば、下界のほかの部分は数論幾何と独立に読める。

**注意**：概念の決め方（どのフォルダをその概念と見るか）で数は大きく変わる。接点の割合は、決め方によらず意味を持つ（塊の中のどの宣言から入るか、だから）。

---

## 手がかり：全体の構造（六つの部分と、その間の関係。2026-11-28 の調査）

人間の著者（2026-11-28）：この構造は、整理する上で重要。きちんと記録しておく。

**六つの部分**：主不等式の閉包の New の宣言（約 9,800）を、フォルダで分ける（`study/tools/key_map.py`。HTML の節「全体の形：六つの部分」）。

| 部分 | フォルダ | 宣言 | テータ持ち上げを直接使う宣言 | 性格 |
|---|---|---:|---:|---|
| 張る理論（定理 B） | `New.Spanning`、`New.Appendix` | 3,266 | 17 | 独立した解析的な議論。ポアンカレ級数、二次モーメント |
| 上界の鎖 | `New.UpperBound` | 1,983 | 338 | テータ持ち上げの議論。シーソー恒等式、合成持ち上げ、衝突と例外的な素数 |
| 下界の体積の比 | `New.Determinant`、`New.OneLift` | 1,778 | 747 | テータ持ち上げの議論。鎖を分ける、比較作用素、L 値の比 |
| 数論幾何（良いひねり） | `New.Congruences` | 1,644 | 11 | 合同、セルマー群、ガロア表現（Lib の約 4,800 宣言を引き連れる） |
| jet の評価 | `New.Derivatives` | 727 | 10 | ①〜④ と正規形。CM 楕円曲線のテータ関数 |
| 組み立て | `New.Reduction`、`New.Main` | 431 | 2 | データ、格子と高さ、主不等式 |

**関係**

```
jet の評価 ──→ 上界の鎖（テータ持ち上げ）──→ 上界 A(a)・A(b) ─┐
                                              定理 B（張る理論）─┼→ 主不等式
jet の評価 ──→ 下界の体積の比（テータ持ち上げ）──→ 下界 C ─────┘
                       ↑
              良いひねりの族（数論幾何）
```

- **互いに独立な塊が三つある**：jet の評価、張る理論（定理 B）、数論幾何。テータ持ち上げの議論（上界の鎖、下界の体積の比）が、jet の評価を主不等式につなぐ。
- **jet の評価は、数学の中心だが、コードの量では小さい**。量が大きいのは、張る理論と数論幾何。
- **張る理論と数論幾何は、テータ持ち上げの理論を、証明の道具としては使わない**。直接使う宣言は 17 と 11 で、どれも同じフォルダに置かれた小さな道具（素点の集合、剰余環など）。
- **張る理論（定理 B）は、主不等式の所で初めて入る**。上界・下界の議論とは、対象の定義（空間 Y₀ の基底の添字、パラメータ、主レベルの保型形式の空間）を共有するだけで、並列。
- **数論幾何は、下界の途中に、定理一つ（良いひねりの族の存在）で入る**。下界から数論幾何へ行く定理は 4 個だけ。逆向きに、数論幾何の側は、下界の側の定義（組、主な組、L 値の比、降下の組、偽の持ち上げとの直交、分母の上界）を多く使う。良いひねりの条件そのものが、テータ持ち上げで定義した対象についての条件だから。証明は持ち上げと独立。
- **張る理論のフォルダの中の、重複度の部分**（`New.Spanning.Multiplicities`、2 ファイル、約 900 行）は、下界の「鎖を一本ずつに分ける」所から使われる（目標の次元 ＝ 一本ずつの持ち上げの源の空間の次元、など）。二次モーメントの議論とは別の内容に見える。置き場所だけが張る理論になっている可能性がある（未読）。

**上の図は理想の形で、実際の依存はこれより多い**（2026-11-28、人間の著者の指摘で数え直した）。図は手で描いた模式図で、主な矢印だけを残してある。図は消さない：この形に近づけることが、コードの整理の目標になる。

部分どうしで、使う側が使われる側の定理を何個使っているか（括弧は定義の数）：

| 使う側 ＼ 使われる側 | jet の評価 | 上界の鎖 | 下界 | 張る理論 | 数論幾何 | 組み立て |
|---|---|---|---|---|---|---|
| jet の評価 | | 1（2） | 0 | 0 | 0 | 92（51） |
| 上界の鎖 | 56（25） | | 1（2） | 2（1） | 0 | 127（85） |
| 下界 | 27（21） | 102（111） | | 7（5） | 4（0） | 94（83） |
| 張る理論 | 9（5） | 41（53） | 3（2） | | 0 | 70（49） |
| 数論幾何 | 15（12） | 31（56） | 35（32） | 7（4） | | 91（73） |
| 組み立て | 5（6） | 17（37） | 2（1） | 6（11） | 0 | |

図で省略したもの：
- 「組み立て」は、全部の部分が使う土台（データの定義と基本的な性質）。
- 下界 → 上界の鎖が、定理 102 個。上界と下界は並列ではない。大半は `UpperBound.Objects`（対象の定義のフォルダ）の基本的な事実。ほかに `UpperBound.Kernels` の、jet の大きさの評価の周りの定理（下界が ① に依存する道）。
- 張る理論 → 上界の鎖（41）、数論幾何 → 上界の鎖（31）、数論幾何 → 下界（35）。大半は対象の定義の基本的な事実と、主な組の性質。
- 張る理論・数論幾何 → jet の評価（9、15）は、jet の定理ではなく、`Derivatives.Field`（体と素点）の基本的な事実。

正確な言い方：**三つの塊は、共通の土台の上で独立**。その土台（データ、体と素点、空間や降下の組といった対象の定義）は、独立したフォルダになっておらず、組み立て・jet の評価（`Derivatives.Field`）・上界（`UpperBound.Objects`）のフォルダに分かれて入っている。

**整理への示唆**（案の段階。実施しない）
- **共通の土台を、独立したフォルダにする**（`Derivatives.Field` と `UpperBound.Objects` のうち、ほかの部分から使われるものを出す）。これで、実際の依存が理想の図に近づく。
- 張る理論は、「定理 B」と「目標の空間は 0 でない」（と重複度の定理）だけを外に見せる形に切り出せるはず。
- 数論幾何は、「良いひねりの族が存在する」を外に見せる形に切り出せる。その主張に出てくる定義（下界の側の、持ち上げの対象）は、数論幾何より前に置く必要がある。
- jet の評価は、いまもほかの部分を使っていない（使うのは、組み立ての部分のデータの定義だけ）。

---

## 調査：境目の定理と合流点、土台と置き場所の候補、データによらない宣言、フォルダの輪（2026-11-29）

調査だけ。コードは変えていない。道具 `study/tools/borders.py`、結果 `study/data/grh/borders.json`、HTML の節「境目と合流点：土台、置き場所、フォルダの輪」。対象は grh の、主不等式の閉包の New。

**考え方（人間の著者、2026-11-28）**：接点の補題が、一か所でしか使われないのか、複数の所で使われるのか。複数で使われるなら、どこで合流するのか。同じグループの中で合流するなら、結局一つ。離れた所で合流するなら、共有されている。

**合流点は機械的に出せる**：その宣言を使う道が全部通る、一番近い宣言（支配木）。宣言ごとに一つ決まるので、宣言のグループ分けに頼らない。六つの部分は、結果を読む物差しとしてだけ使う。
- 合流点が根の側（組み立て）まで上がる → あちこちから使われている → **土台の候補**
- 使う宣言が全部、置いてある部分とは別の一つの部分にある → **置き場所の候補**
- 合流点が、使う側の部分の中にある → 接点は一つ

**結果**
- New の定理 7,738 個のうち、使う部分が一つだけのものが 95%。境目の定理（ほかの部分から使われる定理）は、数論幾何 4、張る理論 21、下界 40、jet の評価 74、上界の鎖 146、組み立て 185。
- 上界の鎖の境目の定理 146 個のうち、合流点が組み立てまで上がるものが 91、下界にあるものが 52。jet の評価は 74 個のうち 49 が組み立てまで上がる。
- **土台の候補 126 個**。`UpperBound.Objects`（対象の定義：基底の添字、空間、パラメータ、鎖、降下の組）と `Derivatives.Field`（体と素点）に集まる。
- **置き場所の候補 100 個**。多い組は、上界の鎖にあって下界だけが使うもの（25）、jet の評価にあって上界だけが使うもの（15）、組み立てにあって上界だけが使うもの（12）。
- **データによらない宣言が 70%**（6,916 / 9,829）：主張にも中身にも、パラメータもデータも（推移的にも）現れない。張る理論 95%、数論幾何 79%、上界の鎖 60%、下界 50%、jet の評価 44%、組み立て 23%。Lib と New の切り分けを考える材料（ただし、「データによらない」は「既知の一般論」を意味しない）。
- **フォルダの輪は、少数の辺でできている**：New のフォルダ（三段目まで）42 個のうち 35 個が一つの輪。しかし、理想の並び（土台 → jet の評価 → 上界 → 下界 → 張る理論 → 数論幾何 → 主不等式）に逆らう辺は、25 組、宣言の辺で 92 本だけ（フォルダをまたぐ辺 53,781 本のうち）。主なもの：`Reduction.Data → Derivatives.Field`（15）、`UpperBound.Size → Reduction.PrimeSums`（14）、`Derivatives.Sharpness → UpperBound.Size`（12）、`Determinant.* → Spanning.Multiplicities`（14）。
- ファイルの間には、もとから輪は無い（Lean が許さない）。

**整理への示唆**（案の段階。実施しない）
- 逆らう辺 92 本の両端にある宣言を動かせば、フォルダの輪は消える。数は少ないので、一つずつ見て決められる。
- 土台の候補 126 個と、体と素点・対象の定義のフォルダを、独立した土台のフォルダにまとめる。
- 張る理論のように、ほとんどがデータによらない部分は、「一般の形の理論」と「この証明への当てはめ」に分けて置ける。

---

## 調査：動かせるか（2026-11-29）

調査だけ。道具 `study/tools/borders.py` の「動かせるか」、HTML の節「境目と合流点」の小節 6。

**調べ方**：理想の並びに逆らう辺 92 本の一本一本について、使われる側の宣言の閉包が、使う側より上の段に届くかを見る。届かなければ（2 個以下）、置き場所だけの問題。機械の判定は、置き場所だけ 49 本、上の段に届く 43 本。届く 43 本の中身を見て、三種類に分けた。

| 種類 | 本数 | 中身 | すること |
|---|---:|---|---|
| 置き場所だけ | 約 55 | 素数の和の定義（`mainAmount`、`mainPrimeSum`、`totalRemainder`、`localPrimeSum`、`localPrimeSumTotal`）、`lambdaKResidueClass`、`logDerivMean`、小さな補題（`Rows.span_piM`、`goodProjTranslate`、`norm_finMultiplier_eq_one` など）、目標の格子の定義 | 宣言を下の段に移す |
| まとまりごと動かせる | 約 30 | 重複度（`Spanning.Multiplicities`、2 ファイル、59 宣言）、体と素点（`Derivatives.Field`、3 ファイル、155 宣言） | ファイルごと移す |
| 本当の依存 | 6 | データの定義 → 真空の理論（`vacuumBoundConst`、3 本）、下界 → 張る理論（`finrank_targetForms_ne_zero`）、下界 → 数論幾何（`exists_isRegularFamily`）、下界 → 離散系列の付録 | 並びの置き方を直すか、依存そのものを見直す |

**まとまりごとの結果**
- **重複度**：張る理論のほかのファイルに、一つも依存していない。外への依存は、土台（`Reduction.Data`、`Derivatives.Field`）、対象の定義（`UpperBound.Objects`）、下界の一つのファイル（`Determinant.Norms` の 3 宣言）だけ。使うのは下界（`Determinant`、`OneLift`）と数論幾何。**張る理論から出して、下界の側に置ける**。
- **体と素点**：3 ファイルとも、外への依存はデータの定義のフォルダだけ（`ChosenPlaces` から真空のファイルへ 1 本）。六つの部分の全部から使われている。**土台に置ける**。
- **素数の和**（`Reduction.PrimeSums`、1 ファイル、12 宣言）：定義（主項、期待値、rem）は、データの定義と、フォン・マンゴルトの重みの定義にしか依存しない。rem を誤差項 R_q で書く恒等式だけが、零点の側のファイルを使う。**定義を土台に、恒等式を上に、と分けられる**。
- **対象の定義**（`UpperBound.Objects`、12 ファイル、607 宣言）：7 ファイル（`AuxiliaryPair`、`InsertBlock`、`LabelsAndIndexTypes`、`LiftChains`、`LiftLawsModuloN`、`Parameters`、`Weights`）は、土台にしか依存しない。**そのまま土台に移せる**。残りの 5 ファイル（`Columns`、`Rows`、`PoincareMap`、`RowChain`、`CharactersAtLevel`）は、シーソー恒等式のフォルダなどへの依存が数本ずつあり、一本ずつ見る必要がある。

**土台について分かったこと**：土台は、初等的なものだけではできていない。データの定数 `constantBound` の定義が、「真空を整にできる」という定理（CM の主定理を使う）から選んだ定数 `vacuumBoundConst` を使っている。つまり、データの定義そのものが、jet の評価の側の定理に依存している。choose で作った定義の一つで、別のチャットの作業（choose の整理）と関係する。

**効果の見積もり**：置き場所だけの約 55 本と、まとまりごとの約 30 本を直せば、逆らう辺は 6 本になる。そのうち 2 本（数論幾何、付録）は並びの置き方で消える。残るのは、データ → 真空の理論（3 本）と、下界 → 張る理論（1 本）。

