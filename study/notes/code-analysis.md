# 文書から移したコードの分析

書いたのは Claude。数学の文書（`study/notes/mainineq-grh.pdf`、`study/notes/outline-jet.pdf`）にあった、Lean のコードの分析の部分（依存の閉包、フォルダの集計、Lean での場所の表）を、HTML で読めるように移したもの（2026-11-28）。数は機械の集計、「解釈」と書いた所は推測を含む。変換は `study/tools/tex_blocks_to_md.py`、作り方は `study/tools/adhoc/make_code_analysis_md.py`。

## 余体積に関わる宣言の分布と依存（grh）


`study/data/grh/slice-twisted-lattice.md`（`study/tools/slice_report.py`）による。

- 抽象的な道具は名前空間 `TwistedLattice` の 40 宣言（定義 18、定理 22）で、**全部が一つのファイル** `New/Reduction/Lattices/TwistedLattice.lean` に在る。
- 具体的な格子は `Data.targetLattice` 一つ（`New/Reduction/IntegralTargetForms.lean`）。
- 名前空間の外で、主張に余体積・指数・体積などが現れる宣言は 8 個だけ（`targetLattice` とその性質 4、定理 A(b) の側 3、定理 C）。


```
star_inequality
├─［上界・余体積］ covolumeLe_of_normSqAt_le（ハダマール。閉包 31）
│      ← 材料：形式の長さ 定理 A(a) span_short_…（New 4,054）
├─［指数］ IndexLe.mono、定理 A(b) indexLe_normalizedPoincare（New 3,964）
│      → indexLe_card_mul（閉包 26）→ indexLe_of_colengthDvd
├─ 定理 B enough_forms
└─［下界］ 定理 C integral_forms_long（New 7,864）
       └─ covolume_add_index_nonneg（閉包 88）= 積公式の議論
            ├─ CovolumeLe.norm_map_det_gram_le、CovolumeLe.sumElim
            ├─ heightLe_pow_mul_det_gram ← norm_pow_mul_det_gram_le
            │     ← exists_matrix_elim_mem_lattice、norm_det_mul_det_gram_le_one
            │          ← norm_inner_le_one（整なベクトルの内積は整）
            └─ volume_ne_zero
       C が渡す材料：
         ・補助の形式 z：exists_span_isAuxiliaryForm_eq_top（New 2,163）
         ・素数ごとのひねりと体積の比の高さ：
             exists_hasSmallRatios_heightLe_liftDeterminant_div（New 6,954）
             heightLe_chainDeterminant_one_div（New 1,321）
```

**観察。**余体積の議論そのもの（ハダマールの上界と積公式の下界）は 100 宣言ほどの軽い層で、普通の格子の「整数のグラム行列式は $1$ 以上」の一般化。**重いのは材料**：上界は形式が短いこと（A(a)）、下界は体積の比の高さ（C の大部分）。


## 上界と下界の性格（宣言の数つき、grh）




|  | 上界（A・B） | 下界（C） |
|---|---|---|
| 性格 | 短いベクトルを作る（構成。ミンコフスキー型） | 格子の余体積を下から抑える（評価） |
| 余体積の扱い | ハダマールで機械的に（31 宣言） | 積公式（88 宣言）＋体積の比の高さ |
| 中身の重さ | 形式が短いこと（A(a)、New 4,054） | ひねりとの体積の比（New 6,954） |
| 主項 main の出どころ | 合成持ち上げの大きさの評価（推測） | 体積の比の高さ（推測） |


## 上界と下界の依存閉包：数論の宣言はどちらに現れるか（両版）


「下界は数論幾何、上界はアルキメデス的な解析」という見立てを、依存の閉包で確かめた。宣言 $h$ の**閉包**は、$h$ から依存の辺（型か値に現れること。自動生成の宣言は親に寄せる）をたどって届く宣言の全体。表の数は、閉包に入る宣言のうち、そのフォルダ（`Lib/` か `New/` の 2 段目）にあるものの数。「上界だけ」は A(a)・A(b)・B の閉包の合併に入り C の閉包に入らないもの、「下界だけ」はその逆。機械の集計（`study/tools/bound_composition.py`、出力は `study/data/grh/bound-composition.md`）。



| フォルダ | A(a) | A(b) | B | C | 上界だけ | 下界だけ |
|---|---|---|---|---|---|---|
| *数論幾何* |  |  |  |  |  |  |
| Lib.GaloisRep（ガロア表現） | 52 | 53 | 52 | 746 | 0 | 693 |
| Lib.PadicHodge（$p$ 進ホッジ） | 5 | 5 | 5 | 1,034 | 0 | 1,029 |
| Lib.PadicComparison（比較定理） | 1 | 1 | 1 | 556 | 0 | 555 |
| Lib.Cohomology（エタール） | 6 | 6 | 6 | 1,048 | 0 | 1,042 |
| Lib.Shimura（志村多様体） | 132 | 132 | 144 | 1,459 | 0 | 1,315 |
| Lib.Cyclotomic | 0 | 0 | 0 | 143 | 0 | 143 |
| New.Congruences（合同・Selmer） | 0 | 0 | 0 | 1,644 | 0 | 1,644 |
| New.Determinant | 4 | 4 | 5 | 1,027 | 0 | 1,020 |
| New.OneLift | 1 | 1 | 1 | 751 | 0 | 750 |
| *古典的な数論（両方に現れる）* |  |  |  |  |  |  |
| Lib.ClassField（素点・局所体・ヘッケ指標） | 667 | 667 | 666 | 1,198 | 0 | 531 |
| Lib.CM（CM 理論・形式群） | 581 | 581 | 581 | 595 | 0 | 14 |
| *上界の側の中身* |  |  |  |  |  |  |
| New.UpperBound | 1,804 | 1,721 | 1,704 | 578 | 1,405 | 162 |
| New.Spanning | 1,133 | 1,133 | 2,935 | 2,572 | 398 | 35 |
| Lib.Weil（ヴェイユ表現） | 1,609 | 1,580 | 1,580 | 1,782 | 225 | 397 |
| New.Derivatives | 497 | 481 | 481 | 642 | 85 | 230 |
| 閉包の全体 | 11,079 | 10,965 | 13,521 | 23,161 | 2,235 | 11,577 |


**読み取れること。**
1. ガロア表現・$p$ 進ホッジ・比較定理・エタールコホモロジー・志村多様体・合同（Selmer）は、ほぼ全部が**下界の閉包にだけ**現れる。
1. 上界の閉包に入る、これらのフォルダの宣言は少なく、中身は一般的な補題だった：Cohomology の 6 は整閉な局所環の補題（`New.Variety.IsAbsIntegrallyClosedLocal`）、PadicHodge の 5 は $\overline{\mathbb{Q}}_p$ とそのガロア群の定義（素点の扱いに使う）、PadicComparison の 1 は平坦性のインスタンス、GaloisRep の 52 は Hilbert 90 のファイルにある副有限環の補題（Witt の定理・直交枠から使う）。置き場所のせいで数論のフォルダにあるだけ。Shimura の 140 前後も、複素テータ関数（Appell–Humbert、テータ空間の次元公式）とアデールの枠で、整モデルではない。
1. ただし上界は**純粋にアルキメデス的ではない**。Lib.CM（581。CM 格子のテータ関数、形式群、良い還元、等分点の値の整数性）は、A の閉包に New.Derivatives（`FormalGroup.FrobeniusCongruence`、`Vacuum.IntegralVacuum` など）から入る。Lib.ClassField（667。素点・局所体・付値・ヘッケ指標）は、`New.Reduction.Data.FieldsAndPlaces` や `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes` から入る。解釈（推測を含む）： A(a) は「整な短いベクトルが張る」主張で、形式の整数性に CM 理論と形式群を、素数の和 $s_{\mathrm{fin}}$ に素点ごとの付値の数え上げを使う。C の数論幾何とは種類の違う、古典的な算術。
1. 上界にだけある 2,235 宣言の中心は UpperBound・Spanning・Weil。入口のファイル名は、ベッセル関数（`Spanning.Bessel.OpenCellPairing`）、ポアンカレ級数の展開と打ち切った積分（`Spanning.Unfolding.CutoffIntegral`）、二次モーメントの数え上げ（`Spanning.SecondMoment.FewTranslates`）、シーソーの計算（`UpperBound.Seesaw.EdgePairEvaluation`）、Fock 模型（`Lib.Weil.Fock.PolynomialVectors`）。解釈（推測を含む）： 抽象的な関数解析より、**具体的な関数の積分の評価と、実群の表現論（ヴェイユ表現・離散系列）**（ファイル名と宣言名からの読み取り。証明は読んでいない）。

閉包に入ることは、その宣言が証明の本質に効くことを意味しない（一度でも型か値に現れれば入る）。辺の種類で「定義の中の定理」を除いて数えても、この表の傾向は変わらない（`study/data/grh/bound-composition-def.md`）。

#### compact 版で同じことを見る

compact 版（`grh-compact/`）では、A と B が一つの定理 `Data.exists_family_covolumeSq_le` にまとまっている。A の中身の定理 `Data.span_short_ramifiedColumns`、B の `Data.enough_forms`、まとめた定理、C の `Data.integral_forms_long` の閉包を比べた。全部の辺でたどると、まとめた定理の閉包（10,755）が C の閉包（11,995）をほぼ含み、上界だけは 267 しかない。B から C の中身に入る辺 `Data.finrank_rows_ne_zero` $\to$ `Data.ramifiedColumns_fill_rows`（`study/notes/refactor-ideas.md` の案 2）と、定義の中の定理の辺が効いている。下の表は、これらの辺を仮に除いた見方（`study/data/grh-compact/bound-composition-hyp.md`）。



| フォルダ | A | B | A＋B | C | 上界だけ | 下界だけ |
|---|---|---|---|---|---|---|
| Lib.GaloisRep | 0 | 246 | 246 | 247 | 1 | 2 |
| Lib.PadicHodge | 4 | 555 | 555 | 803 | 0 | 248 |
| Lib.PadicComparison | 0 | 337 | 337 | 337 | 0 | 0 |
| Lib.Cohomology | 3 | 788 | 788 | 788 | 0 | 0 |
| Lib.Shimura | 122 | 912 | 912 | 913 | 0 | 1 |
| Lib.ClassField | 86 | 623 | 627 | 771 | 0 | 144 |
| Lib.CM | 166 | 166 | 195 | 198 | 0 | 3 |
| New.Selmer | 0 | 31 | 31 | 266 | 0 | 235 |
| New.Lift | 0 | 0 | 0 | 156 | 0 | 156 |
| New.Filling | 0 | 590 | 590 | 103 | 489 | 2 |
| New.RealPlace | 0 | 296 | 296 | 0 | 296 | 0 |
| New.Seesaw | 33 | 274 | 334 | 186 | 168 | 20 |
| 閉包の全体 | 1,713 | 10,226 | 10,652 | 10,327 | 1,857 | 1,532 |


**読み取れること。**
1. **A だけを見ると grh と同じ**：ガロア表現・$p$ 進ホッジ・エタールはほぼ $0$ で、CM（166）・Shimura の複素テータ（122）・ClassField（86）がある。
1. **B が数論幾何をほぼ全部含む**（辺を除いた後でも）。最短の道は次のとおり（括弧はファイル）。
`enough_forms`（`Endgame.ShortAndEnough`）\\ $\to$ `ramifiedColumns_fill_rows`（`Filling.FillingTheorem`）\\ $\to$ `finrank_rows_le_mass`（`Filling.RowDimension`）\\ $\to$ `finrank_rows_eq_finrank_goodForms`（`Trace.GoodFormTransfer`）\\ $\to$ `hasRigidLabels_spaceW`（`Trace.LabelRigidity`）\\ $\to$ `occurringLabels_subsingleton`（`GaloisRep.LabelUniqueness`） 等式 `finrank_rows_eq_finrank_goodForms` の閉包だけで 8,236 宣言、エタール 788・$p$ 進ホッジ 555・比較定理 337・ガロア表現 245 を含む。
1. grh でこれに当たるのは、B の次元の評価 が使う等式。
`targetDim_le_card_mul_besselDegree_mul_mass`\\（`New/Spanning/SecondMoment/SpanningTheorem.lean:93`）\\ $\to$ `targetDim_eq_finrank_goodForms_spaceW`\\（`New/Spanning/Multiplicities/EqualMultiplicities.lean:406`） 主張は同じ形（目標の次元 ＝ 定値空間 $W_j$ の上の良い形式の次元）で、どちらの版も**ヘッケ作用素のトレースが二つのユニタリ群 $U(Y_0)$・$U(W_j)$ の良い形式の上で等しいこと**（`trace_heckeOnGood_eq`）の $T = 1$ の場合として示す。違うのはこのトレースの等式の証明：
  - grh（`EqualMultiplicities.lean:270`）：良い形式への射影 $e_0$ をラベルの冪等元の和 $\sum_c e_c$ に分け、各 $T e_c$ の試験関数が一つの分解する素点でカスプ的であることを示して、簡単な跡公式（`trace_eq_of_isCuspidalAt`）を当てる。ラベルの剛性は要らない。閉包は 5,048、ガロア表現 48、$p$ 進ホッジ・エタール $0$。
  - compact（`New/Trace/GoodFormTransfer.lean:56`）：二つの空間が**ラベルの剛性**（`HasRigidLabels`：ヘッケ固有系ごとに、選んだ素点で現れる原始的なラベルは高々一つ）を満たすことを仮定し、それで $e_0$ を固有系ごとに別の冪等元に取り替えてから跡公式を当てる。剛性の証明 `occurringLabels_subsingleton`（`New/GaloisRep/LabelUniqueness.lean`）は、保型形式に付くガロア表現の局所大域整合性（`Lib.GaloisRep.LocalGlobal.LabelCompatibility`）と $\mathbb{C} \cong \overline{\mathbb{Q}}_2$ を使う。ファイル冒頭の注釈は、内部形式の間の移送、重複度一、深さ $0$ の型の一意性を既知として挙げる。
 同じ主張を二つの版が別の議論で示している。`choose` で作る定義の辺（前の集計で問題にしたもの）は関係しない：この道の辺は全部、定理の証明の中で使う辺。
1. したがって「上界に数論幾何が要らない」は grh 版で成り立つ観察で、compact 版では B の中の次元の等式の示し方のために成り立たない。解釈（推測を含む）： どちらの版も B で使うのは「目標の次元 $\le$ 主レベルの形式の次元」の向きだけ。数学として数論幾何が要るのは C の方。



## 上界が Lib から使うもの（grh）


上界の三つの定理の閉包に入る Lib の宣言を、3 段目のフォルダで数えた（多い順の抜粋。題は `grh/CONTENTS.md`）。


| フォルダ | 宣言 | 中身 |
|---|---|---|
| Lib.Weil（Construction、Periods、DualPair、MixedModel、Fock） | 1,459 | ヴェイユ表現の構成と模型、双対対、テータ持ち上げ、ベッセル周期 |
| Lib.Adelic（TraceFormula、AutomorphicForms、Unitary） | 1,001 | アデールのユニタリ群、保型形式、ポアンカレ級数、トレースの比較 |
| Lib.DiscreteSeries（Bruhat、FlenstedJensen、Theta、Bessel、Haar） | 1,020 | $U(p,q)$ の離散系列、ベッセル関数、ブリュア分解、ハール測度、局所テータ対応 |
| Lib.GLn.SchurModule | 288 | $\mathrm{GL}(n)$ の多項式表現、Weyl 加群のグラム行列 |
| Lib.CM（Sigma、Integrality、FormalGroup） | 448 | CM 楕円曲線のテータ関数、値の整数性、形式群 |
| Lib.ClassField.Places | 253 | 素点、局所体 |
| Lib.LocalGL.Green | 146 | 有限体の上の $\mathrm{GL}_n$ の表現（ラベル） |
| Lib.SiegelWeil.OneVector | 92 | 局所密度、ジーゲルの質量公式 |



## 定理 C の四つの材料の閉包

**四つの材料。** 定理 C は `covolume_add_index_nonneg` に次の四つを入れる（grh の閉包の大きさ。括弧は New の宣言）。


| 材料 | grh／compact | 閉包（grh） |
|---|---|---|
| 補助の形式 | `exists_span_isAuxiliaryForm_eq_top`／`crude_rows` | 8,892（2,163） |
| 素点ごとのひねり | `exists_isRegularFamily`／`exists_isFitFamily` | 16,658（3,094） |
| 持ち上げの単射性 | `injective_lift_targetLattice`／`Exchange/ChainNorms` | 7,118（1,117） |
| 体積の比の高さ | `heightLe_chainDeterminant_one_div`／`heightLe_volume_ratio_sq` | —（主項はここから） |


## 下界の部品とフォルダの対応（両版）


どの部品も、テータ対応の明示的な恒等式で、ひねりを変えたときの変化をヘッケ L 値に押し込める種類の議論。


| 部品 | 中身（注釈から） | grh | compact |
|---|---|---|---|
| ① 鎖を分ける | 持ち上げと降下の三角形、正方形の可換性（上がって下がる $=$ 下がって上がる、L 値の因子を除く）、**交換恒等式**（補空間の階数のテータ積分が定数倍で一致、定数は L 値。Siegel–Weil 型）、有限環の上の線形代数 | `Determinant/Chain`、`Determinant/Exchange` | `Rows/RowVolume`、`Exchange/TriangleNorms`・`OneSquare`・`ExchangeTheorem` |
| ② 一本の持ち上げ | 比較作用素 $U_\vartheta = \mathrm{glue}_\vartheta \mathrm{glue}_\vartheta^*$（ひねりによらないテータ級数を三回の交換で貼る）、Q の外で整、$\vartheta=1$ で短い、偽の持ち上げに直交。積が張る（最大値の点の周りの解析）、偽の持ち上げの周期が消える（降下の塔） | `OneLift/ComparisonOperator`、`OneLift/FalseLifts` | `Rows/ComparisonForms`・`Separation`・`MemberOrthogonality`、`SiegelWeil` |
| ③ ヘッケ値の比 | ランク 1 の持ち上げのノルム $=$ L 値（Rallis）、$s_\infty$ と試験形式の付値 | `OneLift/HeckeValues` | `Rows/HeckeValueHeight`、`Exchange/CharacterLiftNorm` |
| ④ 補助の形式 | 二つのユニタリ群の格子の中の経路、曲がり一回 $=$ 正方形一つ（L 値の比を一つ払う）、$m^2$ 回で最初の経路から最後の経路へ。本数 $\le 4d/b^2$ なのでコストは誤差 | `Determinant/AuxiliaryForms` | `Exchange/CrudeRows`・`Grid*`・`RowLadder` |
| ⑤ まとめ | 積公式 | `covolume_add_index_nonneg` | `integral_forms_long` の中 |



## Lib のフォルダの中身と、数論幾何はどこから届くか（両版）

**Lib のフォルダの中身。**


| フォルダ | 中身（grh の `CONTENTS.md` と compact の注釈から） | 分類 |
|---|---|---|
| Cohomology | スキームのコホモロジー：エタール、固有・滑らかな底変換、Kummer 列と $\mathcal{O}(1)$ の Chern 類、Künneth、Hodge、Woods Hole | 数論幾何 |
| ClassField | 素点、局所体、大域・局所類体論、ヘッケ指標と L 関数、Grunwald、Greenberg–Wiles。**ガロアコホモロジーはここ**（`ClassField/GaloisCohomology`） | 代数的整数論 |
| Cyclotomic | Stickelberger、Kolyvagin のコサイクル、Voronoi、Ш の奇部分 | 代数的整数論 |
| LocalGL | 有限体・局所体の上の $\mathrm{GL}_n$ の表現：Green の指標、パラホリック、岩堀と $U_p$、Shintani 降下（compact はさらに Tadić、Taylor–Wiles、跡公式の比較） | 表現論 |
| GaloisRep | 定値ユニタリ群の保型形式にガロア表現を付ける、局所大域整合性、底変換、擬指標、Taylor–Wiles | 数論幾何 |
| PadicHodge | 周期環、クリスタリン表現、Kisin 加群、Bloch–Kato、Tate–Sen | 数論幾何（$p$ 進） |
| PadicComparison | Hodge–Tate 写像、クリスタリン比較、$p$ 進コホモロジーのフロベニウス合同 | 数論幾何（$p$ 進） |
| Shimura | アーベルスキーム、PEL 型志村多様体の整モデル、Eichler–Shimura、固有系でコホモロジーからガロア表現を切り出す。ほかに複素テータ関数 | 数論幾何 |

解釈（推測を含む）： GaloisRep・Shimura・Cohomology・PadicComparison・PadicHodge は一つの塔：志村多様体のコホモロジーから固有形式のガロア表現を切り出し、それが $\ell$ でクリスタリンであることを示すための土台。

**どこから届くか。** 主定理の閉包から、良いひねりの存在の定理（と compact ではラベルの剛性 `Data.occurringLabels_subsingleton`）を取り除いてたどり直した（`study/data/lib-arith-reach.txt`）。


|  | grh |  | compact |  |  |
|---|---|---|---|---|---|
| Lib フォルダ | 全体 | ひねりを除く | 全体 | ひねりを除く | ＋ラベルも除く |
| GaloisRep | 746 | 54 | 248 | 246 | 29 |
| PadicHodge | 1,034 | 6 | 808 | 556 | 11 |
| PadicComparison | 556 | 1 | 341 | 341 | 1 |
| Cohomology | 1,048 | 6 | 791 | 791 | 5 |
| Shimura | 1,459 | 144 | 915 | 915 | 138 |
| Cyclotomic | 143 | 0 | 36 | 0 | 0 |
| ClassField | 1,198 | 736 | 773 | 641 | 569 |
| LocalGL | 422 | 219 | 276 | 247 | 193 |
| CM | 595 | 595 | 198 | 198 | 198 |
| DiscreteSeries | 1,386 | 1,384 | 724 | 724 | 722 |

- **grh**：数論幾何の 6 フォルダには、良いひねりの存在を除くとほとんど届かない。残りは一般的な補題（副有限環、$\overline{\mathbb{Q}}_p$ の定義、整閉な局所環、平坦性）と複素テータ関数。
- **compact**：ひねりを除いてもほぼ全部に届き、ラベルの剛性も除くと grh と同じ程度になる。ラベルの剛性は、トレースの等式 `finrank_rows_eq_finrank_goodForms` を通して B と C の両方から使われる（節「compact 版で同じことを見る」）。
- ClassField と LocalGL は、両版とも半分ほどがひねりの外でも使われる：素点、ヘッケ指標（ひねり自体がヘッケ指標）、Green の指標（ラベルと $e_0$）。



## 主項の導出の合流点（両版）


上界で main が出る補題と、下界で main が出る補題を出発点にして、依存閉包の共通部分のうち極大なもの（共通部分の中で、ほかの共通の宣言から使われていないもの。二つの導出が合流する地点）を並べた（道具 `study/tools/common_frontier.py`、出力 `study/data/grh/main-term-frontier.md`、`study/data/grh-compact/main-term-frontier.md`）。
- grh：上界 `weylNormSq_compositeLift_le`（補題（文書））と `gaugeLe_restrictedChain_collisionSum`（補題（文書））／下界 `heightLe_inv_ratio`（補題（文書））。
- compact：上界 `Data.short_forms`／下界 `heightLe_inv_ratio`（`Rows/HeckeValueHeight.lean:154`）。

数の評価の補題や設定の定義を除くと、両版で同じ三種類の部品が合流点に残った。


| 部品 | grh | compact |
|---|---|---|
| ① jet のアルキメデス的な大きさ（コーシー型） | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（`UpperBound/Kernels/JetConjugatesAndBounds`） | `norm_jet_le_of_isAdmissibleComb`（`Rows/MemberKernels`） |
| ② 標準データの持ち上げは付値を上げる | `omega_mem_raises_of_schurJet_le`（`UpperBound/Kernels/ThetaLiftGauge`） | `mem_raises_of_standardData`（`Curve/ConjugatesOfJets`） |
| ③ 分解しない素数でのテータ積の正規形（フロベニウス合同） | `exists_hasNormalForm`（`Derivatives/FormalGroup/ThetaProducts`） | `thetaProducts_normal_form`（`Curve/ThetaProducts`） |

つまり両側とも、**$K$ による CM を持つ楕円曲線のテータ関数の積のテイラー係数（jet）**の、大きさと整除性を数えている。


## jet を調べる道具の共有（両版）


上界 A の閉包と、下界 C の閉包（良いひねりの存在を除く。compact ではラベルの剛性と定理 B も除く）で、jet の道具のフォルダの宣言を数えた（grh：A だけ／C だけ／共通）。


| フォルダ（grh） | 中身 | A だけ／C だけ／共通 |
|---|---|---|
| `Derivatives/FormalGroup` | フロベニウス合同、テータ積の正規形 | 0／0／**92** |
| `Derivatives/Vacuum` | 整な真空、jet の整数性、テイラー級数の尺度 | 4／21／**170** |
| `Derivatives/Field` | CM 体 $E$ の素点、ヴェイユのデータ | 6／15／**133** |
| `Derivatives/Divisibility` | 付値の**下から**の評価（予測される整除性） | **75**／11／15 |
| `Derivatives/Sharpness` | 付値の**上から**の評価（鋭さ） | 0／**182**／2 |

compact の jet の道具 `New/Curve` は 15／6／**68**。付値の向きで分かれる部分は、下からが `Columns/LocalStatement`、上からが `Rows/GluedFormTheta`。

正規形・真空の整数性・素点・jet のアルキメデス的な評価は、上界と下界で同じ宣言を使う。分かれるのは整除性の評価の向きだけ。


## jet に結びつける手続き：それぞれの側だけで使うフォルダ（両版）



| 版 | 上界（A）だけで使う | 下界（C）だけで使う |
|---|---|---|
| grh | `UpperBound/Seesaw` 402、`UpperBound/Divisibility` 270、`UpperBound/ElementaryDivisors` 477 | `Determinant/Exchange` 295、`Determinant/Chain` 189、`Determinant/AuxiliaryForms` 433、`OneLift/ComparisonOperator` 379、`OneLift/HeckeValues` 142、`OneLift/FalseLifts` 129 |
| compact | `Seesaw` 50、`Columns` 59、`TwistedHecke` 96 | `Exchange` 276、`Rows` 229 |

共通の部分はテータ持ち上げそのものとテータ核の評価（grh：`UpperBound/Objects` 共通 294、`UpperBound/Kernels` 共通 42、Lib の Weil）。


## 大枠の文書（outline-jet）の各部の、Lean での場所（両版）


版ごとに、宣言の名前と、`src/New` からのファイルと行。grh と compact で名前が違うものもある（対応は内容で取った）。

#### 第 1 部　jet の四つの評価

下の表は「第 1 部　jet の四つの評価」の主張の場所。
\begin{center}

| 項目 | grh | compact |
|---|---|---|
| ① 大きさ $\le s_\infty$ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`<br> `UpperBound/Kernels/JetConjugatesAndBounds.lean:876` | `norm_jet_le_of_isAdmissibleComb`<br> `Rows/MemberKernels.lean:47` |
| ② 大きさの等式 | `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`<br> `OneLift/HeckeValues/AlgebraicPartSize.lean:338`<br> 高さの形：`heightLe_norm_trivialLift_sq`<br> `OneLift/HeckeValues/AlgebraicPartSize.lean:469` | `Data.Pair.log_norm_map_norm_sq_trivialLift`<br> `Exchange/AlgebraicPartConjugates.lean:52`<br> 高さの形：`Data.heightLe_norm_trivialLift_sq`<br> `Rows/Separation.lean:83` |
| ⓪ 準備：jet を計算しやすい形（フロベニウス合同と正規形。③・④ の土台） | `exists_rescale_theta_eq_pow_mul_one_add_smul`<br> `Derivatives/FormalGroup/FrobeniusCongruence.lean:224`<br> `exists_hasNormalForm`<br> `Derivatives/FormalGroup/ThetaProducts.lean:443` | `CMLattice.jet_theta_prod_integral`<br> `Curve/FormalParameter.lean:27`<br> `thetaProducts_normal_form`<br> `Curve/ThetaProducts.lean:86` |
| ③ 付値 $\ge s_{\mathrm{fin}}$ | `norm_jet_minorProd_jetSeries_le`<br> `Derivatives/Vacuum/Divisibility.lean:215`<br> ③′ 持ち上げ一本：`mem_raises_predictedDivisibility`<br> `UpperBound/Kernels/ThetaLiftGauge.lean:335` | 持ち上げ一本（正規形を使う）：`Data.IsGoodDatum.mem_raises`<br> `Columns/LocalStatement.lean:106`<br> 道具：`norm_schurJet_le`（`Curve/JetDivisibility.lean:65`）、`mem_raises_of_standardData`（`Curve/ConjugatesOfJets.lean:137`。どちらも正規形を使わない一般的な補題） |
| ④ 付値 $\le s_{\mathrm{fin}}$（鋭さ） | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`<br> `Derivatives/Sharpness/BoundAttained.lean:381`<br> 使う所：`exists_isTestForm_le_norm_inner_trivialLift`<br> `OneLift/HeckeValues/TwistedValueHeights.lean:700` | `Data.depth_indicator_jet`<br> `Rows/GluedFormTheta.lean:33` |


#### 第 2 部　橋渡し

下の表は「第 2 部　橋渡し」の主張の場所。
\begin{center}

| 項目 | grh | compact |
|---|---|---|
| 上界：シーソー恒等式 | `seesaw_identity`<br> `UpperBound/Seesaw/SeesawIdentity.lean:624` | `seesaw`<br> `Seesaw/SeesawTheorem.lean:135` |
| 下界：交換恒等式 | `exchange_identity`<br> `Determinant/Exchange/TheoremForPartners.lean:1051` | `exchange_theorem`<br> `Exchange/ExchangeTheorem.lean:16` |
| 下界：正方形 | `one_square_identity_of_isEdgeFamily`<br> `Determinant/Exchange/OneSquare.lean:965` | `one_square`<br> `Exchange/OneSquare.lean:59` |
| 下界：鎖を一本ずつに分ける | `exists_chainDeterminant_one_div_eq`<br> `Determinant/Twist/LongForms.lean:162` | `Data.volume_iota_eq_prod_liftVolume`<br> `Rows/RowVolume.lean:37` |
| 下界：比較作用素 | `exists_normDet_sq_mul_det_eq`<br> `OneLift/LiftVolumeHeight.lean:625` | `exists_comparison_forms`<br> `Rows/ComparisonForms.lean:200` |
| 下界：Rallis の内積公式（L 値 $=$ ノルム） | `inner_thetaLift_constForm_self`<br> `OneLift/HeckeValues/CharacterLiftNorm.lean:469` | `Exchange/CharacterLiftNorm.lean` |


#### 第 3 部　二つの不等式と主不等式

下の表は「第 3 部　二つの不等式と主不等式」の主張の場所。
\begin{center}

| 項目 | grh | compact |
|---|---|---|
| 上界：大きさ | `weylNormSq_compositeLift_le`<br> `UpperBound/Size/ArchimedeanSize.lean:436` | `Data.weylNormSq_Bmu_le`<br> `Columns/LocalStatement.lean:201` |
| 上界：整除性 | `exists_err_gaugeLe_compositeLift`<br> `UpperBound/Divisibility/LocalDivisibility.lean:494` | `Data.exists_indexDvd_Bmu_divisible`<br> `Columns/LocalStatement.lean:285` |
| 定理 A | A(a) `span_short_integralRamified_eq_top`<br> `Reduction/ShortAndEnough.lean:254`<br> A(b) `indexLe_normalizedPoincare`<br> `Reduction/ShortAndEnough.lean:373` | `Data.short_forms`<br> `Endgame/ShortAndEnough.lean:138`<br> （(a)(b) を一つに） |
| 定理 B | `enough_forms`<br> `Reduction/ShortAndEnough.lean:448`<br> 抽象的な補題：`isSpread_of_second_moment`<br> `Spanning/SecondMoment/FewTranslates.lean:320` | `Data.enough_forms`<br> `Endgame/ShortAndEnough.lean:173`<br> 抽象的な補題：`Heights/OneDeterminant.lean` |
| 下界：主要な組の比 | `heightLe_inv_ratio`<br> `OneLift/HeckeValues/TwistedValueHeights.lean:860` | `heightLe_inv_ratio`<br> `Rows/HeckeValueHeight.lean:154` |
| 下界：一本の持ち上げ | `heightLe_liftDeterminant_ratio`<br> `OneLift/LiftVolumeHeight.lean:729` | `heightLe_liftVolume_ratio`<br> `Rows/LiftVolumeHeight.lean:103` |
| 下界：体積の比 | `heightLe_chainDeterminant_one_div`<br> `Determinant/Twist/LongForms.lean:180` | `Data.heightLe_volume_ratio_sq`<br> `Endgame/LongForms.lean:19` |
| 下界：積公式 | `TwistedLattice.covolume_add_index_nonneg`<br> `Reduction/Lattices/TwistedLattice.lean:477` | `Data.integral_forms_long` の証明の中 |
| 定理 C | `integral_forms_long`<br> `Determinant/Twist/LongForms.lean:214` | `Data.integral_forms_long`<br> `Endgame/LongForms.lean:63` |
| 主不等式 | `star_inequality`<br> `Reduction/MainInequality.lean:87` | `star_inequality`<br> `Main.lean:121`<br> A と B をまとめた族：`Data.exists_family_covolumeSq_le`<br> `Endgame/LongForms.lean:78` |


#### a-place の長い行とレベル N

下の表は「a-place の長い行とレベル N」の主張の場所。
\begin{center}

| 項目 | grh | compact |
|---|---|---|
| レベル $N$ が超過を打ち消す | `card_aPlaces_mul_excess_le`<br> `UpperBound/Size/ArchimedeanSize.lean:130` | `Data.heightPerRow_le`<br> `Endgame/ShortAndEnough.lean:48`<br> （注釈「Choice of the level prime」） |
| 数の組み替え（main と rem） | `mainAmount_sub_add_two_mul_sum_gain`<br> `UpperBound/Size/ArchimedeanSize.lean:178` | 同上 |
| 期待値 $s_{\mathrm{main}}$ | `mainPrimeSum`<br> `Reduction/PrimeSums.lean:68` | `Data.mainAsk`<br> `Endgame/ShortAndEnough.lean:36` |
| rem | `totalRemainder`<br> `Reduction/PrimeSums.lean:73` | `Data.remainder`<br> `Endgame/ShortAndEnough.lean:42`<br> （a-place を tops と呼ぶ） |
| rem と誤差項 $R_q$ | `totalRemainder_eq`<br> `Reduction/PrimeSums.lean:177` | `Data.remainder_eq`<br> `Endgame/ShortAndEnough.lean:86` |


#### 第 4 部　誤差の制御

下の表は「第 4 部　誤差の制御」の主張の場所。
\begin{center}

| 項目 | grh | compact |
|---|---|---|
| 上界：単因子の評価 | `FrobeniusCycle.elementary_divisors`<br> `UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean:1166`<br> 使う所：`IsMarked.isOntoUpToColength_scaledHeckeOperator`<br> `UpperBound/Divisibility/MarkOperator.lean:345` | `hasType_twisted_hecke`<br> `TwistedHecke/ElementaryDivisors.lean:217` |
| 下界：良いひねりの定義 | `IsRegularFamily`<br> `Determinant/Twist/FitTwists.lean:229` | `Data.IsFitFamily`<br> `Selmer/FitTwists.lean:256` |
| 下界：良いひねりの存在 | `exists_isRegularFamily`<br> `Congruences/FitTwistsExist.lean:517` | `exists_isFitFamily`<br> `Selmer/FitTwistsExist.lean:24` |



