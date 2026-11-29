# Spanning フォルダのリファクタリング候補（grh-snapshot/src/New/Spanning、読むだけの調査）

場所はすべて `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/Spanning/` からの相対パスです。ファイルは一切書き換えていません。

確かさの書き方：「確認済み」は定義や主張のコードを読んで確かめたもの、「推測」は名前や docstring からの推測です。件数は固定文字列の grep で数えた行数で、docstring の行も含みます。

---

## 9. 全体の筋（冒頭の説明から。個々の証明は読んでいません）

**抽象データと具体データ**

- `Filling E 𝔰`（Unfolding/Setup.lean:62）が filling 定理の抽象データです。素数 N、二つの素数 p₀・p₁ と選んだ素点、ϖ、パラメータ b、U(X₀) のレベル `sourceLevel`、各無限素点の `BesselSystem` からなります。
- 追加の仮定は `Filling.IsAdmissible`（Setup.lean:525）です。
- `Data.filling`（Bessel/FillingData.lean:467）が `New.Data` から `Filling` を作ります。Bessel 系は `(D.exists_besselSystem v).choose` で取ります。
- `Data.filling_fits`（Unfolding/FillingAdmissible.lean）が、空間 Y₀ がこのデータに合うこと（`Filling.Fits`）を示します。同じファイルで `IsAdmissible` も示します。
- `Data.levelX_zero_eq_comap` が、`D.levelX 0` は K(M) の逆像であることを示します。
- 以後の評価はすべて抽象側（`S : Filling`）で述べられ、SecondMoment/SpanningTheorem.lean で `D.filling` に適用されます。

**段**

1. **Bessel（実素点）**
   - Bessel 系の存在：LargeFunction（停留点）、CutTailBound（減衰と切断）、SchurBound、Frames/RealBandLimits（切断関数の局所評価 `HasLocalBounds`）から、FillingData の `exists_besselSystem` へ。
   - 開胞体の評価：GramSection → MeanValue → SobolevBound → OpenCellBound（`exists_isOpenCellBound`）→ OpenCellPairing（全素点まとめて）。
   - Orthonormality：W の座標が正規直交であること。
2. **Unfolding**
   - PoincareSeries：`Fits` とポアンカレ級数。`petersson_poincare` で、ペーターソン積が振幅の和 `amplitudeSum` になります。
   - SeriesPeriod と BesselFormula：`D.poincare` がその級数であること。
   - Terms、Link、TermStructure、Climbing：項 γ の分類（Bessel 部分群、胞体の階数、`remainingTerms` Γ*）。
   - AmplitudeSums、CutoffIntegral、Packing、ReducedPoints、ReducedGroups、BesselLevelStructure：ブロック和の収束、被覆、余体積。
   - SquareExpansion → MomentBounds → Moments：三つのモーメント評価と `isNearIsometry_piTensorElem_comp`。
3. **RemainingTerms**
   - Size：一つのブロックは ν × 軌道の評価の和以下。最上の胞体は OpenCellPairing、それ以下は SchurTest、OneRealPlace、SchurOrbit を使います。
   - Gain：`pairDiscriminant_sq_le`。LinkLattice、OrthogonalLifts、Cut、LinkVectors を使います。
   - Count：`sum_pairDiscriminant_inv_le`。FramesOverLattice、FrameCount、FrameParts、LatticesOfCorank、SiegelLemma、Discriminants を使います。
   - Sum：`secondMoment_remainingTerms_le` と `linkSecondMoment_le_of_le_meetNorm`。これが SquareExpansion に渡ります。
4. **MainTerm**
   - GlobalToLocal：類の和を、T でのクルースターマン和と無限素点の軌道積分の積に書きます。
   - SiegelTopBound：ジーゲルの公式を上界として使います。
   - GlobalSieve：`Filling.sieve`。入力は `SieveSystem` で、実素点は `BesselSystem.hasLocalBounds`、有限素点は FiniteSieveSystem です。
   - EnergyEstimate：`linkSecondMoment_isOpenElement_le`。これが MomentBounds の `sum_secondMoment_le` に渡ります。
   - BadTypes：`bad_types_rare` に渡ります。
5. **Frames**（名前空間は `New.Floors`）
   - 抽象的な「素点」の理論：`Place`、`PlaceData`、`Gauge`。Lengths、Levels、Correlations、Densities、Depth、TwoGauges、QuadricVolumes、QuadricPlancherel、OneFrame、Gains、Shells。
   - 実素点での具体化：RealPlaceGauge、RealShells、RealBandLimits。
   - 有限素点での具体化：StandardLevel、FiniteDepth、FiniteShells、BesselVector、KloostermanSum、TopCorrelation、TopFloor、FiberMeasures、FixedLines。
   - Lengths.lean の冒頭に、このフォルダの案内（段 1〜13）があります。
6. **Multiplicities**
   - HeckeEigensystems → EqualMultiplicities。`targetDim_eq_finrank_goodForms_spaceW` で、Y₀ と W_j の良い形式の次元が等しいことを示します。
   - これが SpanningTheorem の `targetDim_le_card_mul_besselDegree_mul_mass` に渡ります。
7. **SecondMoment**
   - FewTranslates は抽象的な補題です：`isSpread_of_second_moment` と `IsSpread.exists_few_le_finrank_iSup_range`。
   - SpanningTheorem が二つの仮定（`isNearIsometry_e₀_comp_scaledPoincare`、`targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）を供給し、`isSpread_goodPoincare` を出します。
   - `Data.enough_forms` は Reduction/ShortAndEnough.lean:453 にあります。
   - PositiveType.lean の `card_mul_sum_det_eq_zero_le` の使い先は確かめていません。MomentBounds の「開でない元」の評価と推測します。

---

## 候補（重要と思う順）

**1. `Filling` は 42 フィールド**
- 種類：5、3
- 場所：Unfolding/Setup.lean:62–150
- 内訳（確認済み）：
  - 選ぶもの 8：`N`、`levelPrime`、`piN`、`deltaE`、`b`、`chosenPlaces`、`sourceLevel`、`besselSystem`
  - インスタンス 2
  - 構造の条件 13：`classAut_eq_bot` から `span_deltaE` まで
  - 大きさの条件 19：`le_levelPrime` から `pow_chain` まで
- 起きていること：
  - `ten_pow_five_le_varrho`、`pow_le_k`、`pow_chain` などは S に依らず、`Shape` だけの条件です。
  - 重複に見えるものがあります（下の「確かさ」参照）。
  - `sourceLevel` は「選ぶもの」ですが、`IsAdmissible.sourceLevel_eq`（:527）で `principalLevel.comap inclHFin` と決まります。
- 直し方：算術データ、Shape の大きさ条件、b との比較の三つに分け、`sourceLevel` は定義にする。
- 確かさ：フィールドの数と内訳は確認済み。重複は私の算術による推測で、Lean では確かめていません。
  - `one_le_b` は `thousand_le_b` から出る。
  - `thousand_mul_le_k` は `pow_le_k` から出る。
  - `M_le_b_pow`（b²³）と `le_M`（b¹⁹）は b¹⁰ ≤ p_i ≤ b¹¹ から出る。
  - `k_le_b`、`succ_le_b`、`rootDiscr_le_b` は `mul_rootDiscr_pow_le` などから出そう。

**2. 大きさの仮定が `Filling` と `IsAdmissible` に分かれている**
- 種類：5
- 場所：Setup.lean:525–558（`IsAdmissible`、11 フィールド：構造 2、大きさ 9）
- 起きていること：`five_le_N` は `Filling` に、`N_le : N ≤ b ^ (60 * 𝔰.n)` は `IsAdmissible` にあります。`scaledSiegelConst_le` は、6 個の定数を組み合わせた一つの不等式です。
- 直し方：「何と何を比べる条件か」で束ね直す（素数の大きさ、モーメントの比、ジーゲル定数）。
- 確かさ：確認済み。

**3. `BesselSystem` は 14 フィールドで、証明用のデータを含む**
- 種類：5、3
- 場所：Bessel/Basic.lean:1067–1098
- 内訳（確認済み）：
  - データ 5：`Index`、`besselFn`、`deg`、`rep`、`bandLimit`
  - インスタンス 3
  - 条件 6：`deg_pos`、`isCutPair`、`irreducible`、`hasSchurBound`、`eight_mul_rank_le`、`hasLocalBounds`
- 起きていること：
  - `bandLimit`（篩の形式 J）は評価のためのデータです。
  - `deg` は `IsDiscreteSeriesBessel.deg_eq`（LargeFunction.lean:68）で `weylDimensionPoly l` と決まるのに、「選ぶもの」になっています。
  - `hasSchurBound : ∀ P ≥ b ^ 5, …` と `eight_mul_rank_le : 8 * 𝔰.r ≤ b` が数を直に持ちます。
- 直し方：「Bessel 関数とその型」（W、rep、既約）と「評価」（Schur、局所評価、切断）を別の構造体または定理に分け、`deg` は型から定義する。
- 確かさ：確認済み。

**4. `Data.filling` の Bessel 系は `choose` で取られ、作り方が定義から読めない**
- 種類：3、10
- 場所：Bessel/FillingData.lean:344（`exists_besselSystem`）、:478（`besselSystem v := (D.exists_besselSystem v).choose`）
- 起きていること：`exists_besselSystem` の証明のコメントによれば、W は停留点 x での正規化した `besselAverage`、W♭ はその切断です。しかしそれは証明の中にあり、`filling` からは見えません。型は `IsDiscreteSeriesBessel.exists_eq_besselAverage`（∃ c x v）で後から主張されます。
- 直し方：W を `besselAverage`（x は停留点）として定義し、切断を `besselCut` で定義して、`BesselSystem` をデータとして組み立てる。
- 確かさ：確認済み（証明は冒頭のコメントと最初の数行だけ読みました）。

**5. `IsCutBessel` と `BesselSystem` が同じ束を二度持つ**
- 種類：2、4
- 場所：Frames/RealShells.lean:75、Frames/RealPlaceGauge.lean:294（`RealPlaceSizes`、7 フィールド）
- 起きていること：
  - `IsCutBessel` は `IsCutPair` と `RealPlaceSizes` を継承し、`irreducible` を加えたものです。`irreducible` は `BesselSystem.irreducible` と同じ文です。
  - `RealPlaceSizes` は `rho_eq : ρ = b ^ (6 * 𝔰.n + 2)` を持ちます。引数 ρ が等式で決まっています。
  - `8 * 𝔰.r ≤ ρ` と `BesselSystem` の `8 * 𝔰.r ≤ b`、`10 ^ 8 ≤ 𝔰.ϱ` と `Filling` の `10 ^ 5 ≤ 𝔰.ϱ` が、強さを変えて並んでいます。
- 直し方：ρ を引数から外して定義にし、Shape の大きさ条件を一か所にまとめる。
- 確かさ：確認済み。

**6. 切断の半径 `b ^ (6 n + 2)` などが直書きでくり返される**
- 種類：4
- 場所と件数（確認済み）：
  - `b ^ (6 * 𝔰.n + 2)`：33 行、11 ファイル。Basic.lean:881 の `InCut`、:1053 の `IsCutPair.lt_besselLength_of_ne`（`InCut` を使わず直書き）、`RealPlaceSizes.rho_eq`、`Data.realPlaceSizes`、RemainingTerms/Box.lean の文。
  - `b ^ (6 * 𝔰.n)`：9 行。Basic.lean:861 の `scaledBesselLength`。
  - `b ^ 26`：21 行、4 ファイル。`residueDomain`、`IsResidueDomain`。
  - `b ^ 27`：9 行。`IsBoxPartitionOfUnity`。
  - `b ^ (37 * 𝔰.n)`：`frameBoxRadius` と名付けられていますが、3 行は直書きのままです。
- 直し方：`cutRadius`、`residueRadius` のように名前を付け、互いの関係（27 = 26 + 1、37n がどこから来るか）を補題にする。
- 確かさ：確認済み。37n の由来は読んでいません。

**7. 枠のグラム行列と判別式が何重にも名付けられている**
- 種類：1
- 場所：Bessel/Basic.lean:669（`frameDisc`）、:884（`RealPlace.gramDiscReal Z := (frameDisc 1 Z).re`）、Setup.lean:200（`frameProducts := (S.ratMiddle E).frameGram γ`）、:279（`termDisc := frameDisc N (frameProducts γ)`）、Terms.lean:130（`termDiscNorm`）、GramSection.lean:67・126（`oneSubNormSqInvCorner`、`gramDiscReal Z = ‖det Z‖² * …`）
- 起きていること：
  - Z(γ) は `Form.frameGram`、`realFrameGram`、`frameProducts` の三つの名前で現れます。
  - 𝗀 は `frameDisc`、`gramDiscReal`、`termDisc`、`termDiscNorm` と、ν² 経由の式で現れます。
  - 同じ型の重ね方がほかにもあります：`middleGram`／`ratMiddle`、`latticeMiddleGram`／`latticeMiddle`、`besselLatticeBasis`／`latticeBasis`。
- 直し方：Z と 𝗀 を「環と N を引数に取る一つの定義」として説明し、名前の表を一か所に置く。
- 確かさ：`frameDisc`、`gramDiscReal`、`termDisc`、`frameProducts` は確認済み。`realFrameGram` の定義そのものは見ておらず、Basic.lean:290・508 の `simp [realFrameGram]`、`simp [frameGram]` からの推測です。

**8. 項の大きさ：`M ^ (2 min(ϱ, j) f) · maxGauge` が二か所に別々に書かれている**
- 種類：1、8
- 場所：RemainingTerms/OrbitSize.lean:62（`orbitBound`）、Data.lean:78（`levelGauge`）、Data.lean:104（`termSize := orbitBound (cellRank γ) (maxGauge …)`）
- 起きていること：`orbitBound j x` は中で `M ^ (2 * min ϱ j * f) * x` を作ります。`levelGauge` も同じ式を `maxGauge` に対して作ります。Sum.lean の冒頭は `termSize` を「gauge `G = S.levelGauge` での `τ² (D_j / (n_p G ^ k)) ^ (1/2)`」と説明しますが、定義は `maxGauge` を渡す形で、`levelGauge` は出てきません。展開すれば同じ量です。
- 直し方：`orbitBound` を `levelGauge` の関数にして、`termSize` を説明どおりに書く。
- 確かさ：確認済み。

**9. `IsOpenCellBound` と `IsKernelBound` はほぼ同じ構造体**
- 種類：2
- 場所：Bessel/OpenCellBound.lean:551、:580
- 起きていること：どちらも「コンパクトな A、確率測度 m、有限測度 ν、`IsL2Contraction`、ν の質量の上界、A が箱の点を含む」です。`IsOpenCellBound` は `g x := γ * t x`、`M := ρ`、`C := pairingBoundSq …` の場合に、`measurable t` と `mem_besselFixer` を足したものです。
- 直し方：`IsOpenCellBound` を、`IsKernelBound` に二条件を足した形で定義する。
- 確かさ：確認済み（二つの定義を見比べました）。

**10. 同じ第二モーメントの評価が四つの層でくり返される**
- 種類：2、4
- 場所：Unfolding/MomentBounds.lean:445（`sum_secondMoment_le`）、Moments.lean:571（`HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`）、SecondMoment/SpanningTheorem.lean:280、:298
- 起きていること：`(1 + 9 / b ^ 4) * mainSecondMoment` が、ブロック、作用素、`D`、次元付きの四つの形で述べられます。関連して、次の数が直に書かれています。
  - `(b ^ 12)⁻¹`（Moments:450、:484、SquareExpansion:659）
  - `5 * (b ^ 4)⁻¹`
  - `(b ^ 8)⁻¹ / 2`
  - `(b ^ 15)⁻¹`（SquareExpansion:579）
  - `b⁻⁴⁰`（Size.lean）
  - `3 / 2 * (8 * D.b ^ 2)⁻¹`（SpanningTheorem:349）
- 直し方：誤差に名前を付け（ε_isom、ε_moment など）、最後に一度だけ b の冪を入れる。
- 確かさ：主張は確認済み。数どうしの依存関係は確かめていません。

**11. `IsSpread B (3 / 2 * ε)` という形の仮定**
- 種類：4
- 場所：SecondMoment/FewTranslates.lean:411、:439、:483
- 起きていること：`IsSpread B η` は η を引数に取ります（:45）。しかし補題は η ではなく `3 / 2 * ε` の形で仮定し、結論に `16 * ε`、`5 / 2`、`2 … / (5 …)` が出ます。`isSpread_of_second_moment`（:324）の結論が `3 / 2 * ε` だからです。
- 直し方：補題を η で述べ、3/2 は適用する所で入れる。
- 確かさ：確認済み。

**12. `FullOrCut` で W と W♭ を選ぶ**
- 種類：7
- 場所：Bessel/Basic.lean:957（`inductive FullOrCut`）、:964（`select`）。出現は 65 行、16 ファイル。`.full` は 185 行、`.cut` は 173 行。
- 起きていること：
  - `BesselSystem.besselFn : FullOrCut → C(…)`、`IsCutPair … (W : FullOrCut → …)`、`amplitudeSum side T c s c'` となっています。
  - `HasAmplitudeBlocks`、`sum_secondMoment_le` は `.full` だけ、`linkSecondMoment`、`secondMoment_remainingTerms_le` は `.cut` だけを使います。
  - `IsCutBessel` は逆に二つの関数 F₀、F を取り、`FullOrCut.select F₀ F` で詰め直します。
- 直し方：`full`、`cut` の二つのフィールドにし、両方に通じる補題だけ関数 W を引数に取る。
- 確かさ：確認済み。

**13. 共役な素点を `Bool` で選ぶ**
- 種類：7
- 場所：Unfolding/Climbing.lean:167（`actionAt`）、:173（`FrameVector := Bool × {v // v ≠ 0}`）、:181（`vectorFixer`、`idOrInvAdjoint ε`）、:245（`MeetsAt`）、:252（`meetNorm`）
- 起きていること：M の上の素点は `(Σ i, chosenPlaces i) × Bool` で、false が w、true が w̄ です。作用は「成分そのもの」か「逆随伴」かを Bool で切り替えます。`fixer`（:276）と `IsOpenElement`（:302）は `chosenPlaces 0`（p₀ 側）だけを見ます。
- 直し方：「M の上の素点」という型を一つ作り、作用をその上の関数として定義する。
- 確かさ：確認済み。

**14. 胞体の階数：`cellRank` は無いとき 0、モーメントは `if` で切り替え**
- 種類：7
- 場所：RemainingTerms/Data.lean:87（`cellRank … else 0`）、OrbitSize.lean:54（`cellRankSecondMoment j := if 𝔰.ϱ < j then mainSecondMoment else identitySecondMoment / tailScale ^ 16`）、Unfolding/Terms.lean:118（`HasCellRank`、三つ目のフィールドが `𝔰.ϱ < j ↔ termDisc γ ≠ 0`）
- 起きていること：「最上の胞体かどうか」が `Fin (ϱ+2)` の大小比較と `if` で表されます。`termSize` は `cellRank` を経由するので、階数が無い γ にも値が付きます。
- 直し方：「開胞体（𝗀 ≠ 0）」と「階数 j ≤ ϱ」を別の場合として型か述語で分ける。
- 確かさ：確認済み。

**15. 同じ語が別の意味で使われる**
- 種類：6
- 確認済みのもの：
  - gauge：`Floors.Gauge`（大きさの尺度の構造体、Frames/Correlations.lean:138）と、`minorGauge`、`maxGauge`、`levelGauge`（項に付く実数）。
  - near：`PlaceData.IsNear j g`（Levels.lean:181）と `Filling.IsNear γ`（Terms.lean:134）。
  - stable：`PlaceData.IsStable`（ベクトル、Levels.lean:208）と `Filling.IsStable`（項の集合、Setup.lean:776）。
  - cut：`IsCutPair`、`InCut`、`PlaceData.IsCut`、`IsCutBessel`。
  - Size：構造体 `Floors.Size` と `termSize`。
  - FillingData：ファイル Bessel/FillingData.lean（`Data.filling` を作る）と、class `Filling.IsFillingData`（有限素点の `PlaceData` の条件、MainTerm/FillingLevel.lean:98）。
  - Data：RemainingTerms/Data.lean（項のデータ）と `New.Data`。
  - admissible：`Filling.IsAdmissible` と「admissible data D」。
  - `tailScale`：多くは τ ですが、SchurOrbit.lean の冒頭だけ α です。
  - `realM`：docstring では κ_v（「添字集合 κ とは無関係」と断り書き付き）。
  - Frames の冒頭は、ℂ を「real place と呼ぶ」と何度も断っています。
- 推測のもの：RemainingTerms/Cut.lean の「the cut」（格子の切り口）、ファイル名 RemainingTerms/Size.lean。冒頭の説明だけから。
- 直し方：語ごとに一つの意味に決めて改名する（例：`PlaceData.IsNearBox`、`termGauge`、`Data.filling` のファイルを `FillingOfData` に）。

**16. `PlaceData` と `Gauge`：選ぶものが後で等式で決まり、連言がフィールドに束ねてある**
- 種類：5、3
- 場所：Frames/Levels.lean:71（`PlaceData`）、Correlations.lean:138（`Gauge`、`Size` の 6 に自前の 18）、StandardLevel.lean:154（`IsLatticeData`）
- `PlaceData` の内訳（確認済み、`HyperbolicBasis` の分は別）：
  - データ 6：`topFloorMeasure`、`measureH`、`levelUnit`、`closePairs`、`boxSet`、`positions`
  - インスタンス 3
  - 条件 5
- 起きていること：
  - 条件が `topFloorMeasure_mem_and_map_eq`、`measureH_mem_and_invariant_and_le_one`、`isOpen_closePairs_and_zero_mem_and_isCompact_closure` のように連言で、すぐ下に成分を取り出す補題が並びます。
  - `IsLatticeData.volume_le_and_boxSet_closePairs_positions_eq` は 5 連言で、`boxSet`、`closePairs`、`positions` を等式で決めます。
  - `Gauge` には尺度と関係の薄い `pairs_le : m ≤ 9 * 𝔰.n`、`one_le_kernelBound`、存在の形の `exists_blockKernel`、`exists_commonBound` が入っています。
- 直し方：連言を一つずつのフィールドに戻す。有限素点と実素点の `PlaceData` は定義として与え、「抽象 `PlaceData` が満たすべき公理」は別に述べる。
- 確かさ：確認済み。

**17. 局所評価の定数が定義の中に直書きされている**
- 種類：4
- 場所：Bessel/Basic.lean:943（`HasLocalBounds`）、:886（`pairingBoundSq`）、:915（`HasSchurBound`）、:971（`IsDecayMajorant`）、:1050
- 中身（確認済み）：
  - `HasLocalBounds`：`(1 + b⁻¹ ^ 10) / deg`、`headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6)`、`b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7)`
  - `pairingBoundSq`：`(ρ ^ (9 * 𝔰.n) / 𝗀) ^ (10 ^ 5 * 𝔰.n ^ 4)`
  - `HasSchurBound`：語の長さ `≤ 2 * 𝔰.n ^ 2`
  - `IsDecayMajorant`：`3 * 𝔰.r ^ 3 * f`、`b ^ (400 * 𝔰.r ^ 2)`
  - `IsCutPair.lintegral_sq_sub_le`：`b⁻¹ ^ (𝔰.r ^ 3 * f)`
- 件数：`2000 * 𝔰.n ^ 9` は 12 行、`𝔰.n ^ 7` は 33 行、`𝔰.n ^ 6` は 45 行、`𝔰.r ^ 3` は 50 行、`10 ^ 5 * 𝔰.n ^ 4` は 10 行。
- 直し方：定義は定数を引数に取り、具体値は `Data` から入れる所で一度だけ書く。
- 確かさ：確認済み。

**18. Frames と MainTerm の次元や指数の直書き**
- 種類：4
- 場所：MainTerm/FillingLevel.lean:98–100、StandardLevel.lean:186–196、RealShells.lean:89、Bessel/SobolevBound.lean
- 中身（確認済み）：
  - `IsFillingData` の型：`PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) … (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)`。`(6 * 𝔰.ϱ + 13)` は 27 行、7 ファイル。
  - `IsLargeLatticeData`：`m < 9 * 𝔰.n`、`53 * 𝔰.n ≤ card ι`。
  - `positionBall`：`T ^ (99 * 𝔰.n)`。`99 * 𝔰.n` は 76 行、12 ファイル。
  - `P ^ 20`：27 行。
  - `b ^ (6 * 𝔰.k`：44 行、4 ファイル（選んだ素点ごとの得）。
  - `b ^ (60 * 𝔰.n`：25 行、10 ファイル。
- 直し方：「双曲対の余分の数 m」「直交部分の階数」を Shape から定義した名前にする。
- 確かさ：確認済み（数え方は grep）。

**19. `Fits` は引数 8、フィールド 7 で、証人が引数に出ている**
- 種類：5、3
- 場所：Unfolding/PoincareSeries.lean:73–96、Bessel/LargeFunction.lean:64（`IsDiscreteSeriesBessel`、4 フィールド）
- 起きていること：
  - 引数は `S V l kw Y η fitScale fitChange` です。`fitScale`、`fitChange` は点の分解 `point_eq` の証人です。
  - `isIdempotentKernel : IsIdempotentKernel (typeKernel l ε)` は S に依らない、l だけの条件です。
  - `IsDiscreteSeriesBessel` は ∃ のフィールドを二つ持ちます（`exists_conj_rep_eq_schur`、`exists_eq_besselAverage`）。
  - `fun _ : Unit ↦ kw` という「一点の素点集合」の形が docstring で断られています。
- 直し方：l の条件と空間の条件を分け、`fitScale`、`fitChange`、η を「V の点の標準形」という一つのデータにまとめる。
- 確かさ：確認済み。

**20. 有限群、表現、冪等元、ポアンカレ写像が `D` 側と `S` 側で二重になっている**
- 種類：1、6
- 場所：SecondMoment/SpanningTheorem.lean:130–170、:194、:254、Unfolding/SeriesPeriod.lean:775、PoincareSeries.lean:318・565・1010、FillingAdmissible.lean:112、Reduction/ShortAndEnough.lean:207
- 起きていること：
  - 群：`D.chosenGL`（Σ 添字）と `D.filling.ResidueGL`（カリー化）。
  - 表現：`D.principalRep (D.spaceY 0)` と `D.levelRepresentation`（`Sigma.uncurry` でつなぐ）。
  - 冪等元：`D.e₀` と `piTensorElem D.goodIdempotentAbove`。`bad_types_rare` が等しいと述べます。
  - 写像：`Fits.poincareSeries`、`Fits.poincareMap`、`D.poincareAt`、`D.poincare`、`D.scaledPoincare`、`D.goodPoincare`、`D.normalizedPoincare`。
  - `sourceFormCoords` も二つあります。
- 直し方：添字の形をどちらかにそろえ、ポアンカレ写像は「元の写像、スケール、射影、制限」の合成として一つの系列で名付ける。
- 確かさ：定義の位置と型は確認済み。`normalizedPoincare`（Spanning の外）の中身は読んでいません。

**21. `secondMoment` と `linkSecondMoment` は正規化も型も違う**
- 種類：1、6
- 場所：RemainingTerms/Size.lean:75、:84
- 起きていること：`secondMoment` は ℝ で、ν² で割ります。`linkSecondMoment` は ℝ≥0∞ で、ν² で割らず、`.cut` 固定で、リンクごとの和です。そのため主張が `linkSecondMoment … ≤ ENNReal.ofReal (w * unipotentCovolume ^ 2)` の形になります（Sum.lean:688、:767、SquareExpansion.lean:576）。
- 直し方：どちらも ν² で割った同じ型にそろえる。
- 確かさ：確認済み。

**22. `residueDomain`、`cutDecayMajorant` など、証明の都合で決まった定義**
- 種類：3
- 場所：Setup.lean:410（`orbitMinima`：ボレル埋め込み `embeddingReal` の像が最小の点を取る）、:417（`residueDomain`）、:423（`residueShift`：`∑ᶠ` で一意な平行移動を取り出す）、:436（`IsResidueDomain.add_mem_spec`）、Basic.lean:991–999（`cutDecayMajorant`、`cutDecayBound`）、:1056（`IsCutPair.majorant_spec`）
- 起きていること：
  - 「M𝓞_E を法とする代表の集合」が、実数への埋め込みの最小元で定義されています。
  - `IsCutPair` のフィールド `majorant_spec` は「最小の優関数が `IsDecayMajorant` を満たす」という形で、その中に `b ^ (400 r²)` の評価が入ります。
- 直し方：代表系は「可測な基本領域」という性質で述べ、構成は存在定理の証明に戻す。減衰は `IsCutPair` の外の定理にする。
- 確かさ：確認済み。「Rewritten from …」の経緯そのものは数えていません。

**23. `LinkSplitting` は結論の不等式までフィールドに持つ**
- 種類：5、3
- 場所：RemainingTerms/Cut.lean:456–487
- 内訳（確認済み）：
  - 引数 7：`c c' j x γ γ' i`
  - データ 5 とインスタンス 1：`CommonIndex`、`commonCols`、`complCols`、`complLattice`、`complShear`
  - 条件 7：最後の `discriminant_sq_mul_le` は「捩れ指数 × 判別式 × x の二乗 × `linkDiscSq` ≤ `levelGauge ^ 2`」という評価そのものです。
- 起きていること：`nonempty_linkSplitting` がこれを作るので、定理の結論が構造体になっています。
- 直し方：「リンクの分解」（選ぶもの）と「判別式の評価」（定理）を分ける。
- 確かさ：定義は確認済み。`nonempty_linkSplitting` の主張は冒頭の説明からの推測です。

**24. `HasPrimitiveRoot5040 E` と `WeilData E` が全体に通されている**
- 種類：10
- 場所：`5040` を含む行は 340 行、31 ファイル。たとえば Moments.lean:450、MomentBounds.lean:445 は `[WeilData E]`。docstring は「Weil data … which include a primitive 5040-th root of unity」と説明します。
- 起きていること：どの主張が本当に 1 の原始 5040 乗根を使うのかが読めません。`omit [HasPrimitiveRoot5040 E] in` が点在しています。Denominators.lean の冒頭は「片方の基底は胞体の階数だけから、もう片方は 5040 乗根があるとき」と区別しています。
- 直し方：仮定を使う補題だけに付け、なぜ 5040 かを一か所で説明する。
- 確かさ：件数は確認済み。どこで本当に必要かは確かめていません。

**25. docstring と中身のずれ、説明のくり返し**
- 種類：8、10
- (a) Sum.lean の冒頭の `termSize` の説明と定義のずれ（候補 8）。確認済み。
- (b) `IsAdmissible` の要約がファイルごとに違います。AmplitudeSums.lean と CutoffIntegral.lean は「b, M and ϖ, κ_v, N, the second moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`」、SiegelTopBound.lean は「…, `besselDegree`, …, an index and the mass」。実際のフィールドに mass や `besselDegree` 単独の条件は無く、`mainSecondMoment` と `scaledSiegelConst_le` の中に出るだけです。確認済み。
- (c) Moments.lean では、`HasAmplitudeBlocks` の意味を述べる同じ段落（「class (a double coset of the definite unitary group …」）が少なくとも 9 回くり返されます（:88、:292、:342、:376、:525、:560、:1136、:1215、:1257）。定義の docstring に一度書けば済みます。確認済み（grep）。
- (d) `Filling` の docstring は `M_le_b_pow`（b²³）と `le_M`（b¹⁹）を独立の条件として書きますが、`le_levelPrime` と `levelPrime_le` から b²⁰ ≤ M ≤ b²² が出るはずです。推測（算術。Lean では確かめていません）。

---

## 読んだ範囲

- **冒頭を読んだファイル：91 のうち 91**（Bessel 12、Frames 22、MainTerm 10、Multiplicities 2、RemainingTerms 22、SecondMoment 3、Unfolding 20）。
- ただし長い冒頭は途中で切って読みました。Frames と RemainingTerms は先頭 32 行ほど、Unfolding と MainTerm は 40 行ほど、ほかは 45 行ほどまでです。Frames/Lengths.lean の案内の段 7〜13、いくつかのファイルの「Notions from other files」の後半と「Relation to the literature」は読んでいません。
- **定義まで読んだもの**：
  - `Shape`（Lib/General/Groups/BesselGroups.lean:44）
  - `Filling`、`IsAdmissible`、`IsResidueDomain`、`IsBoxPartitionOfUnity`、`termsOver` など Setup.lean の :50–610
  - `FullOrCut`、`IsDecayMajorant`、`IsCutPair`、`BesselSystem`、`HasLocalBounds`、`HasSchurBound`、`pairingBoundSq`、`InCut`
  - `IsDiscreteSeriesBessel`、`Fits`、`HasCellRank`
  - `PlaceData`、`Size`、`Gauge`、`RealPlaceSizes`、`IsCutBessel`、`IsLatticeData`、`IsLargeLatticeData`、`IsFillingData`、`Place.IsBessel`、`PlaceData.IsCut`
  - `SieveSystem`、`IsOpenCellBound`、`IsKernelBound`、`LinkSplitting`、`NamesLink`
  - `secondMoment`、`linkSecondMoment`、`orbitBound`、`termSize`、`cellRank`、`levelGauge`、`minorGauge`、`maxGauge`
  - `MeetsAt`、`vectorFixer`、`fixer`、`IsOpenElement`
  - `Data.filling`、`exists_besselSystem` の主張
  - FewTranslates、Moments、MomentBounds、SquareExpansion、Sum、SpanningTheorem の主定理の主張と、`enough_forms` の主張
- **冒頭しか読んでいないもの**（主張も定義も見ていません）：
  - Multiplicities の 2 ファイル
  - MainTerm の大半（GlobalSieve の `sieve`、EnergyEstimate、SiegelTopBound、GlobalToLocal の主張）
  - Frames の大半の主張
  - RemainingTerms の Gain、Count、FramesOverLattice、SchurOrbit、OneRealPlace の主張
  - Bessel の GramSection、MeanValue、SobolevBound、CutTailBound の主張
- 証明の中身はどのファイルでも読んでいません。
- Spanning の外で見たのは、`Shape` の定義、Reduction/ShortAndEnough.lean の `enough_forms` の周辺、定義の位置を調べる grep だけです。grh-par-*、grh-edit、grh-export、Lib の本体は読んでいません。
