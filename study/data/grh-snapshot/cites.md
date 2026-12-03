# 引用数と、主定理から下る構造：`study/data/grh-snapshot/decls`

生成：`study/tools/cite_counts.py`。機械の集計。

## 1. よく引用される宣言

### New・Main の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Data.le_constantBound` | New.Setting.Sizes.Magnitudes | 210 | 0 | 210 | 200 | 1376 | 1376 |
| `New.Data.scale_inequalities` | New.Setting.Sizes.Magnitudes | 207 | 0 | 207 | 199 | 996 | 996 |
| `New.Data.le_of_hasLogBound` | New.Setting.Sizes.Magnitudes | 125 | 0 | 125 | 124 | 865 | 865 |
| `New.Data.m_eq_two_mul_varrho_add_two` | New.Setting.Sizes.LiftIndices | 107 | 2 | 105 | 107 | 1059 | 1059 |
| `New.Data.nat_le_of_hasLogBound` | New.Setting.Sizes.Magnitudes | 93 | 3 | 90 | 93 | 715 | 715 |
| `New.Data.r_add_one` | New.Setting.Sizes.Magnitudes | 79 | 0 | 79 | 78 | 1259 | 1259 |
| `New.Data.k_pos` | New.Setting.Sizes.Magnitudes | 71 | 0 | 71 | 71 | 1234 | 1234 |
| `New.Data.k_even` | New.Setting.Sizes.Magnitudes | 60 | 0 | 60 | 60 | 1030 | 1030 |
| `New.Data.hundred_mul_m_le_k` | New.Setting.Sizes.Magnitudes | 52 | 0 | 52 | 52 | 1022 | 1022 |
| `New.Data.card_rowIndex` | New.YoungDiagram.Indices.RowIndices | 47 | 1 | 46 | 44 | 1079 | 1079 |
| `New.Data.n_apply_zero` | New.Setting.Data | 46 | 0 | 46 | 46 | 1159 | 1159 |
| `New.Data.k_add_t_add_one_le_halfGap` | New.Setting.Sizes.Magnitudes | 44 | 0 | 44 | 44 | 630 | 630 |
| `New.Data.r_odd` | New.Setting.Sizes.Magnitudes | 39 | 0 | 39 | 36 | 1200 | 1200 |
| `New.Data.liftWeight_eq` | New.Setting.Sizes.Magnitudes | 35 | 0 | 35 | 34 | 910 | 910 |
| `New.Data.HasLogBound.pos` | New.Setting.Sizes.Magnitudes | 34 | 0 | 34 | 31 | 828 | 828 |
| `New.Data.card_X` | New.YoungDiagram.Indices.LiftRanks | 29 | 0 | 29 | 29 | 240 | 240 |
| `New.Data.CriticalPair.IsMainPair.hasLiftRank` | New.NumberTheory.Twists.CriticalPairs | 28 | 15 | 13 | 28 | 48 | 48 |
| `New.Data.N_prime` | New.Setting.Data | 28 | 1 | 27 | 28 | 979 | 979 |
| `New.Parameters.isPrimitiveRoot_zeta` | New.Setting.Parameters.FieldsAndPlaces | 28 | 0 | 28 | 24 | 1954 | 1954 |
| `New.Data.t_odd` | New.Setting.Sizes.Magnitudes | 26 | 0 | 26 | 26 | 754 | 754 |
| `New.DescentPair.isHCParam_paramV` | New.ThetaLift.DescentPair.Harmonics | 25 | 5 | 20 | 21 | 195 | 195 |
| `New.Data.isSplitLevel_piNPlaces` | New.NumberTheory.Levels.LevelN.Residues | 24 | 0 | 24 | 23 | 792 | 792 |
| `New.Data.k_le_r` | New.Setting.Sizes.Magnitudes | 23 | 0 | 23 | 22 | 715 | 715 |
| `New.Data.toAutChar_one_and_toTwist_one_and_Q_one` | New.NumberTheory.Twists.TrivialTwist | 23 | 0 | 23 | 23 | 100 | 100 |
| `New.Parameters.phi_algebraMap` | New.Setting.Parameters.FieldsAndPlaces | 22 | 0 | 22 | 21 | 1370 | 1370 |

### Lib の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings | 108 | 0 | 108 | 108 | 7408 | 2516 |
| `New.besselFrame_castSucc` | Lib.Adelic.HermitianIsometries.WittTheorem | 100 | 0 | 100 | 96 | 2062 | 78 |
| `New.reindex_equiv` | Lib.General.Groups.CongruenceSubgroups | 96 | 0 | 96 | 96 | 3382 | 1465 |
| `New.mem_Ô` | Lib.Adelic.FiniteAdeles.Basic | 92 | 0 | 92 | 81 | 10009 | 2979 |
| `New.mem_intGL` | Lib.General.Groups.CongruenceSubgroups | 91 | 1 | 90 | 87 | 5255 | 1784 |
| `New.besselFrame_top` | Lib.Adelic.HermitianIsometries.WittTheorem | 86 | 0 | 86 | 83 | 2086 | 78 |
| `New.rep_apply_apply` | Lib.General.Analysis.HolomorphicIntegrals | 75 | 0 | 75 | 75 | 1631 | 851 |
| `PoincareMap.BesselSeriesData.N_prime` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 73 | 0 | 73 | 68 | 753 | 25 |
| `New.Gf.mem_supportedOn` | Lib.Adelic.UnitaryArithmetic.ComponentsAndBlockSums | 73 | 0 | 73 | 65 | 2753 | 1467 |
| `New.Exchange.SplitTameChar.readsAt` | Lib.Weil.TameAndSplittingCharacters.SplitTameCharacters | 72 | 36 | 36 | 72 | 209 | 69 |
| `New.star_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic | 72 | 0 | 72 | 71 | 5794 | 2084 |
| `New.star_algebraMap_finAdele` | Lib.Adelic.FiniteAdeles.Basic | 71 | 6 | 65 | 69 | 6668 | 2072 |
| `PoincareMap.BesselSeriesData.one_le_b` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 70 | 0 | 70 | 70 | 231 | 16 |
| `New.mem_levelSpace` | Lib.Adelic.Hecke.Basic | 69 | 0 | 69 | 67 | 1065 | 545 |
| `New.pairChar_apply` | Lib.Weil.DualPair.WeilAction | 65 | 0 | 65 | 58 | 1135 | 684 |
| `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 65 | 9 | 56 | 65 | 2028 | 1328 |
| `New.G.adeleMatrix_one` | Lib.Adelic.Unitary.Defs | 64 | 0 | 64 | 64 | 1588 | 786 |
| `New.v_uniformizer` | Lib.Adelic.FiniteAdeles.Basic | 63 | 0 | 63 | 63 | 4469 | 1891 |
| `New.IsIntMatrix.mul` | Lib.General.LinearAlgebra.IntegralLattices | 61 | 0 | 61 | 58 | 1147 | 458 |
| `New.Space.Splitting.coord_mul_frame` | Lib.Adelic.HermitianIsometries.IsotropicSplitting | 61 | 0 | 61 | 48 | 1480 | 750 |
| `New.Variety.freeAb.hom_ext` | Lib.Cohomology.Etale.Basic | 58 | 0 | 58 | 57 | 426 | 21 |
| `New.card_ResField` | Lib.Adelic.FiniteAdeles.Basic | 57 | 0 | 57 | 56 | 10194 | 3028 |
| `New.FinPlace.q_bounds` | Lib.General.NumberTheory.FinitePlaces | 57 | 0 | 57 | 57 | 10276 | 3038 |
| `New.mem_star_place` | Lib.General.NumberTheory.FinitePlaces | 55 | 0 | 55 | 55 | 2895 | 1715 |
| `New.mem_U` | Lib.General.Groups.CongruenceSubgroups | 53 | 0 | 53 | 46 | 7392 | 2036 |

### instance（New・Main と Lib）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType.toNumberField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 7620 | 6691 | 929 | 7619 | 10438 | 4260 |
| `New.CMType.toIsCMField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 6130 | 5124 | 1006 | 6130 | 10114 | 4196 |
| `New.instGroupGf` | Lib.Adelic.Unitary.Defs | 3178 | 2330 | 848 | 3127 | 6682 | 2076 |
| `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 2830 | 2621 | 209 | 2828 | 3291 | 116 |
| `New.Shape.fintypeIndex` | Lib.General.Groups.BesselGroups | 2673 | 2514 | 159 | 2665 | 3097 | 87 |
| `New.instStarRing𝔸f` | Lib.Adelic.FiniteAdeles.Basic | 2644 | 1314 | 1330 | 2632 | 9428 | 2926 |
| `New.Shape.decEqIndex` | Lib.General.Groups.BesselGroups | 2622 | 2445 | 177 | 2616 | 3079 | 80 |
| `New.Parameters.instFieldE` | New.Setting.Parameters.FieldTower | 2386 | 1959 | 427 | 2376 | 3315 | 3315 |
| `New.isIntegral_rat` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1665 | 1181 | 484 | 1662 | 11576 | 4355 |
| `New.instFieldΩ` | Lib.ClassField.GaloisActions.GaloisDefs | 1563 | 1499 | 64 | 1558 | 5224 | 3313 |
| `New.Parameters.instCMTypeE` | New.Setting.Parameters.FieldsAndPlaces | 1544 | 1171 | 373 | 1540 | 3178 | 3178 |
| `New.instFieldResField` | Lib.Adelic.FiniteAdeles.Basic | 1536 | 987 | 549 | 1528 | 10429 | 3081 |
| `New.WeilData.toWeilArithmeticData` | Lib.Weil.WeilData | 1520 | 1125 | 395 | 1519 | 3448 | 1687 |
| `New.Data.instNumberFieldE` | New.Setting.Data | 1458 | 987 | 471 | 1454 | 2194 | 2194 |
| `New.CMType.toPlaceEmbedding` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1334 | 582 | 752 | 1334 | 8692 | 3064 |
| `New.instDecidableEqInfinitePlace_lib` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1244 | 633 | 611 | 1244 | 6510 | 3536 |
| `New.EmbeddedNumberField.toAlgebra` | Lib.ClassField.Places.DecompositionCompletion | 1198 | 1121 | 77 | 1172 | 2901 | 1334 |
| `New.instContinuousAddComplex_lib` | Lib.General.Topology | 1167 | 278 | 889 | 1167 | 8131 | 3660 |
| `New.Period.instCommRingOFlat` | Lib.PadicHodge.PeriodRings.Ainf | 1163 | 920 | 243 | 1075 | 1915 | 50 |
| `New.instNormedAddCommGroup𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1149 | 861 | 288 | 1108 | 2083 | 1000 |
| `New.instNormedSpaceComplex𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1138 | 851 | 287 | 1099 | 2081 | 1000 |
| `New.instMeasurableSpaceMatrix_lib` | Lib.General.Groups.CongruenceSubgroups | 1116 | 720 | 396 | 1114 | 5174 | 1268 |
| `New.Data.instIsCMFieldE` | New.Setting.Data | 1029 | 737 | 292 | 1029 | 1896 | 1896 |
| `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 952 | 779 | 173 | 918 | 2832 | 1336 |
| `New.instInvolutiveStarFinPlace` | Lib.General.NumberTheory.FinitePlaces | 886 | 363 | 523 | 884 | 8066 | 2895 |

### New・Main の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Parameters` | New.Setting.Parameters.FieldTower | 3406 | 3405 | 1 | 3373 | 3424 | 3424 |
| `New.Data` | New.Setting.Data | 2805 | 2804 | 1 | 2730 | 2824 | 2824 |
| `New.Data.towerExp` | New.Setting.Data | 2028 | 1606 | 422 | 2003 | 2585 | 2585 |
| `New.Data.E` | New.Setting.Data | 1909 | 1532 | 377 | 1902 | 2402 | 2402 |
| `New.Data.m` | New.Setting.Data | 928 | 599 | 329 | 923 | 2169 | 2169 |
| `New.Data.Φ` | New.Setting.Data | 890 | 680 | 210 | 886 | 1841 | 1841 |
| `New.Data.t` | New.Setting.Data | 837 | 520 | 317 | 833 | 2043 | 2043 |
| `New.Data.RowIndex` | New.YoungDiagram.Indices.RowIndices | 768 | 646 | 122 | 756 | 1299 | 1299 |
| `New.Parameters.E` | New.Setting.Parameters.FieldTower | 689 | 484 | 205 | 678 | 3316 | 3316 |
| `New.Data.n` | New.Setting.Data | 596 | 377 | 219 | 594 | 1666 | 1666 |
| `New.Parameters.d` | New.Setting.Parameters.FieldTower | 575 | 193 | 382 | 556 | 3406 | 3406 |
| `New.DescentPair.toLevelPlaces` | New.ThetaLift.DescentPair.Basic | 568 | 482 | 86 | 555 | 699 | 584 |
| `New.DescentPair` | New.ThetaLift.DescentPair.Basic | 493 | 462 | 31 | 459 | 929 | 799 |
| `New.Data.TameChar` | New.NumberTheory.Twists.TameCharacters | 447 | 399 | 48 | 430 | 1159 | 1159 |
| `New.Data.InitIndex` | New.Setting.Sizes.LiftIndices | 442 | 319 | 123 | 441 | 1501 | 1501 |
| `New.Data.MFoldTwist` | New.NumberTheory.Twists.TameCharacters | 408 | 374 | 34 | 402 | 477 | 477 |
| `New.DescentPair.columnCount` | New.ThetaLift.DescentPair.Basic | 393 | 332 | 61 | 388 | 484 | 421 |
| `New.DescentPair.incl` | New.ThetaLift.DescentPair.Basic | 393 | 313 | 80 | 381 | 564 | 514 |
| `New.Parameters.q₀` | New.Setting.Parameters.FieldTower | 369 | 42 | 327 | 353 | 3419 | 3419 |
| `New.Data.r` | New.Setting.Data | 369 | 140 | 229 | 363 | 2191 | 2191 |
| `New.Data.X` | New.Setting.Sizes.LiftIndices | 366 | 291 | 75 | 366 | 1500 | 1500 |
| `New.Data.LiftIndex` | New.Setting.Sizes.LiftIndices | 365 | 346 | 19 | 365 | 822 | 822 |
| `New.DescentPair.detExp` | New.ThetaLift.DescentPair.Basic | 364 | 309 | 55 | 359 | 456 | 395 |
| `New.descentResidueLevel` | New.ThetaLift.DescentPair.LevelResidues | 352 | 289 | 63 | 350 | 441 | 394 |
| `New.Data.k` | New.Setting.Data | 340 | 129 | 211 | 336 | 1878 | 1878 |

### Lib の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType` | Lib.General.NumberTheory.NumberFieldEmbeddings | 6656 | 6613 | 43 | 6652 | 10521 | 4285 |
| `New.𝔸f` | Lib.Adelic.FiniteAdeles.Basic | 5503 | 4215 | 1288 | 5402 | 10478 | 3021 |
| `New.FinPlace` | Lib.General.NumberTheory.FinitePlaces | 4780 | 4026 | 754 | 4769 | 11824 | 3393 |
| `New.Gf` | Lib.Adelic.Unitary.Defs | 3641 | 3023 | 618 | 3572 | 6682 | 2076 |
| `New.Shape` | Lib.General.Groups.BesselGroups | 3238 | 3198 | 40 | 3213 | 4542 | 1319 |
| `New.ThePrime` | Lib.General.Algebra.AdicCompletion | 3044 | 3032 | 12 | 3038 | 3339 | 116 |
| `New.Shape.ϱ` | Lib.General.Groups.BesselGroups | 2962 | 2691 | 271 | 2947 | 4484 | 1312 |
| `New.Shape.κ` | Lib.General.Groups.BesselGroups | 2871 | 2604 | 267 | 2856 | 4454 | 1315 |
| `New.Space` | Lib.Adelic.Unitary.Defs | 2845 | 2745 | 100 | 2833 | 6187 | 2023 |
| `New.Shape.MiddleIndex` | Lib.General.Groups.BesselGroups | 2798 | 2545 | 253 | 2785 | 4423 | 1311 |
| `New.U` | Lib.General.Groups.CongruenceSubgroups | 2697 | 1527 | 1170 | 2669 | 8900 | 2223 |
| `New.Shape.BesselIndex` | Lib.General.Groups.BesselGroups | 2681 | 2593 | 88 | 2669 | 4390 | 1311 |
| `New.USign` | Lib.General.Groups.CongruenceSubgroups | 2346 | 1753 | 593 | 2346 | 6383 | 1942 |
| `New.𝔸` | Lib.Adelic.FiniteAdeles.Basic | 2328 | 1530 | 798 | 2323 | 8317 | 2762 |
| `New.WeilData` | Lib.Weil.WeilData | 2108 | 2096 | 12 | 2104 | 3664 | 1787 |
| `New.GInf` | Lib.Adelic.Unitary.Defs | 2048 | 1594 | 454 | 2029 | 5868 | 1845 |
| `New.G` | Lib.Adelic.Unitary.Defs | 1971 | 1653 | 318 | 1954 | 5748 | 1811 |
| `New.LocField` | Lib.Adelic.FiniteAdeles.Basic | 1639 | 1110 | 529 | 1604 | 10856 | 3109 |
| `New.Ω` | Lib.ClassField.GaloisActions.GaloisDefs | 1564 | 1501 | 63 | 1558 | 5225 | 3313 |
| `New.ResField` | Lib.Adelic.FiniteAdeles.Basic | 1558 | 1027 | 531 | 1548 | 10430 | 3081 |
| `PoincareMap.BesselSeriesData` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 1444 | 1441 | 3 | 1294 | 1532 | 73 |
| `New.Ô` | Lib.Adelic.FiniteAdeles.Basic | 1407 | 764 | 643 | 1372 | 10082 | 2985 |
| `New.Shape.Form.splitGram` | Lib.General.Groups.BesselGroups | 1318 | 870 | 448 | 1316 | 2985 | 80 |
| `New.𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1229 | 998 | 231 | 1173 | 2085 | 1000 |
| `New.Shape.Form.G` | Lib.General.Groups.BesselGroups | 1185 | 939 | 246 | 1181 | 2858 | 79 |

## 2. 引用数の分布（定理）

| 直接使う宣言の数 | New・Main の定理 | Lib の定理 |
|---|---:|---:|
| 0 | 113 | 400 |
| 1 | 2362 | 6965 |
| 2〜4 | 1486 | 6778 |
| 5〜19 | 325 | 2929 |
| 20〜99 | 64 | 433 |
| 100 以上 | 13 | 56 |

使われる数が 0 の定理は、主定理か、どこからも使われない定理。1 の定理は、一つの証明のための補題。

## 3. 主定理からの距離（ファイル・ディレクトリ）

宣言の辺をまとめた辺で、ファイルの根 `Main`（`src/Main.lean`。どこからも import されない唯一のファイル）から何段で届くか。

- ファイル：距離 0：1、距離 1：3、距離 2：11、距離 3：101、距離 4：258、距離 5：350、距離 6：217、距離 7：122、距離 8：99、距離 9：73、距離 10：45、距離 11：32、距離 12：38、距離 13：41、距離 14：9、距離 15：1
- ディレクトリ：距離 0：1、距離 1：3、距離 2：6、距離 3：19、距離 4：11、距離 5：2

ディレクトリ（距離 1 と 2）：

- 距離 1：`New.OneSidedBound`、`Statements`、`New.Main`
- 距離 2：`Lib.General`、`New.NumberTheory`、`New.Setting`、`Lib.Analytic`、`New.MainInequality`、`New.Criterion`

## 4. 背骨：根から、閉包の一番大きい子をたどる

各段の「新しく加わる」は、その宣言の閉包から、一つ下の段（閉包の一番大きい子）の閉包を引いたもの。その段の証明が、主な材料のほかに新しく持ち込むもの。

| 段 | 宣言 | 閉包 | 一番大きい子 | 新しく加わる | そのモジュール |
|---:|---|---:|---|---:|---|
| 0 | `riemannHypothesis` | 28577 | `New.grh` | 1 | New.Main 1 |
| 1 | `New.grh` | 28575 | `New.eventually_primeRemainder_le_rpow` | 100 | Lib.Analytic.QuadraticTwist 35、Lib.Analytic.DirichletTheta 34、Lib.Analytic.PolyaVinogradov 9、New.NumberTheory.Zeros.PrimeError 7 ほか |
| 2 | `New.eventually_primeRemainder_le_rpow` | 28474 | `New.eventually_primeRemainder_natCast_le` | 3 | New.OneSidedBound 3 |
| 3 | `New.eventually_primeRemainder_natCast_le` | 28470 | `New.Data.primeRemainder_le` | 200 | New.NumberTheory.DataExistence.Existence 67、New.NumberTheory.DataExistence.PrimeWindowNorms 24、New.NumberTheory.DataExistence.DataScales 19、Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth 18 ほか |
| 4 | `New.Data.primeRemainder_le` | 28269 | `New.star_inequality` | 14 | New.NumberTheory.PrimeSums.PrimeSumRemainder 9、New.NumberTheory.Zeros.PrimeError 4、New.Setting.Parameters.FieldsAndPlaces 1 |
| 5 | `New.star_inequality` | 28254 | `New.Data.integral_forms_long_of_targetIndexNorm_le` | 6606 | KeyTheorems.PoincareMap.Data.FillingDataAndTerms 149、KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic 93、KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups 93、New.ThetaLift.EdgePairs.NeighbourLattice 91 ほか |
| 6 | `New.Data.integral_forms_long_of_targetIndexNorm_le` | 21647 | `New.exists_isRegularFamily` | 3655 | New.LowerBound.GridPaths.PathData 103、New.LowerBound.ComparisonGeometry.GluedLattices 72、New.LowerBound.ComparisonGeometry.ComparisonData 66、New.DiscreteSeries.Positions.Stationary 60 ほか |
| 7 | `New.exists_isRegularFamily` | 17991 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 5 | NumberTheory.ProductFormula.PrimePadicIso 3、New.LowerBound.RegularFamily.Statement 2 |
| 8 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 17985 | `New.Selmer.denominatorLe_range_goodLift` | 3412 | KeyTheorems.GoodTwists.Selmer.SelmerData 76、Lib.CM.Sigma.ThetaSections 66、Lib.General.NumberTheory.GaussValuation 57、Lib.Weil.ThetaExpansions.ThetaDictionary 57 ほか |
| 9 | `New.Selmer.denominatorLe_range_goodLift` | 14572 | `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` | 1149 | Lib.Adelic.TraceFormula.LineStabiliser 82、Lib.Adelic.TraceFormula.CoprimeFactors 57、Lib.DiscreteSeries.Character.WeylCharacterFormula 46、Lib.Adelic.TraceFormula.FibreIntegral 46 ほか |
| 10 | `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` | 13422 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 34 | Lib.General.Algebra.SeriesBounds 7、KeyTheorems.GoodTwists.Denominators.DenominatorBound 5、Lib.General.LinearAlgebra.SchurModule.TensorModel 4、KeyTheorems.GoodTwists.Denominators.DiagonalOperators 4 ほか |
| 11 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 13387 | `GoodTwists.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` | 2057 | Lib.PadicHodge.Kisin.Modules 93、Lib.PadicHodge.Kisin.FrameTheorem 81、Representations.FiniteGL.Green.HallAlgebra 74、New.Setting.Sizes.Magnitudes 71 ほか |
| 12 | `GoodTwists.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` | 11329 | `GoodTwists.Selmer.exists_taylorWilesPlaces_hasRootChain` | 921 | KeyTheorems.GoodTwists.AuxiliaryHecke.OnePrime 69、KeyTheorems.GoodTwists.AuxiliaryHecke.TiedTraces 48、KeyTheorems.GoodTwists.Ribet.TiedRows 47、Lib.General.Algebra.FittingIdealsAndLengths 44 ほか |
| 13 | `GoodTwists.Selmer.exists_taylorWilesPlaces_hasRootChain` | 10407 | `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 435 | Lib.ClassField.GreenbergWiles.Relations 50、KeyTheorems.GoodTwists.PrimeTriangles.TrianglePrimes 42、KeyTheorems.GoodTwists.PrimeTriangles.MaximalRealGalois 41、Lib.ClassField.GreenbergWiles.SelmerLevels 41 ほか |
| 14 | `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 9971 | `GoodTwists.Selmer.eventually_exists_hasRootChain` | 27 | Lib.GaloisRep.TaylorWiles 12、KeyTheorems.GoodTwists.Denominators.HeckeStrings 5、Lib.ClassField.Global.NormOneCharacters 3、KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces 2 ほか |
| 15 | `GoodTwists.Selmer.eventually_exists_hasRootChain` | 9943 | `GoodTwists.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 13 | KeyTheorems.GoodTwists.Denominators.HeckeStrings 8、Lib.GaloisRep.Main.AllRanks 3、Lib.GaloisRep.Main.SelmerModules 1、KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses 1 |
| 16 | `GoodTwists.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 9929 | `GoodTwists.Selmer.isRoot_hecke_chain` | 0 |  |
| 17 | `GoodTwists.Selmer.isRoot_hecke_chain` | 9928 | `New.Patching.Isotypic.attached_galRep` | 84 | Lib.LocalGL.Iwahori.HeckeDegrees 26、Lib.LocalGL.SphericalChainLemma 18、New.ThetaLift.DescentPair.Basic 9、Lib.GaloisRep.LocalGlobal.LocalFormTypes 7 ほか |
| 18 | `New.Patching.Isotypic.attached_galRep` | 9843 | `New.Patching.Isotypic.exists_attached` | 2 | Lib.GaloisRep.Main.AllRanks 2 |
| 19 | `New.Patching.Isotypic.exists_attached` | 9840 | `New.GaloisRep.sphericalCompat_std` | 9 | Lib.GaloisRep.Main.AllRanks 9 |
| 20 | `New.GaloisRep.sphericalCompat_std` | 9830 | `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 38 | Lib.ClassField.HeckeCharacter.Basic 28、Lib.GaloisRep.Main.AllRanks 8、Lib.GaloisRep.Main.AttachedRepresentations 1、Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations 1 |
| 21 | `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 9791 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 2537 | Lib.Adelic.HermitianIsometries.IsotropicSplitting 119、Lib.Weil.Construction.FiniteMultiplier 91、Lib.Weil.HeisenbergRepresentation.HeisenbergModel 87、Lib.Weil.Construction.AdelicRepresentation 86 ほか |
| 22 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 7253 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 3 | Lib.ClassField.Local.ArtinMap 2、Lib.GaloisRep.LocalGlobal.HeckeAvatarCompatibility 1 |
| 23 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 7249 | `New.GaloisRep.sphericalCompat_of_odd` | 50 | Lib.Adelic.UnitaryArithmetic.CongruenceLevels 16、Lib.GaloisRep.Main.AttachedRepresentations 10、Lib.ClassField.GaloisCohomology.ProfiniteCharacters 4、Lib.Adelic.AutomorphicForms.HeckeEigenforms 3 ほか |
| 24 | `New.GaloisRep.sphericalCompat_of_odd` | 7198 | `New.GaloisRep.sphericalCompat_of_split` | 419 | Lib.GaloisRep.BaseChange.CongruenceLevelMatching 46、Lib.GaloisRep.BaseChange.PrimeDegreeTransfer 46、Lib.GaloisRep.BaseChange.CommutingHeckeFamilies 41、Lib.GaloisRep.BaseChange.TwistedTraceIdentity 41 ほか |
| 25 | `New.GaloisRep.sphericalCompat_of_split` | 6778 | `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 375 | Lib.General.Groups.TameHilbert90 51、Lib.Adelic.Reduction.FirstMinimumShortBases 40、Lib.Adelic.AutomorphicForms.HeckeEigenforms 21、Lib.GaloisRep.Main.SplitCase 20 ほか |
| 26 | `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 6402 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 20 | Lib.GaloisRep.Main.SplitCase 12、Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms 3、Lib.GaloisRep.Main.WeightCongruence 2、Lib.Adelic.FiniteAdeles.Basic 1 ほか |
| 27 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 6381 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 288 | Lib.PadicHodge.Kisin.PeriodMatrixBasis 46、Lib.GaloisRep.Main.TraceLimit 33、Lib.PadicHodge.Limit.CrystallineLimit 24、Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations 23 ほか |
| 28 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 6092 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 1168 | Lib.Shimura.TraceFormula.MarkedDefiniteSums 61、Lib.ClassField.GaloisCohomology.ContinuousCocycles 53、Lib.Adelic.Hecke.ClassSums 42、Lib.PadicHodge.Characters 39 ほか |
| 29 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 4923 | `New.Variety.Model.exists_galois_rep` | 1445 | Lib.Shimura.ThetaModuli.PELThetaTori 106、Lib.Shimura.ComplexTheta.AppellHumbertData 65、Lib.Shimura.ThetaFamilies.ThetaFamilyRigidity 54、Lib.Shimura.IntegralModel.UniversalFamily 52 ほか |
| 30 | `New.Variety.Model.exists_galois_rep` | 3477 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 511 | Lib.PadicHodge.KummerCharts.Charts 75、Lib.PadicComparison.Crystalline.ComparisonMap 45、Lib.PadicComparison.ToricTower 39、Lib.General.LinearAlgebra.SmithAlgorithm 38 ほか |
| 31 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 2965 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 342 | Lib.PadicHodge.PeriodRings.CrystallineRings 82、Lib.ClassField.Places.LocalFields 34、Lib.ClassField.GaloisActions.GaloisDefs 32、Lib.PadicHodge.PeriodRings.DeRhamPeriods 27 ほか |
| 32 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 2622 | `New.Variety.exists_hasHodgeTateWeight` | 1093 | Lib.Adelic.FiniteAdeles.Basic 98、Lib.General.Geometry.LineBundles 78、Lib.Cohomology.Hodge.GrothendieckSymbol 53、Lib.General.Geometry.ProjectiveSpace 46 ほか |
| 33 | `New.Variety.exists_hasHodgeTateWeight` | 1528 | `New.Variety.exists_period_map` | 181 | Lib.PadicComparison.HodgeTate.Map 41、Lib.PadicComparison.Primitive.GenericFibre 30、Lib.General.Geometry.EtaleCharts 25、Lib.Cohomology.Hodge.Site 18 ほか |
| 34 | `New.Variety.exists_period_map` | 1346 | `New.Variety.finite_padic_cohomology` | 74 | Lib.PadicComparison.Primitive.Periods 15、Lib.PadicComparison.Completion 15、Lib.PadicComparison.Primitive.PeriodCoefficients 11、Lib.General.Algebra.AdicCompletion 8 ほか |
| 35 | `New.Variety.finite_padic_cohomology` | 1271 | `New.Variety.finite_and_primitive_comparison` | 27 | Lib.PadicComparison.Completion 7、Lib.ClassField.GaloisActions.GaloisDefs 5、Lib.Cohomology.Etale.EllAdicCohomology 3、Lib.General.Algebra.DerivedCompleteness 3 ほか |
| 36 | `New.Variety.finite_and_primitive_comparison` | 1243 | `New.Variety.hasLineFormula_locallyConstant` | 137 | Lib.PadicComparison.Duality.LineIntegration 42、Lib.PadicComparison.Duality.GoodPairs 24、Lib.General.Geometry.PointsOfProperSchemes 9、Lib.General.Geometry.EtaleCharts 8 ほか |
| 37 | `New.Variety.hasLineFormula_locallyConstant` | 1105 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 341 | Lib.PadicHodge.PeriodRings.Ainf 60、Lib.PadicComparison.Descent.AlmostDescent 38、Lib.Cohomology.ProjectiveLine.PerfectLine 36、Lib.PadicComparison.Descent.TestCategory 33 ほか |
| 38 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 763 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 161 | Lib.Cohomology.ChernClasses.ChernClass 35、Lib.Cohomology.TorsionCoefficients.TorsionTheories 26、Lib.Cohomology.Hodge.CupProduct 21、Lib.Cohomology.Hodge.LerayHirsch 17 ほか |
| 39 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 601 | `New.Variety.isDetectedAtPoints_projLine` | 118 | Lib.Cohomology.ChernClasses.ChernClass 27、Lib.Cohomology.TorsionCoefficients.TorsionTheories 22、Lib.Cohomology.Hodge.CupProduct 21、Lib.Cohomology.Etale.FunctorTensor 11 ほか |
| 40 | `New.Variety.isDetectedAtPoints_projLine` | 482 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 5 | Lib.Cohomology.ChernClasses.ChernClass 4、Lib.Cohomology.ProperBaseChange.Theorem 1 |
| 41 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 476 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 27 | Lib.Cohomology.TorsionCoefficients.TorsionTheories 15、Lib.Cohomology.ProperBaseChange.Theorem 6、Lib.Cohomology.Etale.FilteredLimits 2、Lib.General.Geometry.AlgebraPoints 1 ほか |
| 42 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 448 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 4 | Lib.Cohomology.ProperBaseChange.Theorem 3、Lib.Cohomology.Etale.DenseSubfunctors 1 |
| 43 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 443 | `New.Variety.IsProperOver.injective_map_residue` | 3 | Lib.Cohomology.ProperBaseChange.Theorem 3 |
| 44 | `New.Variety.IsProperOver.injective_map_residue` | 439 | `New.Variety.IsProperOver.proper_base_change` | 5 | Lib.Cohomology.Etale.FilteredLimits 2、Lib.Cohomology.ProperBaseChange.ProperFunctors 2、Lib.Cohomology.Etale.Basic 1 |
| 45 | `New.Variety.IsProperOver.proper_base_change` | 433 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 4 | Lib.Cohomology.ProperBaseChange.ProperFunctors 3、Lib.General.LinearAlgebra.TensorChains 1 |
| 46 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 428 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 1 | Lib.Cohomology.ProperBaseChange.Theorem 1 |
| 47 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 426 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 3 | Lib.Cohomology.Etale.FilteredLimits 2、Lib.General.Algebra.FunctorConstructions 1 |
| 48 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 422 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 77 | Lib.Cohomology.ProperBaseChange.SubringSplitting 29、Lib.Cohomology.ProperBaseChange.LineCharts 17、Lib.General.Algebra.AbsIntegrallyClosed 9、Lib.Cohomology.ProperBaseChange.Theorem 7 ほか |
| 49 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 344 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 16 | Lib.Cohomology.ProperBaseChange.SubringSplitting 11、Lib.Cohomology.ProperBaseChange.ProperFunctors 3、Lib.Cohomology.ProperBaseChange.Theorem 2 |
| 50 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 327 | `New.Variety.IsCohomDense.of_affine_cover` | 51 | Lib.Cohomology.ProperBaseChange.PlaceSpace 35、Lib.General.Algebra.AbsIntegrallyClosed 6、Lib.General.Geometry.ProperFunctors 4、Lib.Cohomology.ProperBaseChange.SubringSplitting 3 ほか |
| 51 | `New.Variety.IsCohomDense.of_affine_cover` | 275 | `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 4 | Lib.Cohomology.Etale.DenseSubfunctors 2、Lib.Cohomology.Etale.Basic 1、Lib.General.Algebra.FunctorConstructions 1 |
| 52 | `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 270 | `New.Variety.IsTestCohomEquiv.of_connected` | 51 | Lib.Cohomology.Etale.FilteredLimits 24、Lib.Cohomology.Etale.Basic 9、Lib.Cohomology.Etale.DenseSubfunctors 5、Lib.Cohomology.Etale.BijectiveComparisons 4 ほか |
| 53 | `New.Variety.IsTestCohomEquiv.of_connected` | 218 | `_private.Lib.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 19 | Lib.Cohomology.Etale.FilteredLimits 10、Lib.Cohomology.ProperBaseChange.ProperFunctors 7、Lib.Cohomology.Etale.Basic 1、Lib.Cohomology.Etale.DenseSubfunctors 1 |
| 54 | `_private.Lib.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 198 | `New.Variety.TestCohomology.mayer_vietoris_bijective` | 13 | Lib.Cohomology.ProperBaseChange.ProperFunctors 7、Lib.Cohomology.Etale.DenseSubfunctors 5、Lib.Cohomology.Etale.FilteredLimits 1 |
| 55 | `New.Variety.TestCohomology.mayer_vietoris_bijective` | 184 | `New.Variety.HasPartitions.eq_zero_of_zero_ring` | 35 | Lib.Cohomology.Etale.Basic 12、Lib.General.Algebra.AbsIntegrallyClosed 5、Lib.Cohomology.Etale.DenseSubfunctors 5、Lib.General.Algebra.PreValuationTestRings 4 ほか |
| 56 | `New.Variety.HasPartitions.eq_zero_of_zero_ring` | 148 | `New.Variety.H.push_bijective_of_points` | 3 | Lib.Cohomology.Etale.Basic 3 |
| 57 | `New.Variety.H.push_bijective_of_points` | 144 | `New.Variety.Comparison.HasUniversalPoints.isBijective` | 1 | Lib.Cohomology.Etale.Basic 1 |
| 58 | `New.Variety.Comparison.HasUniversalPoints.isBijective` | 142 | `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 0 |  |
| 59 | `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 141 | `New.Variety.Comparison.isBijective_of_fibres` | 13 | Lib.Cohomology.Etale.BijectiveComparisons 10、Lib.Cohomology.Etale.Basic 3 |
| 60 | `New.Variety.Comparison.isBijective_of_fibres` | 127 | `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 37 | Lib.Cohomology.Etale.Basic 13、Lib.Cohomology.Etale.BijectiveComparisons 9、Lib.Cohomology.Etale.LongExactSequences 5、Lib.General.Algebra.RepresentablePointFunctors 4 ほか |
| 61 | `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 89 | `New.Variety.Comparison.devissage` | 34 | Lib.Cohomology.Etale.BijectiveComparisons 15、Lib.Cohomology.Etale.Basic 14、Lib.Cohomology.Etale.LongExactSequences 2、Lib.General.Algebra.AbelianFunctorOperations 2 ほか |
| 62 | `New.Variety.Comparison.devissage` | 54 | `New.Variety.LongExactSeq.Hom.five_lemma` | 22 | Lib.General.Algebra.AbelianFunctorOperations 8、Lib.Cohomology.Etale.Basic 6、Lib.Cohomology.Etale.LongExactSequences 4、Lib.General.Algebra.FunctorConstructions 2 ほか |
| 63 | `New.Variety.LongExactSeq.Hom.five_lemma` | 31 | `New.Variety.LongExactSeq.Hom.four_lemma` | 2 | Lib.Cohomology.Etale.LongExactSequences 1、Lib.General.Algebra.FunctorConstructions 1 |
| 64 | `New.Variety.LongExactSeq.Hom.four_lemma` | 28 | `New.Variety.LongExactSeq.Hom.rotate` | 9 | Lib.Cohomology.Etale.LongExactSequences 9 |
| 65 | `New.Variety.LongExactSeq.Hom.rotate` | 18 | `New.Variety.LongExactSeq.rotateMap` | 4 | Lib.Cohomology.Etale.LongExactSequences 4 |
| 66 | `New.Variety.LongExactSeq.rotateMap` | 13 | `New.Variety.LongExactSeq.rotate` | 0 |  |
| 67 | `New.Variety.LongExactSeq.rotate` | 12 | `New.Variety.LongExactSeq.exact_g_delta` | 4 | Lib.Cohomology.Etale.LongExactSequences 4 |
| 68 | `New.Variety.LongExactSeq.exact_g_delta` | 7 | `New.Variety.LongExactSeq.g` | 2 | Lib.Cohomology.Etale.LongExactSequences 2 |
| 69 | `New.Variety.LongExactSeq.g` | 4 | `New.Variety.LongExactSeq.B` | 1 | Lib.Cohomology.Etale.LongExactSequences 1 |
| 70 | `New.Variety.LongExactSeq.B` | 2 | `New.Variety.LongExactSeq` | 0 |  |
| 71 | `New.Variety.LongExactSeq` | 1 | （ここで枝分かれ） | 0 |  |

<details><summary>段 0 `riemannHypothesis` で新しく加わる 1 宣言</summary>

- thm `New.zeta_zeros_on_line`（New.Main）

</details>

<details><summary>段 2 `New.eventually_primeRemainder_le_rpow` で新しく加わる 3 宣言</summary>

- thm `New.dvd_two_mul_succ_and_not_dvd_succ`（New.OneSidedBound）
- thm `New.natFloor_rpow_le_two_mul_rpow`（New.OneSidedBound）
- thm `New.primeRemainder_sub_primeRemainder_floor_le`（New.OneSidedBound）

</details>

<details><summary>段 4 `New.Data.primeRemainder_le` で新しく加わる 14 宣言</summary>

- thm `New.Data.card_aPlaces_mul_mainPrimeSum`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.Data.card_filter_mem_bPlaces`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.Data.mem_aPlaces_iff_of_mul_mem_bPlaces`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.Data.sum_aPlaces_lambdaKResidueClass_mul_posPart`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.Data.sum_aPlaces_primeSum`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.Data.sum_log_weight`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.Data.totalRemainder_eq`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.lambdaKResidueClass_eq_ite`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- thm `New.sum_lambdaKResidueClass_mul_posPart`（New.NumberTheory.PrimeSums.PrimeSumRemainder）
- def `New.lambdaKSum`（New.NumberTheory.Zeros.PrimeError）
- def `New.primeRemainder`（New.NumberTheory.Zeros.PrimeError）
- thm `New.primeRemainder_eq_sum`（New.NumberTheory.Zeros.PrimeError）
- thm `New.primeRemainder_eq_sum_posPart`（New.NumberTheory.Zeros.PrimeError）
- thm `New.Parameters.placeClass_placeOfInt_eq_neg_one_iff`（New.Setting.Parameters.FieldsAndPlaces）

</details>

<details><summary>段 7 `New.exists_isRegularFamily` で新しく加わる 5 宣言</summary>

- inductive `New.Data.HasCoprimeModuliAndInverseRatioBounds`（New.LowerBound.RegularFamily.Statement）
- inductive `New.Data.HasPrimewiseTwistBounds`（New.LowerBound.RegularFamily.Statement）
- inductive `ProductFormula.PrimePadicIso`（NumberTheory.ProductFormula.PrimePadicIso）
- def `ProductFormula.PrimePadicIso.iso`（NumberTheory.ProductFormula.PrimePadicIso）
- def `ProductFormula.PrimePadicIso.prime`（NumberTheory.ProductFormula.PrimePadicIso）

</details>

<details><summary>段 10 `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` で新しく加わる 34 宣言</summary>

- def `GoodTwists.Selmer.PreservesHeckeEigenspaces`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.denominatorLe_projectionDenominatorValuationBound`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.exists_operator_ellVal_le_liftValuationBound`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.exp_le_norm_det_smul_of_ellVal_le`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.preservesHeckeEigenspaces_toLin_diagonal`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.diagonal_toLin_sum_smul`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `GoodTwists.Selmer.exists_diagonal_mem_norm_ge`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `GoodTwists.Selmer.exists_integral_combination_norm_ge`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `GoodTwists.Selmer.pow_finrank_le_nnnorm_det`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `New.LevelPlaces.LevelForm.inner_eq_stdClassSum`（Lib.Adelic.AutomorphicForms.LevelForms）
- thm `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.gramForm_mem_embValRing`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.map_inv_weightEmbedding_comp_conj`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.weylGramOver_mul_weylRep`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.smul_classSum_mem`（Lib.Adelic.Hecke.ClassSums）
- thm `New.adeleExtension_star`（Lib.ClassField.Places.ValuationSubrings）
- thm `New.exists_eval_ne_zero_on_grid`（Lib.General.Algebra.SeriesBounds）
- thm `New.exists_integralGridIndex`（Lib.General.Algebra.SeriesBounds）
- thm `New.exists_val_coeff_le_val_eval`（Lib.General.Algebra.SeriesBounds）
- def `New.integralEvalPointOfGrid`（Lib.General.Algebra.SeriesBounds）
- def `New.valuationNormalizedPolynomial`（Lib.General.Algebra.SeriesBounds）
- thm `New.valuationNormalizedPolynomial_spec`（Lib.General.Algebra.SeriesBounds）
- thm `_private.Lib.General.Algebra.SeriesBounds.0.val_coeff_le_val_eval_of_isUnit`（Lib.General.Algebra.SeriesBounds）
- thm `New.fillingMatrixOver_mul_schur`（Lib.General.LinearAlgebra.SchurModule.TensorModel）
- def `New.minorsMatrix`（Lib.General.LinearAlgebra.SchurModule.TensorModel）
- thm `New.minorsMatrix_transpose`（Lib.General.LinearAlgebra.SchurModule.TensorModel）
- thm `New.rowSubst_fillingPoly`（Lib.General.LinearAlgebra.SchurModule.TensorModel）
- thm `New.weylGramOver_mul_schur`（Lib.General.LinearAlgebra.SchurModule.WeylKernel）
- thm `New.ellVal_le_ellVal`（Lib.General.NumberTheory.PadicLimitsValuation）
- thm `New.ellVal_le_iff`（Lib.General.NumberTheory.PadicLimitsValuation）
- def `New.Selmer.projectionDenominatorValuationBound`（New.LowerBound.RegularFamily.LocalExponents）
- thm `New.Selmer.add_denominatorError_le_mul_projectionDenominatorValuationBound`（New.LowerBound.RegularFamily.RibetBounds）
- def `New.Selmer.ClearsProjectionAt`（New.ThetaLift.DescentPair.ProjectionDenominators）
- def `New.Selmer.DenominatorLe`（New.ThetaLift.DescentPair.ProjectionDenominators）

</details>

<details><summary>段 14 `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` で新しく加わる 27 宣言</summary>

- def `GoodTwists.IsAuxiliary`（KeyTheorems.GoodTwists.Auxiliary.PrimeSets）
- thm `GoodTwists.Selmer.eventually_one_le_norm_charpoly_eval_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.eventually_rootAvoidingIndex_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.rootAvoidingIndex`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.rootAvoidingIndex_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.rootAvoidingIndices`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.IsWeakLift`（KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces）
- thm `GoodTwists.Selmer.auxTwist_eq_one_of_mem_inertiaAbove`（KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces）
- thm `New.IsFromU1.eq_one_of_mem_inertiaAbove`（Lib.ClassField.Global.CMSplittingCharacters）
- thm `New.Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove`（Lib.ClassField.Global.CMSplittingCharacters）
- inductive `New.IsFromU1`（Lib.ClassField.Global.NormOneCharacters）
- thm `New.IsFromU1.exists_ideleChar`（Lib.ClassField.Global.NormOneCharacters）
- thm `New.IsFromU1.isLocallyConstant`（Lib.ClassField.Global.NormOneCharacters）
- def `New.placesDividing`（Lib.ClassField.Places.Ideles）
- thm `New.Patching.Isotypic.iSupIndep_val`（Lib.GaloisRep.Main.AllRanks）
- inductive `New.Patching.BaseLevel`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.Eigensystem`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.FormOfLevel`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.IsOffLevel`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.TypedForm`（Lib.GaloisRep.TaylorWiles）
- thm `New.Patching.BaseLevel.eventually_isOffLevel`（Lib.GaloisRep.TaylorWiles）
- thm `New.Patching.BaseLevel.exists_level`（Lib.GaloisRep.TaylorWiles）
- thm `New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleAlgebraicFormFormOfLevel`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.places`（Lib.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.repOff`（Lib.GaloisRep.TaylorWiles）
- thm `New.Patching.Isotypic.eventually_le_eigenformAt_of_fg`（Lib.GaloisRep.TaylorWiles）

</details>

<details><summary>段 15 `GoodTwists.Selmer.eventually_exists_hasRootChain` で新しく加わる 13 宣言</summary>

- thm `GoodTwists.Selmer.coe_coeff_normalizedIntegralMultiple`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.exists_rootChainIntegralFactor`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.norm_coeff_comp_sub_charpoly_smul_lt_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.norm_coeff_lt_one_of_mul_monic`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.norm_eval_one_lt_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.normalizedIntegralMultiple`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.normalizedIntegralMultiple_coeffs`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.normalizedIntegralMultiple_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.cyclotomicInv_frob`（KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses）
- def `New.Patching.EllAdicIntegers`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.instAlgebraEllAdicIntegersComplex`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.instCommRingEllAdicIntegers`（Lib.GaloisRep.Main.AllRanks）
- def `New.Selmer.cyclotomicInv`（Lib.GaloisRep.Main.SelmerModules）

</details>

<details><summary>段 18 `New.Patching.Isotypic.attached_galRep` で新しく加わる 2 宣言</summary>

- thm `New.Patching.Isotypic.attached_galRep_of_exists`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.galRep`（Lib.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 19 `New.Patching.Isotypic.exists_attached` で新しく加わる 9 宣言</summary>

- def `New.Patching.EigenformAt`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.exists_heckeEigenvalues`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.heckeEigenvalues`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.heckePolyAt`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.isEigenform`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.mem_iff_eventually`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.hasHeckePolyAt_of_mem_eigenformAt`（Lib.GaloisRep.Main.AllRanks）
- thm `_private.Lib.GaloisRep.Main.AllRanks.0.New.Patching.mem_eigenformAt_iff`（Lib.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 20 `New.GaloisRep.sphericalCompat_std` で新しく加わる 38 宣言</summary>

- thm `New.AutChar.HasWeight.exists_pow_eq_prod`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.eq_of_mem_integralU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.exists_hasWeight_of_prod_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.integralWeightHom`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.norm_one_and_continuous_of_weightFormula`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.ofComplexHom`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.ofIntegralWeightExtension`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.ofIntegralWeightExtension_spec`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.ofWeightFormula`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.ofWeightFormula_spec`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.weightConditions_of_extension`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.divStar_principalIdele_mem_sup`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.exists_mk_divStar_eq`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.finite_u1_classGroup`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.isOpen_integralU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.mem_integralU1_of_snd_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.norm_map_unitary`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.pow_torsionOrder_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.rationalAdeleEquiv`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.rationalAdeleEquiv_symm_mem_unitary`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.rationalU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.reduceAt_eq_one_of_mem_integralU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.snd_div_divStar_finIdeleIncl_eq_one_of_mul_star_eq`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.toAdele_unitaryOfRationalAdele`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.unitaryOfRationalAdele`（Lib.ClassField.HeckeCharacter.Basic）
- thm `_private.Lib.ClassField.HeckeCharacter.Basic.0.New.mem_integralU1_iff`（Lib.ClassField.HeckeCharacter.Basic）
- thm `_private.Lib.ClassField.HeckeCharacter.Basic.0.New.reduceAt_eq_one_iff`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.AlgHeckeChar.heckeChar`（Lib.GaloisRep.Main.AllRanks）
- thm `New.AutChar.exists_pair_heckeCoeff_ne`（Lib.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.Attached.exists_attached_of_mul_prod`（Lib.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.Attached.of_trace_sub`（Lib.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.Attached.tendsto_trace_sub`（Lib.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.PolyKillsAt.of_mul_of_isCoprime`（Lib.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.isGoodAt_hasJumpsAt_of_trace_eq_sub`（Lib.GaloisRep.Main.AllRanks）
- thm `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.PolyKillsAt.add`（Lib.GaloisRep.Main.AllRanks）
- thm `New.norm_coeff_le_of_mul_monic`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsTraceNondeg.exists_cancel_chars`（Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations）

</details>

<details><summary>段 22 `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` で新しく加わる 3 宣言</summary>

- thm `New.IsPlaceOver.exists_localArtin_eq`（Lib.ClassField.Local.ArtinMap）
- thm `New.IsPlaceOver.localArtin_localNorm`（Lib.ClassField.Local.ArtinMap）
- thm `New.GaloisRep.avatar_baseChange`（Lib.GaloisRep.LocalGlobal.HeckeAvatarCompatibility）

</details>

<details><summary>段 23 `New.GaloisRep.avatarCompatAt_of_isSplit` で新しく加わる 50 宣言</summary>

- thm `New.deltaForm_apply`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）
- def `New.freeLevelEquiv`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `New.sum_deltaForm_apply_rep`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）
- def `New.stdLevel.map`（Lib.Adelic.Unitary.Defs）
- def `New.stdLevel.reduceAt`（Lib.Adelic.Unitary.Defs）
- thm `New.stdSpace_J`（Lib.Adelic.Unitary.Defs）
- thm `New.Variety.classAut_eq_bot`（Lib.Adelic.UnitaryArithmetic.ClassStabilisers）
- thm `New.Variety.eq_one_of_reduceAt_eq_one`（Lib.Adelic.UnitaryArithmetic.ClassStabilisers）
- thm `New.inf_trivialOn_le_levelOf`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.instIsLevelLevelOf`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.isOpen_levelOf`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.isOpen_principalLevel`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `New.levelOf`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.levelOf_le_stdLevel`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.map_eq_one_of_mem_principalLevel`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.mem_levelOf`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.mem_principalLevel`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.mem_prod_finPlace_iff`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `New.principalLevel`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.principalLevel_le_levelOf`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.stdLevel.map_eq_one`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.stdLevel.reduceAt_eq_of_atPlace`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.stdLevel.reduceAt_eq_one_of_atPlace`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `New.stdLevel.reduceFamily`（Lib.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.QZ.exists_extend`（Lib.ClassField.GaloisCohomology.ProfiniteCharacters）
- thm `New.exists_monoidHom_extend`（Lib.ClassField.GaloisCohomology.ProfiniteCharacters）
- def `New.quotientCharacterPullback`（Lib.ClassField.GaloisCohomology.ProfiniteCharacters）
- thm `New.quotientCharacterPullback_spec`（Lib.ClassField.GaloisCohomology.ProfiniteCharacters）
- def `New.divStar`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.IsPlaceOver.exists_localArtin_eq_of_isFrob`（Lib.ClassField.Local.ArtinMap）
- def `New.instDivisibleByDiscreteUnitsInt`（Lib.ClassField.Places.KummerCyclicClasses）
- thm `New.GaloisRep.exists_eigenform_rank_one`（Lib.GaloisRep.LocalGlobal.HeckeAvatarCompatibility）
- thm `New.GaloisRep.Attached.exists_det_eq_avatar`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.HasHeckePolyAt.rightRegular_ofSplitPlace_scalar`（Lib.GaloisRep.Main.AttachedRepresentations）
- inductive `New.IsRankOneCharacter`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsRankOneCharacter.apply_locIdele`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsRankOneCharacter.apply_uniformizer`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsRankOneCharacter.type_eq`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.apply_mul_scalarFin_divStar_principalIdele`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.continuous_scalarFin_divStar`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.exists_character_of_eigenvalues`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.scalarFin_divStar_locIdele`（Lib.GaloisRep.Main.AttachedRepresentations）
- thm `New.heckeGL_dual`（Lib.LocalGL.HeckeGL）
- thm `New.scalar_mul_mem_basicDoubleCoset_iff`（Lib.LocalGL.HeckeGL）
- thm `New.GaloisRep.IsFiniteTypeAt.twist`（Lib.PadicHodge.Characters）
- thm `New.GaloisRep.localConditions_twist`（Lib.PadicHodge.Characters）
- thm `New.AlgHeckeChar.avatar_frob`（Lib.PadicHodge.HeckeAvatars.Characters）
- thm `New.AlgHeckeChar.eventually_avatar_frob`（Lib.PadicHodge.HeckeAvatars.Characters）
- def `New.scalarFin`（Lib.Weil.DualPair.FiniteAction）
- thm `New.heckeSplit_dual`（Lib.Weil.Unramified.SplitHecke）

</details>

<details><summary>段 26 `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` で新しく加わる 20 宣言</summary>

- def `New.Space.formTranslation`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- thm `New.Space.formTranslation_apply_apply_coe`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- def `New.smoothFormRep`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- def `New.weightEmbedding`（Lib.Adelic.FiniteAdeles.Basic）
- inductive `New.IsLevel`（Lib.Adelic.Unitary.Defs）
- thm `New.placeOfEmb_comp_star`（Lib.ClassField.Places.ValuationSubrings）
- inductive `New.GaloisRep.IsPlaceApart`（Lib.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.below_eq`（Lib.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.isSplitPrimeToDisc`（Lib.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.not_inducesPlacePair`（Lib.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.placeOfEmb_eq`（Lib.GaloisRep.Main.SplitCase）
- thm `New.HasNoSmallRelations.const_add_mul`（Lib.GaloisRep.Main.SplitCase）
- thm `New.HasNoSmallRelations.exists_mem_jumps`（Lib.GaloisRep.Main.SplitCase）
- inductive `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel`（Lib.GaloisRep.Main.SplitCase）
- thm `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.exists_eq_ofSplitPlace`（Lib.GaloisRep.Main.SplitCase）
- thm `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.mem`（Lib.GaloisRep.Main.SplitCase）
- thm `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.notMem`（Lib.GaloisRep.Main.SplitCase）
- thm `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.star_notMem`（Lib.GaloisRep.Main.SplitCase）
- def `New.InducesPlacePair`（Lib.GaloisRep.Main.WeightCongruence）
- thm `New.inducesPlacePair_mk`（Lib.GaloisRep.Main.WeightCongruence）

</details>

<details><summary>段 34 `New.Variety.exists_period_map` で新しく加わる 74 宣言</summary>

- thm `New.Variety.Comparison.isBijective_iff_of_coeff_iso`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.ellAdicCohom`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `New.Variety.ellAdicCohom.galoisAction`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `New.Variety.ellAdicPull`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.ellAdicPull.comp`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Adic.exists_approx`（Lib.General.Algebra.AdicCompletion）
- thm `New.Period.flat_padicInt_of_algebra_padic`（Lib.General.Algebra.AdicCompletion）
- def `New.Period.nsmulRange`（Lib.General.Algebra.AdicCompletion）
- thm `New.Period.nsmulRange.mem_span_pow_smul_top_iff`（Lib.General.Algebra.AdicCompletion）
- def `New.Variety.IsSMulDivisible`（Lib.General.Algebra.AdicCompletion）
- def `New.adicMap`（Lib.General.Algebra.AdicCompletion）
- thm `New.adicMap_algebraMap`（Lib.General.Algebra.AdicCompletion）
- thm `New.evalₐ_adicMap`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.Comparison.IsBijective.of_mod`（Lib.PadicComparison.Completion）
- thm `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsCompleteTorsionFree.isSMulRegular_natCast`（Lib.PadicComparison.Completion）
- def `New.Variety.IsCompletionBijective`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsCompletionBijective.of_dvd_sub_of_pow_dvd`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.baseChange`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.eq_zero_of_mem_of_isSMulDivisible`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsReductionMod.comp_algebraMap`（Lib.PadicComparison.Completion）
- def `New.Variety.algCompletion.of`（Lib.PadicComparison.Completion）
- thm `New.Variety.isCompletionBijective_completion`（Lib.PadicComparison.Completion）
- def `New.Variety.moduleCompletion`（Lib.PadicComparison.Completion）
- def `New.Variety.moduleCompletionIso`（Lib.PadicComparison.Completion）
- thm `_private.Lib.PadicComparison.Completion.0.New.Variety.exists_dvd_sub_algebraMap`（Lib.PadicComparison.Completion）
- def `_private.Lib.PadicComparison.Completion.0.New.Variety.partialSums`（Lib.PadicComparison.Completion）
- def `_private.Lib.PadicComparison.Completion.0.New.Variety.partialSums.match_1.splitter`（Lib.PadicComparison.Completion）
- thm `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`（Lib.PadicComparison.Descent.CohomologyBaseChange）
- thm `New.Variety.IsReductionMod.bijective_rTensor`（Lib.PadicComparison.Descent.TestCategory）
- thm `New.Variety.IsReductionMod.lTensor`（Lib.PadicComparison.Descent.TestCategory）
- thm `New.Variety.IsReductionMod.surjective`（Lib.PadicComparison.Descent.TestCategory）
- def `New.Variety.PadicTest.twist`（Lib.PadicComparison.Descent.TestCategory）
- def `New.Variety.algCompletion`（Lib.PadicComparison.Descent.TestCategory）
- thm `New.Variety.isCompleteTorsionFree_completion`（Lib.PadicComparison.Descent.TestCategory）
- def `New.Variety.periodAlg`（Lib.PadicComparison.Descent.TestCategory）
- thm `New.Variety.PadicTest.genericStructureMap_twist`（Lib.PadicComparison.HodgeTate.GaloisWeight）
- def `New.Variety.ActsAsOnFrobeniusFixed`（Lib.PadicComparison.HodgeTate.PeriodMap）
- inductive `New.Variety.IsPadicPeriodMap`（Lib.PadicComparison.HodgeTate.PeriodMap）
- thm `New.Variety.instCompatibleSMulPadicIntPadicCarrier_lib`（Lib.PadicComparison.HodgeTate.PeriodMap）
- def `New.Variety.periodTmul`（Lib.PadicComparison.HodgeTate.PeriodMap）
- def `New.Variety.toTwistAlg`（Lib.PadicComparison.HodgeTate.PeriodMap）
- def `New.Variety.toTwistPoints`（Lib.PadicComparison.HodgeTate.PeriodMap）
- thm `_private.Lib.PadicComparison.HodgeTate.PeriodMap.0.New.Variety.coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed`（Lib.PadicComparison.HodgeTate.PeriodMap）
- thm `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- inductive `New.Variety.IsPeriodRingPair`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.dvd_xi`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.isCompleteTorsionFree`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.isUnit_tau`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.pFlat_smul_eq_zero`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.exists_comp_eq_tau_smul_id`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.exists_isReductionMod_wittOfMaxIdeal`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.Lib.PadicComparison.Primitive.PeriodCoefficients.0.New.Variety.CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.Lib.PadicComparison.Primitive.PeriodCoefficients.0.New.Variety.mem_wittOfMaxIdeal_of_natCast_mul_mem`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.Lib.PadicComparison.Primitive.PeriodCoefficients.0.New.Variety.nonempty_completion_wittOfMaxIdeal_iso`（Lib.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsReductionMod.comp_of_exact_of_comp`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Variety.IsReductionMod.comp_wittLocConstBaseChange`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Variety.exists_primitive_period_comparison`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.instAlgebraPadicInt_lib`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Variety.instIsScalarTowerPadicIntZMod_lib`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Variety.isPerfectTorsionFree_oFlatLocConst`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.primitivePeriodMap`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Variety.primitivePeriodMap_app_tmul`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Variety.primitivePeriodMap_isBijective`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.wittIncludeRight`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConst`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConstBaseChange`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConstCancelIso`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConstToPeriodAlg`（Lib.PadicComparison.Primitive.Periods）
- def `New.Variety.wittToPeriodAlg`（Lib.PadicComparison.Primitive.Periods）
- thm `New.Lift.mem_wittOfMaxIdeal`（Lib.PadicHodge.Kisin.ArtinSchreierSequence）
- thm `New.Lift.teichmuller_mem_wittOfMaxIdeal`（Lib.PadicHodge.Kisin.ArtinSchreierSequence）
- def `New.Lift.wittOfMaxIdeal`（Lib.PadicHodge.Kisin.ArtinSchreierSequence）
- thm `New.smul_coe_Cp`（Lib.PadicHodge.PeriodRings.AxTheorem）

</details>

<details><summary>段 35 `New.Variety.finite_padic_cohomology` で新しく加わる 27 宣言</summary>

- thm `New.instCharZeroΩ`（Lib.ClassField.GaloisActions.GaloisDefs）
- def `New.instFieldΩ`（Lib.ClassField.GaloisActions.GaloisDefs）
- thm `New.instIsAlgClosedΩ`（Lib.ClassField.GaloisActions.GaloisDefs）
- thm `New.instIsAlgebraicRatΩ`（Lib.ClassField.GaloisActions.GaloisDefs）
- def `New.Ω`（Lib.ClassField.GaloisActions.GaloisDefs）
- def `New.Variety.ModShortExact`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.piAbFunctor.π`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.exists_ellAdicCoeff_modShortExact`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.finite_H_ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.H.pi_bijective`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.piAbFunctor.lift`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.perfectRing_locConstAlg`（Lib.Cohomology.Etale.PadicTestAlgebras）
- def `New.Variety.piAbFunctor`（Lib.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsCompleteTorsionFree.complete`（Lib.General.Algebra.AdicCompletion）
- def `New.Variety.IsDerivedComplete`（Lib.General.Algebra.AdicCompletion）
- thm `New.isAdicComplete_over_base`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.IsDerivedComplete.exists_apply_eq_of_approx`（Lib.General.Algebra.DerivedCompleteness）
- thm `New.Variety.IsDerivedComplete.of_isAdicComplete`（Lib.General.Algebra.DerivedCompleteness）
- thm `New.Variety.IsDerivedComplete.pi`（Lib.General.Algebra.DerivedCompleteness）
- thm `New.Variety.IsCompleteTorsionFree.isDerivedComplete`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.cohomology`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.congr`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.of_retract`（Lib.PadicComparison.Completion）
- thm `New.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`（Lib.PadicComparison.Completion）
- thm `New.Variety.modShortExact_of_isReductionMod`（Lib.PadicComparison.Completion）
- thm `New.Variety.modShortExact_of_isSMulRegular_of_isReductionMod`（Lib.PadicComparison.Completion）

</details>

<details><summary>段 40 `New.Variety.isDetectedAtPoints_projLine` で新しく加わる 5 宣言</summary>

- def `New.Variety.projLine`（Lib.Cohomology.ChernClasses.ChernClass）
- def `New.Variety.projLine.unimodularRow`（Lib.Cohomology.ChernClasses.ChernClass）
- def `New.Variety.projLinePow`（Lib.Cohomology.ChernClasses.ChernClass）
- def `New.Variety.projLineSetoid`（Lib.Cohomology.ChernClasses.ChernClass）
- thm `New.Variety.isProperOver_projLinePow`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 41 `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` で新しく加わる 27 宣言</summary>

- def `New.Variety.testOfPoint`（Lib.Cohomology.ChernClasses.ChernClass）
- thm `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`（Lib.Cohomology.Etale.FilteredLimits）
- thm `_private.Lib.Cohomology.Etale.FilteredLimits.0.New.Variety.IsCohomContinuous.baseChange_cocone`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IdealFamily.pullToTests`（Lib.Cohomology.ProperBaseChange.Theorem）
- inductive `New.Variety.IsDetectedAtPoints`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.residueTest`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.botLocusBaseChange`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.isProperOver_botLocusBaseChange`（Lib.Cohomology.ProperBaseChange.Theorem）
- inductive `New.Variety.IdealFamily`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.IdealFamily.botLocus`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.IdealFamily.ideal`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `New.Variety.IdealFamily.map_eq`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.IdealFamily.whisker`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- inductive `New.Variety.InvertsPrime`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `New.Variety.InvertsPrime.isUnit_prime`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `New.Variety.InvertsPrime.toThePrime`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.TestOver`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.TestOver.toTest`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.elementsProj`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.locConstAlong`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.onePointFunctor`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.ringOf`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.sectionLift`（Lib.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.CommAlg`（Lib.General.Algebra.FunctorConstructions）
- thm `New.nullstellensatz_exists_le_ker`（Lib.General.Algebra.MultivariatePolynomials）
- def `New.Variety.CommAlg.homOfRingHom`（Lib.General.Geometry.AlgebraPoints）

</details>

<details><summary>段 42 `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` で新しく加わる 4 宣言</summary>

- thm `New.Variety.H.map_map`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.TestCohomology.map_id_apply`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.map_unitPoints_ι_add_eq_zero`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.unitVanishingIdeal`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 43 `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` で新しく加わる 3 宣言</summary>

- thm `New.Variety.TestCohomology.map_eq_zero_of_factors`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.map_unitPoints_ι_eq_zero_of_forall_dvd`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.unitPoints_singleton_le_of_forall_dvd`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 44 `New.Variety.IsProperOver.injective_map_residue` で新しく加わる 5 宣言</summary>

- def `New.Variety.baseChangeOf`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.baseChangeFunctor`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.baseChangeTransition`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsProperOver.baseChange`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.isProperOver_id_reprBy`（Lib.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 45 `New.Variety.IsProperOver.proper_base_change` で新しく加わる 4 宣言</summary>

- thm `New.Variety.IsProperOver.exists_valuativeLift_hasCohomDenseImage`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsProperOver.of_isPullback`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib`（Lib.General.LinearAlgebra.TensorChains）

</details>

<details><summary>段 46 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` で新しく加わる 1 宣言</summary>

- thm `New.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 47 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` で新しく加わる 3 宣言</summary>

- thm `New.Variety.IsAcyclicOver.isCohomEquiv`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.bijective_const_of_isDomain`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.mono_of_app_injective`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 48 `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` で新しく加わる 77 宣言</summary>

- thm `New.Variety.exists_map_dvd_of_mem_map`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomContinuous.of_isRelAffine`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.exists_ringHom_of_locallyConstant`（Lib.Cohomology.Etale.PadicTestAlgebras）
- def `New.Variety.IsLineChartCase`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.eventually_mem_span_closure`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_common_lift_of_isIdempotentElem`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_eq_basicOpen_of_isClopen_of_preimage_eq`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_eq_locConstSpec_map_sub_map`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_isNoetherian_pow_le_fg`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_locallyConstant_eq_sub_of_pow_eq_mul`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_pow_eq_mul_of_local`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.Icc_subset_Icc_union_Icc_union_Icc`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.eventually_zpow_mul_mem_range`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_finset_subset_span_of_isIntegral`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_locallyConstant_sub_pow_mem_of_pow_eq_one`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_pow_eq_mul_of_away`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_pow_le_of_mul_le`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_pow_smul_mem_range_of_pow_succ_smul_mem_range`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.isPrimitiveRoot_map_of_isRoot_cyclotomic`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.Lib.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.mem_span_range_zpowers_of_mem_adjoin`（Lib.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.ResiduePlace.baseRingMap_mem_placeGraph`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_eq_projHom_comp_of_le_finiteValueSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isProperOver_placeSpace`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isRelAffine_killingPlaces`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_fractionGraph_projHom`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.IsProperOver.isCohomContinuous`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsProperOver.isRelAffine_pointMap`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsAbsIntegrallyClosed.isLocalization_away`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsAbsIntegrallyClosed.isLocalization_away_integralClosureAdjoin`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsMayerVietorisExact.eq_zero`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.eq_zero_of_map_eq_zero`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.exists_map_eq_and_map_eq`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.inf_eq`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.isAbsIntegrallyClosed`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.isSplitting_of_integralClosureAdjoin`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.isUnit_natCast_of_isUnit`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.map_extendedIdeal`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.range_le`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.exists_locallyConstant_of_fibers`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.instAlgebraSubtypeMemSubring_lib`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.instIsScalarTowerSubtypeMemSubring_lib`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.integralClosureAdjoin`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.integralClosureAdjoin_le_iff`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.isAbsIntegrallyClosed_integralClosureAdjoin`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.isIntegral_adjoin_pair_of_le_sup`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.le_integralClosureAdjoin`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.mem_integralClosureAdjoin`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.mem_range_algebraMap_prod_of_inf_eq`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Subring.exists_notMem_and_inv_notMem_of_not_isUnit`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Subring.isUnit_of_inv_mem`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.ResiduePlace.baseRingMap_valueMap_mk`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.ResiduePlace.extendedIdeal_le_ker_residueValue_comp`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.ResiduePlace.residueValue`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.ResiduePlace.valueMap`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.residueValue_apply`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_matchingRootIndex`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_orderedMonicFactors`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_sub_mul_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsAbsIntegrallyClosed.firstMatchingRoot`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.firstMatchingRoot_spec`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`（Lib.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsAbsIntegrallyClosed.powerRootPolynomial`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.powerRootPolynomial_spec`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.instIsAlgClosedResidueField_lib`（Lib.General.Algebra.AbsIntegrallyClosedLocalInstances）
- inductive `New.ThePrime`（Lib.General.Algebra.AdicCompletion）
- thm `New.ThePrime.toFact`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel`（Lib.General.Algebra.MultivariatePolynomials）
- thm `New.Variety.IsProperOver.valuative_cover`（Lib.General.Geometry.ProperFunctors）

</details>

<details><summary>段 49 `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` で新しく加わる 16 宣言</summary>

- thm `New.Variety.TestCohomology.mayer_vietoris_injective`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.TestCohomology.mayer_vietoris_injective_of_sub_surjective`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.Lib.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.map_biprod_lift_neg_biprodAddEquiv_symm`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- inductive `New.Variety.IsMayerVietorisExact`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsMayerVietorisExact.exists_eq_sub`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsMayerVietorisExact.exists_glue`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.eq_sup`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.left_le`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.lt_left`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.lt_right`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.right_le`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.absIntegrallyClosedSubrings.extendedIdeal`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.absIntegrallyClosedSubrings.quotientFunctor`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.absIntegrallyClosedSubrings.toRingHom`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.placesFiniteOn_eq_inf_of_isSplitting`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 50 `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` で新しく加わる 51 宣言</summary>

- inductive `New.Variety.ResiduePlace`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.PlaceField`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- inductive `New.Variety.ResiduePlace.ValuativeLift`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.absolutely_flat`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.isAlgClosed_residueField`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.isProperOver`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.map_point_eq`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.ValuativeLift.point`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.base_mem`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.denominator`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_algebraMap_residueField_comp_eq`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.finiteValueSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.finiteValueSubring_mem_or_inv_mem`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.fractionGraph`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isCoprime_denominator_numerator`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isRelAffine_placesFiniteOn`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.killingPlaces`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_finiteValueSubring_iff`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_fractionGraph`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ne_zero_of_notMem_valuationSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.numerator`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placeGraph`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.placeGraph_map`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.placeGraph_unique`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placeSpace`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placeSpaceMap`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placesFiniteOn`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.prime`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.prodValuationRing`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.projHom`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.projHom_mem_killingPlaces`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.toFieldProd`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.valuationSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `_private.Lib.Cohomology.ProperBaseChange.PlaceSpace.0.New.Variety.ResiduePlace.exists_valuationSubring_eq_finiteValueSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.absIntegrallyClosedSubrings`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- inductive `New.Variety.absIntegrallyClosedSubrings.IsSplitting`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.le_or_le`（Lib.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.isUnit_or_isUnit_of_add_one`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.toIsAbsIntegrallyClosed`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.toIsDomain`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.toIsLocalRing`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.instIsAbsIntegrallyClosedOfIsAlgClosed`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.instIsAbsIntegrallyClosedLocal`（Lib.General.Algebra.AbsIntegrallyClosedLocalInstances）
- thm `New.Variety.instIsAbsIntegrallyClosedLocalSubtypeMemValuationSubring`（Lib.General.Algebra.AbsIntegrallyClosedLocalInstances）
- thm `New.Variety.isTest_of_preValuationRing`（Lib.General.Algebra.PreValuationTestRings）
- inductive `New.Variety.IsProperOver`（Lib.General.Geometry.ProperFunctors）
- thm `New.Variety.IsProperOver.diagonal_closed`（Lib.General.Geometry.ProperFunctors）
- thm `New.Variety.IsProperOver.ext_of_jointly_injective`（Lib.General.Geometry.ProperFunctors）
- thm `New.Variety.IsProperOver.injective_map_valuationSubring`（Lib.General.Geometry.ProperFunctors）

</details>

<details><summary>段 51 `New.Variety.IsCohomDense.of_affine_cover` で新しく加わる 4 宣言</summary>

- def `New.Variety.HasZariskiDescent`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.hasZariskiDescent`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.inf`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.IsZariskiLocallyTop`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 52 `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` で新しく加わる 51 宣言</summary>

- def `New.Variety.HasCohomDenseImage`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.exists_quotient`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.exists_valuationSubring_atPrime`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.localization`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.pi`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.exists_associated_localization`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.locallyConstant_mem_of_indicator`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.unitPoints`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.zeroPoints`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.bijectiveUpTo_congr`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_congr`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_cech`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.pointMap_id_bijective_of_fullyFaithful`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.HasPartitions.isCohomDense_partition`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.bijective_map_prod_map_of_idempotent`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.elemKillingMaps`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.pointMap_bijective_of_existsUnique`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.preimage_pointMap_elemKillingMaps_sup`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.ContinuousUpTo.of_cech`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.Envelope.IsSolution`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.Envelope.IsSolutionClosed`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.IsSolutionClosed.isTest`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.IsSolutionClosed.map_dvd_iff`（Lib.Cohomology.Etale.FilteredLimits）
- inductive `New.Variety.Envelope.SolutionName`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.Envelope.SolutionName.brecOn.go`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.exists_isSolutionClosed`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.exists_natTrans_isTest_and_factors`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsAcyclicOver`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsAcyclicOver.of_bijective`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsCohomContinuous.of_hasCohomDenseImage`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsRelAffine.comp`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsTest.filtered_colimit`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.continuousUpTo_locConstCoeff`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.instIsRightAdjointOverPointFunctorPullbackOver`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isCorepresentable_cech`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isFilteredColimit_locConstSpec`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isRelAffine_zeroPoints`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isRelAffine_ι_of_forall_map_mem_iff`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.locConstClass`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.map_locConstClass`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.pullbackOver`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.unitPoints_le_range_reprMap`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isZeroLocusFamily_zeroPoints`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_eval₂_eq_zero`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.isAlgClosed`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.of_isLocalization`（Lib.General.Algebra.AbsIntegrallyClosed）
- inductive `New.Variety.IsAbsIntegrallyClosedLocal`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.exists_dvd_idempotent_of_notMem`（Lib.General.Algebra.AbsIntegrallyClosedLocalInstances）
- def `New.Variety.baseRingMap`（Lib.General.Algebra.RepresentablePointFunctors）
- thm `New.Variety.baseRingMap_map`（Lib.General.Algebra.RepresentablePointFunctors）
- def `New.Variety.reprMap`（Lib.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 53 `New.Variety.IsTestCohomEquiv.of_connected` で新しく加わる 19 宣言</summary>

- def `New.Variety.IsTestCohomEquiv`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.ContinuousUpTo`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsCohomContinuous`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsFilteredColimit`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsRelAffine.baseChange`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.TestCohomology.antitoneFamily`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.TestCohomology.map_comp`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.cohomologyFunctor`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isFilteredColimit_iff_bijective`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.onTests`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsRelAffine.preimage`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.isRelAffine`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_bot`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.forall_gt_of_chain_counterexample`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.injective_of_isFilteredColimit_of_map_eq_zero`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.surjective_of_isFilteredColimit_of_exists_lift`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.Lib.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_map_fromPreimage_or_exists_isIdempotentElem`（Lib.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 54 `_private.Lib.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` で新しく加わる 13 宣言</summary>

- thm `New.Variety.IsCohomDense.mono`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.of_preimage_le`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.of_top_le`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.preimage`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.trans`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.IsRelAffine`（Lib.Cohomology.Etale.FilteredLimits）
- inductive `New.Variety.IsZeroLocusFamily`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.antitone`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.antitone_preimage`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_sSup_iff`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_sup_iff`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.subsingleton_of_mem_span_of_mem_span_one_sub`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.subsingleton_of_mem_top`（Lib.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 55 `New.Variety.TestCohomology.mayer_vietoris_bijective` で新しく加わる 35 宣言</summary>

- def `New.Variety.IsCohomDense`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomEquiv.comp_iff`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsComparableRing.id`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.isComparableRing_of_associated`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.quotient`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.TestCohomology.map`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.TestRing`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.liftCoeff`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.locConstCoeff`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.locConstSpec`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.mapOnTests`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.testIncl`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.IsBijective.eqv`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomDense.isCohomEquiv`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsTest.isRadical_span_idempotent`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.hasPartitions_locConstCoeff`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.isCohomEquiv_iff_range`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.mayer_vietoris_shortExact`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.H.add`（Lib.Cohomology.Etale.FunctorTensor）
- def `New.Variety.addCommGroupH`（Lib.Cohomology.Etale.FunctorTensor）
- thm `New.Variety.LongExactSeq.f_injective_of_g_surjective`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.isCohomEquiv_quotient_of_acyclic`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.TestCohomology.isCohomEquiv_sup_of_isCohomDense`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.Lib.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.TestCohomology.prod_map_homOfLe_eq_comp`（Lib.Cohomology.ProperBaseChange.ProperFunctors）
- inductive `New.Variety.IsAbsIntegrallyClosed`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root_of_coeffs_subset_range`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.of_surjective`（Lib.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsComparableRing`（Lib.General.Algebra.AbsIntegrallyClosed）
- def `CategoryTheory.Subfunctor.whisker`（Lib.General.Algebra.FunctorConstructions）
- inductive `New.Variety.IsTest`（Lib.General.Algebra.PreValuationTestRings）
- thm `New.Variety.IsTest.isComparableRing`（Lib.General.Algebra.PreValuationTestRings）
- thm `New.Variety.IsTest.isReduced`（Lib.General.Algebra.PreValuationTestRings）
- thm `New.Variety.IsTest.toIsAbsIntegrallyClosed`（Lib.General.Algebra.PreValuationTestRings）
- def `New.Variety.PointFunctor`（Lib.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 56 `New.Variety.HasPartitions.eq_zero_of_zero_ring` で新しく加わる 3 宣言</summary>

- inductive `New.Variety.HasPartitions`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.bijective_prod`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.IsQuotientByElem`（Lib.Cohomology.Etale.Basic）

</details>

<details><summary>段 57 `New.Variety.H.push_bijective_of_points` で新しく加わる 1 宣言</summary>

- thm `New.Variety.Comparison.pull_id_eq_push`（Lib.Cohomology.Etale.Basic）

</details>

<details><summary>段 59 `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` で新しく加わる 13 宣言</summary>

- def `New.Variety.homReprEquiv`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instProjectiveFunctorAbObjTypeFreeAbReprBy`（Lib.Cohomology.Etale.Basic）
- thm `_private.Lib.Cohomology.Etale.Basic.0.New.Variety.homReprEquiv_comp`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.HasUniversalPoints`（Lib.Cohomology.Etale.BijectiveComparisons）
- inductive `New.Variety.Comparison.IsUnivPoint`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsUnivPoint.apply_eq_map`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsUnivPoint.coeff_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsUnivPoint.existsUnique_hom`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.Comparison.homOfValue`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.homOfValue_app`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_of_repr`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_reprBy_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.projective_and_eval_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）

</details>

<details><summary>段 60 `New.Variety.Comparison.isBijective_of_fibres` で新しく加わる 37 宣言</summary>

- def `New.Variety.Comparison.id`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.id_pull`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.pull_trans`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.trans`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.H.dimension_shift_induction`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.H.mapExactFunctor_restrictAlong_id`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.H.map_comp`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.H.map_id`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomEquiv.of_isIso`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.fibreProd`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.fibreProd.fst`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.fibreProd.snd`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.mapExactFunctor_mapExactFunctor`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.IsBijective.precomp_of_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsBijective.trans`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsBijective.trans_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomEquiv.bij`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomEquiv.of_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsPointwiseSurjective.isCover`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isCohomEquiv_iff_isBijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_fibreProd`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.bijective_iff_of_comm_sq`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.Comparison.pull_hom_covariant`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.H.sigma_bijective`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.bijective_succ_family`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.covariant`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.instIsGrothendieckAbelianAbFunctor`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.sigma.desc`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.sigma.ι`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.IsPointwiseSurjective`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.freeAb.homEquiv`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.sigma`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.pointMap`（Lib.General.Algebra.RepresentablePointFunctors）
- thm `New.Variety.pointMap_comp`（Lib.General.Algebra.RepresentablePointFunctors）
- def `New.Variety.reprBy`（Lib.General.Algebra.RepresentablePointFunctors）
- def `New.Variety.reprFunctor`（Lib.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 61 `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` で新しく加わる 34 宣言</summary>

- thm `New.Variety.Comparison.map_pull_eq_pull_map`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.IsCohomEquiv`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.abCoker`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.abCoker.desc`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.abCoker.π`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.cech`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.cech.proj`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.cechFunctor`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.exact_of_app`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.freeAb.hom_ext`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instEpiFunctorAbπ`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.shortExact_of_app`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.sum_app_apply`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.toArrowFunctor`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.IsBijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Devissage.toStepwiseFourLemma`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.IsCover`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.cech_descent_step`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.instIsIsoFunctorTypeProjOfNatNatFinHAdd`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.boundary`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.boundaryFromCoker`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.boundaryFromCoker_comp_π`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.boundary_comp_boundary`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.noWitness`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.proj_boundary_of_eq_zero`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.reindexWitness`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.shortExact_boundaryFromCoker`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.shortExact_boundaryFromCoker_π`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.BijectiveUpTo.congr`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.StepwiseFourLemma.bijectiveUpTo_quotient`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.freeAbMap`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.isoOfAppBijective`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.freeAb`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 62 `New.Variety.Comparison.devissage` で新しく加わる 22 宣言</summary>

- def `New.Variety.Comparison.pull`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.H`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.H.map`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.H.push`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.HasAbFunctorExt`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instHasAbFunctorExt`（Lib.Cohomology.Etale.Basic）
- inductive `New.Variety.Devissage`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.H.subsingleton_of_id_eq_zero`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.pull_hom_contravariant`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.contravariant`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.exact_of_shortComplex_exact`（Lib.Cohomology.Etale.LongExactSequences）
- inductive `New.Variety.StepwiseFourLemma`（Lib.Cohomology.Etale.LongExactSequences）
- inductive `New.Variety.Comparison`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.Comparison.coeffHom`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.Comparison.functor`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.IsClosedClass`（Lib.General.Algebra.AbelianFunctorOperations）
- inductive `New.Variety.IsExactFunctor`（Lib.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsExactFunctor.toAdditive`（Lib.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsExactFunctor.toPreservesFiniteColimits`（Lib.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsExactFunctor.toPreservesFiniteLimits`（Lib.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.AbFunctor`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.restrictAlong`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 63 `New.Variety.LongExactSeq.Hom.five_lemma` で新しく加わる 2 宣言</summary>

- thm `New.Variety.allBijective_iff_forall_bijectiveUpTo`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.AllBijective`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 64 `New.Variety.LongExactSeq.Hom.four_lemma` で新しく加わる 9 宣言</summary>

- def `New.Variety.BijectiveUpTo`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.BijectiveUpTo.injective`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.BijectiveUpTo.surjective`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.eq_zero_of_delta_eq_zero`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.exists_preimage`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.exists_preimage_mod_f`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.rotateMap_injective`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.rotateMap_surjective`（Lib.Cohomology.Etale.LongExactSequences）
- def `_private.Lib.Cohomology.Etale.LongExactSequences.0.New.Variety.LongExactSeq.rotate.match_1.splitter`（Lib.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 65 `New.Variety.LongExactSeq.Hom.rotate` で新しく加わる 4 宣言</summary>

- inductive `New.Variety.LongExactSeq.Hom`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_delta`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_f`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_g`（Lib.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 67 `New.Variety.LongExactSeq.rotate` で新しく加わる 4 宣言</summary>

- thm `New.Variety.LongExactSeq.exact_delta_f`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.exact_f_g`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.f`（Lib.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.injective_f`（Lib.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 68 `New.Variety.LongExactSeq.exact_g_delta` で新しく加わる 2 宣言</summary>

- def `New.Variety.LongExactSeq.A`（Lib.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.δ`（Lib.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 69 `New.Variety.LongExactSeq.g` で新しく加わる 1 宣言</summary>

- def `New.Variety.LongExactSeq.C`（Lib.Cohomology.Etale.LongExactSequences）

</details>

