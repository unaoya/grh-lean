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
| `New.Data.r_add_one` | New.Setting.Sizes.Magnitudes | 79 | 0 | 79 | 78 | 1263 | 1263 |
| `New.Data.k_pos` | New.Setting.Sizes.Magnitudes | 71 | 0 | 71 | 71 | 1238 | 1238 |
| `New.Data.k_even` | New.Setting.Sizes.Magnitudes | 60 | 0 | 60 | 60 | 1030 | 1030 |
| `New.Data.hundred_mul_m_le_k` | New.Setting.Sizes.Magnitudes | 52 | 0 | 52 | 52 | 1022 | 1022 |
| `New.Data.card_rowIndex` | New.YoungDiagram.Indices.RowIndices | 47 | 1 | 46 | 44 | 1083 | 1083 |
| `New.Data.n_apply_zero` | New.Setting.Data | 46 | 0 | 46 | 46 | 1163 | 1163 |
| `New.Data.k_add_t_add_one_le_halfGap` | New.Setting.Sizes.Magnitudes | 44 | 0 | 44 | 44 | 630 | 630 |
| `New.Data.r_odd` | New.Setting.Sizes.Magnitudes | 39 | 0 | 39 | 36 | 1200 | 1200 |
| `New.Data.liftWeight_eq` | New.Setting.Sizes.Magnitudes | 35 | 0 | 35 | 34 | 910 | 910 |
| `New.Data.HasLogBound.pos` | New.Setting.Sizes.Magnitudes | 34 | 0 | 34 | 31 | 828 | 828 |
| `New.Data.card_X` | New.YoungDiagram.Indices.LiftRanks | 29 | 0 | 29 | 29 | 240 | 240 |
| `New.Data.CriticalPair.IsMainPair.hasLiftRank` | New.NumberTheory.Twists.CriticalPairs | 28 | 15 | 13 | 28 | 48 | 48 |
| `New.Data.N_prime` | New.Setting.Data | 28 | 1 | 27 | 28 | 979 | 973 |
| `New.Data.t_odd` | New.Setting.Sizes.Magnitudes | 26 | 0 | 26 | 26 | 754 | 754 |
| `New.Data.k_le_r` | New.Setting.Sizes.Magnitudes | 23 | 0 | 23 | 22 | 715 | 715 |
| `New.Data.toAutChar_one_and_toTwist_one_and_Q_one` | New.NumberTheory.Twists.TrivialTwist | 23 | 0 | 23 | 23 | 100 | 100 |
| `New.Data.targetParameter_eq` | New.YoungDiagram.Indices.TargetParameter | 21 | 0 | 21 | 20 | 529 | 529 |
| `New.Data.CriticalPair.hasWeight` | New.NumberTheory.Twists.CriticalPairs | 20 | 1 | 19 | 18 | 205 | 205 |
| `New.Data.r_add_six_le_t` | New.Setting.Sizes.Magnitudes | 20 | 0 | 20 | 20 | 570 | 570 |
| `New.Data.finite_isChosen` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 20 | 8 | 12 | 19 | 1319 | 1319 |

### Lib の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.map_star_complex` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 108 | 0 | 108 | 108 | 7411 | 1915 |
| `New.besselFrame_castSucc` | Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem | 100 | 0 | 100 | 96 | 2064 | 78 |
| `New.reindex_equiv` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 97 | 0 | 97 | 97 | 3384 | 1194 |
| `New.mem_Ô` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 92 | 0 | 92 | 81 | 10013 | 2122 |
| `New.mem_intGL` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 91 | 1 | 90 | 87 | 5257 | 1418 |
| `New.besselFrame_top` | Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem | 86 | 0 | 86 | 83 | 2088 | 78 |
| `New.rep_apply_apply` | Foundations.Analysis.General.Analysis.HolomorphicIntegrals | 75 | 0 | 75 | 75 | 1631 | 714 |
| `PoincareMap.BesselSeriesData.N_prime` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 73 | 0 | 73 | 68 | 753 | 25 |
| `New.Gf.mem_supportedOn` | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums | 73 | 0 | 73 | 65 | 2753 | 1194 |
| `New.Exchange.SplitTameChar.readsAt` | AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters | 72 | 36 | 36 | 72 | 209 | 69 |
| `New.star_mem_Ô` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 72 | 0 | 72 | 71 | 5797 | 1573 |
| `New.star_algebraMap_finAdele` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 71 | 6 | 65 | 69 | 6670 | 1515 |
| `PoincareMap.BesselSeriesData.one_le_b` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 69 | 0 | 69 | 69 | 232 | 16 |
| `New.mem_levelSpace` | NumberTheory.NumberFields.Adelic.Hecke.Basic | 69 | 0 | 69 | 67 | 1065 | 488 |
| `New.pairChar_apply` | AutomorphicTheory.Weil.DualPair.WeilAction | 65 | 0 | 65 | 58 | 1135 | 624 |
| `New.FinPlace.isPlaceOver_placeOver` | NumberTheory.NumberFields.ClassField.Places.ValuationSubrings | 65 | 9 | 56 | 65 | 2028 | 1129 |
| `New.G.adeleMatrix_one` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 64 | 0 | 64 | 64 | 1588 | 663 |
| `New.v_uniformizer` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 63 | 0 | 63 | 63 | 4469 | 1411 |
| `New.IsIntMatrix.mul` | Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices | 61 | 0 | 61 | 58 | 1147 | 421 |
| `New.Space.Splitting.coord_mul_frame` | Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting | 61 | 0 | 61 | 48 | 1480 | 623 |
| `New.Variety.freeAb.hom_ext` | GaloisRepresentations.Existence.Cohomology.Etale.Basic | 58 | 0 | 58 | 57 | 426 | 21 |
| `New.card_ResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 57 | 0 | 57 | 56 | 10197 | 2152 |
| `New.FinPlace.q_bounds` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 57 | 0 | 57 | 57 | 10279 | 2158 |
| `New.mem_star_place` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 55 | 0 | 55 | 55 | 2895 | 1364 |
| `New.mem_U` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 53 | 0 | 53 | 46 | 7396 | 1531 |

### instance（New・Main と Lib）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType.toNumberField` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 7621 | 6692 | 929 | 7620 | 10445 | 3288 |
| `New.CMType.toIsCMField` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 6130 | 5124 | 1006 | 6130 | 10121 | 3255 |
| `New.instGroupGf` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 3178 | 2330 | 848 | 3127 | 6684 | 1567 |
| `New.ThePrime.toFact` | NumberTheory.NumberFields.General.Algebra.AdicCompletion | 2830 | 2621 | 209 | 2828 | 3291 | 116 |
| `New.Shape.fintypeIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2674 | 2515 | 159 | 2666 | 3099 | 87 |
| `New.instStarRing𝔸f` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 2644 | 1314 | 1330 | 2632 | 9431 | 2097 |
| `New.Shape.decEqIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2622 | 2445 | 177 | 2616 | 3081 | 80 |
| `New.Parameters.instFieldE` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 2387 | 1960 | 427 | 2377 | 3320 | 2892 |
| `New.isIntegral_rat` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 1666 | 1182 | 484 | 1663 | 11584 | 3275 |
| `New.instFieldΩ` | NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs | 1563 | 1499 | 64 | 1558 | 5229 | 2902 |
| `New.Parameters.instCMTypeE` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces | 1544 | 1171 | 373 | 1540 | 3183 | 2877 |
| `New.instFieldResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1537 | 988 | 549 | 1529 | 10432 | 2190 |
| `New.WeilData.toWeilArithmeticData` | AutomorphicTheory.Weil.WeilData | 1520 | 1125 | 395 | 1519 | 3448 | 1232 |
| `New.Data.instNumberFieldE` | New.Setting.Data | 1459 | 988 | 471 | 1455 | 2195 | 2182 |
| `New.CMType.toPlaceEmbedding` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 1334 | 582 | 752 | 1334 | 8695 | 2236 |
| `New.instDecidableEqInfinitePlace_numberTheory` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 1246 | 635 | 611 | 1246 | 6518 | 3035 |
| `New.EmbeddedNumberField.toAlgebra` | NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion | 1198 | 1121 | 77 | 1172 | 2901 | 1135 |
| `New.instContinuousAddComplex_foundations` | Foundations.LinearAlgebra.General.Topology | 1167 | 278 | 889 | 1167 | 8139 | 3045 |
| `New.Period.instCommRingOFlat` | GaloisRepresentations.PadicHodge.PeriodRings.Ainf | 1163 | 920 | 243 | 1075 | 1915 | 50 |
| `New.instNormedAddCommGroup𝒮` | AutomorphicTheory.Weil.Construction.AdelicRepresentation | 1149 | 861 | 288 | 1108 | 2083 | 748 |
| `New.instNormedSpaceComplex𝒮` | AutomorphicTheory.Weil.Construction.AdelicRepresentation | 1138 | 851 | 287 | 1099 | 2081 | 748 |
| `New.instMeasurableSpaceMatrix_foundations` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 1116 | 720 | 396 | 1114 | 5178 | 992 |
| `New.Data.instIsCMFieldE` | New.Setting.Data | 1029 | 737 | 292 | 1029 | 1897 | 1887 |
| `New.EmbeddedNumberField.toNumberField` | NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion | 952 | 779 | 173 | 918 | 2832 | 1137 |
| `New.instInvolutiveStarFinPlace` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 886 | 363 | 523 | 884 | 8069 | 2086 |

### New・Main の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Data` | New.Setting.Data | 2810 | 2809 | 1 | 2735 | 2829 | 2815 |
| `New.Data.towerExp` | New.Setting.Data | 2029 | 1607 | 422 | 2004 | 2590 | 2576 |
| `New.Data.E` | New.Setting.Data | 1910 | 1533 | 377 | 1903 | 2403 | 2389 |
| `New.Data.m` | New.Setting.Data | 931 | 602 | 329 | 926 | 2174 | 2174 |
| `New.Data.Φ` | New.Setting.Data | 890 | 680 | 210 | 886 | 1841 | 1832 |
| `New.Data.t` | New.Setting.Data | 837 | 520 | 317 | 833 | 2047 | 2047 |
| `New.Data.RowIndex` | New.YoungDiagram.Indices.RowIndices | 772 | 650 | 122 | 760 | 1303 | 1303 |
| `New.Data.n` | New.Setting.Data | 596 | 377 | 219 | 594 | 1670 | 1670 |
| `New.Data.TameChar` | New.NumberTheory.Twists.TameCharacters | 449 | 400 | 49 | 432 | 1160 | 1160 |
| `New.Data.InitIndex` | New.Setting.Sizes.LiftIndices | 442 | 319 | 123 | 441 | 1505 | 1505 |
| `New.Data.MFoldTwist` | New.NumberTheory.Twists.TameCharacters | 409 | 375 | 34 | 403 | 478 | 478 |
| `New.Data.r` | New.Setting.Data | 369 | 140 | 229 | 363 | 2195 | 2195 |
| `New.Data.LiftIndex` | New.Setting.Sizes.LiftIndices | 369 | 350 | 19 | 369 | 827 | 827 |
| `New.Data.X` | New.Setting.Sizes.LiftIndices | 366 | 291 | 75 | 366 | 1504 | 1504 |
| `New.Data.k` | New.Setting.Data | 340 | 129 | 211 | 336 | 1882 | 1882 |
| `New.Data.N` | New.Setting.Data | 321 | 216 | 105 | 317 | 1537 | 1531 |
| `New.Data.Twist.toTameChar` | New.NumberTheory.Twists.TameCharacters | 312 | 186 | 126 | 305 | 785 | 785 |
| `New.Data.Y` | New.YoungDiagram.Indices.RowIndices | 309 | 259 | 50 | 308 | 858 | 858 |
| `New.Data.GridIndex` | New.YoungDiagram.Grids.GridNodes | 296 | 229 | 67 | 269 | 1003 | 1003 |
| `New.Data.logB` | New.Setting.Data | 285 | 64 | 221 | 275 | 1584 | 1584 |
| `New.Data.columnCount` | New.YoungDiagram.Weights.WeightColumns | 278 | 232 | 46 | 267 | 438 | 438 |
| `New.Data.ϱ` | New.Setting.Sizes.LiftIndices | 277 | 114 | 163 | 276 | 1470 | 1470 |
| `New.Data.paramW` | New.YoungDiagram.Indices.RowIndices | 273 | 236 | 37 | 272 | 358 | 358 |
| `New.Data.logX` | New.Setting.Data | 257 | 32 | 225 | 250 | 1622 | 1622 |
| `New.Data.PrincipalForm` | New.AutomorphicForm.FormSpaces.PrincipalForms | 234 | 214 | 20 | 229 | 276 | 276 |

### Lib の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 6658 | 6615 | 43 | 6654 | 10528 | 3290 |
| `New.𝔸f` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 5505 | 4217 | 1288 | 5404 | 10482 | 2134 |
| `New.FinPlace` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 4781 | 4027 | 754 | 4770 | 11828 | 2373 |
| `New.Gf` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 3641 | 3023 | 618 | 3572 | 6684 | 1567 |
| `New.Parameters` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 3411 | 3410 | 1 | 3378 | 3429 | 2941 |
| `New.Shape` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 3240 | 3200 | 40 | 3215 | 4548 | 1323 |
| `New.ThePrime` | NumberTheory.NumberFields.General.Algebra.AdicCompletion | 3044 | 3032 | 12 | 3038 | 3339 | 116 |
| `New.Shape.ϱ` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2964 | 2692 | 272 | 2949 | 4490 | 1316 |
| `New.Shape.κ` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2872 | 2605 | 267 | 2857 | 4460 | 1319 |
| `New.Space` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 2845 | 2745 | 100 | 2833 | 6189 | 1485 |
| `New.Shape.MiddleIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2799 | 2546 | 253 | 2786 | 4429 | 1315 |
| `New.U` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 2701 | 1530 | 1171 | 2673 | 8906 | 1614 |
| `New.Shape.BesselIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2682 | 2594 | 88 | 2670 | 4396 | 1315 |
| `New.USign` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 2348 | 1754 | 594 | 2348 | 6387 | 1441 |
| `New.𝔸` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 2328 | 1530 | 798 | 2323 | 8320 | 2019 |
| `New.WeilData` | AutomorphicTheory.Weil.WeilData | 2108 | 2096 | 12 | 2104 | 3664 | 1250 |
| `New.GInf` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 2050 | 1595 | 455 | 2031 | 5872 | 1430 |
| `New.G` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 1971 | 1653 | 318 | 1954 | 5750 | 1402 |
| `New.LocField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1639 | 1110 | 529 | 1604 | 10860 | 2198 |
| `New.Ω` | NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs | 1564 | 1501 | 63 | 1558 | 5230 | 2902 |
| `New.ResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1559 | 1028 | 531 | 1549 | 10433 | 2190 |
| `PoincareMap.BesselSeriesData` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 1445 | 1442 | 3 | 1295 | 1534 | 73 |
| `New.Ô` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1407 | 764 | 643 | 1372 | 10086 | 2127 |
| `New.Shape.Form.splitGram` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 1318 | 870 | 448 | 1316 | 2987 | 80 |
| `New.𝒮` | AutomorphicTheory.Weil.Construction.AdelicRepresentation | 1229 | 998 | 231 | 1173 | 2085 | 748 |

## 2. 引用数の分布（定理）

| 直接使う宣言の数 | New・Main の定理 | Lib の定理 |
|---|---:|---:|
| 0 | 88 | 429 |
| 1 | 1397 | 7937 |
| 2〜4 | 807 | 7460 |
| 5〜19 | 200 | 3055 |
| 20〜99 | 57 | 440 |
| 100 以上 | 10 | 59 |

使われる数が 0 の定理は、主定理か、どこからも使われない定理。1 の定理は、一つの証明のための補題。

## 3. 主定理からの距離（ファイル・ディレクトリ）

宣言の辺をまとめた辺で、ファイルの根 `Main`（`src/Main.lean`。どこからも import されない唯一のファイル）から何段で届くか。

- ファイル：距離 0：1、距離 1：3、距離 2：11、距離 3：101、距離 4：258、距離 5：350、距離 6：217、距離 7：122、距離 8：99、距離 9：73、距離 10：45、距離 11：32、距離 12：38、距離 13：41、距離 14：9、距離 15：1
- ディレクトリ：距離 0：1、距離 1：3、距離 2：7、距離 3：22、距離 4：6

ディレクトリ（距離 1 と 2）：

- 距離 1：`New.OneSidedBound`、`Statements`、`New.Main`
- 距離 2：`NumberTheory.NumberFields`、`NumberTheory.ClassField`、`New.NumberTheory`、`NumberTheory.CyclotomicTower`、`New.Setting`、`New.MainInequality`、`New.Criterion`

## 4. 背骨：根から、閉包の一番大きい子をたどる

各段の「新しく加わる」は、その宣言の閉包から、一つ下の段（閉包の一番大きい子）の閉包を引いたもの。その段の証明が、主な材料のほかに新しく持ち込むもの。

| 段 | 宣言 | 閉包 | 一番大きい子 | 新しく加わる | そのモジュール |
|---:|---|---:|---|---:|---|
| 0 | `riemannHypothesis` | 28588 | `New.grh` | 1 | New.Main 1 |
| 1 | `New.grh` | 28586 | `New.eventually_primeRemainder_le_rpow` | 100 | Lib.Analytic.QuadraticTwist 35、Lib.Analytic.DirichletTheta 34、Lib.Analytic.PolyaVinogradov 9、NumberTheory.ClassField.NumberTheory.Zeros.PrimeError 7 ほか |
| 2 | `New.eventually_primeRemainder_le_rpow` | 28485 | `New.eventually_primeRemainder_natCast_le` | 3 | New.OneSidedBound 3 |
| 3 | `New.eventually_primeRemainder_natCast_le` | 28481 | `New.Data.primeRemainder_le` | 200 | New.NumberTheory.DataExistence.Existence 67、New.NumberTheory.DataExistence.PrimeWindowNorms 24、New.NumberTheory.DataExistence.DataScales 19、NumberTheory.ClassField.Analytic.PrimeNumberTheorem.LFunctionGrowth 18 ほか |
| 4 | `New.Data.primeRemainder_le` | 28280 | `New.star_inequality` | 14 | New.NumberTheory.PrimeSums.PrimeSumRemainder 9、NumberTheory.ClassField.NumberTheory.Zeros.PrimeError 4、NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces 1 |
| 5 | `New.star_inequality` | 28265 | `New.Data.integral_forms_long_of_targetIndexNorm_le` | 6612 | KeyTheorems.PoincareMap.Data.FillingDataAndTerms 149、KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic 93、KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups 93、AutomorphicTheory.ThetaLift.EdgePairs.NeighbourLattice 91 ほか |
| 6 | `New.Data.integral_forms_long_of_targetIndexNorm_le` | 21652 | `New.exists_isRegularFamily` | 3658 | New.LowerBound.GridPaths.PathData 104、New.LowerBound.ComparisonGeometry.GluedLattices 72、New.LowerBound.ComparisonGeometry.ComparisonData 66、Representations.DiscreteSeries.Positions.Stationary 60 ほか |
| 7 | `New.exists_isRegularFamily` | 17993 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 5 | NumberTheory.ProductFormula.PrimePadicIso 3、New.LowerBound.RegularFamily.Statement 2 |
| 8 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 17987 | `New.Selmer.denominatorLe_range_goodLift` | 3414 | KeyTheorems.GoodTwists.Selmer.SelmerData 76、AutomorphicTheory.ThetaFunction.CM.Sigma.ThetaSections 66、NumberTheory.NumberFields.General.NumberTheory.GaussValuation 57、AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaDictionary 57 ほか |
| 9 | `New.Selmer.denominatorLe_range_goodLift` | 14572 | `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` | 1149 | AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LineStabiliser 82、AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CoprimeFactors 57、Representations.DiscreteSeries.Character.WeylCharacterFormula 46、AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.FibreIntegral 46 ほか |
| 10 | `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` | 13422 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 34 | Foundations.PowerSeries.General.Algebra.SeriesBounds 7、KeyTheorems.GoodTwists.Denominators.DenominatorBound 5、Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel 4、KeyTheorems.GoodTwists.Denominators.DiagonalOperators 4 ほか |
| 11 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 13387 | `GoodTwists.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` | 2057 | GaloisRepresentations.PadicHodge.Kisin.Modules 93、GaloisRepresentations.PadicHodge.Kisin.FrameTheorem 81、Representations.FiniteGL.Green.HallAlgebra 74、New.Setting.Sizes.Magnitudes 71 ほか |
| 12 | `GoodTwists.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` | 11329 | `GoodTwists.Selmer.exists_taylorWilesPlaces_hasRootChain` | 921 | KeyTheorems.GoodTwists.AuxiliaryHecke.OnePrime 69、KeyTheorems.GoodTwists.AuxiliaryHecke.TiedTraces 48、KeyTheorems.GoodTwists.Ribet.TiedRows 47、NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths 44 ほか |
| 13 | `GoodTwists.Selmer.exists_taylorWilesPlaces_hasRootChain` | 10407 | `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 435 | GaloisRepresentations.Selmer.ClassField.GreenbergWiles.Relations 50、KeyTheorems.GoodTwists.PrimeTriangles.TrianglePrimes 42、KeyTheorems.GoodTwists.PrimeTriangles.MaximalRealGalois 41、GaloisRepresentations.Selmer.ClassField.GreenbergWiles.SelmerLevels 41 ほか |
| 14 | `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 9971 | `GoodTwists.Selmer.eventually_exists_hasRootChain` | 27 | GaloisRepresentations.Selmer.GaloisRep.TaylorWiles 12、KeyTheorems.GoodTwists.Denominators.HeckeStrings 5、NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters 3、KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces 2 ほか |
| 15 | `GoodTwists.Selmer.eventually_exists_hasRootChain` | 9943 | `GoodTwists.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 13 | KeyTheorems.GoodTwists.Denominators.HeckeStrings 8、GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 3、GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules 1、KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses 1 |
| 16 | `GoodTwists.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 9929 | `GoodTwists.Selmer.isRoot_hecke_chain` | 0 |  |
| 17 | `GoodTwists.Selmer.isRoot_hecke_chain` | 9928 | `New.Patching.Isotypic.attached_galRep` | 84 | AutomorphicTheory.AutomorphicForm.LocalGL.Iwahori.HeckeDegrees 26、AutomorphicTheory.AutomorphicForm.LocalGL.SphericalChainLemma 18、AutomorphicTheory.ThetaLift.DescentPair.Basic 9、GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.LocalFormTypes 7 ほか |
| 18 | `New.Patching.Isotypic.attached_galRep` | 9843 | `New.Patching.Isotypic.exists_attached` | 2 | GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 2 |
| 19 | `New.Patching.Isotypic.exists_attached` | 9840 | `New.GaloisRep.sphericalCompat_std` | 9 | GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 9 |
| 20 | `New.GaloisRep.sphericalCompat_std` | 9830 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 38 | NumberTheory.ClassField.HeckeCharacter.Basic 28、GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 8、GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations 1、GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations 1 |
| 21 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 9791 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 2537 | Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting 119、AutomorphicTheory.Weil.Construction.FiniteMultiplier 91、AutomorphicTheory.Weil.HeisenbergRepresentation.HeisenbergModel 87、AutomorphicTheory.Weil.Construction.AdelicRepresentation 86 ほか |
| 22 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 7253 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 3 | NumberTheory.ClassField.Local.ArtinMap 2、GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeAvatarCompatibility 1 |
| 23 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 7249 | `New.GaloisRep.sphericalCompat_of_odd` | 50 | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels 16、GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations 10、NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters 4、AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms 3 ほか |
| 24 | `New.GaloisRep.sphericalCompat_of_odd` | 7198 | `New.GaloisRep.sphericalCompat_of_split` | 419 | GaloisRepresentations.Selmer.GaloisRep.BaseChange.CongruenceLevelMatching 46、GaloisRepresentations.Selmer.GaloisRep.BaseChange.PrimeDegreeTransfer 46、GaloisRepresentations.Selmer.GaloisRep.BaseChange.CommutingHeckeFamilies 41、GaloisRepresentations.Selmer.GaloisRep.BaseChange.TwistedTraceIdentity 41 ほか |
| 25 | `New.GaloisRep.sphericalCompat_of_split` | 6778 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 375 | NumberTheory.NumberFields.General.Groups.TameHilbert90 51、Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases 40、AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms 21、GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase 20 ほか |
| 26 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 6402 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 20 | GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase 12、AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms 3、GaloisRepresentations.Selmer.GaloisRep.Main.WeightCongruence 2、NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic 1 ほか |
| 27 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 6381 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 288 | GaloisRepresentations.PadicHodge.Kisin.PeriodMatrixBasis 46、GaloisRepresentations.Selmer.GaloisRep.Main.TraceLimit 33、GaloisRepresentations.Selmer.PadicHodge.Limit.CrystallineLimit 24、GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations 23 ほか |
| 28 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 6092 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 1168 | GaloisRepresentations.Existence.Shimura.TraceFormula.MarkedDefiniteSums 61、NumberTheory.ClassField.GaloisCohomology.ContinuousCocycles 53、NumberTheory.NumberFields.Adelic.Hecke.ClassSums 42、GaloisRepresentations.PadicHodge.Characters 39 ほか |
| 29 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 4923 | `New.Variety.Model.exists_galois_rep` | 1445 | GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori 106、AutomorphicTheory.ThetaFunction.Shimura.ComplexTheta.AppellHumbertData 65、GaloisRepresentations.Existence.Shimura.ThetaFamilies.ThetaFamilyRigidity 54、GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily 52 ほか |
| 30 | `New.Variety.Model.exists_galois_rep` | 3477 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 511 | GaloisRepresentations.PadicHodge.KummerCharts.Charts 75、GaloisRepresentations.Existence.PadicComparison.Crystalline.ComparisonMap 45、GaloisRepresentations.Existence.PadicComparison.ToricTower 39、Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm 38 ほか |
| 31 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 2965 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 342 | GaloisRepresentations.PadicHodge.PeriodRings.CrystallineRings 82、NumberTheory.NumberFields.ClassField.Places.LocalFields 34、NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs 32、GaloisRepresentations.PadicHodge.PeriodRings.DeRhamPeriods 27 ほか |
| 32 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 2622 | `New.Variety.exists_hasHodgeTateWeight` | 1093 | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic 98、GaloisRepresentations.Existence.General.Geometry.LineBundles 78、GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbol 53、GaloisRepresentations.Existence.General.Geometry.ProjectiveSpace 46 ほか |
| 33 | `New.Variety.exists_hasHodgeTateWeight` | 1528 | `New.Variety.exists_period_map` | 181 | GaloisRepresentations.Existence.PadicComparison.HodgeTate.Map 41、GaloisRepresentations.Existence.PadicComparison.Primitive.GenericFibre 30、GaloisRepresentations.Existence.General.Geometry.EtaleCharts 25、GaloisRepresentations.Existence.Cohomology.Hodge.Site 18 ほか |
| 34 | `New.Variety.exists_period_map` | 1346 | `New.Variety.finite_padic_cohomology` | 74 | GaloisRepresentations.Existence.PadicComparison.Primitive.Periods 15、GaloisRepresentations.Existence.PadicComparison.Completion 15、GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients 11、NumberTheory.NumberFields.General.Algebra.AdicCompletion 8 ほか |
| 35 | `New.Variety.finite_padic_cohomology` | 1271 | `New.Variety.finite_and_primitive_comparison` | 27 | GaloisRepresentations.Existence.PadicComparison.Completion 7、NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs 5、GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology 3、GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness 3 ほか |
| 36 | `New.Variety.finite_and_primitive_comparison` | 1243 | `New.Variety.hasLineFormula_locallyConstant` | 137 | GaloisRepresentations.Existence.PadicComparison.Duality.LineIntegration 42、GaloisRepresentations.Existence.PadicComparison.Duality.GoodPairs 24、GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes 9、GaloisRepresentations.Existence.General.Geometry.EtaleCharts 8 ほか |
| 37 | `New.Variety.hasLineFormula_locallyConstant` | 1105 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 341 | GaloisRepresentations.PadicHodge.PeriodRings.Ainf 60、GaloisRepresentations.Existence.PadicComparison.Descent.AlmostDescent 38、GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine 36、GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory 33 ほか |
| 38 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 763 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 161 | GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass 35、GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories 26、GaloisRepresentations.Existence.Cohomology.Hodge.CupProduct 21、GaloisRepresentations.Existence.Cohomology.Hodge.LerayHirsch 17 ほか |
| 39 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 601 | `New.Variety.isDetectedAtPoints_projLine` | 118 | GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass 27、GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories 22、GaloisRepresentations.Existence.Cohomology.Hodge.CupProduct 21、GaloisRepresentations.Existence.Cohomology.Etale.FunctorTensor 11 ほか |
| 40 | `New.Variety.isDetectedAtPoints_projLine` | 482 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 5 | GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass 4、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 1 |
| 41 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 476 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 27 | GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories 15、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 6、GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 2、GaloisRepresentations.Existence.General.Geometry.AlgebraPoints 1 ほか |
| 42 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 448 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 4 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 3、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 1 |
| 43 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 443 | `New.Variety.IsProperOver.injective_map_residue` | 3 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 3 |
| 44 | `New.Variety.IsProperOver.injective_map_residue` | 439 | `New.Variety.IsProperOver.proper_base_change` | 5 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 2、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 2、GaloisRepresentations.Existence.Cohomology.Etale.Basic 1 |
| 45 | `New.Variety.IsProperOver.proper_base_change` | 433 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 4 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 3、Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains 1 |
| 46 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 428 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 1 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 1 |
| 47 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 426 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 3 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 2、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 1 |
| 48 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 422 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 77 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting 29、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts 17、Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed 9、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 7 ほか |
| 49 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 344 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 16 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting 11、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 3、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 2 |
| 50 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 327 | `New.Variety.IsCohomDense.of_affine_cover` | 51 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace 35、Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed 6、GaloisRepresentations.Existence.General.Geometry.ProperFunctors 4、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting 3 ほか |
| 51 | `New.Variety.IsCohomDense.of_affine_cover` | 275 | `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 4 | GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 2、GaloisRepresentations.Existence.Cohomology.Etale.Basic 1、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 1 |
| 52 | `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 270 | `New.Variety.IsTestCohomEquiv.of_connected` | 51 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 24、GaloisRepresentations.Existence.Cohomology.Etale.Basic 9、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 5、GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 4 ほか |
| 53 | `New.Variety.IsTestCohomEquiv.of_connected` | 218 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 19 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 10、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 7、GaloisRepresentations.Existence.Cohomology.Etale.Basic 1、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 1 |
| 54 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 198 | `New.Variety.TestCohomology.mayer_vietoris_bijective` | 13 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 7、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 5、GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 1 |
| 55 | `New.Variety.TestCohomology.mayer_vietoris_bijective` | 184 | `New.Variety.HasPartitions.eq_zero_of_zero_ring` | 35 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 12、Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed 5、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 5、GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings 4 ほか |
| 56 | `New.Variety.HasPartitions.eq_zero_of_zero_ring` | 148 | `New.Variety.H.push_bijective_of_points` | 3 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 3 |
| 57 | `New.Variety.H.push_bijective_of_points` | 144 | `New.Variety.Comparison.HasUniversalPoints.isBijective` | 1 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 1 |
| 58 | `New.Variety.Comparison.HasUniversalPoints.isBijective` | 142 | `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 0 |  |
| 59 | `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 141 | `New.Variety.Comparison.isBijective_of_fibres` | 13 | GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 10、GaloisRepresentations.Existence.Cohomology.Etale.Basic 3 |
| 60 | `New.Variety.Comparison.isBijective_of_fibres` | 127 | `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 37 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 13、GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 9、GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 5、GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors 4 ほか |
| 61 | `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 89 | `New.Variety.Comparison.devissage` | 34 | GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 15、GaloisRepresentations.Existence.Cohomology.Etale.Basic 14、GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 2、GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations 2 ほか |
| 62 | `New.Variety.Comparison.devissage` | 54 | `New.Variety.LongExactSeq.Hom.five_lemma` | 22 | GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations 8、GaloisRepresentations.Existence.Cohomology.Etale.Basic 6、GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 4、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 2 ほか |
| 63 | `New.Variety.LongExactSeq.Hom.five_lemma` | 31 | `New.Variety.LongExactSeq.Hom.four_lemma` | 2 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 1、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 1 |
| 64 | `New.Variety.LongExactSeq.Hom.four_lemma` | 28 | `New.Variety.LongExactSeq.Hom.rotate` | 9 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 9 |
| 65 | `New.Variety.LongExactSeq.Hom.rotate` | 18 | `New.Variety.LongExactSeq.rotateMap` | 4 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 4 |
| 66 | `New.Variety.LongExactSeq.rotateMap` | 13 | `New.Variety.LongExactSeq.rotate` | 0 |  |
| 67 | `New.Variety.LongExactSeq.rotate` | 12 | `New.Variety.LongExactSeq.exact_g_delta` | 4 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 4 |
| 68 | `New.Variety.LongExactSeq.exact_g_delta` | 7 | `New.Variety.LongExactSeq.g` | 2 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 2 |
| 69 | `New.Variety.LongExactSeq.g` | 4 | `New.Variety.LongExactSeq.B` | 1 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 1 |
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
- def `New.lambdaKSum`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- def `New.primeRemainder`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- thm `New.primeRemainder_eq_sum`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- thm `New.primeRemainder_eq_sum_posPart`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- thm `New.Parameters.placeClass_placeOfInt_eq_neg_one_iff`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces）

</details>

<details><summary>段 7 `New.exists_isRegularFamily` で新しく加わる 5 宣言</summary>

- inductive `New.Data.HasCoprimeModuliAndInverseRatioBounds`（New.LowerBound.RegularFamily.Statement）
- inductive `New.Data.HasPrimewiseTwistBounds`（New.LowerBound.RegularFamily.Statement）
- inductive `ProductFormula.PrimePadicIso`（NumberTheory.ProductFormula.PrimePadicIso）
- def `ProductFormula.PrimePadicIso.iso`（NumberTheory.ProductFormula.PrimePadicIso）
- def `ProductFormula.PrimePadicIso.prime`（NumberTheory.ProductFormula.PrimePadicIso）

</details>

<details><summary>段 10 `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` で新しく加わる 34 宣言</summary>

- thm `New.LevelPlaces.LevelForm.inner_eq_stdClassSum`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms）
- thm `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.gramForm_mem_embValRing`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.map_inv_weightEmbedding_comp_conj`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.weylGramOver_mul_weylRep`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- def `New.Selmer.ClearsProjectionAt`（AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators）
- def `New.Selmer.DenominatorLe`（AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators）
- thm `New.exists_eval_ne_zero_on_grid`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `New.exists_integralGridIndex`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `New.exists_val_coeff_le_val_eval`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- def `New.integralEvalPointOfGrid`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- def `New.valuationNormalizedPolynomial`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `New.valuationNormalizedPolynomial_spec`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `_private.Foundations.PowerSeries.General.Algebra.SeriesBounds.0.val_coeff_le_val_eval_of_isUnit`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- def `GoodTwists.Selmer.PreservesHeckeEigenspaces`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.denominatorLe_projectionDenominatorValuationBound`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.exists_operator_ellVal_le_liftValuationBound`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.exp_le_norm_det_smul_of_ellVal_le`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.preservesHeckeEigenspaces_toLin_diagonal`（KeyTheorems.GoodTwists.Denominators.DenominatorBound）
- thm `GoodTwists.Selmer.diagonal_toLin_sum_smul`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `GoodTwists.Selmer.exists_diagonal_mem_norm_ge`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `GoodTwists.Selmer.exists_integral_combination_norm_ge`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- thm `GoodTwists.Selmer.pow_finrank_le_nnnorm_det`（KeyTheorems.GoodTwists.Denominators.DiagonalOperators）
- def `New.Selmer.projectionDenominatorValuationBound`（New.LowerBound.RegularFamily.LocalExponents）
- thm `New.Selmer.add_denominatorError_le_mul_projectionDenominatorValuationBound`（New.LowerBound.RegularFamily.RibetBounds）
- thm `New.smul_classSum_mem`（NumberTheory.NumberFields.Adelic.Hecke.ClassSums）
- thm `New.adeleExtension_star`（NumberTheory.NumberFields.ClassField.Places.ValuationSubrings）
- thm `New.ellVal_le_ellVal`（NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation）
- thm `New.ellVal_le_iff`（NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation）
- thm `New.fillingMatrixOver_mul_schur`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- def `New.minorsMatrix`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- thm `New.minorsMatrix_transpose`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- thm `New.rowSubst_fillingPoly`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- thm `New.weylGramOver_mul_schur`（Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylKernel）

</details>

<details><summary>段 14 `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` で新しく加わる 27 宣言</summary>

- thm `New.Patching.Isotypic.iSupIndep_val`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- inductive `New.Patching.BaseLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.Eigensystem`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.FormOfLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.IsOffLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.TypedForm`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `New.Patching.BaseLevel.eventually_isOffLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `New.Patching.BaseLevel.exists_level`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleAlgebraicFormFormOfLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.places`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `New.Patching.BaseLevel.repOff`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `New.Patching.Isotypic.eventually_le_eigenformAt_of_fg`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `GoodTwists.IsAuxiliary`（KeyTheorems.GoodTwists.Auxiliary.PrimeSets）
- thm `GoodTwists.Selmer.eventually_one_le_norm_charpoly_eval_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.eventually_rootAvoidingIndex_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.rootAvoidingIndex`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.rootAvoidingIndex_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.rootAvoidingIndices`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.IsWeakLift`（KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces）
- thm `GoodTwists.Selmer.auxTwist_eq_one_of_mem_inertiaAbove`（KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces）
- thm `New.IsFromU1.eq_one_of_mem_inertiaAbove`（NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters）
- thm `New.Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove`（NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters）
- inductive `New.IsFromU1`（NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters）
- thm `New.IsFromU1.exists_ideleChar`（NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters）
- thm `New.IsFromU1.isLocallyConstant`（NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters）
- def `New.placesDividing`（NumberTheory.NumberFields.ClassField.Places.Ideles）

</details>

<details><summary>段 15 `GoodTwists.Selmer.eventually_exists_hasRootChain` で新しく加わる 13 宣言</summary>

- def `New.Patching.EllAdicIntegers`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Patching.instAlgebraEllAdicIntegersComplex`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Patching.instCommRingEllAdicIntegers`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Selmer.cyclotomicInv`（GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules）
- thm `GoodTwists.Selmer.coe_coeff_normalizedIntegralMultiple`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.exists_rootChainIntegralFactor`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.norm_coeff_comp_sub_charpoly_smul_lt_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.norm_coeff_lt_one_of_mul_monic`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.norm_eval_one_lt_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.normalizedIntegralMultiple`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.normalizedIntegralMultiple_coeffs`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.normalizedIntegralMultiple_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.cyclotomicInv_frob`（KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses）

</details>

<details><summary>段 18 `New.Patching.Isotypic.attached_galRep` で新しく加わる 2 宣言</summary>

- thm `New.Patching.Isotypic.attached_galRep_of_exists`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.galRep`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 19 `New.Patching.Isotypic.exists_attached` で新しく加わる 9 宣言</summary>

- def `New.Patching.EigenformAt`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.exists_heckeEigenvalues`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.heckeEigenvalues`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.heckePolyAt`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.isEigenform`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.mem_iff_eventually`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.Patching.hasHeckePolyAt_of_mem_eigenformAt`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.New.Patching.mem_eigenformAt_iff`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 20 `New.GaloisRep.sphericalCompat_std` で新しく加わる 38 宣言</summary>

- thm `New.norm_coeff_le_of_mul_monic`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- def `New.AlgHeckeChar.heckeChar`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.AutChar.exists_pair_heckeCoeff_ne`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.Attached.exists_attached_of_mul_prod`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.Attached.of_trace_sub`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.Attached.tendsto_trace_sub`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.PolyKillsAt.of_mul_of_isCoprime`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.GaloisRep.isGoodAt_hasJumpsAt_of_trace_eq_sub`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.New.GaloisRep.PolyKillsAt.add`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `New.IsTraceNondeg.exists_cancel_chars`（GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations）
- thm `New.AutChar.HasWeight.exists_pow_eq_prod`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.eq_of_mem_integralU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.exists_hasWeight_of_prod_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.integralWeightHom`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.norm_one_and_continuous_of_weightFormula`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.ofComplexHom`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.ofIntegralWeightExtension`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.ofIntegralWeightExtension_spec`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.AutChar.ofWeightFormula`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.ofWeightFormula_spec`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.weightConditions_of_extension`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.divStar_principalIdele_mem_sup`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.exists_mk_divStar_eq`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.exists_snd_div_divStar_finIdeleIncl_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.finite_u1_classGroup`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.isOpen_integralU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.mem_integralU1_of_snd_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.norm_map_unitary`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.pow_torsionOrder_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.rationalAdeleEquiv`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.rationalAdeleEquiv_symm_mem_unitary`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.rationalU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.reduceAt_eq_one_of_mem_integralU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.snd_div_divStar_finIdeleIncl_eq_one_of_mul_star_eq`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.toAdele_unitaryOfRationalAdele`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `New.unitaryOfRationalAdele`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `_private.NumberTheory.ClassField.HeckeCharacter.Basic.0.New.mem_integralU1_iff`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `_private.NumberTheory.ClassField.HeckeCharacter.Basic.0.New.reduceAt_eq_one_iff`（NumberTheory.ClassField.HeckeCharacter.Basic）

</details>

<details><summary>段 22 `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` で新しく加わる 3 宣言</summary>

- thm `New.GaloisRep.avatar_baseChange`（GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeAvatarCompatibility）
- thm `New.IsPlaceOver.exists_localArtin_eq`（NumberTheory.ClassField.Local.ArtinMap）
- thm `New.IsPlaceOver.localArtin_localNorm`（NumberTheory.ClassField.Local.ArtinMap）

</details>

<details><summary>段 23 `New.GaloisRep.avatarCompatAt_of_isSplit` で新しく加わる 50 宣言</summary>

- thm `New.deltaForm_apply`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms）
- def `New.freeLevelEquiv`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `New.sum_deltaForm_apply_rep`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `New.heckeGL_dual`（AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL）
- thm `New.scalar_mul_mem_basicDoubleCoset_iff`（AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL）
- thm `New.heckeSplit_dual`（AutomorphicTheory.AutomorphicForm.Weil.Unramified.SplitHecke）
- def `New.scalarFin`（AutomorphicTheory.Weil.DualPair.FiniteAction）
- thm `New.GaloisRep.IsFiniteTypeAt.twist`（GaloisRepresentations.PadicHodge.Characters）
- thm `New.GaloisRep.localConditions_twist`（GaloisRepresentations.PadicHodge.Characters）
- thm `New.GaloisRep.Attached.exists_det_eq_avatar`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.HasHeckePolyAt.rightRegular_ofSplitPlace_scalar`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- inductive `New.IsRankOneCharacter`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsRankOneCharacter.apply_locIdele`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsRankOneCharacter.apply_uniformizer`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.IsRankOneCharacter.type_eq`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.apply_mul_scalarFin_divStar_principalIdele`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.continuous_scalarFin_divStar`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.exists_character_of_eigenvalues`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.scalarFin_divStar_locIdele`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `New.AlgHeckeChar.avatar_frob`（GaloisRepresentations.PadicHodge.HeckeAvatars.Characters）
- thm `New.AlgHeckeChar.eventually_avatar_frob`（GaloisRepresentations.PadicHodge.HeckeAvatars.Characters）
- thm `New.GaloisRep.exists_eigenform_rank_one`（GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeAvatarCompatibility）
- thm `New.QZ.exists_extend`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- thm `New.exists_monoidHom_extend`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- def `New.quotientCharacterPullback`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- thm `New.quotientCharacterPullback_spec`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- def `New.divStar`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `New.IsPlaceOver.exists_localArtin_eq_of_isFrob`（NumberTheory.ClassField.Local.ArtinMap）
- def `New.instDivisibleByDiscreteUnitsInt`（NumberTheory.ClassField.Places.KummerCyclicClasses）
- def `New.stdLevel.map`（Representations.UnitaryGroups.Adelic.Unitary.Defs）
- def `New.stdLevel.reduceAt`（Representations.UnitaryGroups.Adelic.Unitary.Defs）
- thm `New.stdSpace_J`（Representations.UnitaryGroups.Adelic.Unitary.Defs）
- thm `New.Variety.classAut_eq_bot`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers）
- thm `New.Variety.eq_one_of_reduceAt_eq_one`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers）
- thm `New.inf_trivialOn_le_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.instIsLevelLevelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.isOpen_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.isOpen_principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `New.levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.levelOf_le_stdLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.map_eq_one_of_mem_principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.mem_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.mem_principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.mem_prod_finPlace_iff`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `New.principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.principalLevel_le_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.stdLevel.map_eq_one`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.stdLevel.reduceAt_eq_of_atPlace`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `New.stdLevel.reduceAt_eq_one_of_atPlace`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `New.stdLevel.reduceFamily`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）

</details>

<details><summary>段 26 `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` で新しく加わる 20 宣言</summary>

- def `New.Space.formTranslation`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- thm `New.Space.formTranslation_apply_apply_coe`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- def `New.smoothFormRep`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- inductive `New.GaloisRep.IsPlaceApart`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.below_eq`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.isSplitPrimeToDisc`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.not_inducesPlacePair`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `New.GaloisRep.IsPlaceApart.placeOfEmb_eq`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `New.HasNoSmallRelations.const_add_mul`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `New.HasNoSmallRelations.exists_mem_jumps`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- inductive `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.exists_eq_ofSplitPlace`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.mem`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.notMem`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.New.GaloisRep.IsTypeLevel.star_notMem`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- def `New.InducesPlacePair`（GaloisRepresentations.Selmer.GaloisRep.Main.WeightCongruence）
- thm `New.inducesPlacePair_mk`（GaloisRepresentations.Selmer.GaloisRep.Main.WeightCongruence）
- def `New.weightEmbedding`（NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic）
- thm `New.placeOfEmb_comp_star`（NumberTheory.NumberFields.ClassField.Places.ValuationSubrings）
- inductive `New.IsLevel`（Representations.UnitaryGroups.Adelic.Unitary.Defs）

</details>

<details><summary>段 34 `New.Variety.exists_period_map` で新しく加わる 74 宣言</summary>

- thm `New.Variety.Comparison.isBijective_iff_of_coeff_iso`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.ellAdicCohom`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- def `New.Variety.ellAdicCohom.galoisAction`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- def `New.Variety.ellAdicPull`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.ellAdicPull.comp`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.Comparison.IsBijective.of_mod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsCompleteTorsionFree.isSMulRegular_natCast`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `New.Variety.IsCompletionBijective`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsCompletionBijective.of_dvd_sub_of_pow_dvd`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.baseChange`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.eq_zero_of_mem_of_isSMulDivisible`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsReductionMod.comp_algebraMap`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `New.Variety.algCompletion.of`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.isCompletionBijective_completion`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `New.Variety.moduleCompletion`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `New.Variety.moduleCompletionIso`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Completion.0.New.Variety.exists_dvd_sub_algebraMap`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `_private.GaloisRepresentations.Existence.PadicComparison.Completion.0.New.Variety.partialSums`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `_private.GaloisRepresentations.Existence.PadicComparison.Completion.0.New.Variety.partialSums.match_1.splitter`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`（GaloisRepresentations.Existence.PadicComparison.Descent.CohomologyBaseChange）
- thm `New.Variety.IsReductionMod.bijective_rTensor`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `New.Variety.IsReductionMod.lTensor`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `New.Variety.IsReductionMod.surjective`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- def `New.Variety.PadicTest.twist`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- def `New.Variety.algCompletion`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `New.Variety.isCompleteTorsionFree_completion`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- def `New.Variety.periodAlg`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `New.Variety.PadicTest.genericStructureMap_twist`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.GaloisWeight）
- def `New.Variety.ActsAsOnFrobeniusFixed`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- inductive `New.Variety.IsPadicPeriodMap`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- thm `New.Variety.instCompatibleSMulPadicIntPadicCarrier_galoisRepresentations`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- def `New.Variety.periodTmul`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- def `New.Variety.toTwistAlg`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- def `New.Variety.toTwistPoints`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap.0.New.Variety.coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- thm `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- inductive `New.Variety.IsPeriodRingPair`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.dvd_xi`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.isCompleteTorsionFree`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.isUnit_tau`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsPeriodRingPair.pFlat_smul_eq_zero`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.exists_comp_eq_tau_smul_id`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.exists_isReductionMod_wittOfMaxIdeal`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients.0.New.Variety.CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients.0.New.Variety.mem_wittOfMaxIdeal_of_natCast_mul_mem`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients.0.New.Variety.nonempty_completion_wittOfMaxIdeal_iso`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `New.Variety.IsReductionMod.comp_of_exact_of_comp`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Variety.IsReductionMod.comp_wittLocConstBaseChange`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Variety.exists_primitive_period_comparison`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.instAlgebraPadicInt_galoisRepresentations`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Variety.instIsScalarTowerPadicIntZMod_galoisRepresentations`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Variety.isPerfectTorsionFree_oFlatLocConst`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.primitivePeriodMap`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Variety.primitivePeriodMap_app_tmul`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Variety.primitivePeriodMap_isBijective`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.wittIncludeRight`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConst`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConstBaseChange`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConstCancelIso`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.wittLocConstToPeriodAlg`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `New.Variety.wittToPeriodAlg`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `New.Lift.mem_wittOfMaxIdeal`（GaloisRepresentations.PadicHodge.Kisin.ArtinSchreierSequence）
- thm `New.Lift.teichmuller_mem_wittOfMaxIdeal`（GaloisRepresentations.PadicHodge.Kisin.ArtinSchreierSequence）
- def `New.Lift.wittOfMaxIdeal`（GaloisRepresentations.PadicHodge.Kisin.ArtinSchreierSequence）
- thm `New.smul_coe_Cp`（GaloisRepresentations.PadicHodge.PeriodRings.AxTheorem）
- thm `New.Adic.exists_approx`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `New.Period.flat_padicInt_of_algebra_padic`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `New.Period.nsmulRange`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `New.Period.nsmulRange.mem_span_pow_smul_top_iff`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `New.Variety.IsSMulDivisible`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `New.adicMap`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `New.adicMap_algebraMap`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `New.evalₐ_adicMap`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）

</details>

<details><summary>段 35 `New.Variety.finite_padic_cohomology` で新しく加わる 27 宣言</summary>

- def `New.Variety.ModShortExact`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.piAbFunctor.π`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.ellAdicCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.exists_ellAdicCoeff_modShortExact`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.finite_H_ellAdicCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.H.pi_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.piAbFunctor.lift`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.piAbFunctor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsDerivedComplete.exists_apply_eq_of_approx`（GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness）
- thm `New.Variety.IsDerivedComplete.of_isAdicComplete`（GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness）
- thm `New.Variety.IsDerivedComplete.pi`（GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness）
- thm `New.Variety.IsCompleteTorsionFree.isDerivedComplete`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.cohomology`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.congr`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.of_retract`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.modShortExact_of_isReductionMod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.modShortExact_of_isSMulRegular_of_isReductionMod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `New.Variety.perfectRing_locConstAlg`（GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras）
- thm `New.instCharZeroΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- def `New.instFieldΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- thm `New.instIsAlgClosedΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- thm `New.instIsAlgebraicRatΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- def `New.Ω`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- thm `New.Variety.IsCompleteTorsionFree.complete`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `New.Variety.IsDerivedComplete`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `New.isAdicComplete_over_base`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）

</details>

<details><summary>段 40 `New.Variety.isDetectedAtPoints_projLine` で新しく加わる 5 宣言</summary>

- def `New.Variety.projLine`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- def `New.Variety.projLine.unimodularRow`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- def `New.Variety.projLinePow`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- def `New.Variety.projLineSetoid`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- thm `New.Variety.isProperOver_projLinePow`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 41 `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` で新しく加わる 27 宣言</summary>

- thm `New.nullstellensatz_exists_le_ker`（Foundations.PowerSeries.General.Algebra.MultivariatePolynomials）
- def `New.Variety.testOfPoint`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- thm `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `_private.GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits.0.New.Variety.IsCohomContinuous.baseChange_cocone`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IdealFamily.pullToTests`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- inductive `New.Variety.IsDetectedAtPoints`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.residueTest`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.botLocusBaseChange`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.isProperOver_botLocusBaseChange`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- inductive `New.Variety.IdealFamily`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.IdealFamily.botLocus`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.IdealFamily.ideal`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `New.Variety.IdealFamily.map_eq`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.IdealFamily.whisker`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- inductive `New.Variety.InvertsPrime`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `New.Variety.InvertsPrime.isUnit_prime`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `New.Variety.InvertsPrime.toThePrime`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.TestOver`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.TestOver.toTest`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.elementsProj`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.locConstAlong`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.onePointFunctor`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.ringOf`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.sectionLift`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `New.Variety.CommAlg`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `New.Variety.CommAlg.homOfRingHom`（GaloisRepresentations.Existence.General.Geometry.AlgebraPoints）

</details>

<details><summary>段 42 `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` で新しく加わる 4 宣言</summary>

- thm `New.Variety.H.map_map`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.TestCohomology.map_id_apply`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.map_unitPoints_ι_add_eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.unitVanishingIdeal`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 43 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` で新しく加わる 3 宣言</summary>

- thm `New.Variety.TestCohomology.map_eq_zero_of_factors`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.map_unitPoints_ι_eq_zero_of_forall_dvd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.unitPoints_singleton_le_of_forall_dvd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 44 `New.Variety.IsProperOver.injective_map_residue` で新しく加わる 5 宣言</summary>

- def `New.Variety.baseChangeOf`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.baseChangeFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.baseChangeTransition`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsProperOver.baseChange`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.isProperOver_id_reprBy`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 45 `New.Variety.IsProperOver.proper_base_change` で新しく加わる 4 宣言</summary>

- thm `New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_foundations`（Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains）
- thm `New.Variety.IsProperOver.exists_valuativeLift_hasCohomDenseImage`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsProperOver.of_isPullback`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 46 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` で新しく加わる 1 宣言</summary>

- thm `New.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 47 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` で新しく加わる 3 宣言</summary>

- thm `New.Variety.IsAcyclicOver.isCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.bijective_const_of_isDomain`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.mono_of_app_injective`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 48 `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` で新しく加わる 77 宣言</summary>

- thm `New.Variety.IsAbsIntegrallyClosed.exists_matchingRootIndex`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_orderedMonicFactors`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_eq`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_sub_mul_eq`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsAbsIntegrallyClosed.firstMatchingRoot`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.firstMatchingRoot_spec`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsAbsIntegrallyClosed.powerRootPolynomial`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.powerRootPolynomial_spec`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.instIsAlgClosedResidueField_foundations`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel`（Foundations.PowerSeries.General.Algebra.MultivariatePolynomials）
- thm `New.Variety.exists_map_dvd_of_mem_map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomContinuous.of_isRelAffine`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsLineChartCase`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.eventually_mem_span_closure`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_common_lift_of_isIdempotentElem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_eq_basicOpen_of_isClopen_of_preimage_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_eq_locConstSpec_map_sub_map`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_isNoetherian_pow_le_fg`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_locallyConstant_eq_sub_of_pow_eq_mul`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.exists_pow_eq_mul_of_local`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.Icc_subset_Icc_union_Icc_union_Icc`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.eventually_zpow_mul_mem_range`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_finset_subset_span_of_isIntegral`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_locallyConstant_sub_pow_mem_of_pow_eq_one`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_pow_eq_mul_of_away`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_pow_le_of_mul_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.exists_pow_smul_mem_range_of_pow_succ_smul_mem_range`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.isPrimitiveRoot_map_of_isRoot_cyclotomic`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.New.Variety.mem_span_range_zpowers_of_mem_adjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `New.Variety.ResiduePlace.baseRingMap_mem_placeGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_eq_projHom_comp_of_le_finiteValueSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isProperOver_placeSpace`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isRelAffine_killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_fractionGraph_projHom`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.IsProperOver.isCohomContinuous`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsProperOver.isRelAffine_pointMap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsAbsIntegrallyClosed.isLocalization_away`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsAbsIntegrallyClosed.isLocalization_away_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsMayerVietorisExact.eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.eq_zero_of_map_eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.exists_map_eq_and_map_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.inf_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.isAbsIntegrallyClosed`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.isSplitting_of_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.isUnit_natCast_of_isUnit`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.map_extendedIdeal`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.range_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.exists_locallyConstant_of_fibers`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.instAlgebraSubtypeMemSubring_galoisRepresentations`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed_galoisRepresentations`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.instIsScalarTowerSubtypeMemSubring_galoisRepresentations`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.integralClosureAdjoin_le_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.isAbsIntegrallyClosed_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.isIntegral_adjoin_pair_of_le_sup`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.le_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.mem_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.mem_range_algebraMap_prod_of_inf_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Subring.exists_notMem_and_inv_notMem_of_not_isUnit`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Subring.isUnit_of_inv_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.ResiduePlace.baseRingMap_valueMap_mk`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.ResiduePlace.extendedIdeal_le_ker_residueValue_comp`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.ResiduePlace.residueValue`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.ResiduePlace.valueMap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.residueValue_apply`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.IsProperOver.valuative_cover`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `New.Variety.exists_ringHom_of_locallyConstant`（GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras）
- inductive `New.ThePrime`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `New.ThePrime.toFact`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）

</details>

<details><summary>段 49 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` で新しく加わる 16 宣言</summary>

- thm `New.Variety.TestCohomology.mayer_vietoris_injective`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.TestCohomology.mayer_vietoris_injective_of_sub_surjective`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.map_biprod_lift_neg_biprodAddEquiv_symm`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- inductive `New.Variety.IsMayerVietorisExact`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsMayerVietorisExact.exists_eq_sub`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.IsMayerVietorisExact.exists_glue`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.eq_sup`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.left_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.lt_left`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.lt_right`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.right_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.absIntegrallyClosedSubrings.extendedIdeal`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.absIntegrallyClosedSubrings.quotientFunctor`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `New.Variety.absIntegrallyClosedSubrings.toRingHom`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.placesFiniteOn_eq_inf_of_isSplitting`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 50 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` で新しく加わる 51 宣言</summary>

- thm `New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.isUnit_or_isUnit_of_add_one`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.toIsAbsIntegrallyClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.toIsDomain`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.toIsLocalRing`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.instIsAbsIntegrallyClosedOfIsAlgClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.instIsAbsIntegrallyClosedLocal`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- thm `New.Variety.instIsAbsIntegrallyClosedLocalSubtypeMemValuationSubring`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- inductive `New.Variety.ResiduePlace`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.PlaceField`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- inductive `New.Variety.ResiduePlace.ValuativeLift`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.absolutely_flat`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.isAlgClosed_residueField`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.isProperOver`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ValuativeLift.map_point_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.ValuativeLift.point`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.base_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.denominator`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_algebraMap_residueField_comp_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.finiteValueSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.finiteValueSubring_mem_or_inv_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.fractionGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isCoprime_denominator_numerator`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isRelAffine_placesFiniteOn`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_finiteValueSubring_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_fractionGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.ne_zero_of_notMem_valuationSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.numerator`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placeGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.placeGraph_map`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.placeGraph_unique`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placeSpace`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placeSpaceMap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.placesFiniteOn`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.prime`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.prodValuationRing`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.projHom`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.projHom_mem_killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.toFieldProd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.ResiduePlace.valuationSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace.0.New.Variety.ResiduePlace.exists_valuationSubring_eq_finiteValueSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `New.Variety.absIntegrallyClosedSubrings`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- inductive `New.Variety.absIntegrallyClosedSubrings.IsSplitting`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.absIntegrallyClosedSubrings.IsSplitting.le_or_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `New.Variety.isTest_of_preValuationRing`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- inductive `New.Variety.IsProperOver`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `New.Variety.IsProperOver.diagonal_closed`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `New.Variety.IsProperOver.ext_of_jointly_injective`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `New.Variety.IsProperOver.injective_map_valuationSubring`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）

</details>

<details><summary>段 51 `New.Variety.IsCohomDense.of_affine_cover` で新しく加わる 4 宣言</summary>

- def `New.Variety.HasZariskiDescent`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.hasZariskiDescent`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.inf`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.IsZariskiLocallyTop`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 52 `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` で新しく加わる 51 宣言</summary>

- thm `New.Variety.IsAbsIntegrallyClosed.exists_eval₂_eq_zero`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.isAlgClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.of_isLocalization`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- inductive `New.Variety.IsAbsIntegrallyClosedLocal`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.exists_dvd_idempotent_of_notMem`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- def `New.Variety.HasCohomDenseImage`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.exists_quotient`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.exists_valuationSubring_atPrime`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.localization`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.pi`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.exists_associated_localization`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.locallyConstant_mem_of_indicator`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.unitPoints`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.zeroPoints`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.bijectiveUpTo_congr`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_congr`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_cech`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.pointMap_id_bijective_of_fullyFaithful`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.HasPartitions.isCohomDense_partition`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.bijective_map_prod_map_of_idempotent`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.elemKillingMaps`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.pointMap_bijective_of_existsUnique`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.preimage_pointMap_elemKillingMaps_sup`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.ContinuousUpTo.of_cech`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.Envelope.IsSolution`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.Envelope.IsSolutionClosed`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.IsSolutionClosed.isTest`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.IsSolutionClosed.map_dvd_iff`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- inductive `New.Variety.Envelope.SolutionName`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.Envelope.SolutionName.brecOn.go`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.exists_isSolutionClosed`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.Envelope.exists_natTrans_isTest_and_factors`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsAcyclicOver`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsAcyclicOver.of_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsCohomContinuous.of_hasCohomDenseImage`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsRelAffine.comp`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsTest.filtered_colimit`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.continuousUpTo_locConstCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.instIsRightAdjointOverPointFunctorPullbackOver`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isCorepresentable_cech`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isFilteredColimit_locConstSpec`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isRelAffine_zeroPoints`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isRelAffine_ι_of_forall_map_mem_iff`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.locConstClass`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.map_locConstClass`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.pullbackOver`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.unitPoints_le_range_reprMap`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isZeroLocusFamily_zeroPoints`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- def `New.Variety.baseRingMap`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- thm `New.Variety.baseRingMap_map`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- def `New.Variety.reprMap`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 53 `New.Variety.IsTestCohomEquiv.of_connected` で新しく加わる 19 宣言</summary>

- def `New.Variety.IsTestCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.ContinuousUpTo`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsCohomContinuous`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.IsFilteredColimit`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsRelAffine.baseChange`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.TestCohomology.antitoneFamily`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.TestCohomology.map_comp`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.cohomologyFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.isFilteredColimit_iff_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `New.Variety.onTests`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsRelAffine.preimage`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.isRelAffine`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_bot`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.forall_gt_of_chain_counterexample`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.injective_of_isFilteredColimit_of_map_eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.surjective_of_isFilteredColimit_of_exists_lift`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_map_fromPreimage_or_exists_isIdempotentElem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 54 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` で新しく加わる 13 宣言</summary>

- thm `New.Variety.IsCohomDense.mono`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.of_preimage_le`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.of_top_le`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.preimage`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.trans`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.IsRelAffine`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- inductive `New.Variety.IsZeroLocusFamily`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.antitone`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.antitone_preimage`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_sSup_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_sup_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.subsingleton_of_mem_span_of_mem_span_one_sub`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.subsingleton_of_mem_top`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 55 `New.Variety.TestCohomology.mayer_vietoris_bijective` で新しく加わる 35 宣言</summary>

- inductive `New.Variety.IsAbsIntegrallyClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root_of_coeffs_subset_range`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.of_surjective`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsComparableRing`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsCohomDense`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomEquiv.comp_iff`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsComparableRing.id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.isComparableRing_of_associated`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.quotient`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.TestCohomology.map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.TestRing`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.liftCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.locConstCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.locConstSpec`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.mapOnTests`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.testIncl`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.IsBijective.eqv`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomDense.isCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsTest.isRadical_span_idempotent`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.hasPartitions_locConstCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.isCohomEquiv_iff_range`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.mayer_vietoris_shortExact`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.H.add`（GaloisRepresentations.Existence.Cohomology.Etale.FunctorTensor）
- def `New.Variety.addCommGroupH`（GaloisRepresentations.Existence.Cohomology.Etale.FunctorTensor）
- thm `New.Variety.LongExactSeq.f_injective_of_g_surjective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.isCohomEquiv_quotient_of_acyclic`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.TestCohomology.isCohomEquiv_sup_of_isCohomDense`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.New.Variety.TestCohomology.prod_map_homOfLe_eq_comp`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- def `CategoryTheory.Subfunctor.whisker`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- inductive `New.Variety.IsTest`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- thm `New.Variety.IsTest.isComparableRing`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- thm `New.Variety.IsTest.isReduced`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- thm `New.Variety.IsTest.toIsAbsIntegrallyClosed`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- def `New.Variety.PointFunctor`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 56 `New.Variety.HasPartitions.eq_zero_of_zero_ring` で新しく加わる 3 宣言</summary>

- inductive `New.Variety.HasPartitions`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.bijective_prod`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.IsQuotientByElem`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）

</details>

<details><summary>段 57 `New.Variety.H.push_bijective_of_points` で新しく加わる 1 宣言</summary>

- thm `New.Variety.Comparison.pull_id_eq_push`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）

</details>

<details><summary>段 59 `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` で新しく加わる 13 宣言</summary>

- def `New.Variety.homReprEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.instProjectiveFunctorAbObjTypeFreeAbReprBy`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `_private.GaloisRepresentations.Existence.Cohomology.Etale.Basic.0.New.Variety.homReprEquiv_comp`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.HasUniversalPoints`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- inductive `New.Variety.Comparison.IsUnivPoint`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsUnivPoint.apply_eq_map`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsUnivPoint.coeff_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsUnivPoint.existsUnique_hom`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.Comparison.homOfValue`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.homOfValue_app`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_of_repr`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_reprBy_iff`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.projective_and_eval_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）

</details>

<details><summary>段 60 `New.Variety.Comparison.isBijective_of_fibres` で新しく加わる 37 宣言</summary>

- def `New.Variety.Comparison.id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.id_pull`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.pull_trans`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.trans`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.H.dimension_shift_induction`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.H.mapExactFunctor_restrictAlong_id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.H.map_comp`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.H.map_id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomEquiv.of_isIso`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.fibreProd`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.fibreProd.fst`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.fibreProd.snd`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.mapExactFunctor_mapExactFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.IsBijective.precomp_of_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsBijective.trans`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsBijective.trans_iff`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomEquiv.bij`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomEquiv.of_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsPointwiseSurjective.isCover`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isCohomEquiv_iff_isBijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_fibreProd`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_iff`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.bijective_iff_of_comm_sq`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.Comparison.pull_hom_covariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.H.sigma_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.bijective_succ_family`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.covariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.instIsGrothendieckAbelianAbFunctor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.sigma.desc`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.sigma.ι`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.IsPointwiseSurjective`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `New.Variety.freeAb.homEquiv`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `New.Variety.sigma`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `New.Variety.pointMap`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- thm `New.Variety.pointMap_comp`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- def `New.Variety.reprBy`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- def `New.Variety.reprFunctor`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 61 `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` で新しく加わる 34 宣言</summary>

- thm `New.Variety.Comparison.map_pull_eq_pull_map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.IsCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.abCoker`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.abCoker.desc`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.abCoker.π`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.cech`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.cech.proj`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.cechFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.exact_of_app`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.freeAb.hom_ext`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.instEpiFunctorAbπ`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.shortExact_of_app`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.sum_app_apply`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.toArrowFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.IsBijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Devissage.toStepwiseFourLemma`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.IsCover`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.cech_descent_step`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.instIsIsoFunctorTypeProjOfNatNatFinHAdd`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.boundary`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.boundaryFromCoker`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.boundaryFromCoker_comp_π`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.boundary_comp_boundary`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.noWitness`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.proj_boundary_of_eq_zero`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.witnessed.reindexWitness`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.shortExact_boundaryFromCoker`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.witnessed.shortExact_boundaryFromCoker_π`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.BijectiveUpTo.congr`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.StepwiseFourLemma.bijectiveUpTo_quotient`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.freeAbMap`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.isoOfAppBijective`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.freeAb`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 62 `New.Variety.Comparison.devissage` で新しく加わる 22 宣言</summary>

- def `New.Variety.Comparison.pull`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.H`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.H.map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.H.push`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `New.Variety.HasAbFunctorExt`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `New.Variety.instHasAbFunctorExt`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- inductive `New.Variety.Devissage`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.H.subsingleton_of_id_eq_zero`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.pull_hom_contravariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.contravariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.exact_of_shortComplex_exact`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- inductive `New.Variety.StepwiseFourLemma`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- inductive `New.Variety.Comparison`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.Comparison.coeffHom`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.Comparison.functor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.IsClosedClass`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- inductive `New.Variety.IsExactFunctor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsExactFunctor.toAdditive`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsExactFunctor.toPreservesFiniteColimits`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `New.Variety.IsExactFunctor.toPreservesFiniteLimits`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `New.Variety.AbFunctor`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `New.Variety.restrictAlong`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 63 `New.Variety.LongExactSeq.Hom.five_lemma` で新しく加わる 2 宣言</summary>

- thm `New.Variety.allBijective_iff_forall_bijectiveUpTo`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.AllBijective`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 64 `New.Variety.LongExactSeq.Hom.four_lemma` で新しく加わる 9 宣言</summary>

- def `New.Variety.BijectiveUpTo`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.BijectiveUpTo.injective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.BijectiveUpTo.surjective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.eq_zero_of_delta_eq_zero`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.exists_preimage`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.exists_preimage_mod_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.rotateMap_injective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.rotateMap_surjective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `_private.GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences.0.New.Variety.LongExactSeq.rotate.match_1.splitter`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 65 `New.Variety.LongExactSeq.Hom.rotate` で新しく加わる 4 宣言</summary>

- inductive `New.Variety.LongExactSeq.Hom`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_delta`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_g`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 67 `New.Variety.LongExactSeq.rotate` で新しく加わる 4 宣言</summary>

- thm `New.Variety.LongExactSeq.exact_delta_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.exact_f_g`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `New.Variety.LongExactSeq.injective_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 68 `New.Variety.LongExactSeq.exact_g_delta` で新しく加わる 2 宣言</summary>

- def `New.Variety.LongExactSeq.A`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `New.Variety.LongExactSeq.δ`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 69 `New.Variety.LongExactSeq.g` で新しく加わる 1 宣言</summary>

- def `New.Variety.LongExactSeq.C`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

