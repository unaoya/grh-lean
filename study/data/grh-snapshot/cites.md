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
| `NumberFields.map_star_complex` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 108 | 0 | 108 | 108 | 7411 | 1915 |
| `UnitaryGroups.besselFrame_castSucc` | Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem | 100 | 0 | 100 | 96 | 2064 | 78 |
| `MatrixAlgebra.reindex_equiv` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 97 | 0 | 97 | 97 | 3384 | 1194 |
| `NumberFields.mem_Ô` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 92 | 0 | 92 | 81 | 10013 | 2122 |
| `MatrixAlgebra.mem_intGL` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 91 | 1 | 90 | 87 | 5257 | 1418 |
| `UnitaryGroups.besselFrame_top` | Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem | 86 | 0 | 86 | 83 | 2088 | 78 |
| `Analysis.rep_apply_apply` | Foundations.Analysis.General.Analysis.HolomorphicIntegrals | 75 | 0 | 75 | 75 | 1631 | 714 |
| `PoincareMap.BesselSeriesData.N_prime` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 73 | 0 | 73 | 68 | 753 | 25 |
| `UnitaryGroups.Gf.mem_supportedOn` | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums | 73 | 0 | 73 | 65 | 2753 | 1194 |
| `Weil.Exchange.SplitTameChar.readsAt` | AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters | 72 | 36 | 36 | 72 | 209 | 69 |
| `NumberFields.star_mem_Ô` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 72 | 0 | 72 | 71 | 5797 | 1573 |
| `NumberFields.star_algebraMap_finAdele` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 71 | 6 | 65 | 69 | 6670 | 1515 |
| `NumberFields.mem_levelSpace` | NumberTheory.NumberFields.Adelic.Hecke.Basic | 69 | 0 | 69 | 67 | 1065 | 488 |
| `PoincareMap.BesselSeriesData.one_le_b` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 69 | 0 | 69 | 69 | 232 | 16 |
| `NumberFields.FinPlace.isPlaceOver_placeOver` | NumberTheory.NumberFields.ClassField.Places.ValuationSubrings | 65 | 9 | 56 | 65 | 2028 | 1129 |
| `Weil.pairChar_apply` | AutomorphicTheory.Weil.DualPair.WeilAction | 65 | 0 | 65 | 58 | 1135 | 624 |
| `UnitaryGroups.G.adeleMatrix_one` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 64 | 0 | 64 | 64 | 1588 | 663 |
| `NumberFields.v_uniformizer` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 63 | 0 | 63 | 63 | 4469 | 1411 |
| `MatrixAlgebra.IsIntMatrix.mul` | Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices | 61 | 0 | 61 | 58 | 1147 | 421 |
| `UnitaryGroups.Space.Splitting.coord_mul_frame` | Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting | 61 | 0 | 61 | 48 | 1480 | 623 |
| `Existence.Variety.freeAb.hom_ext` | GaloisRepresentations.Existence.Cohomology.Etale.Basic | 58 | 0 | 58 | 57 | 426 | 21 |
| `NumberFields.card_ResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 57 | 0 | 57 | 56 | 10197 | 2152 |
| `NumberFields.FinPlace.q_bounds` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 57 | 0 | 57 | 57 | 10279 | 2158 |
| `NumberFields.mem_star_place` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 55 | 0 | 55 | 55 | 2895 | 1364 |
| `MatrixAlgebra.mem_U` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 53 | 0 | 53 | 46 | 7396 | 1531 |

### instance（New・Main と Lib）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `NumberFields.CMType.toNumberField` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 7621 | 6692 | 929 | 7620 | 10445 | 3288 |
| `NumberFields.CMType.toIsCMField` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 6130 | 5124 | 1006 | 6130 | 10121 | 3255 |
| `UnitaryGroups.instGroupGf` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 3178 | 2330 | 848 | 3127 | 6684 | 1567 |
| `NumberFields.ThePrime.toFact` | NumberTheory.NumberFields.General.Algebra.AdicCompletion | 2830 | 2621 | 209 | 2828 | 3291 | 116 |
| `MatrixAlgebra.Shape.fintypeIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2674 | 2515 | 159 | 2666 | 3099 | 87 |
| `NumberFields.instStarRing𝔸f` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 2644 | 1314 | 1330 | 2632 | 9431 | 2097 |
| `MatrixAlgebra.Shape.decEqIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2622 | 2445 | 177 | 2616 | 3081 | 80 |
| `CyclotomicTower.Parameters.instFieldE` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 2387 | 1960 | 427 | 2377 | 3320 | 2892 |
| `NumberFields.isIntegral_rat` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 1666 | 1182 | 484 | 1663 | 11584 | 3275 |
| `NumberFields.instFieldΩ` | NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs | 1563 | 1499 | 64 | 1558 | 5229 | 2902 |
| `CyclotomicTower.Parameters.instCMTypeE` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces | 1544 | 1171 | 373 | 1540 | 3183 | 2877 |
| `NumberFields.instFieldResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1537 | 988 | 549 | 1529 | 10432 | 2190 |
| `Weil.WeilData.toWeilArithmeticData` | AutomorphicTheory.Weil.WeilData | 1520 | 1125 | 395 | 1519 | 3448 | 1232 |
| `New.Data.instNumberFieldE` | New.Setting.Data | 1459 | 988 | 471 | 1455 | 2195 | 2182 |
| `NumberFields.CMType.toPlaceEmbedding` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 1334 | 582 | 752 | 1334 | 8695 | 2236 |
| `NumberFields.instDecidableEqInfinitePlace_numberTheory` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 1246 | 635 | 611 | 1246 | 6518 | 3035 |
| `NumberFields.EmbeddedNumberField.toAlgebra` | NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion | 1198 | 1121 | 77 | 1172 | 2901 | 1135 |
| `MatrixAlgebra.instContinuousAddComplex_foundations` | Foundations.LinearAlgebra.General.Topology | 1167 | 278 | 889 | 1167 | 8139 | 3045 |
| `PadicHodge.Period.instCommRingOFlat` | GaloisRepresentations.PadicHodge.PeriodRings.Ainf | 1163 | 920 | 243 | 1075 | 1915 | 50 |
| `Weil.instNormedAddCommGroup𝒮` | AutomorphicTheory.Weil.Construction.AdelicRepresentation | 1149 | 861 | 288 | 1108 | 2083 | 748 |
| `Weil.instNormedSpaceComplex𝒮` | AutomorphicTheory.Weil.Construction.AdelicRepresentation | 1138 | 851 | 287 | 1099 | 2081 | 748 |
| `MatrixAlgebra.instMeasurableSpaceMatrix_foundations` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 1116 | 720 | 396 | 1114 | 5178 | 992 |
| `New.Data.instIsCMFieldE` | New.Setting.Data | 1029 | 737 | 292 | 1029 | 1897 | 1887 |
| `NumberFields.EmbeddedNumberField.toNumberField` | NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion | 952 | 779 | 173 | 918 | 2832 | 1137 |
| `NumberFields.instInvolutiveStarFinPlace` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 886 | 363 | 523 | 884 | 8069 | 2086 |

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
| `NumberFields.CMType` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 6658 | 6615 | 43 | 6654 | 10528 | 3290 |
| `NumberFields.𝔸f` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 5505 | 4217 | 1288 | 5404 | 10482 | 2134 |
| `NumberFields.FinPlace` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces | 4781 | 4027 | 754 | 4770 | 11828 | 2373 |
| `UnitaryGroups.Gf` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 3641 | 3023 | 618 | 3572 | 6684 | 1567 |
| `CyclotomicTower.Parameters` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 3411 | 3410 | 1 | 3378 | 3429 | 2941 |
| `MatrixAlgebra.Shape` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 3240 | 3200 | 40 | 3215 | 4548 | 1323 |
| `NumberFields.ThePrime` | NumberTheory.NumberFields.General.Algebra.AdicCompletion | 3044 | 3032 | 12 | 3038 | 3339 | 116 |
| `MatrixAlgebra.Shape.ϱ` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2964 | 2692 | 272 | 2949 | 4490 | 1316 |
| `MatrixAlgebra.Shape.κ` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2872 | 2605 | 267 | 2857 | 4460 | 1319 |
| `UnitaryGroups.Space` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 2845 | 2745 | 100 | 2833 | 6189 | 1485 |
| `MatrixAlgebra.Shape.MiddleIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2799 | 2546 | 253 | 2786 | 4429 | 1315 |
| `MatrixAlgebra.U` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 2701 | 1530 | 1171 | 2673 | 8906 | 1614 |
| `MatrixAlgebra.Shape.BesselIndex` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 2682 | 2594 | 88 | 2670 | 4396 | 1315 |
| `MatrixAlgebra.USign` | Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups | 2348 | 1754 | 594 | 2348 | 6387 | 1441 |
| `NumberFields.𝔸` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 2328 | 1530 | 798 | 2323 | 8320 | 2019 |
| `Weil.WeilData` | AutomorphicTheory.Weil.WeilData | 2108 | 2096 | 12 | 2104 | 3664 | 1250 |
| `UnitaryGroups.GInf` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 2050 | 1595 | 455 | 2031 | 5872 | 1430 |
| `UnitaryGroups.G` | Representations.UnitaryGroups.Adelic.Unitary.Defs | 1971 | 1653 | 318 | 1954 | 5750 | 1402 |
| `NumberFields.LocField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1639 | 1110 | 529 | 1604 | 10860 | 2198 |
| `NumberFields.Ω` | NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs | 1564 | 1501 | 63 | 1558 | 5230 | 2902 |
| `NumberFields.ResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1559 | 1028 | 531 | 1549 | 10433 | 2190 |
| `PoincareMap.BesselSeriesData` | KeyTheorems.PoincareMap.Data.FillingDataAndTerms | 1445 | 1442 | 3 | 1295 | 1534 | 73 |
| `NumberFields.Ô` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic | 1407 | 764 | 643 | 1372 | 10086 | 2127 |
| `MatrixAlgebra.Shape.Form.splitGram` | Foundations.LinearAlgebra.General.Groups.BesselGroups | 1318 | 870 | 448 | 1316 | 2987 | 80 |
| `Weil.𝒮` | AutomorphicTheory.Weil.Construction.AdelicRepresentation | 1229 | 998 | 231 | 1173 | 2085 | 748 |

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
| 1 | `New.grh` | 28586 | `New.eventually_primeRemainder_le_rpow` | 100 | Lib.Analytic.QuadraticTwist 35、Lib.Analytic.DirichletTheta 34、Lib.Analytic.PolyaVinogradov 9、Lib.Analytic.Landau 7 ほか |
| 2 | `New.eventually_primeRemainder_le_rpow` | 28485 | `New.eventually_primeRemainder_natCast_le` | 3 | New.OneSidedBound 3 |
| 3 | `New.eventually_primeRemainder_natCast_le` | 28481 | `New.Data.primeRemainder_le` | 200 | New.NumberTheory.DataExistence.Existence 67、New.NumberTheory.DataExistence.PrimeWindowNorms 24、New.NumberTheory.DataExistence.DataScales 19、NumberTheory.ClassField.Analytic.PrimeNumberTheorem.LFunctionGrowth 18 ほか |
| 4 | `New.Data.primeRemainder_le` | 28280 | `New.star_inequality` | 14 | New.NumberTheory.PrimeSums.PrimeSumRemainder 9、NumberTheory.ClassField.NumberTheory.Zeros.PrimeError 4、NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces 1 |
| 5 | `New.star_inequality` | 28265 | `New.Data.integral_forms_long_of_targetIndexNorm_le` | 6612 | KeyTheorems.PoincareMap.Data.FillingDataAndTerms 149、KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic 93、KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups 93、AutomorphicTheory.ThetaLift.EdgePairs.NeighbourLattice 91 ほか |
| 6 | `New.Data.integral_forms_long_of_targetIndexNorm_le` | 21652 | `New.exists_isRegularFamily` | 3658 | New.LowerBound.GridPaths.PathData 104、New.LowerBound.ComparisonGeometry.GluedLattices 72、New.LowerBound.ComparisonGeometry.ComparisonData 66、New.LowerBound.AuxiliaryForms.TurnedPathData 60 ほか |
| 7 | `New.exists_isRegularFamily` | 17993 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 5 | NumberTheory.ProductFormula.PrimePadicIso 3、New.LowerBound.RegularFamily.Statement 2 |
| 8 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 17987 | `New.Selmer.denominatorLe_range_goodLift` | 3414 | KeyTheorems.GoodTwists.Selmer.SelmerData 76、AutomorphicTheory.ThetaFunction.CM.Sigma.ThetaSections 66、NumberTheory.NumberFields.General.NumberTheory.GaussValuation 57、AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaDictionary 57 ほか |
| 9 | `New.Selmer.denominatorLe_range_goodLift` | 14572 | `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` | 1149 | AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LineStabiliser 82、AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CoprimeFactors 57、Representations.DiscreteSeries.Character.WeylCharacterFormula 46、AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.FibreIntegral 46 ほか |
| 10 | `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` | 13422 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 34 | Foundations.PowerSeries.General.Algebra.SeriesBounds 7、KeyTheorems.GoodTwists.Denominators.DenominatorBound 5、AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge 4、Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel 4 ほか |
| 11 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData` | 13387 | `GoodTwists.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` | 2057 | GaloisRepresentations.PadicHodge.Kisin.Modules 93、GaloisRepresentations.PadicHodge.Kisin.FrameTheorem 81、Representations.FiniteGL.Green.HallAlgebra 74、New.Setting.Sizes.Magnitudes 71 ほか |
| 12 | `GoodTwists.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForm` | 11329 | `GoodTwists.Selmer.exists_taylorWilesPlaces_hasRootChain` | 921 | KeyTheorems.GoodTwists.AuxiliaryHecke.OnePrime 69、KeyTheorems.GoodTwists.AuxiliaryHecke.TiedTraces 48、KeyTheorems.GoodTwists.Ribet.TiedRows 47、GaloisRepresentations.PadicHodge.Kisin.CrystallineDuality 44 ほか |
| 13 | `GoodTwists.Selmer.exists_taylorWilesPlaces_hasRootChain` | 10407 | `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 435 | GaloisRepresentations.Selmer.ClassField.GreenbergWiles.Relations 50、KeyTheorems.GoodTwists.PrimeTriangles.TrianglePrimes 42、KeyTheorems.GoodTwists.PrimeTriangles.MaximalRealGalois 41、KeyTheorems.GoodTwists.PrimeTriangles.KummerMaps 41 ほか |
| 14 | `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 9971 | `GoodTwists.Selmer.eventually_exists_hasRootChain` | 27 | GaloisRepresentations.Selmer.GaloisRep.TaylorWiles 12、KeyTheorems.GoodTwists.Denominators.HeckeStrings 5、NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters 3、KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces 2 ほか |
| 15 | `GoodTwists.Selmer.eventually_exists_hasRootChain` | 9943 | `GoodTwists.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 13 | KeyTheorems.GoodTwists.Denominators.HeckeStrings 8、GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 3、KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses 1、GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules 1 |
| 16 | `GoodTwists.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 9929 | `GoodTwists.Selmer.isRoot_hecke_chain` | 0 |  |
| 17 | `GoodTwists.Selmer.isRoot_hecke_chain` | 9928 | `Selmer.Patching.Isotypic.attached_galRep` | 84 | AutomorphicTheory.AutomorphicForm.LocalGL.Iwahori.HeckeDegrees 26、AutomorphicTheory.AutomorphicForm.LocalGL.SphericalChainLemma 18、AutomorphicTheory.ThetaLift.DescentPair.Basic 9、GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.LocalFormTypes 7 ほか |
| 18 | `Selmer.Patching.Isotypic.attached_galRep` | 9843 | `Selmer.Patching.Isotypic.exists_attached` | 2 | GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 2 |
| 19 | `Selmer.Patching.Isotypic.exists_attached` | 9840 | `Selmer.GaloisRep.sphericalCompat_std` | 9 | GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 9 |
| 20 | `Selmer.GaloisRep.sphericalCompat_std` | 9830 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.Selmer.GaloisRep.exists_attached_mul_prod_X_sub_C` | 38 | NumberTheory.ClassField.HeckeCharacter.Basic 28、GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks 8、GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations 1、GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations 1 |
| 21 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.Selmer.GaloisRep.exists_attached_mul_prod_X_sub_C` | 9791 | `Selmer.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 2537 | Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting 119、AutomorphicTheory.Weil.Construction.FiniteMultiplier 91、AutomorphicTheory.Weil.HeisenbergRepresentation.HeisenbergModel 87、AutomorphicTheory.Weil.Construction.AdelicRepresentation 86 ほか |
| 22 | `Selmer.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 7253 | `Selmer.GaloisRep.avatarCompatAt_of_isSplit` | 3 | NumberTheory.ClassField.Local.ArtinMap 2、GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeAvatarCompatibility 1 |
| 23 | `Selmer.GaloisRep.avatarCompatAt_of_isSplit` | 7249 | `Selmer.GaloisRep.sphericalCompat_of_odd` | 50 | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels 16、GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations 10、NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters 4、Representations.UnitaryGroups.Adelic.Unitary.Defs 3 ほか |
| 24 | `Selmer.GaloisRep.sphericalCompat_of_odd` | 7198 | `Selmer.GaloisRep.sphericalCompat_of_split` | 419 | GaloisRepresentations.Selmer.GaloisRep.BaseChange.CongruenceLevelMatching 46、GaloisRepresentations.Selmer.GaloisRep.BaseChange.PrimeDegreeTransfer 46、GaloisRepresentations.Selmer.GaloisRep.BaseChange.CommutingHeckeFamilies 41、GaloisRepresentations.Selmer.GaloisRep.BaseChange.TwistedTraceIdentity 41 ほか |
| 25 | `Selmer.GaloisRep.sphericalCompat_of_split` | 6778 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.exists_rep_of_free_weight` | 375 | NumberTheory.NumberFields.General.Groups.TameHilbert90 51、Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases 40、AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms 21、GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase 20 ほか |
| 26 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.exists_rep_of_free_weight` | 6402 | `Selmer.GaloisRep.exists_rep_of_cuspidal_type` | 20 | GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase 12、AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms 3、GaloisRepresentations.Selmer.GaloisRep.Main.WeightCongruence 2、NumberTheory.NumberFields.ClassField.Places.ValuationSubrings 1 ほか |
| 27 | `Selmer.GaloisRep.exists_rep_of_cuspidal_type` | 6381 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.Selmer.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 288 | GaloisRepresentations.PadicHodge.Kisin.PeriodMatrixBasis 46、GaloisRepresentations.Selmer.GaloisRep.Main.TraceLimit 33、GaloisRepresentations.Selmer.PadicHodge.Limit.CrystallineLimit 24、GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations 23 ほか |
| 28 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.Selmer.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 6092 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.Selmer.GaloisRep.exists_padicRep_of_pel` | 1168 | GaloisRepresentations.Existence.Shimura.TraceFormula.MarkedDefiniteSums 61、NumberTheory.ClassField.GaloisCohomology.ContinuousCocycles 53、NumberTheory.NumberFields.Adelic.Hecke.ClassSums 42、GaloisRepresentations.PadicHodge.Characters 39 ほか |
| 29 | `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SeedRepresentation.0.Selmer.GaloisRep.exists_padicRep_of_pel` | 4923 | `Existence.Variety.Model.exists_galois_rep` | 1445 | GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori 106、AutomorphicTheory.ThetaFunction.Shimura.ComplexTheta.AppellHumbertData 65、GaloisRepresentations.Existence.Shimura.ThetaFamilies.ThetaFamilyRigidity 54、GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily 52 ほか |
| 30 | `Existence.Variety.Model.exists_galois_rep` | 3477 | `Existence.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 511 | GaloisRepresentations.PadicHodge.KummerCharts.Charts 75、GaloisRepresentations.Existence.PadicComparison.Crystalline.ComparisonMap 45、GaloisRepresentations.Existence.PadicComparison.ToricTower 39、Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm 38 ほか |
| 31 | `Existence.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 2965 | `Existence.Variety.Model.isNullHecke_mul_of_kills_weight` | 342 | GaloisRepresentations.PadicHodge.PeriodRings.CrystallineRings 82、NumberTheory.NumberFields.ClassField.Places.LocalFields 34、NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs 32、GaloisRepresentations.PadicHodge.PeriodRings.DeRhamPeriods 27 ほか |
| 32 | `Existence.Variety.Model.isNullHecke_mul_of_kills_weight` | 2622 | `Existence.Variety.exists_hasHodgeTateWeight` | 1093 | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic 98、GaloisRepresentations.Existence.General.Geometry.LineBundles 78、GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbol 53、GaloisRepresentations.Existence.General.Geometry.ProjectiveSpace 46 ほか |
| 33 | `Existence.Variety.exists_hasHodgeTateWeight` | 1528 | `Existence.Variety.exists_period_map` | 181 | GaloisRepresentations.Existence.PadicComparison.HodgeTate.Map 41、GaloisRepresentations.Existence.PadicComparison.Primitive.GenericFibre 30、GaloisRepresentations.Existence.General.Geometry.EtaleCharts 25、GaloisRepresentations.Existence.Cohomology.Hodge.Site 18 ほか |
| 34 | `Existence.Variety.exists_period_map` | 1346 | `Existence.Variety.finite_padic_cohomology` | 74 | GaloisRepresentations.Existence.PadicComparison.Completion 15、GaloisRepresentations.Existence.PadicComparison.Primitive.Periods 15、GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients 11、NumberTheory.NumberFields.General.Algebra.AdicCompletion 8 ほか |
| 35 | `Existence.Variety.finite_padic_cohomology` | 1271 | `Existence.Variety.finite_and_primitive_comparison` | 27 | GaloisRepresentations.Existence.PadicComparison.Completion 7、NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs 5、GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology 3、GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness 3 ほか |
| 36 | `Existence.Variety.finite_and_primitive_comparison` | 1243 | `Existence.Variety.hasLineFormula_locallyConstant` | 137 | GaloisRepresentations.Existence.PadicComparison.Duality.LineIntegration 42、GaloisRepresentations.Existence.PadicComparison.Duality.GoodPairs 24、GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes 9、GaloisRepresentations.Existence.General.Geometry.EtaleCharts 8 ほか |
| 37 | `Existence.Variety.hasLineFormula_locallyConstant` | 1105 | `Existence.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 341 | GaloisRepresentations.PadicHodge.PeriodRings.Ainf 60、GaloisRepresentations.Existence.PadicComparison.Descent.AlmostDescent 38、GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine 36、GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory 33 ほか |
| 38 | `Existence.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 763 | `Existence.Variety.etaOneClass_residueTest_bot_eq_zero` | 161 | GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass 35、GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories 26、GaloisRepresentations.Existence.Cohomology.Hodge.CupProduct 21、GaloisRepresentations.Existence.Cohomology.Hodge.LerayHirsch 17 ほか |
| 39 | `Existence.Variety.etaOneClass_residueTest_bot_eq_zero` | 601 | `Existence.Variety.isDetectedAtPoints_projLine` | 118 | GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass 27、GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories 22、GaloisRepresentations.Existence.Cohomology.Hodge.CupProduct 21、GaloisRepresentations.Existence.Cohomology.Etale.FunctorTensor 11 ほか |
| 40 | `Existence.Variety.isDetectedAtPoints_projLine` | 482 | `Existence.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 5 | GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass 4、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 1 |
| 41 | `Existence.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 476 | `Existence.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 27 | GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories 15、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 6、GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 2、GaloisRepresentations.Existence.General.Geometry.AlgebraPoints 1 ほか |
| 42 | `Existence.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 448 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 4 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 3、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 1 |
| 43 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 443 | `Existence.Variety.IsProperOver.injective_map_residue` | 3 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 3 |
| 44 | `Existence.Variety.IsProperOver.injective_map_residue` | 439 | `Existence.Variety.IsProperOver.proper_base_change` | 5 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 2、GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 2、GaloisRepresentations.Existence.Cohomology.Etale.Basic 1 |
| 45 | `Existence.Variety.IsProperOver.proper_base_change` | 433 | `Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 4 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 3、Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains 1 |
| 46 | `Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 428 | `Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 1 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 1 |
| 47 | `Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 426 | `Existence.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 3 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 2、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 1 |
| 48 | `Existence.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 422 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 77 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting 29、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts 17、Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed 9、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 7 ほか |
| 49 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 344 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 16 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting 11、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 3、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem 2 |
| 50 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 327 | `Existence.Variety.IsCohomDense.of_affine_cover` | 51 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace 35、Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed 6、GaloisRepresentations.Existence.General.Geometry.ProperFunctors 4、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting 3 ほか |
| 51 | `Existence.Variety.IsCohomDense.of_affine_cover` | 275 | `Existence.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 4 | GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 2、GaloisRepresentations.Existence.Cohomology.Etale.Basic 1、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 1 |
| 52 | `Existence.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 270 | `Existence.Variety.IsTestCohomEquiv.of_connected` | 51 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 24、GaloisRepresentations.Existence.Cohomology.Etale.Basic 9、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 5、GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 4 ほか |
| 53 | `Existence.Variety.IsTestCohomEquiv.of_connected` | 218 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.Existence.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 19 | GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 10、GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 7、GaloisRepresentations.Existence.Cohomology.Etale.Basic 1、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 1 |
| 54 | `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.Existence.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 198 | `Existence.Variety.TestCohomology.mayer_vietoris_bijective` | 13 | GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors 7、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 5、GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits 1 |
| 55 | `Existence.Variety.TestCohomology.mayer_vietoris_bijective` | 184 | `Existence.Variety.HasPartitions.eq_zero_of_zero_ring` | 35 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 12、GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors 5、Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed 5、GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings 4 ほか |
| 56 | `Existence.Variety.HasPartitions.eq_zero_of_zero_ring` | 148 | `Existence.Variety.H.push_bijective_of_points` | 3 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 3 |
| 57 | `Existence.Variety.H.push_bijective_of_points` | 144 | `Existence.Variety.Comparison.HasUniversalPoints.isBijective` | 1 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 1 |
| 58 | `Existence.Variety.Comparison.HasUniversalPoints.isBijective` | 142 | `Existence.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 0 |  |
| 59 | `Existence.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 141 | `Existence.Variety.Comparison.isBijective_of_fibres` | 13 | GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 10、GaloisRepresentations.Existence.Cohomology.Etale.Basic 3 |
| 60 | `Existence.Variety.Comparison.isBijective_of_fibres` | 127 | `Existence.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 37 | GaloisRepresentations.Existence.Cohomology.Etale.Basic 13、GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 9、GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 5、GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors 4 ほか |
| 61 | `Existence.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 89 | `Existence.Variety.Comparison.devissage` | 34 | GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons 15、GaloisRepresentations.Existence.Cohomology.Etale.Basic 14、GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations 2、GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 2 ほか |
| 62 | `Existence.Variety.Comparison.devissage` | 54 | `Existence.Variety.LongExactSeq.Hom.five_lemma` | 22 | GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations 8、GaloisRepresentations.Existence.Cohomology.Etale.Basic 6、GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 4、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 2 ほか |
| 63 | `Existence.Variety.LongExactSeq.Hom.five_lemma` | 31 | `Existence.Variety.LongExactSeq.Hom.four_lemma` | 2 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 1、GaloisRepresentations.Existence.General.Algebra.FunctorConstructions 1 |
| 64 | `Existence.Variety.LongExactSeq.Hom.four_lemma` | 28 | `Existence.Variety.LongExactSeq.Hom.rotate` | 9 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 9 |
| 65 | `Existence.Variety.LongExactSeq.Hom.rotate` | 18 | `Existence.Variety.LongExactSeq.rotateMap` | 4 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 4 |
| 66 | `Existence.Variety.LongExactSeq.rotateMap` | 13 | `Existence.Variety.LongExactSeq.rotate` | 0 |  |
| 67 | `Existence.Variety.LongExactSeq.rotate` | 12 | `Existence.Variety.LongExactSeq.exact_g_delta` | 4 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 4 |
| 68 | `Existence.Variety.LongExactSeq.exact_g_delta` | 7 | `Existence.Variety.LongExactSeq.δ` | 2 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 2 |
| 69 | `Existence.Variety.LongExactSeq.δ` | 4 | `Existence.Variety.LongExactSeq.A` | 1 | GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences 1 |
| 70 | `Existence.Variety.LongExactSeq.A` | 2 | `Existence.Variety.LongExactSeq` | 0 |  |
| 71 | `Existence.Variety.LongExactSeq` | 1 | （ここで枝分かれ） | 0 |  |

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
- def `ClassField.lambdaKSum`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- def `ClassField.primeRemainder`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- thm `ClassField.primeRemainder_eq_sum`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- thm `ClassField.primeRemainder_eq_sum_posPart`（NumberTheory.ClassField.NumberTheory.Zeros.PrimeError）
- thm `CyclotomicTower.Parameters.placeClass_placeOfInt_eq_neg_one_iff`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces）

</details>

<details><summary>段 7 `New.exists_isRegularFamily` で新しく加わる 5 宣言</summary>

- inductive `New.Data.HasCoprimeModuliAndInverseRatioBounds`（New.LowerBound.RegularFamily.Statement）
- inductive `New.Data.HasPrimewiseTwistBounds`（New.LowerBound.RegularFamily.Statement）
- inductive `ProductFormula.PrimePadicIso`（NumberTheory.ProductFormula.PrimePadicIso）
- def `ProductFormula.PrimePadicIso.iso`（NumberTheory.ProductFormula.PrimePadicIso）
- def `ProductFormula.PrimePadicIso.prime`（NumberTheory.ProductFormula.PrimePadicIso）

</details>

<details><summary>段 10 `New.Selmer.denominatorLe_projectionDenominatorValuationBound_of_admissibleData` で新しく加わる 34 宣言</summary>

- thm `AutomorphicForm.LevelPlaces.LevelForm.inner_eq_stdClassSum`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms）
- thm `AutomorphicForm.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- thm `AutomorphicForm.gramForm_mem_embValRing`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- thm `AutomorphicForm.map_inv_weightEmbedding_comp_conj`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- thm `AutomorphicForm.weylGramOver_mul_weylRep`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge）
- def `ThetaLift.Selmer.ClearsProjectionAt`（AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators）
- def `ThetaLift.Selmer.DenominatorLe`（AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators）
- thm `FormalSeries.exists_eval_ne_zero_on_grid`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `FormalSeries.exists_integralGridIndex`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `FormalSeries.exists_val_coeff_le_val_eval`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- def `FormalSeries.integralEvalPointOfGrid`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- def `FormalSeries.valuationNormalizedPolynomial`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
- thm `FormalSeries.valuationNormalizedPolynomial_spec`（Foundations.PowerSeries.General.Algebra.SeriesBounds）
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
- thm `NumberFields.smul_classSum_mem`（NumberTheory.NumberFields.Adelic.Hecke.ClassSums）
- thm `NumberFields.adeleExtension_star`（NumberTheory.NumberFields.ClassField.Places.ValuationSubrings）
- thm `NumberFields.ellVal_le_ellVal`（NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation）
- thm `NumberFields.ellVal_le_iff`（NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation）
- thm `SchurModule.fillingMatrixOver_mul_schur`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- def `SchurModule.minorsMatrix`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- thm `SchurModule.minorsMatrix_transpose`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- thm `SchurModule.rowSubst_fillingPoly`（Representations.SchurModule.General.LinearAlgebra.SchurModule.TensorModel）
- thm `SchurModule.weylGramOver_mul_schur`（Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylKernel）

</details>

<details><summary>段 14 `GoodTwists.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` で新しく加わる 27 宣言</summary>

- thm `Selmer.Patching.Isotypic.iSupIndep_val`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- inductive `Selmer.Patching.BaseLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.Eigensystem`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.FormOfLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.IsOffLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.TypedForm`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `Selmer.Patching.BaseLevel.eventually_isOffLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `Selmer.Patching.BaseLevel.exists_level`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `Selmer.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleAlgebraicFormFormOfLevel`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.instFintypeElemIsotypicEigensystem`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.places`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `Selmer.Patching.BaseLevel.repOff`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- thm `Selmer.Patching.Isotypic.eventually_le_eigenformAt_of_fg`（GaloisRepresentations.Selmer.GaloisRep.TaylorWiles）
- def `GoodTwists.IsAuxiliary`（KeyTheorems.GoodTwists.Auxiliary.PrimeSets）
- thm `GoodTwists.Selmer.eventually_one_le_norm_charpoly_eval_one`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.eventually_rootAvoidingIndex_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.rootAvoidingIndex`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- thm `GoodTwists.Selmer.rootAvoidingIndex_spec`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.rootAvoidingIndices`（KeyTheorems.GoodTwists.Denominators.HeckeStrings）
- def `GoodTwists.Selmer.IsWeakLift`（KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces）
- thm `GoodTwists.Selmer.auxTwist_eq_one_of_mem_inertiaAbove`（KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces）
- thm `CyclotomicTower.IsFromU1.eq_one_of_mem_inertiaAbove`（NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters）
- thm `CyclotomicTower.Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove`（NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters）
- inductive `CyclotomicTower.IsFromU1`（NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters）
- thm `CyclotomicTower.IsFromU1.exists_ideleChar`（NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters）
- thm `CyclotomicTower.IsFromU1.isLocallyConstant`（NumberTheory.CyclotomicTower.ClassField.Global.NormOneCharacters）
- def `NumberFields.placesDividing`（NumberTheory.NumberFields.ClassField.Places.Ideles）

</details>

<details><summary>段 15 `GoodTwists.Selmer.eventually_exists_hasRootChain` で新しく加わる 13 宣言</summary>

- def `Selmer.Patching.EllAdicIntegers`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.Patching.instAlgebraEllAdicIntegersComplex`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.Patching.instCommRingEllAdicIntegers`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.cyclotomicInv`（GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules）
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

<details><summary>段 18 `Selmer.Patching.Isotypic.attached_galRep` で新しく加わる 2 宣言</summary>

- thm `Selmer.Patching.Isotypic.attached_galRep_of_exists`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.Patching.Isotypic.galRep`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 19 `Selmer.Patching.Isotypic.exists_attached` で新しく加わる 9 宣言</summary>

- def `Selmer.Patching.EigenformAt`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.Patching.Isotypic`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `Selmer.Patching.Isotypic.exists_heckeEigenvalues`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.Patching.Isotypic.heckeEigenvalues`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- def `Selmer.Patching.Isotypic.heckePolyAt`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `Selmer.Patching.Isotypic.isEigenform`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `Selmer.Patching.Isotypic.mem_iff_eventually`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `Selmer.Patching.hasHeckePolyAt_of_mem_eigenformAt`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.Selmer.Patching.mem_eigenformAt_iff`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 20 `Selmer.GaloisRep.sphericalCompat_std` で新しく加わる 38 宣言</summary>

- thm `PadicHodge.norm_coeff_le_of_mul_monic`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- def `ClassField.AlgHeckeChar.heckeChar`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `ClassField.AutChar.exists_pair_heckeCoeff_ne`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `PadicHodge.GaloisRep.Attached.exists_attached_of_mul_prod`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `PadicHodge.GaloisRep.Attached.of_trace_sub`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `PadicHodge.GaloisRep.Attached.tendsto_trace_sub`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `PadicHodge.GaloisRep.PolyKillsAt.of_mul_of_isCoprime`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `Selmer.GaloisRep.isGoodAt_hasJumpsAt_of_trace_eq_sub`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks.0.PadicHodge.GaloisRep.PolyKillsAt.add`（GaloisRepresentations.Selmer.GaloisRep.Main.AllRanks）
- thm `MatrixAlgebra.IsTraceNondeg.exists_cancel_chars`（GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations）
- thm `ClassField.AutChar.HasWeight.exists_pow_eq_prod`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.AutChar.eq_of_mem_integralU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.AutChar.exists_hasWeight_of_prod_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.AutChar.integralWeightHom`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.AutChar.norm_one_and_continuous_of_weightFormula`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.AutChar.ofComplexHom`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.AutChar.ofIntegralWeightExtension`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.AutChar.ofIntegralWeightExtension_spec`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.AutChar.ofWeightFormula`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.AutChar.ofWeightFormula_spec`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.AutChar.weightConditions_of_extension`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.divStar_principalIdele_mem_sup`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.exists_mk_divStar_eq`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.exists_snd_div_divStar_finIdeleIncl_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.finite_u1_classGroup`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.isOpen_integralU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.mem_integralU1_of_snd_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.norm_map_unitary`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.pow_torsionOrder_eq_one`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.rationalAdeleEquiv`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.rationalAdeleEquiv_symm_mem_unitary`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.rationalU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.reduceAt_eq_one_of_mem_integralU1`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.snd_div_divStar_finIdeleIncl_eq_one_of_mul_star_eq`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `ClassField.toAdele_unitaryOfRationalAdele`（NumberTheory.ClassField.HeckeCharacter.Basic）
- def `ClassField.unitaryOfRationalAdele`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `_private.NumberTheory.ClassField.HeckeCharacter.Basic.0.ClassField.mem_integralU1_iff`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `_private.NumberTheory.ClassField.HeckeCharacter.Basic.0.ClassField.reduceAt_eq_one_iff`（NumberTheory.ClassField.HeckeCharacter.Basic）

</details>

<details><summary>段 22 `Selmer.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` で新しく加わる 3 宣言</summary>

- thm `Selmer.GaloisRep.avatar_baseChange`（GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeAvatarCompatibility）
- thm `NumberFields.IsPlaceOver.exists_localArtin_eq`（NumberTheory.ClassField.Local.ArtinMap）
- thm `NumberFields.IsPlaceOver.localArtin_localNorm`（NumberTheory.ClassField.Local.ArtinMap）

</details>

<details><summary>段 23 `Selmer.GaloisRep.avatarCompatAt_of_isSplit` で新しく加わる 50 宣言</summary>

- thm `AutomorphicForm.deltaForm_apply`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms）
- def `AutomorphicForm.freeLevelEquiv`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `AutomorphicForm.sum_deltaForm_apply_rep`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `AutomorphicForm.heckeGL_dual`（AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL）
- thm `AutomorphicForm.scalar_mul_mem_basicDoubleCoset_iff`（AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL）
- thm `AutomorphicForm.heckeSplit_dual`（AutomorphicTheory.AutomorphicForm.Weil.Unramified.SplitHecke）
- def `Weil.scalarFin`（AutomorphicTheory.Weil.DualPair.FiniteAction）
- thm `PadicHodge.GaloisRep.IsFiniteTypeAt.twist`（GaloisRepresentations.PadicHodge.Characters）
- thm `PadicHodge.GaloisRep.localConditions_twist`（GaloisRepresentations.PadicHodge.Characters）
- thm `AutomorphicForm.HasHeckePolyAt.rightRegular_ofSplitPlace_scalar`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.GaloisRep.Attached.exists_det_eq_avatar`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- inductive `PadicHodge.IsRankOneCharacter`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.IsRankOneCharacter.apply_locIdele`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.IsRankOneCharacter.apply_uniformizer`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.IsRankOneCharacter.type_eq`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.apply_mul_scalarFin_divStar_principalIdele`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.continuous_scalarFin_divStar`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.exists_character_of_eigenvalues`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `PadicHodge.scalarFin_divStar_locIdele`（GaloisRepresentations.PadicHodge.GaloisRep.Main.AttachedRepresentations）
- thm `ClassField.AlgHeckeChar.avatar_frob`（GaloisRepresentations.PadicHodge.HeckeAvatars.Characters）
- thm `ClassField.AlgHeckeChar.eventually_avatar_frob`（GaloisRepresentations.PadicHodge.HeckeAvatars.Characters）
- thm `Selmer.GaloisRep.exists_eigenform_rank_one`（GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeAvatarCompatibility）
- thm `ClassField.exists_monoidHom_extend`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- def `ClassField.quotientCharacterPullback`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- thm `ClassField.quotientCharacterPullback_spec`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- thm `NumberFields.QZ.exists_extend`（NumberTheory.ClassField.GaloisCohomology.ProfiniteCharacters）
- def `ClassField.divStar`（NumberTheory.ClassField.HeckeCharacter.Basic）
- thm `NumberFields.IsPlaceOver.exists_localArtin_eq_of_isFrob`（NumberTheory.ClassField.Local.ArtinMap）
- def `ClassField.instDivisibleByDiscreteUnitsInt`（NumberTheory.ClassField.Places.KummerCyclicClasses）
- def `UnitaryGroups.stdLevel.map`（Representations.UnitaryGroups.Adelic.Unitary.Defs）
- def `UnitaryGroups.stdLevel.reduceAt`（Representations.UnitaryGroups.Adelic.Unitary.Defs）
- thm `UnitaryGroups.stdSpace_J`（Representations.UnitaryGroups.Adelic.Unitary.Defs）
- thm `UnitaryGroups.Variety.classAut_eq_bot`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers）
- thm `UnitaryGroups.Variety.eq_one_of_reduceAt_eq_one`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers）
- thm `UnitaryGroups.inf_trivialOn_le_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.instIsLevelLevelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.isOpen_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.isOpen_principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `UnitaryGroups.levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.levelOf_le_stdLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.map_eq_one_of_mem_principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.mem_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.mem_principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.mem_prod_finPlace_iff`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `UnitaryGroups.principalLevel`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.principalLevel_le_levelOf`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.stdLevel.map_eq_one`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.stdLevel.reduceAt_eq_of_atPlace`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- thm `UnitaryGroups.stdLevel.reduceAt_eq_one_of_atPlace`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）
- def `UnitaryGroups.stdLevel.reduceFamily`（Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels）

</details>

<details><summary>段 26 `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.exists_rep_of_free_weight` で新しく加わる 20 宣言</summary>

- def `AutomorphicForm.smoothFormRep`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- def `UnitaryGroups.Space.formTranslation`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- thm `UnitaryGroups.Space.formTranslation_apply_apply_coe`（AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- thm `MatrixAlgebra.HasNoSmallRelations.const_add_mul`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `MatrixAlgebra.HasNoSmallRelations.exists_mem_jumps`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- inductive `Selmer.GaloisRep.IsPlaceApart`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `Selmer.GaloisRep.IsPlaceApart.below_eq`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `Selmer.GaloisRep.IsPlaceApart.isSplitPrimeToDisc`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `Selmer.GaloisRep.IsPlaceApart.not_inducesPlacePair`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `Selmer.GaloisRep.IsPlaceApart.placeOfEmb_eq`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- inductive `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.IsTypeLevel`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.IsTypeLevel.exists_eq_ofSplitPlace`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.IsTypeLevel.mem`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.IsTypeLevel.notMem`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- thm `_private.GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase.0.Selmer.GaloisRep.IsTypeLevel.star_notMem`（GaloisRepresentations.Selmer.GaloisRep.Main.SplitCase）
- def `Selmer.InducesPlacePair`（GaloisRepresentations.Selmer.GaloisRep.Main.WeightCongruence）
- thm `Selmer.inducesPlacePair_mk`（GaloisRepresentations.Selmer.GaloisRep.Main.WeightCongruence）
- def `NumberFields.weightEmbedding`（NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic）
- thm `NumberFields.placeOfEmb_comp_star`（NumberTheory.NumberFields.ClassField.Places.ValuationSubrings）
- inductive `UnitaryGroups.IsLevel`（Representations.UnitaryGroups.Adelic.Unitary.Defs）

</details>

<details><summary>段 34 `Existence.Variety.exists_period_map` で新しく加わる 74 宣言</summary>

- thm `Existence.Variety.Comparison.isBijective_iff_of_coeff_iso`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.ellAdicCohom`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- def `Existence.Variety.ellAdicCohom.galoisAction`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- def `Existence.Variety.ellAdicPull`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `Existence.Variety.ellAdicPull.comp`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `Existence.Variety.Comparison.IsBijective.of_mod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `Existence.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `Existence.Variety.IsCompletionBijective`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `Existence.Variety.IsCompletionBijective.of_dvd_sub_of_pow_dvd`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `Existence.Variety.algCompletion.of`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `Existence.Variety.isCompletionBijective_completion`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `Existence.Variety.moduleCompletion`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `Existence.Variety.moduleCompletionIso`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsCompleteTorsionFree.isSMulRegular_natCast`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsDerivedComplete.baseChange`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsDerivedComplete.eq_zero_of_mem_of_isSMulDivisible`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsReductionMod.comp_algebraMap`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Completion.0.Existence.Variety.exists_dvd_sub_algebraMap`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `_private.GaloisRepresentations.Existence.PadicComparison.Completion.0.Existence.Variety.partialSums`（GaloisRepresentations.Existence.PadicComparison.Completion）
- def `_private.GaloisRepresentations.Existence.PadicComparison.Completion.0.Existence.Variety.partialSums.match_1.splitter`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `Existence.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`（GaloisRepresentations.Existence.PadicComparison.Descent.CohomologyBaseChange）
- def `Existence.Variety.PadicTest.twist`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- def `Existence.Variety.algCompletion`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `Existence.Variety.isCompleteTorsionFree_completion`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- def `Existence.Variety.periodAlg`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `NumberFields.Variety.IsReductionMod.bijective_rTensor`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `NumberFields.Variety.IsReductionMod.lTensor`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `NumberFields.Variety.IsReductionMod.surjective`（GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory）
- thm `Existence.Variety.PadicTest.genericStructureMap_twist`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.GaloisWeight）
- def `Existence.Variety.ActsAsOnFrobeniusFixed`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- inductive `Existence.Variety.IsPadicPeriodMap`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- thm `Existence.Variety.instCompatibleSMulPadicIntPadicCarrier_galoisRepresentations`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- def `Existence.Variety.periodTmul`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- def `Existence.Variety.toTwistAlg`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- def `Existence.Variety.toTwistPoints`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap.0.Existence.Variety.coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed`（GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap）
- thm `Existence.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- inductive `Existence.Variety.IsPeriodRingPair`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.IsPeriodRingPair.dvd_xi`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.IsPeriodRingPair.isCompleteTorsionFree`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.IsPeriodRingPair.isUnit_tau`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.IsPeriodRingPair.pFlat_smul_eq_zero`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.exists_comp_eq_tau_smul_id`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.exists_isReductionMod_wittOfMaxIdeal`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients.0.Existence.Variety.CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients.0.Existence.Variety.mem_wittOfMaxIdeal_of_natCast_mul_mem`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `_private.GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients.0.Existence.Variety.nonempty_completion_wittOfMaxIdeal_iso`（GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients）
- thm `Existence.Variety.exists_primitive_period_comparison`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.instAlgebraPadicInt_galoisRepresentations`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `Existence.Variety.instIsScalarTowerPadicIntZMod_galoisRepresentations`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `Existence.Variety.isPerfectTorsionFree_oFlatLocConst`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.primitivePeriodMap`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `Existence.Variety.primitivePeriodMap_app_tmul`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `Existence.Variety.primitivePeriodMap_isBijective`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.wittIncludeRight`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.wittLocConst`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.wittLocConstBaseChange`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.wittLocConstCancelIso`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.wittLocConstToPeriodAlg`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- def `Existence.Variety.wittToPeriodAlg`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `NumberFields.Variety.IsReductionMod.comp_of_exact_of_comp`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `NumberFields.Variety.IsReductionMod.comp_wittLocConstBaseChange`（GaloisRepresentations.Existence.PadicComparison.Primitive.Periods）
- thm `PadicHodge.Lift.mem_wittOfMaxIdeal`（GaloisRepresentations.PadicHodge.Kisin.ArtinSchreierSequence）
- thm `PadicHodge.Lift.teichmuller_mem_wittOfMaxIdeal`（GaloisRepresentations.PadicHodge.Kisin.ArtinSchreierSequence）
- def `PadicHodge.Lift.wittOfMaxIdeal`（GaloisRepresentations.PadicHodge.Kisin.ArtinSchreierSequence）
- thm `PadicHodge.smul_coe_Cp`（GaloisRepresentations.PadicHodge.PeriodRings.AxTheorem）
- thm `NumberFields.Adic.exists_approx`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `NumberFields.Period.flat_padicInt_of_algebra_padic`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `NumberFields.Period.nsmulRange`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `NumberFields.Period.nsmulRange.mem_span_pow_smul_top_iff`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `NumberFields.Variety.IsSMulDivisible`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `NumberFields.adicMap`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `NumberFields.adicMap_algebraMap`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `NumberFields.evalₐ_adicMap`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）

</details>

<details><summary>段 35 `Existence.Variety.finite_padic_cohomology` で新しく加わる 27 宣言</summary>

- def `Existence.Variety.ModShortExact`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.piAbFunctor.π`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.ellAdicCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `Existence.Variety.exists_ellAdicCoeff_modShortExact`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `Existence.Variety.finite_H_ellAdicCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology）
- thm `Existence.Variety.H.pi_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.piAbFunctor.lift`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.piAbFunctor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `NumberFields.Variety.IsDerivedComplete.exists_apply_eq_of_approx`（GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness）
- thm `NumberFields.Variety.IsDerivedComplete.of_isAdicComplete`（GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness）
- thm `NumberFields.Variety.IsDerivedComplete.pi`（GaloisRepresentations.Existence.General.Algebra.DerivedCompleteness）
- thm `Existence.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `Existence.Variety.modShortExact_of_isReductionMod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `Existence.Variety.modShortExact_of_isSMulRegular_of_isReductionMod`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsCompleteTorsionFree.isDerivedComplete`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsDerivedComplete.cohomology`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsDerivedComplete.congr`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `NumberFields.Variety.IsDerivedComplete.of_retract`（GaloisRepresentations.Existence.PadicComparison.Completion）
- thm `PadicHodge.Variety.perfectRing_locConstAlg`（GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras）
- thm `NumberFields.instCharZeroΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- def `NumberFields.instFieldΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- thm `NumberFields.instIsAlgClosedΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- thm `NumberFields.instIsAlgebraicRatΩ`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- def `NumberFields.Ω`（NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs）
- thm `NumberFields.Variety.IsCompleteTorsionFree.complete`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- def `NumberFields.Variety.IsDerivedComplete`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `NumberFields.isAdicComplete_over_base`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）

</details>

<details><summary>段 40 `Existence.Variety.isDetectedAtPoints_projLine` で新しく加わる 5 宣言</summary>

- def `Existence.Variety.projLine`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- def `Existence.Variety.projLine.unimodularRow`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- def `Existence.Variety.projLinePow`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- def `Existence.Variety.projLineSetoid`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- thm `Existence.Variety.isProperOver_projLinePow`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 41 `Existence.Variety.IdealFamily.isDetectedAtPoints_of_proper` で新しく加わる 27 宣言</summary>

- thm `FormalSeries.nullstellensatz_exists_le_ker`（Foundations.PowerSeries.General.Algebra.MultivariatePolynomials）
- def `Existence.Variety.testOfPoint`（GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass）
- thm `Existence.Variety.IsCohomContinuous.isFilteredColimit_adjoin`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `_private.GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits.0.Existence.Variety.IsCohomContinuous.baseChange_cocone`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.IdealFamily.pullToTests`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- inductive `Existence.Variety.IsDetectedAtPoints`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `Existence.Variety.IsProperOver.isTestCohomEquiv_field_extension`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `Existence.Variety.residueTest`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.botLocusBaseChange`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.isProperOver_botLocusBaseChange`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- inductive `Existence.Variety.IdealFamily`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.IdealFamily.botLocus`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.IdealFamily.ideal`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `Existence.Variety.IdealFamily.map_eq`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.IdealFamily.whisker`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- inductive `Existence.Variety.InvertsPrime`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `Existence.Variety.InvertsPrime.isUnit_prime`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- thm `Existence.Variety.InvertsPrime.toThePrime`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.TestOver`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.TestOver.toTest`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.elementsProj`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.locConstAlong`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.onePointFunctor`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.ringOf`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.sectionLift`（GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories）
- def `Existence.Variety.CommAlg`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `Existence.Variety.CommAlg.homOfRingHom`（GaloisRepresentations.Existence.General.Geometry.AlgebraPoints）

</details>

<details><summary>段 42 `Existence.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` で新しく加わる 4 宣言</summary>

- thm `Existence.Variety.H.map_map`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.TestCohomology.map_id_apply`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.map_unitPoints_ι_add_eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.unitVanishingIdeal`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 43 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` で新しく加わる 3 宣言</summary>

- thm `Existence.Variety.TestCohomology.map_eq_zero_of_factors`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.map_unitPoints_ι_eq_zero_of_forall_dvd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.unitPoints_singleton_le_of_forall_dvd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 44 `Existence.Variety.IsProperOver.injective_map_residue` で新しく加わる 5 宣言</summary>

- def `Existence.Variety.baseChangeOf`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.baseChangeFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.baseChangeTransition`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsProperOver.baseChange`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.isProperOver_id_reprBy`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 45 `Existence.Variety.IsProperOver.proper_base_change` で新しく加わる 4 宣言</summary>

- thm `MatrixAlgebra.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_foundations`（Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains）
- thm `Existence.Variety.IsProperOver.exists_valuativeLift_hasCohomDenseImage`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsProperOver.hasCohomDenseImage_of_surjective`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsProperOver.of_isPullback`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 46 `Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` で新しく加わる 1 宣言</summary>

- thm `Existence.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 47 `Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` で新しく加わる 3 宣言</summary>

- thm `Existence.Variety.IsAcyclicOver.isCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.bijective_const_of_isDomain`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.mono_of_app_injective`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 48 `Existence.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` で新しく加わる 77 宣言</summary>

- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_matchingRootIndex`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_orderedMonicFactors`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_pow_eq`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_pow_sub_mul_eq`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `FormalSeries.Variety.IsAbsIntegrallyClosed.firstMatchingRoot`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.firstMatchingRoot_spec`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `FormalSeries.Variety.IsAbsIntegrallyClosed.powerRootPolynomial`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.powerRootPolynomial_spec`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.instIsAlgClosedResidueField_foundations`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel`（Foundations.PowerSeries.General.Algebra.MultivariatePolynomials）
- thm `Existence.Variety.exists_map_dvd_of_mem_map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsCohomContinuous.of_isRelAffine`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.IsLineChartCase`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.eventually_mem_span_closure`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.exists_common_lift_of_isIdempotentElem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.exists_eq_basicOpen_of_isClopen_of_preimage_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.exists_eq_locConstSpec_map_sub_map`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.exists_isNoetherian_pow_le_fg`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.exists_locallyConstant_eq_sub_of_pow_eq_mul`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.exists_pow_eq_mul_of_local`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.Icc_subset_Icc_union_Icc_union_Icc`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.eventually_zpow_mul_mem_range`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.exists_finset_subset_span_of_isIntegral`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.exists_locallyConstant_sub_pow_mem_of_pow_eq_one`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.exists_pow_eq_mul_of_away`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.exists_pow_le_of_mul_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.exists_pow_smul_mem_range_of_pow_succ_smul_mem_range`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.isPrimitiveRoot_map_of_isRoot_cyclotomic`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts.0.Existence.Variety.mem_span_range_zpowers_of_mem_adjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.LineCharts）
- thm `Existence.Variety.ResiduePlace.baseRingMap_mem_placeGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.exists_eq_projHom_comp_of_le_finiteValueSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.isProperOver_placeSpace`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.isRelAffine_killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.mem_fractionGraph_projHom`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.IsProperOver.isCohomContinuous`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsProperOver.isRelAffine_pointMap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsMayerVietorisExact.eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.eq_zero_of_map_eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.exists_map_eq_and_map_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.inf_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.mem_range_comap_or`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.exists_mem_extendedIdeal_dvd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.exists_valuationSubring_mem_range_comap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.isAbsIntegrallyClosed`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.isSplitting_of_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.isUnit_natCast_of_isUnit`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.map_extendedIdeal`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.range_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.exists_locallyConstant_of_fibers`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `Existence.Variety.instAlgebraSubtypeMemSubring_galoisRepresentations`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed_galoisRepresentations`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.instIsScalarTowerSubtypeMemSubring_galoisRepresentations`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `Existence.Variety.integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.integralClosureAdjoin_le_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.isAbsIntegrallyClosed_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.isIntegral_adjoin_pair_of_le_sup`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.le_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.mem_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.mem_range_algebraMap_prod_of_inf_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.isLocalization_away`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.isLocalization_away_integralClosureAdjoin`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Subring.exists_notMem_and_inv_notMem_of_not_isUnit`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Subring.isUnit_of_inv_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.ResiduePlace.baseRingMap_valueMap_mk`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `Existence.Variety.ResiduePlace.extendedIdeal_le_ker_residueValue_comp`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `Existence.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `Existence.Variety.ResiduePlace.residueValue`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- def `Existence.Variety.ResiduePlace.valueMap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `Existence.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.residueValue_apply`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `Existence.Variety.IsProperOver.valuative_cover`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `PadicHodge.Variety.exists_ringHom_of_locallyConstant`（GaloisRepresentations.PadicHodge.Cohomology.Etale.PadicTestAlgebras）
- inductive `NumberFields.ThePrime`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）
- thm `NumberFields.ThePrime.toFact`（NumberTheory.NumberFields.General.Algebra.AdicCompletion）

</details>

<details><summary>段 49 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` で新しく加わる 16 宣言</summary>

- thm `Existence.Variety.TestCohomology.mayer_vietoris_injective`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.TestCohomology.mayer_vietoris_injective_of_sub_surjective`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.Existence.Variety.map_biprod_lift_neg_biprodAddEquiv_symm`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- inductive `Existence.Variety.IsMayerVietorisExact`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.IsMayerVietorisExact.exists_eq_sub`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.IsMayerVietorisExact.exists_glue`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.eq_sup`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.left_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.lt_left`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.lt_right`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.right_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `Existence.Variety.absIntegrallyClosedSubrings.extendedIdeal`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `Existence.Variety.absIntegrallyClosedSubrings.quotientFunctor`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- def `Existence.Variety.absIntegrallyClosedSubrings.toRingHom`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.placesFiniteOn_eq_inf_of_isSplitting`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 50 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.Theorem.0.Existence.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` で新しく加わる 51 宣言</summary>

- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosedLocal.isUnit_or_isUnit_of_add_one`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosedLocal.toIsAbsIntegrallyClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosedLocal.toIsDomain`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosedLocal.toIsLocalRing`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.instIsAbsIntegrallyClosedOfIsAlgClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.instIsAbsIntegrallyClosedLocal`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- thm `FormalSeries.Variety.instIsAbsIntegrallyClosedLocalSubtypeMemValuationSubring`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- inductive `Existence.Variety.ResiduePlace`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.PlaceField`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- inductive `Existence.Variety.ResiduePlace.ValuativeLift`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.ValuativeLift.absolutely_flat`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.ValuativeLift.isAlgClosed_residueField`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.ValuativeLift.isProperOver`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.ValuativeLift.map_point_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.ValuativeLift.point`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.base_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.denominator`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.exists_algebraMap_residueField_comp_eq`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.finiteValueSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.finiteValueSubring_mem_or_inv_mem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.fractionGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.isCoprime_denominator_numerator`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.isRelAffine_placesFiniteOn`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.mem_finiteValueSubring_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.mem_fractionGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.ne_zero_of_notMem_valuationSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.numerator`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.placeGraph`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.placeGraph_map`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.placeGraph_unique`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.placeSpace`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.placeSpaceMap`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.placesFiniteOn`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.prime`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.prodValuationRing`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.projHom`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `Existence.Variety.ResiduePlace.projHom_mem_killingPlaces`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.toFieldProd`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.ResiduePlace.valuationSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace.0.Existence.Variety.ResiduePlace.exists_valuationSubring_eq_finiteValueSubring`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace）
- def `Existence.Variety.absIntegrallyClosedSubrings`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- inductive `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.absIntegrallyClosedSubrings.IsSplitting.le_or_le`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting）
- thm `Existence.Variety.isTest_of_preValuationRing`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- inductive `Existence.Variety.IsProperOver`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `Existence.Variety.IsProperOver.diagonal_closed`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `Existence.Variety.IsProperOver.ext_of_jointly_injective`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）
- thm `Existence.Variety.IsProperOver.injective_map_valuationSubring`（GaloisRepresentations.Existence.General.Geometry.ProperFunctors）

</details>

<details><summary>段 51 `Existence.Variety.IsCohomDense.of_affine_cover` で新しく加わる 4 宣言</summary>

- def `Existence.Variety.HasZariskiDescent`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.HasPartitions.hasZariskiDescent`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.IsCohomDense.inf`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `Existence.Variety.IsZariskiLocallyTop`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 52 `Existence.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` で新しく加わる 51 宣言</summary>

- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_eval₂_eq_zero`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.isAlgClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.of_isLocalization`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- inductive `FormalSeries.Variety.IsAbsIntegrallyClosedLocal`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.exists_dvd_idempotent_of_notMem`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances）
- def `Existence.Variety.HasCohomDenseImage`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.HasPartitions.exists_quotient`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsTest.exists_valuationSubring_atPrime`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsTest.localization`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsTest.pi`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.exists_associated_localization`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.locallyConstant_mem_of_indicator`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.unitPoints`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.zeroPoints`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.Comparison.bijectiveUpTo_congr`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.isBijective_congr`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.isPullback_cech`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.pointMap_id_bijective_of_fullyFaithful`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.HasPartitions.isCohomDense_partition`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.bijective_map_prod_map_of_idempotent`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `Existence.Variety.elemKillingMaps`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.pointMap_bijective_of_existsUnique`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.preimage_pointMap_elemKillingMaps_sup`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.ContinuousUpTo.of_cech`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.Envelope.IsSolution`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.Envelope.IsSolutionClosed`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.Envelope.IsSolutionClosed.isTest`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.Envelope.IsSolutionClosed.map_dvd_iff`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- inductive `Existence.Variety.Envelope.SolutionName`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.Envelope.SolutionName.brecOn.go`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.Envelope.exists_isSolutionClosed`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.Envelope.exists_natTrans_isTest_and_factors`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.IsAcyclicOver`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsAcyclicOver.of_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsCohomContinuous.of_hasCohomDenseImage`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsRelAffine.comp`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsTest.filtered_colimit`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.continuousUpTo_locConstCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.instIsRightAdjointOverPointFunctorPullbackOver`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.isCorepresentable_cech`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.isFilteredColimit_locConstSpec`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.isRelAffine_zeroPoints`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.isRelAffine_ι_of_forall_map_mem_iff`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.locConstClass`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.map_locConstClass`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.pullbackOver`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.unitPoints_le_range_reprMap`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.isZeroLocusFamily_zeroPoints`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- def `Existence.Variety.baseRingMap`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- thm `Existence.Variety.baseRingMap_map`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- def `Existence.Variety.reprMap`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 53 `Existence.Variety.IsTestCohomEquiv.of_connected` で新しく加わる 19 宣言</summary>

- def `Existence.Variety.IsTestCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `Existence.Variety.ContinuousUpTo`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.IsCohomContinuous`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.IsFilteredColimit`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsRelAffine.baseChange`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.TestCohomology.antitoneFamily`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.TestCohomology.map_comp`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.cohomologyFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.isFilteredColimit_iff_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- def `Existence.Variety.onTests`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- thm `Existence.Variety.IsRelAffine.preimage`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.isRelAffine`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.mem_bot`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.forall_gt_of_chain_counterexample`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.injective_of_isFilteredColimit_of_map_eq_zero`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.surjective_of_isFilteredColimit_of_exists_lift`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.Existence.Variety.bijective_map_fromPreimage_or_exists_isIdempotentElem`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 54 `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.Existence.Variety.bijective_prod_map_sup_span_of_isCohomDense` で新しく加わる 13 宣言</summary>

- thm `Existence.Variety.IsCohomDense.mono`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.IsCohomDense.of_preimage_le`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.IsCohomDense.of_top_le`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.IsCohomDense.preimage`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.IsCohomDense.trans`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `Existence.Variety.IsRelAffine`（GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits）
- inductive `Existence.Variety.IsZeroLocusFamily`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.antitone`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.antitone_preimage`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.mem_sSup_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.mem_sup_iff`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.subsingleton_of_mem_span_of_mem_span_one_sub`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `Existence.Variety.IsZeroLocusFamily.subsingleton_of_mem_top`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）

</details>

<details><summary>段 55 `Existence.Variety.TestCohomology.mayer_vietoris_bijective` で新しく加わる 35 宣言</summary>

- inductive `FormalSeries.Variety.IsAbsIntegrallyClosed`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_root`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.exists_root_of_coeffs_subset_range`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- thm `FormalSeries.Variety.IsAbsIntegrallyClosed.of_surjective`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `FormalSeries.Variety.IsComparableRing`（Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosed）
- def `Existence.Variety.IsCohomDense`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsCohomEquiv.comp_iff`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsTest.isComparableRing_of_associated`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsTest.quotient`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.TestCohomology.map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.TestRing`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.liftCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.locConstCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.locConstSpec`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.mapOnTests`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.testIncl`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `FormalSeries.Variety.IsComparableRing.id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.Comparison.IsBijective.eqv`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.IsCohomDense.isCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.IsTest.isRadical_span_idempotent`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.hasPartitions_locConstCoeff`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.isCohomEquiv_iff_range`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- thm `Existence.Variety.mayer_vietoris_shortExact`（GaloisRepresentations.Existence.Cohomology.Etale.DenseSubfunctors）
- def `Existence.Variety.H.add`（GaloisRepresentations.Existence.Cohomology.Etale.FunctorTensor）
- def `Existence.Variety.addCommGroupH`（GaloisRepresentations.Existence.Cohomology.Etale.FunctorTensor）
- thm `Existence.Variety.LongExactSeq.f_injective_of_g_surjective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.isCohomEquiv_quotient_of_acyclic`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.TestCohomology.isCohomEquiv_sup_of_isCohomDense`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- thm `_private.GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors.0.Existence.Variety.TestCohomology.prod_map_homOfLe_eq_comp`（GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors）
- def `CategoryTheory.Subfunctor.whisker`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- inductive `Existence.Variety.IsTest`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- thm `Existence.Variety.IsTest.isComparableRing`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- thm `Existence.Variety.IsTest.isReduced`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- thm `Existence.Variety.IsTest.toIsAbsIntegrallyClosed`（GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings）
- def `Existence.Variety.PointFunctor`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 56 `Existence.Variety.HasPartitions.eq_zero_of_zero_ring` で新しく加わる 3 宣言</summary>

- inductive `Existence.Variety.HasPartitions`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.HasPartitions.bijective_prod`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.IsQuotientByElem`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）

</details>

<details><summary>段 57 `Existence.Variety.H.push_bijective_of_points` で新しく加わる 1 宣言</summary>

- thm `Existence.Variety.Comparison.pull_id_eq_push`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）

</details>

<details><summary>段 59 `Existence.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` で新しく加わる 13 宣言</summary>

- def `Existence.Variety.homReprEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.instProjectiveFunctorAbObjTypeFreeAbReprBy`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `_private.GaloisRepresentations.Existence.Cohomology.Etale.Basic.0.Existence.Variety.homReprEquiv_comp`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.Comparison.HasUniversalPoints`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- inductive `Existence.Variety.Comparison.IsUnivPoint`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.IsUnivPoint.apply_eq_map`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.IsUnivPoint.coeff_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.IsUnivPoint.existsUnique_hom`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.Comparison.homOfValue`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.homOfValue_app`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.isBijective_of_repr`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.isBijective_reprBy_iff`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.projective_and_eval_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）

</details>

<details><summary>段 60 `Existence.Variety.Comparison.isBijective_of_fibres` で新しく加わる 37 宣言</summary>

- def `Existence.Variety.Comparison.id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.Comparison.id_pull`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.Comparison.pull_trans`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.Comparison.trans`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.H.dimension_shift_induction`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.H.mapExactFunctor_restrictAlong_id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.H.map_comp`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.H.map_id`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.IsCohomEquiv.of_isIso`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.fibreProd`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.fibreProd.fst`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.fibreProd.snd`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.mapExactFunctor_mapExactFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.Comparison.IsBijective.precomp_of_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.IsBijective.trans`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.IsBijective.trans_iff`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.IsCohomEquiv.bij`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.IsCohomEquiv.of_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.IsPointwiseSurjective.isCover`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.isCohomEquiv_iff_isBijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.isPullback_fibreProd`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.isPullback_iff`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.bijective_iff_of_comm_sq`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.Comparison.pull_hom_covariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.H.sigma_bijective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.bijective_succ_family`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.LongExactSeq.covariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.instIsGrothendieckAbelianAbFunctor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.sigma.desc`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.sigma.ι`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.IsPointwiseSurjective`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `Existence.Variety.freeAb.homEquiv`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `Existence.Variety.sigma`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `Existence.Variety.pointMap`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- thm `Existence.Variety.pointMap_comp`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- def `Existence.Variety.reprBy`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）
- def `Existence.Variety.reprFunctor`（GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors）

</details>

<details><summary>段 61 `Existence.Variety.Comparison.bijectiveUpTo_of_cech_pred` で新しく加わる 34 宣言</summary>

- thm `Existence.Variety.Comparison.map_pull_eq_pull_map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.IsCohomEquiv`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.abCoker`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.abCoker.desc`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.abCoker.π`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.cech`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.cech.proj`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.cechFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.exact_of_app`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.freeAb.hom_ext`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.instEpiFunctorAbπ`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.shortExact_of_app`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.sum_app_apply`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.toArrowFunctor`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.Comparison.IsBijective`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Devissage.toStepwiseFourLemma`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.IsCover`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.cech_descent_step`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.instIsIsoFunctorTypeProjOfNatNatFinHAdd`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.witnessed`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.witnessed.boundary`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.witnessed.boundaryFromCoker`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.witnessed.boundaryFromCoker_comp_π`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.witnessed.boundary_comp_boundary`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.witnessed.noWitness`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.witnessed.proj_boundary_of_eq_zero`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- def `Existence.Variety.witnessed.reindexWitness`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.witnessed.shortExact_boundaryFromCoker`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.witnessed.shortExact_boundaryFromCoker_π`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.BijectiveUpTo.congr`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.StepwiseFourLemma.bijectiveUpTo_quotient`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.freeAbMap`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.isoOfAppBijective`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.freeAb`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 62 `Existence.Variety.Comparison.devissage` で新しく加わる 22 宣言</summary>

- def `Existence.Variety.Comparison.pull`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.H`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.H.map`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.H.push`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- def `Existence.Variety.HasAbFunctorExt`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- thm `Existence.Variety.instHasAbFunctorExt`（GaloisRepresentations.Existence.Cohomology.Etale.Basic）
- inductive `Existence.Variety.Devissage`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.H.subsingleton_of_id_eq_zero`（GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons）
- thm `Existence.Variety.Comparison.pull_hom_contravariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.LongExactSeq.contravariant`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.exact_of_shortComplex_exact`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- inductive `Existence.Variety.StepwiseFourLemma`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- inductive `Existence.Variety.Comparison`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.Comparison.coeffHom`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.Comparison.functor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.IsClosedClass`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- inductive `Existence.Variety.IsExactFunctor`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `Existence.Variety.IsExactFunctor.toAdditive`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `Existence.Variety.IsExactFunctor.toPreservesFiniteColimits`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- thm `Existence.Variety.IsExactFunctor.toPreservesFiniteLimits`（GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations）
- def `Existence.Variety.AbFunctor`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）
- def `Existence.Variety.restrictAlong`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 63 `Existence.Variety.LongExactSeq.Hom.five_lemma` で新しく加わる 2 宣言</summary>

- thm `Existence.Variety.allBijective_iff_forall_bijectiveUpTo`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.AllBijective`（GaloisRepresentations.Existence.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 64 `Existence.Variety.LongExactSeq.Hom.four_lemma` で新しく加わる 9 宣言</summary>

- def `Existence.Variety.BijectiveUpTo`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.BijectiveUpTo.injective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.BijectiveUpTo.surjective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.eq_zero_of_delta_eq_zero`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.exists_preimage`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.exists_preimage_mod_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.rotateMap_injective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.rotateMap_surjective`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `_private.GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences.0.Existence.Variety.LongExactSeq.rotate.match_1.splitter`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 65 `Existence.Variety.LongExactSeq.Hom.rotate` で新しく加わる 4 宣言</summary>

- inductive `Existence.Variety.LongExactSeq.Hom`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.comm_delta`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.comm_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.Hom.comm_g`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 67 `Existence.Variety.LongExactSeq.rotate` で新しく加わる 4 宣言</summary>

- thm `Existence.Variety.LongExactSeq.exact_delta_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.exact_f_g`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.LongExactSeq.f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- thm `Existence.Variety.LongExactSeq.injective_f`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 68 `Existence.Variety.LongExactSeq.exact_g_delta` で新しく加わる 2 宣言</summary>

- def `Existence.Variety.LongExactSeq.B`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）
- def `Existence.Variety.LongExactSeq.g`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

<details><summary>段 69 `Existence.Variety.LongExactSeq.δ` で新しく加わる 1 宣言</summary>

- def `Existence.Variety.LongExactSeq.C`（GaloisRepresentations.Existence.Cohomology.Etale.LongExactSequences）

</details>

