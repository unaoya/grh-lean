# 引用数と、主定理から下る構造：`study/data/grh-snapshot/decls`

生成：`study/tools/cite_counts.py`。機械の集計。

## 1. よく引用される宣言

### New・Main の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Data.le_constantBound` | New.Reduction.Data.Magnitudes | 230 | 0 | 230 | 217 | 1442 | 1442 |
| `New.Data.scale_inequalities` | New.Reduction.Data.Magnitudes | 228 | 0 | 228 | 215 | 1440 | 1440 |
| `New.Data.le_of_hasLogBound` | New.Reduction.Data.Magnitudes | 139 | 0 | 139 | 138 | 1346 | 1346 |
| `New.Data.nat_le_of_hasLogBound` | New.Reduction.Data.Magnitudes | 99 | 3 | 96 | 94 | 1356 | 1356 |
| `New.Data.m_eq_two_mul_varrho_add_two` | New.UpperBound.Objects.Columns | 96 | 1 | 95 | 95 | 805 | 805 |
| `New.Data.r_add_one` | New.Reduction.Data.Magnitudes | 90 | 0 | 90 | 87 | 1235 | 1235 |
| `New.Filling.N_prime` | New.Spanning.Unfolding.Setup | 76 | 0 | 76 | 71 | 793 | 793 |
| `New.Data.k_pos` | New.Reduction.Data.Magnitudes | 71 | 0 | 71 | 71 | 1111 | 1111 |
| `New.Filling.one_le_b` | New.Spanning.Unfolding.Setup | 66 | 0 | 66 | 66 | 266 | 266 |
| `New.Data.k_even` | New.Reduction.Data.Magnitudes | 65 | 0 | 65 | 65 | 951 | 951 |
| `New.Data.hundred_mul_m_le_k` | New.Reduction.Data.Magnitudes | 57 | 0 | 57 | 57 | 935 | 935 |
| `New.Data.k_add_t_add_one_le_halfGap` | New.Reduction.Data.Magnitudes | 46 | 0 | 46 | 46 | 628 | 628 |
| `New.Data.card_rowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | 45 | 0 | 45 | 43 | 908 | 908 |
| `New.Data.r_odd` | New.Reduction.Data.Magnitudes | 44 | 0 | 44 | 41 | 1235 | 1235 |
| `New.Data.liftWeight_eq` | New.Reduction.Data.Magnitudes | 40 | 0 | 40 | 40 | 855 | 855 |
| `New.Floors.IsCutBessel.toRealPlaceSizes` | New.Spanning.Frames.RealShells | 39 | 25 | 14 | 18 | 136 | 136 |
| `New.Data.k_le_r` | New.Reduction.Data.Magnitudes | 38 | 0 | 38 | 38 | 1058 | 1058 |
| `New.Data.HasLogBound.pos` | New.Reduction.Data.Magnitudes | 36 | 0 | 36 | 33 | 1328 | 1328 |
| `New.Filling.thousand_le_b` | New.Spanning.Unfolding.Setup | 32 | 0 | 32 | 32 | 258 | 258 |
| `New.Filling.levelPrime_prime_and_ne` | New.Spanning.Unfolding.Setup | 30 | 0 | 30 | 27 | 739 | 739 |
| `New.Parameters.isPrimitiveRoot_zeta` | New.Reduction.Data.FieldsAndPlaces | 28 | 0 | 28 | 24 | 1963 | 1963 |
| `New.Data.t_odd` | New.Reduction.Data.Magnitudes | 28 | 0 | 28 | 28 | 721 | 721 |
| `New.Data.m_even` | New.Reduction.Data.Magnitudes | 27 | 0 | 27 | 25 | 1244 | 1244 |
| `New.Data.card_X` | New.UpperBound.Objects.Columns | 26 | 0 | 26 | 21 | 235 | 235 |
| `New.FrobeniusCycle.prime` | New.UpperBound.ElementaryDivisors.TwistingData | 25 | 0 | 25 | 19 | 113 | 113 |

### Lib の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.map_star_complex` | Lib.Adelic.Adeles.Basic | 109 | 0 | 109 | 107 | 6921 | 4367 |
| `New.besselFrame_castSucc` | Lib.Adelic.Witt.WittTheorem | 103 | 0 | 103 | 99 | 2039 | 1938 |
| `New.reindex_equiv` | Lib.General.Groups.CongruenceSubgroups | 95 | 0 | 95 | 95 | 3133 | 1925 |
| `New.mem_Ô` | Lib.Adelic.Adeles.Basic | 93 | 0 | 93 | 82 | 9259 | 4699 |
| `New.besselFrame_top` | Lib.Adelic.Witt.WittTheorem | 89 | 0 | 89 | 86 | 2074 | 1967 |
| `New.mem_intGL` | Lib.General.Groups.CongruenceSubgroups | 88 | 1 | 87 | 84 | 4883 | 2943 |
| `New.Gf.mem_supportedOn` | Lib.Adelic.Unitary.ComponentsAndBlockSums | 76 | 0 | 76 | 68 | 2556 | 1580 |
| `New.star_mem_Ô` | Lib.Adelic.Adeles.Basic | 74 | 0 | 74 | 73 | 5466 | 3692 |
| `New.rep_apply_apply` | Lib.General.Analysis.HolomorphicIntegrals | 74 | 0 | 74 | 74 | 1510 | 987 |
| `New.star_algebraMap_finAdele` | Lib.Adelic.Adeles.Basic | 72 | 5 | 67 | 70 | 6174 | 3709 |
| `New.mem_levelSpace` | Lib.Adelic.Hecke.Basic | 71 | 0 | 71 | 69 | 989 | 584 |
| `New.pairChar_apply` | Lib.Weil.DualPair.WeilAction | 66 | 0 | 66 | 59 | 1079 | 811 |
| `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 64 | 8 | 56 | 64 | 1918 | 1556 |
| `New.G.adeleMatrix_one` | Lib.Adelic.Unitary.Defs | 64 | 0 | 64 | 64 | 1518 | 955 |
| `New.Exchange.SplitTameChar.readsAt` | Lib.ClassField.HeckeCharacter.SplitTameCharacters | 63 | 31 | 32 | 63 | 201 | 158 |
| `New.v_uniformizer` | Lib.Adelic.Adeles.Basic | 63 | 0 | 63 | 63 | 4315 | 2379 |
| `New.IsIntMatrix.mul` | Lib.General.LinearAlgebra.IntegralLattices | 63 | 0 | 63 | 60 | 1121 | 941 |
| `New.Variety.freeAb.hom_ext` | Lib.Cohomology.Etale.Basic | 58 | 0 | 58 | 57 | 423 | 60 |
| `New.Space.Splitting.coord_mul_frame` | Lib.Weil.MixedModel.IsotropicSplitting | 56 | 0 | 56 | 44 | 1356 | 885 |
| `New.card_ResField` | Lib.Adelic.Adeles.Basic | 56 | 0 | 56 | 55 | 9461 | 4838 |
| `New.FinPlace.q_bounds` | Lib.Adelic.Adeles.Basic | 55 | 0 | 55 | 54 | 9541 | 4874 |
| `New.mem_star_place` | Lib.Adelic.Adeles.Basic | 54 | 0 | 54 | 53 | 2774 | 1944 |
| `New.FitsRanks.refl` | Lib.GLn.SchurModule.SchurMatrix | 54 | 0 | 54 | 49 | 1309 | 908 |
| `New.smul_algebraMap_eq_algebraMap_smul` | Lib.General.Algebra.AdicCompletion | 53 | 0 | 53 | 52 | 2768 | 1865 |
| `New.FinPlace.one_lt_q` | Lib.Adelic.Adeles.Basic | 52 | 0 | 52 | 49 | 9553 | 4874 |

### instance（New・Main と Lib）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 7121 | 6327 | 794 | 7118 | 9712 | 5802 |
| `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 5747 | 4827 | 920 | 5745 | 9444 | 5713 |
| `New.instGroupGf` | Lib.Adelic.Unitary.Defs | 3037 | 2290 | 747 | 2987 | 6157 | 3580 |
| `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 2741 | 2535 | 206 | 2739 | 3234 | 1223 |
| `New.Shape.fintypeIndex` | Lib.General.Groups.BesselGroups | 2571 | 2429 | 142 | 2563 | 3549 | 3184 |
| `New.instStarRing𝔸f` | Lib.Adelic.Adeles.Basic | 2537 | 1251 | 1286 | 2525 | 8736 | 4637 |
| `New.Shape.decEqIndex` | Lib.General.Groups.BesselGroups | 2524 | 2363 | 161 | 2518 | 2984 | 2616 |
| `New.Parameters.instFieldE` | New.Reduction.Data.FieldsAndPlaces | 2384 | 2018 | 366 | 2357 | 3189 | 3189 |
| `New.isIntegral_rat` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1804 | 1305 | 499 | 1804 | 10796 | 6270 |
| `New.Parameters.instCMTypeE` | New.Reduction.Data.FieldsAndPlaces | 1511 | 1217 | 294 | 1507 | 3073 | 3073 |
| `New.instFieldΩ` | Lib.ClassField.Places.GaloisDefs | 1483 | 1418 | 65 | 1478 | 4802 | 3773 |
| `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 1458 | 987 | 471 | 1453 | 2173 | 2173 |
| `New.instFieldResField` | Lib.Adelic.Adeles.Basic | 1424 | 900 | 524 | 1416 | 9664 | 4882 |
| `New.CMType.toPlaceEmbedding` | Lib.Adelic.Adeles.Basic | 1303 | 574 | 729 | 1301 | 8083 | 4577 |
| `New.instContinuousAddComplex_lib` | Lib.General.Topology | 1168 | 284 | 884 | 1168 | 7832 | 4505 |
| `New.Period.instCommRingOFlat` | Lib.PadicHodge.PeriodRings.Ainf | 1152 | 910 | 242 | 1064 | 1897 | 601 |
| `New.instDecidableEqInfinitePlace_lib` | Lib.General.NumberTheory.NumberFieldEmbeddings | 1151 | 582 | 569 | 1151 | 6182 | 4037 |
| `New.EmbeddedNumberField.toAlgebra` | Lib.ClassField.Places.DecompositionCompletion | 1141 | 1063 | 78 | 1115 | 2803 | 2024 |
| `New.instMeasurableSpaceMatrix_lib` | Lib.General.Groups.CongruenceSubgroups | 1101 | 717 | 384 | 1099 | 4997 | 3578 |
| `New.instNormedAddCommGroup𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1084 | 812 | 272 | 1043 | 1894 | 1123 |
| `New.instNormedSpaceComplex𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1074 | 802 | 272 | 1035 | 1892 | 1123 |
| `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 1026 | 697 | 329 | 1026 | 1893 | 1893 |
| `New.instTopologicalSpaceGf` | Lib.Adelic.Unitary.Defs | 952 | 532 | 420 | 933 | 4615 | 3105 |
| `New.instInvolutiveStarFinPlace` | Lib.Adelic.Adeles.Basic | 868 | 349 | 519 | 855 | 7486 | 4704 |
| `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 775 | 612 | 163 | 741 | 2695 | 2010 |

### New・Main の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Parameters` | New.Reduction.Data.FieldsAndPlaces | 3276 | 3275 | 1 | 3217 | 3294 | 3294 |
| `New.Data` | New.Reduction.Data.AdmissibleData | 2773 | 2772 | 1 | 2697 | 2792 | 2792 |
| `New.Data.towerExp` | New.Reduction.Data.AdmissibleData | 2103 | 1745 | 358 | 2076 | 2568 | 2568 |
| `New.Data.E` | New.Reduction.Data.AdmissibleData | 1990 | 1669 | 321 | 1982 | 2397 | 2397 |
| `New.Filling` | New.Spanning.Unfolding.Setup | 1398 | 1395 | 3 | 1248 | 1512 | 1512 |
| `New.Data.m` | New.Reduction.Data.AdmissibleData | 820 | 539 | 281 | 815 | 1979 | 1979 |
| `New.Data.Φ` | New.Reduction.Data.AdmissibleData | 794 | 594 | 200 | 788 | 1742 | 1742 |
| `New.Data.t` | New.Reduction.Data.AdmissibleData | 779 | 468 | 311 | 777 | 1816 | 1816 |
| `New.Filling.G` | New.Spanning.Unfolding.Setup | 724 | 683 | 41 | 692 | 1019 | 1019 |
| `New.Data.RowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | 683 | 572 | 111 | 669 | 1126 | 1126 |
| `New.Parameters.E` | New.Reduction.Data.FieldsAndPlaces | 645 | 412 | 233 | 617 | 3190 | 3190 |
| `New.Parameters.d` | New.Reduction.Data.FieldsAndPlaces | 553 | 182 | 371 | 528 | 3276 | 3276 |
| `New.Data.n` | New.Reduction.Data.AdmissibleData | 518 | 328 | 190 | 518 | 1431 | 1431 |
| `New.DescentPair.toLevelPlaces` | New.UpperBound.Objects.AuxiliaryPair | 501 | 427 | 74 | 477 | 678 | 678 |
| `New.Filling.Classes` | New.Spanning.Unfolding.Setup | 489 | 464 | 25 | 465 | 724 | 724 |
| `New.Floors.PlaceData` | New.Spanning.Frames.Levels | 475 | 472 | 3 | 411 | 654 | 654 |
| `New.Filling.ratMiddle` | New.Spanning.Unfolding.Setup | 457 | 257 | 200 | 443 | 1060 | 1060 |
| `New.DescentPair` | New.UpperBound.Objects.AuxiliaryPair | 449 | 422 | 27 | 383 | 889 | 889 |
| `New.Data.InitIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | 388 | 283 | 105 | 381 | 1313 | 1313 |
| `New.Parameters.q₀` | New.Reduction.Data.FieldsAndPlaces | 384 | 42 | 342 | 354 | 3289 | 3289 |
| `New.Filling.GFin` | New.Spanning.Unfolding.Setup | 383 | 232 | 151 | 354 | 1013 | 1013 |
| `New.Data.Twist.toTameChar` | New.Reduction.Data.LevelAndTwists | 376 | 231 | 145 | 369 | 805 | 805 |
| `New.Data.MFoldTwist` | New.Reduction.Data.LevelAndTwists | 372 | 346 | 26 | 366 | 454 | 454 |
| `New.Filling.N` | New.Spanning.Unfolding.Setup | 370 | 196 | 174 | 345 | 1360 | 1360 |
| `New.Data.TameChar` | New.Reduction.Data.LevelAndTwists | 369 | 325 | 44 | 348 | 1162 | 1162 |

### Lib の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType` | Lib.Adelic.Adeles.Basic | 6035 | 5986 | 49 | 6029 | 9825 | 5860 |
| `New.𝔸f` | Lib.Adelic.Adeles.Basic | 5200 | 3979 | 1221 | 5108 | 9691 | 4760 |
| `New.FinPlace` | Lib.Adelic.Adeles.Basic | 4472 | 3766 | 706 | 4365 | 10922 | 5378 |
| `New.Gf` | Lib.Adelic.Unitary.Defs | 3396 | 2851 | 545 | 3328 | 6157 | 3580 |
| `New.Shape` | Lib.General.Groups.BesselGroups | 3096 | 3053 | 43 | 3071 | 4219 | 3792 |
| `New.ThePrime` | Lib.General.Algebra.AdicCompletion | 2951 | 2939 | 12 | 2945 | 3282 | 1223 |
| `New.U` | Lib.General.Groups.CongruenceSubgroups | 2851 | 1660 | 1191 | 2825 | 8264 | 4753 |
| `New.Shape.ϱ` | Lib.General.Groups.BesselGroups | 2834 | 2574 | 260 | 2819 | 4178 | 3769 |
| `New.Shape.κ` | Lib.General.Groups.BesselGroups | 2746 | 2496 | 250 | 2731 | 4139 | 3719 |
| `New.Shape.MiddleIndex` | Lib.General.Groups.BesselGroups | 2691 | 2455 | 236 | 2678 | 4121 | 3709 |
| `New.Space` | Lib.Adelic.Unitary.Defs | 2626 | 2526 | 100 | 2613 | 5712 | 3590 |
| `New.Shape.BesselIndex` | Lib.General.Groups.BesselGroups | 2581 | 2498 | 83 | 2569 | 4092 | 3694 |
| `New.USign` | Lib.General.Groups.CongruenceSubgroups | 2230 | 1694 | 536 | 2230 | 5874 | 3532 |
| `New.𝔸` | Lib.Adelic.Adeles.Basic | 2187 | 1427 | 760 | 2182 | 7572 | 4302 |
| `New.WeilData` | Lib.Weil.Construction.WeilData | 2014 | 1997 | 17 | 1996 | 3533 | 2024 |
| `New.GInf` | Lib.Adelic.Unitary.Defs | 1907 | 1496 | 411 | 1889 | 5378 | 3387 |
| `New.G` | Lib.Adelic.Unitary.Defs | 1826 | 1521 | 305 | 1810 | 5271 | 3328 |
| `New.LocField` | Lib.Adelic.Adeles.Basic | 1550 | 1036 | 514 | 1515 | 10056 | 4944 |
| `New.Ω` | Lib.ClassField.Places.GaloisDefs | 1484 | 1420 | 64 | 1478 | 4803 | 3773 |
| `New.ResField` | Lib.Adelic.Adeles.Basic | 1447 | 940 | 507 | 1437 | 9665 | 4882 |
| `New.Ô` | Lib.Adelic.Adeles.Basic | 1325 | 702 | 623 | 1296 | 9327 | 4722 |
| `New.Shape.Form.splitGram` | Lib.General.Groups.BesselGroups | 1266 | 835 | 431 | 1264 | 2904 | 2571 |
| `New.Period.OFlat` | Lib.PadicHodge.PeriodRings.Ainf | 1158 | 921 | 237 | 1065 | 1900 | 601 |
| `New.𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1154 | 934 | 220 | 1099 | 1911 | 1123 |
| `New.Shape.Form.G` | Lib.General.Groups.BesselGroups | 1130 | 891 | 239 | 1126 | 2779 | 2484 |

## 2. 引用数の分布（定理）

| 直接使う宣言の数 | New・Main の定理 | Lib の定理 |
|---|---:|---:|
| 0 | 207 | 380 |
| 1 | 4361 | 4393 |
| 2〜4 | 2925 | 4975 |
| 5〜19 | 644 | 2603 |
| 20〜99 | 73 | 402 |
| 100 以上 | 15 | 58 |

使われる数が 0 の定理は、主定理か、どこからも使われない定理。1 の定理は、一つの証明のための補題。

## 3. 主定理からの距離（ファイル・ディレクトリ）

宣言の辺をまとめた辺で、ファイルの根 `Main`（`src/Main.lean`。どこからも import されない唯一のファイル）から何段で届くか。

- ファイル：距離 0：1、距離 1：3、距離 2：11、距離 3：36、距離 4：154、距離 5：184、距離 6：184、距離 7：98、距離 8：49、距離 9：26、距離 10：33、距離 11：31、距離 12：8、距離 13：1
- ディレクトリ：距離 0：1、距離 1：3、距離 2：12、距離 3：11、距離 4：2

ディレクトリ（距離 1 と 2）：

- 距離 1：`New.Reduction`、`Statements`、`New.Main`
- 距離 2：`New.Spanning`、`New.UpperBound`、`Lib.General`、`Lib.Weil`、`Lib.Adelic`、`Lib.Shimura`、`Lib.ClassField`、`New.Determinant`、`Lib.Cohomology`、`New.Derivatives`、`Lib.GLn`、`Lib.Analytic`

## 4. 背骨：根から、閉包の一番大きい子をたどる

各段の「新しく加わる」は、その宣言の閉包から、一つ下の段（閉包の一番大きい子）の閉包を引いたもの。その段の証明が、主な材料のほかに新しく持ち込むもの。

| 段 | 宣言 | 閉包 | 一番大きい子 | 新しく加わる | そのモジュール |
|---:|---|---:|---|---:|---|
| 0 | `riemannHypothesis` | 26450 | `New.grh` | 1 | New.Main 1 |
| 1 | `New.grh` | 26448 | `New.eventually_primeRemainder_le_rpow` | 97 | Lib.Analytic.QuadraticTwist 35、Lib.Analytic.DirichletTheta 34、Lib.Analytic.PolyaVinogradov 9、Lib.Analytic.Landau 7 ほか |
| 2 | `New.eventually_primeRemainder_le_rpow` | 26350 | `New.eventually_primeRemainder_natCast_le` | 3 | New.Reduction.OneSidedBound 3 |
| 3 | `New.eventually_primeRemainder_natCast_le` | 26346 | `New.Data.primeRemainder_le` | 181 | New.Reduction.Data.Existence 108、Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth 18、Lib.Analytic.Primes 12、Lib.Analytic.PrimeNumberTheorem.Tauberian 12 ほか |
| 4 | `New.Data.primeRemainder_le` | 26164 | `New.star_inequality` | 15 | New.Reduction.PrimeSums 10、New.Reduction.Zeros.PrimeError 4、New.Reduction.Data.FieldsAndPlaces 1 |
| 5 | `New.star_inequality` | 26148 | `New.Data.integral_forms_long` | 2383 | New.UpperBound.ElementaryDivisors.RootLemma 98、New.UpperBound.Seesaw.NeighbourLattice 94、New.UpperBound.Objects.LiftLawsModuloN 79、New.UpperBound.Seesaw.EdgePairEvaluation 79 ほか |
| 6 | `New.Data.integral_forms_long` | 23764 | `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 1203 | New.Determinant.AuxiliaryForms.PathData 86、New.Determinant.AuxiliaryForms.Turns 79、New.Determinant.AuxiliaryForms.LastPath 58、New.Determinant.Chain.TriangleLifts 54 ほか |
| 7 | `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 22560 | `New.exists_isRegularFamily` | 5557 | New.Spanning.Unfolding.Setup 146、New.OneLift.FalseLifts.BottomOfTower 110、New.Spanning.Bessel.Basic 104、Lib.DiscreteSeries.Bruhat.FloorGroups 93 ほか |
| 8 | `New.exists_isRegularFamily` | 17002 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 61 | New.Congruences.FitTwistsExist 10、New.Reduction.Data.AdmissibleData 7、New.Reduction.Data.LevelAndTwists 7、New.Determinant.Twist.FitTwists 7 ほか |
| 9 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 16940 | `New.Selmer.denominatorLe_range_goodLift` | 2998 | New.Congruences.Selmer.SelmerData 76、Lib.CM.Sigma.ThetaSections 65、Lib.SiegelWeil.SingularForms.CentreCoefficients 57、Lib.Weil.Construction.ThetaDictionary 57 ほか |
| 10 | `New.Selmer.denominatorLe_range_goodLift` | 13941 | `New.Selmer.denominatorLe_clearingBound` | 1016 | Lib.Adelic.TraceFormula.LineStabiliser 82、Lib.Adelic.TraceFormula.CoprimeFactors 49、Lib.Adelic.TraceFormula.FibreIntegral 46、Lib.DiscreteSeries.Character.WeylCharacterFormula 46 ほか |
| 11 | `New.Selmer.denominatorLe_clearingBound` | 12924 | `New.Selmer.exists_operator_det_clearingBound` | 61 | Lib.GLn.Dual 26、New.UpperBound.Objects.AuxiliaryPair 9、Lib.GLn.SchurModule.GramMatrix 6、Lib.Weil.DualPair.Defs 6 ほか |
| 12 | `New.Selmer.exists_operator_det_clearingBound` | 12862 | `New.Selmer.exists_operator_ellVal_le_liftValuationBound` | 20 | Lib.Adelic.AutomorphicForms.PAdicGauge 5、Lib.GLn.SchurModule.TensorModel 4、New.Congruences.FirstOrder.TraceRelations 3、Lib.Adelic.Hecke.ClassSums 1 ほか |
| 13 | `New.Selmer.exists_operator_ellVal_le_liftValuationBound` | 12841 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForms` | 5 | New.Congruences.FirstOrder.DenominatorBound 2、New.Congruences.FirstOrder.HeckeStrings 2、Lib.General.Algebra.SeriesBounds 1 |
| 14 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForms` | 12835 | `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` | 544 | Lib.LocalGL.Green.HallAlgebra 73、Lib.General.Groups.CharacterTheory 66、Lib.LocalGL.Shintani.CosetDescent 37、Lib.LocalGL.Green.TauFunctions 31 ほか |
| 15 | `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` | 12290 | `New.Selmer.exists_taylorWilesPlaces_hasRootChain` | 1871 | Lib.PadicHodge.Kisin.Modules 91、New.Congruences.Lifting.ExponentLattices 85、Lib.PadicHodge.Kisin.FrameTheorem 79、New.Congruences.FirstOrder.RibetMatrices 69 ほか |
| 16 | `New.Selmer.exists_taylorWilesPlaces_hasRootChain` | 10418 | `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 526 | New.Congruences.FirstOrder.KummerMaps 74、Lib.ClassField.GreenbergWiles.Relations 48、Lib.ClassField.GreenbergWiles.SelmerLevels 39、New.Congruences.FirstOrder.TrianglePrimes 38 ほか |
| 17 | `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 9891 | `New.Selmer.eventually_exists_hasRootChain` | 86 | New.Reduction.Data.AdmissibleData 15、New.Congruences.GaloisRepresentations.SelmerHypotheses 13、Lib.GaloisRep.TaylorWiles 12、Lib.GaloisRep.Main.SelmerModules 7 ほか |
| 18 | `New.Selmer.eventually_exists_hasRootChain` | 9804 | `New.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 11 | New.Congruences.FirstOrder.HeckeStrings 6、Lib.GaloisRep.Main.AllRanks 3、New.Congruences.GaloisRepresentations.SelmerHypotheses 1、Lib.GaloisRep.Main.SelmerModules 1 |
| 19 | `New.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 9792 | `New.Selmer.isRoot_hecke_chain` | 0 |  |
| 20 | `New.Selmer.isRoot_hecke_chain` | 9791 | `New.Patching.Isotypic.attached_galRep` | 305 | Lib.CM.Sigma.Basic 64、New.Reduction.Data.FieldsAndPlaces 46、Lib.LocalGL.Iwahori.HeckeDegrees 26、New.Derivatives.Field.PrimeDecomposition 22 ほか |
| 21 | `New.Patching.Isotypic.attached_galRep` | 9485 | `New.Patching.Isotypic.exists_attached` | 2 | Lib.GaloisRep.Main.AllRanks 2 |
| 22 | `New.Patching.Isotypic.exists_attached` | 9482 | `New.GaloisRep.sphericalCompat_std` | 9 | Lib.GaloisRep.Main.AllRanks 9 |
| 23 | `New.GaloisRep.sphericalCompat_std` | 9472 | `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 27 | Lib.ClassField.HeckeCharacter.Basic 17、Lib.GaloisRep.Main.AllRanks 8、Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations 1、Lib.GaloisRep.Main.AttachedRepresentations 1 |
| 24 | `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 9444 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 2409 | Lib.Weil.MixedModel.IsotropicSplitting 106、Lib.Weil.Construction.FiniteMultiplier 87、Lib.Weil.Construction.HeisenbergModel 86、Lib.Weil.Construction.AdelicRepresentation 83 ほか |
| 25 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 7034 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 3 | Lib.ClassField.Local.ArtinMap 2、Lib.ClassField.Avatar.LocalGlobalCompatibility 1 |
| 26 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 7030 | `New.GaloisRep.sphericalCompat_of_odd` | 46 | Lib.Adelic.Unitary.CongruenceLevels 16、Lib.GaloisRep.Main.AttachedRepresentations 10、Lib.PadicHodge.Characters 4、Lib.Adelic.Unitary.Defs 3 ほか |
| 27 | `New.GaloisRep.sphericalCompat_of_odd` | 6983 | `New.GaloisRep.sphericalCompat_of_split` | 401 | Lib.GaloisRep.BaseChange.CommutingHeckeFamilies 49、Lib.GaloisRep.BaseChange.PrimeDegreeTransfer 46、Lib.GaloisRep.BaseChange.CongruenceLevelMatching 45、Lib.GaloisRep.BaseChange.TwistedTraceIdentity 41 ほか |
| 28 | `New.GaloisRep.sphericalCompat_of_split` | 6581 | `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 338 | Lib.Adelic.Reduction.FirstMinimumShortBases 36、Lib.GaloisRep.Hilbert90.TameActions 31、Lib.Adelic.AutomorphicForms.HeckeEigenforms 21、Lib.GaloisRep.Main.SplitCase 20 ほか |
| 29 | `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 6242 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 20 | Lib.GaloisRep.Main.SplitCase 12、Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms 3、Lib.GaloisRep.WeightCongruence 2、Lib.Adelic.Adeles.Basic 1 ほか |
| 30 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 6221 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 286 | Lib.PadicHodge.Kisin.PeriodMatrixBasis 46、Lib.PadicHodge.Limit.TraceLimit 33、Lib.PadicHodge.Limit.CrystallineLimit 24、Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations 23 ほか |
| 31 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 5934 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 1122 | Lib.Shimura.TraceFormula.MarkedDefiniteSums 61、Lib.ClassField.GaloisCohomology.ContinuousCocycles 60、Lib.PadicHodge.Characters 45、Lib.Adelic.Hecke.ClassSums 42 ほか |
| 32 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 4811 | `New.Variety.Model.exists_galois_rep` | 1431 | Lib.Shimura.ThetaModuli.PELThetaTori 106、Lib.Shimura.Uniformisation.HolomorphicFamilies 67、Lib.Shimura.ComplexTheta.AppellHumbertData 66、Lib.Shimura.ThetaModuli.ThetaFamilyRigidity 54 ほか |
| 33 | `New.Variety.Model.exists_galois_rep` | 3379 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 448 | Lib.PadicHodge.Kisin.Charts 65、Lib.PadicComparison.Crystalline.ComparisonMap 45、Lib.PadicComparison.ToricTower 39、Lib.ClassField.Places.ValuationSubrings 23 ほか |
| 34 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 2930 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 326 | Lib.PadicHodge.PeriodRings.CrystallineRings 82、Lib.ClassField.Places.GaloisDefs 32、Lib.PadicHodge.PeriodRings.DeRhamPeriods 27、Lib.ClassField.Places.LocalFields 25 ほか |
| 35 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 2603 | `New.Variety.exists_hasHodgeTateWeight` | 1080 | Lib.Adelic.Adeles.Basic 113、Lib.General.Geometry.LineBundles 78、Lib.Cohomology.Hodge.GrothendieckSymbol 53、Lib.Shimura.Uniformisation.AdelicFrames 50 ほか |
| 36 | `New.Variety.exists_hasHodgeTateWeight` | 1522 | `New.Variety.exists_period_map` | 181 | Lib.PadicComparison.HodgeTate.Map 41、Lib.PadicComparison.HodgeTate.GenericFibre 30、Lib.General.Geometry.EtaleCharts 25、Lib.Cohomology.Hodge.Site 18 ほか |
| 37 | `New.Variety.exists_period_map` | 1340 | `New.Variety.finite_padic_cohomology` | 74 | Lib.PadicComparison.Completion 15、Lib.PadicComparison.Primitive.Periods 15、Lib.PadicComparison.Primitive.PeriodCoefficients 11、Lib.General.Algebra.AdicCompletion 8 ほか |
| 38 | `New.Variety.finite_padic_cohomology` | 1265 | `New.Variety.finite_and_primitive_comparison` | 27 | Lib.PadicComparison.Completion 11、Lib.ClassField.Places.GaloisDefs 5、Lib.General.Algebra.AdicCompletion 3、Lib.Cohomology.Etale.EllAdicCohomology 3 ほか |
| 39 | `New.Variety.finite_and_primitive_comparison` | 1237 | `New.Variety.hasLineFormula_locallyConstant` | 136 | Lib.PadicComparison.Duality.LineIntegration 42、Lib.PadicComparison.Duality.GoodPairs 25、Lib.General.Geometry.EtaleCharts 11、Lib.General.Geometry.PointsOfProperSchemes 9 ほか |
| 40 | `New.Variety.hasLineFormula_locallyConstant` | 1100 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 341 | Lib.PadicHodge.PeriodRings.Ainf 60、Lib.PadicComparison.Descent.AlmostDescent 38、Lib.PadicComparison.Descent.TestCategory 36、Lib.Cohomology.ProjectiveLine.PerfectLine 36 ほか |
| 41 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 758 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 161 | Lib.Cohomology.ProjectiveLine.ChernClass 35、Lib.Cohomology.TorsionTheories 26、Lib.Cohomology.Hodge.CupProduct 21、Lib.Cohomology.LerayHirsch 17 ほか |
| 42 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 596 | `New.Variety.isDetectedAtPoints_projLine` | 118 | Lib.Cohomology.Hodge.CupProduct 29、Lib.Cohomology.ProjectiveLine.ChernClass 27、Lib.Cohomology.TorsionTheories 22、Lib.Cohomology.Etale.RelativeChains 10 ほか |
| 43 | `New.Variety.isDetectedAtPoints_projLine` | 477 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 5 | Lib.Cohomology.ProjectiveLine.ChernClass 4、Lib.Cohomology.ProperBaseChange.Theorem 1 |
| 44 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 471 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 27 | Lib.Cohomology.TorsionTheories 15、Lib.Cohomology.ProperBaseChange.Theorem 6、Lib.Cohomology.Etale.FilteredLimits 2、Lib.Cohomology.ProjectiveLine.ChernClass 1 ほか |
| 45 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 443 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 4 | Lib.Cohomology.ProperBaseChange.Theorem 3、Lib.Cohomology.Etale.DenseSubfunctors 1 |
| 46 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 438 | `New.Variety.IsProperOver.injective_map_residue` | 3 | Lib.Cohomology.ProperBaseChange.Theorem 3 |
| 47 | `New.Variety.IsProperOver.injective_map_residue` | 434 | `New.Variety.IsProperOver.proper_base_change` | 5 | Lib.Cohomology.Etale.ProperFunctors 2、Lib.Cohomology.Etale.FilteredLimits 2、Lib.Cohomology.Etale.Basic 1 |
| 48 | `New.Variety.IsProperOver.proper_base_change` | 428 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 4 | Lib.Cohomology.Etale.ProperFunctors 3、Lib.General.LinearAlgebra.TensorChains 1 |
| 49 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 423 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 1 | Lib.Cohomology.ProperBaseChange.Theorem 1 |
| 50 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 421 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 3 | Lib.Cohomology.Etale.FilteredLimits 2、Lib.General.Algebra.FunctorConstructions 1 |
| 51 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 417 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 72 | Lib.Cohomology.ProperBaseChange.SubringSplitting 29、Lib.Cohomology.ProperBaseChange.LineCharts 17、Lib.Cohomology.ProperBaseChange.Theorem 7、Lib.Cohomology.ProperBaseChange.PlaceSpace 6 ほか |
| 52 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` | 344 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 16 | Lib.Cohomology.ProperBaseChange.SubringSplitting 11、Lib.Cohomology.Etale.ProperFunctors 3、Lib.Cohomology.ProperBaseChange.Theorem 2 |
| 53 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` | 327 | `New.Variety.IsCohomDense.of_affine_cover` | 51 | Lib.Cohomology.ProperBaseChange.PlaceSpace 39、Lib.General.Algebra.AbsIntegrallyClosed 6、Lib.Cohomology.ProperBaseChange.SubringSplitting 3、Lib.Cohomology.Etale.Basic 3 |
| 54 | `New.Variety.IsCohomDense.of_affine_cover` | 275 | `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 4 | Lib.Cohomology.Etale.DenseSubfunctors 2、Lib.General.Algebra.FunctorConstructions 1、Lib.Cohomology.Etale.Basic 1 |
| 55 | `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` | 270 | `New.Variety.IsTestCohomEquiv.of_connected` | 51 | Lib.Cohomology.Etale.FilteredLimits 24、Lib.Cohomology.Etale.Basic 12、Lib.Cohomology.Etale.DenseSubfunctors 6、Lib.Cohomology.Etale.BijectiveComparisons 4 ほか |
| 56 | `New.Variety.IsTestCohomEquiv.of_connected` | 218 | `_private.Lib.Cohomology.Etale.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 19 | Lib.Cohomology.Etale.FilteredLimits 10、Lib.Cohomology.Etale.ProperFunctors 7、Lib.Cohomology.Etale.Basic 1、Lib.Cohomology.Etale.DenseSubfunctors 1 |
| 57 | `_private.Lib.Cohomology.Etale.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` | 198 | `New.Variety.TestCohomology.mayer_vietoris_bijective` | 13 | Lib.Cohomology.Etale.ProperFunctors 7、Lib.Cohomology.Etale.DenseSubfunctors 5、Lib.Cohomology.Etale.FilteredLimits 1 |
| 58 | `New.Variety.TestCohomology.mayer_vietoris_bijective` | 184 | `New.Variety.HasPartitions.eq_zero_of_zero_ring` | 35 | Lib.Cohomology.Etale.Basic 17、Lib.General.Algebra.AbsIntegrallyClosed 5、Lib.Cohomology.Etale.DenseSubfunctors 5、Lib.Cohomology.Hodge.CupProduct 2 ほか |
| 59 | `New.Variety.HasPartitions.eq_zero_of_zero_ring` | 148 | `New.Variety.H.push_bijective_of_points` | 3 | Lib.Cohomology.Etale.Basic 3 |
| 60 | `New.Variety.H.push_bijective_of_points` | 144 | `New.Variety.Comparison.HasUniversalPoints.isBijective` | 1 | Lib.Cohomology.Etale.Basic 1 |
| 61 | `New.Variety.Comparison.HasUniversalPoints.isBijective` | 142 | `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 0 |  |
| 62 | `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` | 141 | `New.Variety.Comparison.isBijective_of_fibres` | 13 | Lib.Cohomology.Etale.BijectiveComparisons 10、Lib.Cohomology.Etale.Basic 3 |
| 63 | `New.Variety.Comparison.isBijective_of_fibres` | 127 | `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 37 | Lib.Cohomology.Etale.Basic 19、Lib.Cohomology.Etale.BijectiveComparisons 10、Lib.General.Algebra.LongExactSequences 5、Lib.General.Algebra.FunctorConstructions 3 |
| 64 | `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` | 89 | `New.Variety.Comparison.devissage` | 34 | Lib.Cohomology.Etale.Basic 16、Lib.Cohomology.Etale.BijectiveComparisons 15、Lib.General.Algebra.LongExactSequences 2、Lib.General.Algebra.FunctorConstructions 1 |
| 65 | `New.Variety.Comparison.devissage` | 54 | `New.Variety.LongExactSeq.Hom.five_lemma` | 22 | Lib.Cohomology.Etale.Basic 13、Lib.General.Algebra.LongExactSequences 4、Lib.Cohomology.Etale.BijectiveComparisons 3、Lib.General.Algebra.FunctorConstructions 2 |
| 66 | `New.Variety.LongExactSeq.Hom.five_lemma` | 31 | `New.Variety.LongExactSeq.Hom.four_lemma` | 2 | Lib.General.Algebra.LongExactSequences 1、Lib.General.Algebra.FunctorConstructions 1 |
| 67 | `New.Variety.LongExactSeq.Hom.four_lemma` | 28 | `New.Variety.LongExactSeq.Hom.rotate` | 9 | Lib.General.Algebra.LongExactSequences 9 |
| 68 | `New.Variety.LongExactSeq.Hom.rotate` | 18 | `New.Variety.LongExactSeq.rotateMap` | 4 | Lib.General.Algebra.LongExactSequences 4 |
| 69 | `New.Variety.LongExactSeq.rotateMap` | 13 | `New.Variety.LongExactSeq.rotate` | 0 |  |
| 70 | `New.Variety.LongExactSeq.rotate` | 12 | `New.Variety.LongExactSeq.exact_f_g` | 4 | Lib.General.Algebra.LongExactSequences 4 |
| 71 | `New.Variety.LongExactSeq.exact_f_g` | 7 | `New.Variety.LongExactSeq.f` | 2 | Lib.General.Algebra.LongExactSequences 2 |
| 72 | `New.Variety.LongExactSeq.f` | 4 | `New.Variety.LongExactSeq.A` | 1 | Lib.General.Algebra.LongExactSequences 1 |
| 73 | `New.Variety.LongExactSeq.A` | 2 | `New.Variety.LongExactSeq` | 0 |  |
| 74 | `New.Variety.LongExactSeq` | 1 | （ここで枝分かれ） | 0 |  |

<details><summary>段 0 `riemannHypothesis` で新しく加わる 1 宣言</summary>

- thm `New.zeta_zeros_on_line`（New.Main）

</details>

<details><summary>段 2 `New.eventually_primeRemainder_le_rpow` で新しく加わる 3 宣言</summary>

- thm `New.dvd_two_mul_succ_and_not_dvd_succ`（New.Reduction.OneSidedBound）
- thm `New.natFloor_rpow_le_two_mul_rpow`（New.Reduction.OneSidedBound）
- thm `New.primeRemainder_sub_primeRemainder_floor_le`（New.Reduction.OneSidedBound）

</details>

<details><summary>段 4 `New.Data.primeRemainder_le` で新しく加わる 15 宣言</summary>

- thm `New.Parameters.placeClass_placeOfInt_eq_neg_one_iff`（New.Reduction.Data.FieldsAndPlaces）
- thm `New.Data.card_aPlaces_mul_mainPrimeSum`（New.Reduction.PrimeSums）
- thm `New.Data.card_filter_mem_bPlaces`（New.Reduction.PrimeSums）
- thm `New.Data.f_eq_card_aPlaces_mul`（New.Reduction.PrimeSums）
- thm `New.Data.mem_aPlaces_iff_of_mul_mem_bPlaces`（New.Reduction.PrimeSums）
- thm `New.Data.sum_aPlaces_lambdaKResidueClass_mul_posPart`（New.Reduction.PrimeSums）
- thm `New.Data.sum_aPlaces_primeSum`（New.Reduction.PrimeSums）
- thm `New.Data.sum_log_weight`（New.Reduction.PrimeSums）
- thm `New.Data.totalRemainder_eq`（New.Reduction.PrimeSums）
- thm `New.lambdaKResidueClass_eq_ite`（New.Reduction.PrimeSums）
- thm `New.sum_lambdaKResidueClass_mul_posPart`（New.Reduction.PrimeSums）
- def `New.lambdaKSum`（New.Reduction.Zeros.PrimeError）
- def `New.primeRemainder`（New.Reduction.Zeros.PrimeError）
- thm `New.primeRemainder_eq_sum`（New.Reduction.Zeros.PrimeError）
- thm `New.primeRemainder_eq_sum_posPart`（New.Reduction.Zeros.PrimeError）

</details>

<details><summary>段 8 `New.exists_isRegularFamily` で新しく加わる 61 宣言</summary>

- thm `New.card_GL_le`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.card_Ô_quot_span`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.principalLevel_le_of_dvd`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.principalLevel_subgroupOf_stdLevel_eq_ker`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.relIndex_principalLevel_le`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.Selmer.oddClassBound_le`（New.Congruences.FirstOrder.TraceRelations）
- thm `New.Selmer.isNegligible_denominatorError`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.isNegligible_padicValNat_card_stdClasses`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.isNegligible_padicValNat_oddClassBound`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.isNegligible_twistError`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.prod_Ioc_natB_le_pow`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.sum_clearingBound_add_padicValNat_le`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.sum_defectBound_mul_log_le`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.sum_half_pow_mul_log_le`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.sum_localDefectBound_mul_log_le`（New.Congruences.FitTwistsExist）
- thm `New.Selmer.sum_padicValNat_mul_log_le`（New.Congruences.FitTwistsExist）
- inductive `New.Data.HasSmallRatios`（New.Determinant.Twist.FitTwists）
- inductive `New.Data.IsDenominatorBound`（New.Determinant.Twist.FitTwists）
- inductive `New.Data.IsNegligible`（New.Determinant.Twist.FitTwists）
- thm `New.Data.IsNegligible.sum_mul_log_le`（New.Determinant.Twist.FitTwists）
- inductive `New.Data.IsRegularFamily`（New.Determinant.Twist.FitTwists）
- def `New.Data.denominatorBudget`（New.Determinant.Twist.FitTwists）
- def `New.Data.regularDenominatorBound`（New.Determinant.Twist.FitTwists）
- def `New.Data.errorUnit`（New.Reduction.Data.AdmissibleData）
- thm `New.Data.log_N_mem`（New.Reduction.Data.AdmissibleData）
- thm `New.Parameters.logLevelMin_mem_Icc`（New.Reduction.Data.AdmissibleData）
- thm `New.log_mul_div_two_pi_mem_Icc`（New.Reduction.Data.AdmissibleData）
- thm `New.one_le_rootDiscr`（New.Reduction.Data.AdmissibleData）
- thm `New.rootDiscr_mem_Icc`（New.Reduction.Data.AdmissibleData）
- thm `New.sum_log_div_card_mem_Icc`（New.Reduction.Data.AdmissibleData）
- thm `New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue`（New.Reduction.Data.LevelAndTwists）
- def `New.Data.logLevelTarget`（New.Reduction.Data.LevelAndTwists）
- thm `New.Data.logLevelTarget_eq_logLevelMin`（New.Reduction.Data.LevelAndTwists）
- thm `New.Data.logLevelTarget_mem_Icc`（New.Reduction.Data.LevelAndTwists）
- thm `New.Data.log_N_mem_Icc`（New.Reduction.Data.LevelAndTwists）
- thm `New.Data.log_N_mem_Icc_logLevelTarget`（New.Reduction.Data.LevelAndTwists）
- thm `New.Data.weight_le_b`（New.Reduction.Data.LevelAndTwists）
- thm `New.Data.M_mem_Icc`（New.Reduction.Data.Magnitudes）
- thm `New.Data.instHasLogUpperLogCastRealFactorialOfHMul`（New.Reduction.Data.Magnitudes）
- thm `New.Data.instHasLogUpperLogHPowRealNatOfHMulCast`（New.Reduction.Data.Magnitudes）
- thm `New.Data.log_classNumber_le`（New.Reduction.Data.Sizes）
- def `New.HeightLe`（New.Reduction.Lattices.Heights）
- thm `New.HeightLe.of_le`（New.Reduction.Lattices.Heights）
- thm `New.HeightLe.of_mul_le`（New.Reduction.Lattices.Heights）
- inductive `New.PrimePadicIso`（New.Reduction.Lattices.Heights）
- def `New.PrimePadicIso.iso`（New.Reduction.Lattices.Heights）
- def `New.PrimePadicIso.prime`（New.Reduction.Lattices.Heights）
- thm `New.Filling.encard_le_of_isIntegral_norm_le`（New.Spanning.RemainingTerms.Box）
- thm `New.Data.card_GL_resField_eq_card_GL_zmod`（New.UpperBound.Objects.LiftChains）
- thm `New.Data.card_pi_GL_chosenPlace`（New.UpperBound.Objects.LiftChains）
- thm `New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX`（New.UpperBound.Objects.LiftChains）
- thm `New.Data.log_chosenGroupOrder_le`（New.UpperBound.Objects.LiftChains）
- thm `New.Data.principalLevel_le_chosenLevel`（New.UpperBound.Objects.LiftChains）
- thm `New.Space.card_stdClasses_le`（New.UpperBound.Size.ClassCount）
- thm `New.Space.isIntegral_conjTranspose_mul_apply`（New.UpperBound.Size.ClassCount）
- thm `New.Space.norm_gram_apply_le_cube`（New.UpperBound.Size.ClassCount）
- thm `New.Space.norm_map_mul_apply_le`（New.UpperBound.Size.ClassCount）
- thm `New.Space.stdClasses_eq_of_gram_eq`（New.UpperBound.Size.ClassCount）
- thm `New.Data.card_stdClasses_le_exp`（New.UpperBound.Size.Estimates）
- thm `New.Data.card_stdClasses_le_exp_mul_log`（New.UpperBound.Size.Estimates）

</details>

<details><summary>段 11 `New.Selmer.denominatorLe_clearingBound` で新しく加わる 61 宣言</summary>

- def `New.Rows.evalForm`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- inductive `New.GL.IsDualIsometry`（Lib.GLn.Dual）
- thm `New.GL.IsDualIsometry.equivariant`（Lib.GLn.Dual）
- thm `New.GL.IsDualIsometry.exists_inv`（Lib.GLn.Dual）
- thm `New.GL.IsDualIsometry.gram_eq`（Lib.GLn.Dual）
- thm `New.GL.IsDualIsometry.mulVec_weylEval`（Lib.GLn.Dual）
- inductive `New.GL.MixedCartanEmbedding`（Lib.GLn.Dual）
- def `New.GL.MixedCartanEmbedding.matrix`（Lib.GLn.Dual）
- thm `New.GL.complementary_columns_symm`（Lib.GLn.Dual）
- thm `New.GL.diagramWeight_zero_eq_sum_min_mul`（Lib.GLn.Dual）
- thm `New.GL.exists_int_duality_matrix`（Lib.GLn.Dual）
- thm `New.GL.exists_sign_minor_columnComplement`（Lib.GLn.Dual）
- thm `New.GL.exists_squarePart_eq`（Lib.GLn.Dual）
- thm `New.GL.exists_star_matrix`（Lib.GLn.Dual）
- thm `New.GL.map_intCast_mul`（Lib.GLn.Dual）
- thm `New.GL.prod_columns_eq_prod_complementary`（Lib.GLn.Dual）
- thm `New.GL.sign_mul_det_complementary_minor`（Lib.GLn.Dual）
- def `New.GL.weylEvalAt`（Lib.GLn.Dual）
- def `New.columnComplement`（Lib.GLn.Dual）
- thm `New.columnComplement_injective`（Lib.GLn.Dual）
- thm `New.exists_isDualIsometry`（Lib.GLn.Dual）
- def `New.fillingComplement`（Lib.GLn.Dual）
- thm `New.fillingComplement_apply`（Lib.GLn.Dual）
- thm `New.fillingComplement_bijective`（Lib.GLn.Dual）
- def `New.mixedCartan`（Lib.GLn.Dual）
- thm `New.nonempty_mixedCartanEmbedding`（Lib.GLn.Dual）
- thm `New.range_columnComplement`（Lib.GLn.Dual）
- thm `New.diagramWeight_add`（Lib.GLn.SchurModule.Basic）
- def `New.GL.comulMatrix`（Lib.GLn.SchurModule.GramMatrix）
- thm `New.GL.comulMatrix_equivariant`（Lib.GLn.SchurModule.GramMatrix）
- thm `New.GL.comulMatrix_isometry`（Lib.GLn.SchurModule.GramMatrix）
- thm `New.GL.comulMatrix_mulVec_weylEval`（Lib.GLn.SchurModule.GramMatrix）
- thm `New.GL.hasLeftInv_comulMatrix`（Lib.GLn.SchurModule.GramMatrix）
- thm `New.GL.vecMul_comulMatrix_eq_iff`（Lib.GLn.SchurModule.GramMatrix）
- thm `New.schur_mulVec_weylEval_of_schurDetExp_eq_zero`（Lib.GLn.SchurModule.SchurMatrix）
- def `New.Rows.levelResidueAt`（Lib.General.Algebra.LevelModulus）
- thm `New.Rows.places_levelModulus`（Lib.General.Algebra.LevelModulus）
- thm `New.Space.add_apply`（Lib.Weil.Construction.AdelicRepresentation）
- thm `New.Space.projOn_mem_finitePart`（Lib.Weil.Construction.VacuumProjections）
- thm `New.Space.rho_finVec_mem_finitePart`（Lib.Weil.Construction.VacuumProjections）
- def `New.Modulus.ResidueRing`（Lib.Weil.DualPair.Defs）
- def `New.Modulus.ideal`（Lib.Weil.DualPair.Defs）
- def `New.Modulus.liftFn`（Lib.Weil.DualPair.Defs）
- thm `New.Modulus.ne_bot`（Lib.Weil.DualPair.Defs）
- def `New.Modulus.places`（Lib.Weil.DualPair.Defs）
- def `New.Modulus.reduction`（Lib.Weil.DualPair.Defs）
- def `New.Rows.modulusResidue`（Lib.Weil.DualPair.KernelDecay）
- def `New.vacuumDatum`（Lib.Weil.DualPair.KernelLaws）
- thm `New.Space.schrodingerOp_mem_finitePart`（Lib.Weil.MixedModel.NamedData）
- thm `New.Space.schrodingerOp_mem_finitePart_of_mem`（Lib.Weil.MixedModel.NamedData）
- def `New.DescentPair.IsTestForm`（New.OneLift.TestedForms）
- def `New.Selmer.DenominatorLe`（New.OneLift.TestedForms）
- def `New.DescentPair.W`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.blockDatum`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.conjKernel`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.fockDatum`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.fockPoly`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.normalizedDescent`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.numbering`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.residueBlockDatum`（New.UpperBound.Objects.AuxiliaryPair）
- def `New.DescentPair.tensorPoly`（New.UpperBound.Objects.AuxiliaryPair）

</details>

<details><summary>段 12 `New.Selmer.exists_operator_det_clearingBound` で新しく加わる 20 宣言</summary>

- thm `New.LevelPlaces.LevelForm.inner_eq_stdClassSum`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.gramForm_mem_embValRing`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.map_inv_weightEmbedding_comp_conj`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.weylGramOver_mul_weylRep`（Lib.Adelic.AutomorphicForms.PAdicGauge）
- thm `New.smul_classSum_mem`（Lib.Adelic.Hecke.ClassSums）
- thm `New.adeleExtension_star`（Lib.ClassField.Places.ValuationSubrings）
- thm `New.fillingMatrixOver_mul_schur`（Lib.GLn.SchurModule.TensorModel）
- def `New.minorsMatrix`（Lib.GLn.SchurModule.TensorModel）
- thm `New.minorsMatrix_transpose`（Lib.GLn.SchurModule.TensorModel）
- thm `New.rowSubst_fillingPoly`（Lib.GLn.SchurModule.TensorModel）
- thm `New.weylGramOver_mul_schur`（Lib.GLn.SchurModule.WeylKernel）
- thm `New.ellVal_le_iff`（Lib.General.NumberTheory.PadicLimitsValuation）
- def `New.Selmer.clearingBound`（New.Congruences.ClearingBound）
- thm `New.Selmer.exp_le_norm_det_smul_of_ellVal_le`（New.Congruences.FirstOrder.DenominatorBound）
- thm `New.Selmer.pow_finrank_le_nnnorm_det`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.add_denominatorError_le_mul_clearingBound`（New.Congruences.FirstOrder.TraceRelations）
- thm `New.Selmer.denominatorError_eq_natCast`（New.Congruences.FirstOrder.TraceRelations）
- thm `New.Selmer.denominatorError_ne_top`（New.Congruences.FirstOrder.TraceRelations）
- def `New.Selmer.twistError`（New.Congruences.GaloisRepresentations.SelmerHypotheses）

</details>

<details><summary>段 13 `New.Selmer.exists_operator_ellVal_le_liftValuationBound` で新しく加わる 5 宣言</summary>

- thm `New.exists_val_coeff_le_val_eval`（Lib.General.Algebra.SeriesBounds）
- def `New.Selmer.PreservesHeckeEigenspaces`（New.Congruences.FirstOrder.DenominatorBound）
- thm `New.Selmer.preservesHeckeEigenspaces_toLin_diagonal`（New.Congruences.FirstOrder.DenominatorBound）
- thm `New.Selmer.exists_diagonal_mem_norm_ge`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.exists_integral_combination_norm_ge`（New.Congruences.FirstOrder.HeckeStrings）

</details>

<details><summary>段 18 `New.Selmer.eventually_exists_hasRootChain` で新しく加わる 11 宣言</summary>

- def `New.Patching.EllAdicIntegers`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.instAlgebraEllAdicIntegersComplex`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.instCommRingEllAdicIntegers`（Lib.GaloisRep.Main.AllRanks）
- def `New.Selmer.cyclotomicInv`（Lib.GaloisRep.Main.SelmerModules）
- thm `New.Selmer.norm_coeff_comp_sub_charpoly_smul_lt_one`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.norm_coeff_lt_one_of_mul_monic`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.norm_eval_one_lt_one`（New.Congruences.FirstOrder.HeckeStrings）
- def `New.Selmer.normalizedIntegralMultiple`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.normalizedIntegralMultiple_coeffs`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.normalizedIntegralMultiple_spec`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.cyclotomicInv_frob`（New.Congruences.GaloisRepresentations.SelmerHypotheses）

</details>

<details><summary>段 21 `New.Patching.Isotypic.attached_galRep` で新しく加わる 2 宣言</summary>

- thm `New.Patching.Isotypic.attached_galRep_of_exists`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.galRep`（Lib.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 22 `New.Patching.Isotypic.exists_attached` で新しく加わる 9 宣言</summary>

- def `New.Patching.Isotypic`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.exists_heckeEigenvalues`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.heckeEigenvalues`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.Isotypic.heckePolyAt`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.isEigenform`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.Isotypic.mem_iff_eventually`（Lib.GaloisRep.Main.AllRanks）
- def `New.Patching.eigenformsAt`（Lib.GaloisRep.Main.AllRanks）
- thm `New.Patching.hasHeckePolyAt_of_mem_eigenformsAt`（Lib.GaloisRep.Main.AllRanks）
- thm `_private.Lib.GaloisRep.Main.AllRanks.0.New.Patching.mem_eigenformsAt_iff`（Lib.GaloisRep.Main.AllRanks）

</details>

<details><summary>段 23 `New.GaloisRep.sphericalCompat_std` で新しく加わる 27 宣言</summary>

- thm `New.AutChar.HasWeight.exists_pow_eq_prod`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.eq_of_mem_integralU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.exists_hasWeight`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.AutChar.exists_hasWeight_of_prod_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.divStar_principalIdele_mem_sup`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.exists_mk_divStar_eq`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.exists_snd_div_divStar_finIdeleIncl_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.exists_unitary_of_mem_rationalU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.finite_u1_classGroup`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.isOpen_integralU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.mem_integralU1_of_snd_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.norm_map_unitary`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.pow_torsionOrder_eq_one`（Lib.ClassField.HeckeCharacter.Basic）
- def `New.rationalU1`（Lib.ClassField.HeckeCharacter.Basic）
- thm `New.reduceAt_eq_one_of_mem_integralU1`（Lib.ClassField.HeckeCharacter.Basic）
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

<details><summary>段 25 `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` で新しく加わる 3 宣言</summary>

- thm `New.GaloisRep.avatar_baseChange`（Lib.ClassField.Avatar.LocalGlobalCompatibility）
- thm `New.IsPlaceOver.exists_localArtin_eq`（Lib.ClassField.Local.ArtinMap）
- thm `New.IsPlaceOver.localArtin_localNorm`（Lib.ClassField.Local.ArtinMap）

</details>

<details><summary>段 26 `New.GaloisRep.avatarCompatAt_of_isSplit` で新しく加わる 46 宣言</summary>

- thm `New.deltaForm_apply`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）
- def `New.freeLevelEquiv`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `New.sum_deltaForm_apply_rep`（Lib.Adelic.AutomorphicForms.HeckeEigenforms）
- thm `New.inf_trivialOn_le_levelOf`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.instIsLevelLevelOf`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.isOpen_levelOf`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.isOpen_principalLevel`（Lib.Adelic.Unitary.CongruenceLevels）
- def `New.levelOf`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.levelOf_le_stdLevel`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.map_eq_one_of_mem_principalLevel`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.mem_levelOf`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.mem_principalLevel`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.mem_prod_finPlace_iff`（Lib.Adelic.Unitary.CongruenceLevels）
- def `New.principalLevel`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.principalLevel_le_levelOf`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.stdLevel.map_eq_one`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.stdLevel.reduceAt_eq_of_atPlace`（Lib.Adelic.Unitary.CongruenceLevels）
- thm `New.stdLevel.reduceAt_eq_one_of_atPlace`（Lib.Adelic.Unitary.CongruenceLevels）
- def `New.stdLevel.reduceFamily`（Lib.Adelic.Unitary.CongruenceLevels）
- def `New.stdLevel.map`（Lib.Adelic.Unitary.Defs）
- def `New.stdLevel.reduceAt`（Lib.Adelic.Unitary.Defs）
- thm `New.stdSpace_J`（Lib.Adelic.Unitary.Defs）
- thm `New.GaloisRep.exists_eigenform_rank_one`（Lib.ClassField.Avatar.LocalGlobalCompatibility）
- def `New.instDivisibleByDiscreteUnitsInt`（Lib.ClassField.GaloisCohomology.KummerCyclicClasses）
- def `New.divStar`（Lib.ClassField.HeckeCharacter.Basic）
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
- thm `New.exists_monoidHom_extend`（Lib.General.Groups.ProfiniteCharacters）
- thm `New.AlgHeckeChar.avatar_frob`（Lib.PadicHodge.Characters）
- thm `New.AlgHeckeChar.eventually_avatar_frob`（Lib.PadicHodge.Characters）
- thm `New.GaloisRep.IsFiniteTypeAt.twist`（Lib.PadicHodge.Characters）
- thm `New.GaloisRep.localConditions_twist`（Lib.PadicHodge.Characters）
- thm `New.Variety.classAut_eq_bot`（Lib.Shimura.HeckeTower.HeckeData）
- thm `New.Variety.eq_one_of_reduceAt_eq_one`（Lib.Shimura.HeckeTower.HeckeData）
- def `New.scalarFin`（Lib.Weil.DualPair.FiniteAction）
- thm `New.heckeGL_dual`（Lib.Weil.Unramified.HeckeGL）
- thm `New.scalar_mul_mem_basicDoubleCoset_iff`（Lib.Weil.Unramified.HeckeGL）
- thm `New.heckeSplit_dual`（Lib.Weil.Unramified.SplitHecke）

</details>

<details><summary>段 29 `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` で新しく加わる 20 宣言</summary>

- def `New.weightEmbedding`（Lib.Adelic.Adeles.Basic）
- def `New.Space.formTranslation`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- thm `New.Space.formTranslation_apply_apply_coe`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）
- def `New.smoothFormRep`（Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms）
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
- def `New.InducesPlacePair`（Lib.GaloisRep.WeightCongruence）
- thm `New.inducesPlacePair_mk`（Lib.GaloisRep.WeightCongruence）

</details>

<details><summary>段 37 `New.Variety.exists_period_map` で新しく加わる 74 宣言</summary>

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
- thm `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`（Lib.General.Algebra.CohomologyBaseChange）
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
- thm `New.Lift.mem_wittOfMaxIdeal`（Lib.PadicHodge.ArtinSchreierSequence）
- thm `New.Lift.teichmuller_mem_wittOfMaxIdeal`（Lib.PadicHodge.ArtinSchreierSequence）
- def `New.Lift.wittOfMaxIdeal`（Lib.PadicHodge.ArtinSchreierSequence）
- thm `New.smul_coe_Cp`（Lib.PadicHodge.PeriodRings.AxTheorem）

</details>

<details><summary>段 38 `New.Variety.finite_padic_cohomology` で新しく加わる 27 宣言</summary>

- thm `New.instCharZeroΩ`（Lib.ClassField.Places.GaloisDefs）
- def `New.instFieldΩ`（Lib.ClassField.Places.GaloisDefs）
- thm `New.instIsAlgClosedΩ`（Lib.ClassField.Places.GaloisDefs）
- thm `New.instIsAlgebraicRatΩ`（Lib.ClassField.Places.GaloisDefs）
- def `New.Ω`（Lib.ClassField.Places.GaloisDefs）
- def `New.Variety.piAbFunctor`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.piAbFunctor.π`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.exists_ellAdicCoeff_modShortExact`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.finite_H_ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.IsCompleteTorsionFree.complete`（Lib.General.Algebra.AdicCompletion）
- def `New.Variety.IsDerivedComplete`（Lib.General.Algebra.AdicCompletion）
- thm `New.isAdicComplete_over_base`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.H.pi_bijective`（Lib.General.Algebra.LongExactSequences）
- def `New.Variety.piAbFunctor.lift`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.IsCompleteTorsionFree.isDerivedComplete`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.cohomology`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.congr`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.exists_apply_eq_of_approx`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.of_isAdicComplete`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.of_retract`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.pi`（Lib.PadicComparison.Completion）
- def `New.Variety.ModShortExact`（Lib.PadicComparison.Completion）
- thm `New.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`（Lib.PadicComparison.Completion）
- thm `New.Variety.modShortExact_of_isReductionMod`（Lib.PadicComparison.Completion）
- thm `New.Variety.modShortExact_of_isSMulRegular_of_isReductionMod`（Lib.PadicComparison.Completion）
- thm `New.Variety.perfectRing_locConstAlg`（Lib.PadicComparison.Descent.TestCategory）

</details>

<details><summary>段 43 `New.Variety.isDetectedAtPoints_projLine` で新しく加わる 5 宣言</summary>

- def `New.Variety.projLine`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLine.unimodularRow`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLinePow`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLineSetoid`（Lib.Cohomology.ProjectiveLine.ChernClass）
- thm `New.Variety.isProperOver_projLinePow`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 44 `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` で新しく加わる 27 宣言</summary>

- def `New.Variety.CommAlg.homOfRingHom`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`（Lib.Cohomology.Etale.FilteredLimits）
- thm `_private.Lib.Cohomology.Etale.FilteredLimits.0.New.Variety.IsCohomContinuous.baseChange_cocone`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.testOfPoint`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.IdealFamily.pullToTests`（Lib.Cohomology.ProperBaseChange.Theorem）
- inductive `New.Variety.IsDetectedAtPoints`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.residueTest`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.botLocusBaseChange`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.isProperOver_botLocusBaseChange`（Lib.Cohomology.ProperBaseChange.Theorem）
- inductive `New.Variety.IdealFamily`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.IdealFamily.botLocus`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.IdealFamily.ideal`（Lib.Cohomology.TorsionTheories）
- thm `New.Variety.IdealFamily.map_eq`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.IdealFamily.whisker`（Lib.Cohomology.TorsionTheories）
- inductive `New.Variety.InvertsPrime`（Lib.Cohomology.TorsionTheories）
- thm `New.Variety.InvertsPrime.isUnit_prime`（Lib.Cohomology.TorsionTheories）
- thm `New.Variety.InvertsPrime.toThePrime`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.TestOver`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.TestOver.toTest`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.elementsProj`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.locConstAlong`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.onePointFunctor`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.ringOf`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.sectionLift`（Lib.Cohomology.TorsionTheories）
- def `New.Variety.CommAlg`（Lib.General.Algebra.FunctorConstructions）
- thm `New.nullstellensatz_exists_le_ker`（Lib.General.Algebra.MultivariatePolynomials）

</details>

<details><summary>段 45 `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` で新しく加わる 4 宣言</summary>

- thm `New.Variety.H.map_map`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.TestCohomology.map_id_apply`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.map_unitPoints_ι_add_eq_zero`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.unitVanishingIdeal`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 46 `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` で新しく加わる 3 宣言</summary>

- thm `New.Variety.TestCohomology.map_eq_zero_of_factors`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.map_unitPoints_ι_eq_zero_of_forall_dvd`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.unitPoints_singleton_le_of_forall_dvd`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 47 `New.Variety.IsProperOver.injective_map_residue` で新しく加わる 5 宣言</summary>

- def `New.Variety.baseChangeOf`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.baseChangeFunctor`（Lib.Cohomology.Etale.FilteredLimits）
- def `New.Variety.baseChangeTransition`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsProperOver.baseChange`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.isProperOver_id_reprBy`（Lib.Cohomology.Etale.ProperFunctors）

</details>

<details><summary>段 48 `New.Variety.IsProperOver.proper_base_change` で新しく加わる 4 宣言</summary>

- thm `New.Variety.IsProperOver.exists_valuativeLift_hasCohomDenseImage`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsProperOver.of_isPullback`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib`（Lib.General.LinearAlgebra.TensorChains）

</details>

<details><summary>段 49 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` で新しく加わる 1 宣言</summary>

- thm `New.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 50 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` で新しく加わる 3 宣言</summary>

- thm `New.Variety.IsAcyclicOver.isCohomEquiv`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.bijective_const_of_isDomain`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.mono_of_app_injective`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 51 `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` で新しく加わる 72 宣言</summary>

- thm `New.Variety.exists_map_dvd_of_mem_map`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instIsAlgClosedResidueField_lib`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomContinuous.of_isRelAffine`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.exists_ringHom_of_locallyConstant`（Lib.Cohomology.Etale.PadicTestAlgebras）
- thm `New.Variety.IsProperOver.isCohomContinuous`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsProperOver.isRelAffine_pointMap`（Lib.Cohomology.Etale.ProperFunctors）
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
- thm `New.Variety.IsProperOver.valuative_cover`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.baseRingMap_mem_placeGraph`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.exists_eq_projHom_comp_of_le_finiteValueSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isProperOver_placeSpace`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.isRelAffine_killingPlaces`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.ResiduePlace.mem_fractionGraph_projHom`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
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
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_sub_mul_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`（Lib.General.Algebra.AbsIntegrallyClosed）
- inductive `New.ThePrime`（Lib.General.Algebra.AdicCompletion）
- thm `New.ThePrime.toFact`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel`（Lib.General.Algebra.MultivariatePolynomials）

</details>

<details><summary>段 52 `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting` で新しく加わる 16 宣言</summary>

- thm `New.Variety.TestCohomology.mayer_vietoris_injective`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.TestCohomology.mayer_vietoris_injective_of_sub_surjective`（Lib.Cohomology.Etale.ProperFunctors）
- thm `_private.Lib.Cohomology.Etale.ProperFunctors.0.New.Variety.map_biprod_lift_neg_biprodAddEquiv_symm`（Lib.Cohomology.Etale.ProperFunctors）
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

<details><summary>段 53 `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting` で新しく加わる 51 宣言</summary>

- thm `New.Variety.instIsAbsIntegrallyClosedLocal`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instIsAbsIntegrallyClosedLocalSubtypeMemValuationSubring`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.isTest_of_preValuationRing`（Lib.Cohomology.Etale.Basic）
- inductive `New.Variety.IsProperOver`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.IsProperOver.diagonal_closed`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.IsProperOver.ext_of_jointly_injective`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.IsProperOver.injective_map_valuationSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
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

</details>

<details><summary>段 54 `New.Variety.IsCohomDense.of_affine_cover` で新しく加わる 4 宣言</summary>

- def `New.Variety.HasZariskiDescent`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.hasZariskiDescent`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.inf`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.IsZariskiLocallyTop`（Lib.General.Algebra.FunctorConstructions）

</details>

<details><summary>段 55 `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts` で新しく加わる 51 宣言</summary>

- def `New.Variety.HasCohomDenseImage`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.exists_quotient`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.exists_valuationSubring_atPrime`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.localization`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.pi`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.baseRingMap`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.baseRingMap_map`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.exists_associated_localization`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.locallyConstant_mem_of_indicator`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.reprMap`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.unitPoints`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.zeroPoints`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.bijectiveUpTo_congr`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.isBijective_congr`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_cech`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.pointMap_id_bijective_of_fullyFaithful`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.HasPartitions.isCohomDense_partition`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.bijective_map_prod_map_of_idempotent`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.elemKillingMaps`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.exists_dvd_idempotent_of_notMem`（Lib.Cohomology.Etale.DenseSubfunctors）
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
- thm `New.Variety.isZeroLocusFamily_zeroPoints`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_eval₂_eq_zero`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.isAlgClosed`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.of_isLocalization`（Lib.General.Algebra.AbsIntegrallyClosed）
- inductive `New.Variety.IsAbsIntegrallyClosedLocal`（Lib.General.Algebra.AbsIntegrallyClosed）

</details>

<details><summary>段 56 `New.Variety.IsTestCohomEquiv.of_connected` で新しく加わる 19 宣言</summary>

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
- thm `New.Variety.IsRelAffine.preimage`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.isRelAffine`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_bot`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.forall_gt_of_chain_counterexample`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.injective_of_isFilteredColimit_of_map_eq_zero`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.surjective_of_isFilteredColimit_of_exists_lift`（Lib.Cohomology.Etale.ProperFunctors）
- thm `_private.Lib.Cohomology.Etale.ProperFunctors.0.New.Variety.bijective_map_fromPreimage_or_exists_isIdempotentElem`（Lib.Cohomology.Etale.ProperFunctors）

</details>

<details><summary>段 57 `_private.Lib.Cohomology.Etale.ProperFunctors.0.New.Variety.bijective_prod_map_sup_span_of_isCohomDense` で新しく加わる 13 宣言</summary>

- thm `New.Variety.IsCohomDense.mono`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.of_preimage_le`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.of_top_le`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.preimage`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsCohomDense.trans`（Lib.Cohomology.Etale.DenseSubfunctors）
- def `New.Variety.IsRelAffine`（Lib.Cohomology.Etale.FilteredLimits）
- inductive `New.Variety.IsZeroLocusFamily`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.antitone`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.antitone_preimage`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_sSup_iff`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.mem_sup_iff`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.subsingleton_of_mem_span_of_mem_span_one_sub`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsZeroLocusFamily.subsingleton_of_mem_top`（Lib.Cohomology.Etale.ProperFunctors）

</details>

<details><summary>段 58 `New.Variety.TestCohomology.mayer_vietoris_bijective` で新しく加わる 35 宣言</summary>

- def `New.Variety.IsCohomDense`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomEquiv.comp_iff`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsComparableRing.id`（Lib.Cohomology.Etale.Basic）
- inductive `New.Variety.IsTest`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.isComparableRing`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.isComparableRing_of_associated`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.isReduced`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.quotient`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsTest.toIsAbsIntegrallyClosed`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.PointFunctor`（Lib.Cohomology.Etale.Basic）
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
- thm `New.Variety.TestCohomology.isCohomEquiv_sup_of_isCohomDense`（Lib.Cohomology.Etale.ProperFunctors）
- thm `_private.Lib.Cohomology.Etale.ProperFunctors.0.New.Variety.TestCohomology.prod_map_homOfLe_eq_comp`（Lib.Cohomology.Etale.ProperFunctors）
- def `New.Variety.H.add`（Lib.Cohomology.Hodge.CupProduct）
- def `New.Variety.addCommGroupH`（Lib.Cohomology.Hodge.CupProduct）
- inductive `New.Variety.IsAbsIntegrallyClosed`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root_of_coeffs_subset_range`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.of_surjective`（Lib.General.Algebra.AbsIntegrallyClosed）
- def `New.Variety.IsComparableRing`（Lib.General.Algebra.AbsIntegrallyClosed）
- def `CategoryTheory.Subfunctor.whisker`（Lib.General.Algebra.FunctorConstructions）
- thm `New.Variety.LongExactSeq.f_injective_of_g_surjective`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.isCohomEquiv_quotient_of_acyclic`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 59 `New.Variety.HasPartitions.eq_zero_of_zero_ring` で新しく加わる 3 宣言</summary>

- inductive `New.Variety.HasPartitions`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.HasPartitions.bijective_prod`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.IsQuotientByElem`（Lib.Cohomology.Etale.Basic）

</details>

<details><summary>段 60 `New.Variety.H.push_bijective_of_points` で新しく加わる 1 宣言</summary>

- thm `New.Variety.Comparison.pull_id_eq_push`（Lib.Cohomology.Etale.Basic）

</details>

<details><summary>段 62 `New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback` で新しく加わる 13 宣言</summary>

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

<details><summary>段 63 `New.Variety.Comparison.isBijective_of_fibres` で新しく加わる 37 宣言</summary>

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
- thm `New.Variety.instIsGrothendieckAbelianAbFunctor`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.mapExactFunctor_mapExactFunctor`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.pointMap`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.reprBy`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.reprFunctor`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.sigma.desc`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.sigma.ι`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.Comparison.IsBijective.precomp_of_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsBijective.trans`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.Comparison.IsBijective.trans_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomEquiv.bij`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsCohomEquiv.of_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.IsPointwiseSurjective.isCover`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isCohomEquiv_iff_isBijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_fibreProd`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.isPullback_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.pointMap_comp`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.IsPointwiseSurjective`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.freeAb.homEquiv`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.sigma`（Lib.General.Algebra.FunctorConstructions）
- thm `New.Variety.Comparison.bijective_iff_of_comm_sq`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.Comparison.pull_hom_covariant`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.H.sigma_bijective`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.bijective_succ_family`（Lib.General.Algebra.LongExactSequences）
- def `New.Variety.LongExactSeq.covariant`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 64 `New.Variety.Comparison.bijectiveUpTo_of_cech_pred` で新しく加わる 34 宣言</summary>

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
- def `New.Variety.freeAbMap`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instEpiFunctorAbπ`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.isoOfAppBijective`（Lib.Cohomology.Etale.Basic）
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
- def `New.Variety.freeAb`（Lib.General.Algebra.FunctorConstructions）
- thm `New.Variety.BijectiveUpTo.congr`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.StepwiseFourLemma.bijectiveUpTo_quotient`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 65 `New.Variety.Comparison.devissage` で新しく加わる 22 宣言</summary>

- inductive `New.Variety.Comparison`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.coeffHom`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.functor`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.Comparison.pull`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.H`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.H.map`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.H.push`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.HasAbFunctorExt`（Lib.Cohomology.Etale.Basic）
- inductive `New.Variety.IsExactFunctor`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsExactFunctor.toAdditive`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsExactFunctor.toPreservesFiniteColimits`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsExactFunctor.toPreservesFiniteLimits`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.instHasAbFunctorExt`（Lib.Cohomology.Etale.Basic）
- inductive `New.Variety.Devissage`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `New.Variety.H.subsingleton_of_id_eq_zero`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.IsClosedClass`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.AbFunctor`（Lib.General.Algebra.FunctorConstructions）
- def `New.Variety.restrictAlong`（Lib.General.Algebra.FunctorConstructions）
- thm `New.Variety.Comparison.pull_hom_contravariant`（Lib.General.Algebra.LongExactSequences）
- def `New.Variety.LongExactSeq.contravariant`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.exact_of_shortComplex_exact`（Lib.General.Algebra.LongExactSequences）
- inductive `New.Variety.StepwiseFourLemma`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 66 `New.Variety.LongExactSeq.Hom.five_lemma` で新しく加わる 2 宣言</summary>

- def `New.Variety.AllBijective`（Lib.General.Algebra.FunctorConstructions）
- thm `New.Variety.allBijective_iff_forall_bijectiveUpTo`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 67 `New.Variety.LongExactSeq.Hom.four_lemma` で新しく加わる 9 宣言</summary>

- def `New.Variety.BijectiveUpTo`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.BijectiveUpTo.injective`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.BijectiveUpTo.surjective`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.eq_zero_of_delta_eq_zero`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.exists_preimage`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.exists_preimage_mod_f`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.rotateMap_injective`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.rotateMap_surjective`（Lib.General.Algebra.LongExactSequences）
- def `_private.Lib.General.Algebra.LongExactSequences.0.New.Variety.LongExactSeq.rotate.match_1.splitter`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 68 `New.Variety.LongExactSeq.Hom.rotate` で新しく加わる 4 宣言</summary>

- inductive `New.Variety.LongExactSeq.Hom`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_delta`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_f`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.Hom.comm_g`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 70 `New.Variety.LongExactSeq.rotate` で新しく加わる 4 宣言</summary>

- thm `New.Variety.LongExactSeq.exact_delta_f`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.exact_g_delta`（Lib.General.Algebra.LongExactSequences）
- thm `New.Variety.LongExactSeq.injective_f`（Lib.General.Algebra.LongExactSequences）
- def `New.Variety.LongExactSeq.δ`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 71 `New.Variety.LongExactSeq.exact_f_g` で新しく加わる 2 宣言</summary>

- def `New.Variety.LongExactSeq.C`（Lib.General.Algebra.LongExactSequences）
- def `New.Variety.LongExactSeq.g`（Lib.General.Algebra.LongExactSequences）

</details>

<details><summary>段 72 `New.Variety.LongExactSeq.f` で新しく加わる 1 宣言</summary>

- def `New.Variety.LongExactSeq.B`（Lib.General.Algebra.LongExactSequences）

</details>

