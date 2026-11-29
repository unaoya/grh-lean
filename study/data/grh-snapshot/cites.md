# 引用数と、主定理から下る構造：`study/data/grh-snapshot/decls`

生成：`study/tools/cite_counts.py`。機械の集計。

## 1. よく引用される宣言

### New・Main の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Data.le_constantBound` | New.Reduction.Data.Magnitudes | 229 | 0 | 229 | 216 | 2727 | 2727 |
| `New.Data.scale_inequalities` | New.Reduction.Data.Magnitudes | 227 | 0 | 227 | 214 | 2726 | 2726 |
| `New.Data.le_of_hasLogBound` | New.Reduction.Data.Magnitudes | 138 | 0 | 138 | 137 | 2726 | 2726 |
| `New.Data.m_eq_two_mul_varrho_add_two` | New.UpperBound.Objects.Columns | 95 | 1 | 94 | 94 | 2726 | 2726 |
| `New.Data.r_add_one` | New.Reduction.Data.Magnitudes | 90 | 0 | 90 | 87 | 2726 | 2726 |
| `New.Data.nat_le_of_hasLogBound` | New.Reduction.Data.Magnitudes | 86 | 0 | 86 | 81 | 2726 | 2726 |
| `New.Filling.N_prime` | New.Spanning.Unfolding.Setup | 76 | 0 | 76 | 71 | 1497 | 1497 |
| `New.Data.k_pos` | New.Reduction.Data.Magnitudes | 71 | 0 | 71 | 71 | 2726 | 2726 |
| `New.Filling.one_le_b` | New.Spanning.Unfolding.Setup | 66 | 0 | 66 | 65 | 1497 | 1497 |
| `New.Data.k_even` | New.Reduction.Data.Magnitudes | 65 | 0 | 65 | 65 | 2726 | 2726 |
| `New.Data.hundred_mul_m_le_k` | New.Reduction.Data.Magnitudes | 57 | 0 | 57 | 57 | 2726 | 2726 |
| `New.Data.k_add_t_add_one_le_halfGap` | New.Reduction.Data.Magnitudes | 46 | 0 | 46 | 46 | 618 | 618 |
| `New.Data.card_rowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | 44 | 0 | 44 | 42 | 885 | 885 |
| `New.Data.r_odd` | New.Reduction.Data.Magnitudes | 44 | 0 | 44 | 41 | 2726 | 2726 |
| `New.Data.liftWeight_eq` | New.Reduction.Data.Magnitudes | 40 | 0 | 40 | 40 | 2726 | 2726 |
| `New.Floors.IsCutBessel.toRealPlaceSizes` | New.Spanning.Frames.RealShells | 39 | 25 | 14 | 18 | 136 | 136 |
| `New.Data.k_le_r` | New.Reduction.Data.Magnitudes | 38 | 0 | 38 | 38 | 2726 | 2726 |
| `New.Data.HasLogBound.pos` | New.Reduction.Data.Magnitudes | 36 | 0 | 36 | 33 | 2726 | 2726 |
| `New.Filling.thousand_le_b` | New.Spanning.Unfolding.Setup | 32 | 0 | 32 | 31 | 1497 | 1497 |
| `New.Filling.levelPrime_prime_and_ne` | New.Spanning.Unfolding.Setup | 30 | 0 | 30 | 27 | 1497 | 1497 |
| `New.Parameters.isPrimitiveRoot_zeta` | New.Reduction.Data.FieldsAndPlaces | 28 | 0 | 28 | 24 | 2987 | 2987 |
| `New.Data.t_odd` | New.Reduction.Data.Magnitudes | 28 | 0 | 28 | 28 | 711 | 711 |
| `New.Data.m_even` | New.Reduction.Data.Magnitudes | 27 | 0 | 27 | 25 | 2726 | 2726 |
| `New.Data.card_X` | New.UpperBound.Objects.Columns | 26 | 0 | 26 | 21 | 233 | 233 |
| `New.FrobeniusCycle.prime` | New.UpperBound.ElementaryDivisors.TwistingData | 25 | 0 | 25 | 19 | 113 | 113 |

### Lib の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.map_star_complex` | Lib.Adelic.Adeles.Basic | 109 | 0 | 109 | 107 | 8922 | 5680 |
| `New.besselFrame_castSucc` | Lib.Adelic.Witt.WittTheorem | 103 | 0 | 103 | 99 | 2016 | 1921 |
| `New.mem_Ô` | Lib.Adelic.Adeles.Basic | 93 | 0 | 93 | 82 | 10285 | 5697 |
| `New.reindex_equiv` | Lib.General.Groups.CongruenceSubgroups | 93 | 0 | 93 | 93 | 8006 | 5397 |
| `New.besselFrame_top` | Lib.Adelic.Witt.WittTheorem | 89 | 0 | 89 | 86 | 2050 | 1949 |
| `New.mem_intGL` | Lib.General.Groups.CongruenceSubgroups | 88 | 1 | 87 | 84 | 8446 | 5418 |
| `New.Gf.mem_supportedOn` | Lib.Adelic.Unitary.ComponentsAndBlockSums | 76 | 0 | 76 | 68 | 7487 | 5131 |
| `New.star_mem_Ô` | Lib.Adelic.Adeles.Basic | 74 | 0 | 74 | 73 | 7784 | 5303 |
| `New.rep_apply_apply` | Lib.General.Analysis.HolomorphicIntegrals | 74 | 0 | 74 | 74 | 2193 | 1557 |
| `New.star_algebraMap_finAdele` | Lib.Adelic.Adeles.Basic | 72 | 5 | 67 | 70 | 8158 | 5317 |
| `New.mem_levelSpace` | Lib.Adelic.Hecke.Basic | 71 | 0 | 71 | 69 | 995 | 577 |
| `New.pairChar_apply` | Lib.Weil.DualPair.WeilAction | 66 | 0 | 66 | 59 | 1808 | 1430 |
| `New.G.adeleMatrix_one` | Lib.Adelic.Unitary.Defs | 64 | 0 | 64 | 64 | 1883 | 1156 |
| `New.v_uniformizer` | Lib.Adelic.Adeles.Basic | 63 | 0 | 63 | 63 | 8503 | 5481 |
| `New.IsIntMatrix.mul` | Lib.General.LinearAlgebra.IntegralLattices | 63 | 0 | 63 | 60 | 2305 | 2125 |
| `New.FinPlace.isPlaceOver_placeOver` | Lib.ClassField.Places.ValuationSubrings | 62 | 8 | 54 | 62 | 3769 | 3213 |
| `New.Exchange.SplitTameChar.readsAt` | Lib.ClassField.HeckeCharacter.SplitTameCharacters | 62 | 31 | 31 | 62 | 199 | 156 |
| `New.Variety.freeAb.hom_ext` | Lib.Cohomology.Etale.Basic | 58 | 0 | 58 | 57 | 508 | 60 |
| `New.Space.Splitting.coord_mul_frame` | Lib.Weil.MixedModel.IsotropicSplitting | 56 | 0 | 56 | 44 | 1568 | 899 |
| `New.card_ResField` | Lib.Adelic.Adeles.Basic | 56 | 0 | 56 | 55 | 10452 | 5789 |
| `New.FinPlace.q_bounds` | Lib.Adelic.Adeles.Basic | 54 | 0 | 54 | 53 | 10498 | 5800 |
| `New.FitsRanks.refl` | Lib.GLn.SchurModule.SchurMatrix | 54 | 0 | 54 | 49 | 7407 | 5130 |
| `New.mem_star_place` | Lib.Adelic.Adeles.Basic | 54 | 0 | 54 | 53 | 7534 | 5269 |
| `New.FinPlace.one_lt_q` | Lib.Adelic.Adeles.Basic | 52 | 0 | 52 | 49 | 10510 | 5800 |
| `New.toAdele_apply_snd` | Lib.Adelic.Adeles.Basic | 52 | 0 | 52 | 51 | 7851 | 5183 |

### instance（New・Main と Lib）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 6931 | 6141 | 790 | 6930 | 9539 | 5687 |
| `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 5585 | 4672 | 913 | 5585 | 9273 | 5598 |
| `New.instGroupGf` | Lib.Adelic.Unitary.Defs | 2949 | 2201 | 748 | 2901 | 8080 | 5216 |
| `New.ThePrime.toFact` | Lib.General.Algebra.AdicCompletion | 2634 | 2430 | 204 | 2634 | 3227 | 1237 |
| `New.Shape.fintypeIndex` | Lib.General.Groups.BesselGroups | 2545 | 2403 | 142 | 2537 | 3493 | 3137 |
| `New.Shape.decEqIndex` | Lib.General.Groups.BesselGroups | 2498 | 2337 | 161 | 2492 | 2946 | 2587 |
| `New.instStarRing𝔸f` | Lib.Adelic.Adeles.Basic | 2496 | 1214 | 1282 | 2484 | 9666 | 5643 |
| `New.Parameters.instFieldE` | New.Reduction.Data.FieldsAndPlaces | 2337 | 1975 | 362 | 2310 | 3122 | 3122 |
| `New.isIntegral_rat` | Lib.Adelic.Adeles.Basic | 1762 | 1265 | 497 | 1748 | 10773 | 6140 |
| `New.Parameters.instCMTypeE` | New.Reduction.Data.FieldsAndPlaces | 1481 | 1193 | 288 | 1477 | 3006 | 3006 |
| `New.instFieldΩ` | Lib.ClassField.Places.GaloisDefs | 1450 | 1384 | 66 | 1445 | 4815 | 3699 |
| `New.Data.instNumberFieldE` | New.Reduction.Data.AdmissibleData | 1433 | 966 | 467 | 1428 | 2726 | 2726 |
| `New.instFieldResField` | Lib.Adelic.Adeles.Basic | 1415 | 893 | 522 | 1407 | 10599 | 5814 |
| `New.CMType.toPlaceEmbedding` | Lib.Adelic.Adeles.Basic | 1248 | 521 | 727 | 1248 | 8921 | 5432 |
| `New.instDecidableEqInfinitePlace_lib` | Lib.Adelic.Adeles.Basic | 1150 | 580 | 570 | 1150 | 8529 | 5449 |
| `New.EmbeddedNumberField.toAlgebra` | Lib.ClassField.Places.DecompositionCompletion | 1120 | 1035 | 85 | 1098 | 4397 | 3470 |
| `New.instMeasurableSpaceMatrix_lib` | Lib.General.Groups.CongruenceSubgroups | 1096 | 713 | 383 | 1094 | 8545 | 5876 |
| `New.Period.instCommRingOFlat` | Lib.PadicHodge.PeriodRings.Ainf | 1082 | 843 | 239 | 995 | 2040 | 660 |
| `New.instNormedAddCommGroup𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1077 | 808 | 269 | 1036 | 2498 | 1646 |
| `New.instNormedSpaceComplex𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1067 | 798 | 269 | 1028 | 2496 | 1646 |
| `New.Data.instIsCMFieldE` | New.Reduction.Data.AdmissibleData | 1006 | 685 | 321 | 1006 | 2726 | 2726 |
| `New.instTopologicalSpaceGf` | Lib.Adelic.Unitary.Defs | 940 | 520 | 420 | 920 | 7438 | 5133 |
| `New.instInvolutiveStarFinPlace` | Lib.Adelic.Adeles.Basic | 858 | 347 | 511 | 846 | 8985 | 5739 |
| `New.instContinuousAddComplex_lib` | Lib.Shimura.ComplexTheta.AppellHumbertData | 855 | 187 | 668 | 797 | 7646 | 5258 |
| `New.EmbeddedNumberField.toNumberField` | Lib.ClassField.Places.DecompositionCompletion | 760 | 598 | 162 | 729 | 4310 | 3454 |

### New・Main の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.Parameters` | New.Reduction.Data.FieldsAndPlaces | 3217 | 3216 | 1 | 3158 | 3227 | 3227 |
| `New.Data` | New.Reduction.Data.AdmissibleData | 2715 | 2714 | 1 | 2640 | 2726 | 2726 |
| `New.Data.towerExp` | New.Reduction.Data.AdmissibleData | 2056 | 1703 | 353 | 2028 | 2726 | 2726 |
| `New.Data.E` | New.Reduction.Data.AdmissibleData | 1945 | 1627 | 318 | 1936 | 2726 | 2726 |
| `New.Filling` | New.Spanning.Unfolding.Setup | 1384 | 1381 | 3 | 1235 | 1497 | 1497 |
| `New.Data.m` | New.Reduction.Data.AdmissibleData | 794 | 526 | 268 | 788 | 2726 | 2726 |
| `New.Data.Φ` | New.Reduction.Data.AdmissibleData | 786 | 588 | 198 | 780 | 2726 | 2726 |
| `New.Data.t` | New.Reduction.Data.AdmissibleData | 762 | 452 | 310 | 759 | 2726 | 2726 |
| `New.Filling.G` | New.Spanning.Unfolding.Setup | 717 | 675 | 42 | 684 | 1497 | 1497 |
| `New.Data.RowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | 668 | 558 | 110 | 654 | 2726 | 2726 |
| `New.Parameters.E` | New.Reduction.Data.FieldsAndPlaces | 644 | 411 | 233 | 616 | 3123 | 3123 |
| `New.Parameters.d` | New.Reduction.Data.FieldsAndPlaces | 551 | 182 | 369 | 526 | 3209 | 3209 |
| `New.Data.n` | New.Reduction.Data.AdmissibleData | 505 | 322 | 183 | 505 | 2726 | 2726 |
| `New.Filling.Classes` | New.Spanning.Unfolding.Setup | 483 | 455 | 28 | 458 | 1497 | 1497 |
| `New.DescentPair.toLevelPlaces` | New.UpperBound.Objects.AuxiliaryPair | 480 | 408 | 72 | 456 | 652 | 652 |
| `New.Floors.PlaceData` | New.Spanning.Frames.Levels | 468 | 465 | 3 | 404 | 646 | 646 |
| `New.Filling.ratMiddle` | New.Spanning.Unfolding.Setup | 455 | 256 | 199 | 440 | 1497 | 1497 |
| `New.DescentPair` | New.UpperBound.Objects.AuxiliaryPair | 422 | 395 | 27 | 356 | 861 | 861 |
| `New.Parameters.q₀` | New.Reduction.Data.FieldsAndPlaces | 383 | 42 | 341 | 353 | 3222 | 3222 |
| `New.Filling.GFin` | New.Spanning.Unfolding.Setup | 380 | 231 | 149 | 350 | 1497 | 1497 |
| `New.Data.InitIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | 374 | 276 | 98 | 367 | 2726 | 2726 |
| `New.Data.MFoldTwist` | New.Reduction.Data.LevelAndTwists | 370 | 344 | 26 | 364 | 452 | 452 |
| `New.Filling.N` | New.Spanning.Unfolding.Setup | 366 | 192 | 174 | 341 | 1497 | 1497 |
| `New.Data.TameChar` | New.Reduction.Data.LevelAndTwists | 366 | 322 | 44 | 345 | 2726 | 2726 |
| `New.Data.Twist.toTameChar` | New.Reduction.Data.LevelAndTwists | 364 | 222 | 142 | 357 | 2726 | 2726 |

### Lib の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `New.CMType` | Lib.Adelic.Adeles.Basic | 5890 | 5840 | 50 | 5886 | 9651 | 5744 |
| `New.𝔸f` | Lib.Adelic.Adeles.Basic | 5015 | 3765 | 1250 | 4924 | 10658 | 5755 |
| `New.FinPlace` | Lib.Adelic.Adeles.Basic | 4399 | 3704 | 695 | 4293 | 11612 | 6132 |
| `New.Gf` | Lib.Adelic.Unitary.Defs | 3299 | 2753 | 546 | 3233 | 8080 | 5216 |
| `New.Shape` | Lib.General.Groups.BesselGroups | 3058 | 3016 | 42 | 3033 | 5773 | 5360 |
| `New.ThePrime` | Lib.General.Algebra.AdicCompletion | 2827 | 2815 | 12 | 2826 | 3256 | 1237 |
| `New.U` | Lib.General.Groups.CongruenceSubgroups | 2801 | 1615 | 1186 | 2775 | 10116 | 6337 |
| `New.Shape.ϱ` | Lib.General.Groups.BesselGroups | 2796 | 2537 | 259 | 2781 | 5734 | 5339 |
| `New.Shape.κ` | Lib.General.Groups.BesselGroups | 2713 | 2464 | 249 | 2698 | 5695 | 5289 |
| `New.Shape.MiddleIndex` | Lib.General.Groups.BesselGroups | 2655 | 2419 | 236 | 2642 | 5678 | 5280 |
| `New.Space` | Lib.Adelic.Unitary.Defs | 2581 | 2484 | 97 | 2568 | 7256 | 5117 |
| `New.Shape.BesselIndex` | Lib.General.Groups.BesselGroups | 2545 | 2462 | 83 | 2533 | 5649 | 5265 |
| `New.USign` | Lib.General.Groups.CongruenceSubgroups | 2212 | 1677 | 535 | 2212 | 8040 | 5316 |
| `New.𝔸` | Lib.Adelic.Adeles.Basic | 2164 | 1402 | 762 | 2159 | 9082 | 5524 |
| `New.WeilData` | Lib.Weil.Construction.WeilData | 1995 | 1974 | 21 | 1977 | 7781 | 5287 |
| `New.GInf` | Lib.Adelic.Unitary.Defs | 1885 | 1474 | 411 | 1867 | 7550 | 5177 |
| `New.G` | Lib.Adelic.Unitary.Defs | 1811 | 1502 | 309 | 1795 | 7467 | 5142 |
| `New.LocField` | Lib.Adelic.Adeles.Basic | 1524 | 1014 | 510 | 1489 | 10951 | 5875 |
| `New.Ω` | Lib.ClassField.Places.GaloisDefs | 1451 | 1386 | 65 | 1445 | 4816 | 3699 |
| `New.ResField` | Lib.Adelic.Adeles.Basic | 1438 | 933 | 505 | 1428 | 10600 | 5814 |
| `New.Ô` | Lib.Adelic.Adeles.Basic | 1306 | 686 | 620 | 1277 | 10353 | 5720 |
| `New.Shape.Form.splitGram` | Lib.General.Groups.BesselGroups | 1257 | 826 | 431 | 1255 | 2867 | 2542 |
| `New.𝒮` | Lib.Weil.Construction.AdelicRepresentation | 1147 | 927 | 220 | 1093 | 7256 | 5117 |
| `New.Shape.Form.G` | Lib.General.Groups.BesselGroups | 1121 | 883 | 238 | 1117 | 2742 | 2455 |
| `New.Period.OFlat` | Lib.PadicHodge.PeriodRings.Ainf | 1086 | 852 | 234 | 996 | 2040 | 660 |

## 2. 引用数の分布（定理）

| 直接使う宣言の数 | New・Main の定理 | Lib の定理 |
|---|---:|---:|
| 0 | 201 | 354 |
| 1 | 4363 | 4238 |
| 2〜4 | 2869 | 4886 |
| 5〜19 | 638 | 2585 |
| 20〜99 | 73 | 401 |
| 100 以上 | 15 | 56 |

使われる数が 0 の定理は、主定理か、どこからも使われない定理。1 の定理は、一つの証明のための補題。

## 3. 主定理からの距離（ファイル・ディレクトリ）

宣言の辺をまとめた辺で、ファイルの根 `Main`（`src/Main.lean`。どこからも import されない唯一のファイル）から何段で届くか。

- ファイル：距離 0：1、距離 1：3、距離 2：11、距離 3：40、距離 4：170、距離 5：191、距離 6：176、距離 7：88、距離 8：48、距離 9：23、距離 10：30、距離 11：17、距離 12：4
- ディレクトリ：距離 0：1、距離 1：3、距離 2：15、距離 3：8、距離 4：2

ディレクトリ（距離 1 と 2）：

- 距離 1：`New.Reduction`、`Statements`、`New.Main`
- 距離 2：`New.Spanning`、`New.UpperBound`、`Lib.Weil`、`Lib.General`、`Lib.Adelic`、`Lib.Shimura`、`Lib.ClassField`、`New.Determinant`、`Lib.Cohomology`、`Lib.PadicHodge`、`New.OneLift`、`New.Derivatives`、`Lib.PadicComparison`、`Lib.GLn`、`Lib.Analytic`

## 4. 背骨：根から、閉包の一番大きい子をたどる

各段の「新しく加わる」は、その宣言の閉包から、一つ下の段（閉包の一番大きい子）の閉包を引いたもの。その段の証明が、主な材料のほかに新しく持ち込むもの。

| 段 | 宣言 | 閉包 | 一番大きい子 | 新しく加わる | そのモジュール |
|---:|---|---:|---|---:|---|
| 0 | `riemannHypothesis` | 25939 | `New.grh` | 1 | New.Main 1 |
| 1 | `New.grh` | 25937 | `New.eventually_primeRemainder_le_rpow` | 97 | Lib.Analytic.QuadraticTwist 35、Lib.Analytic.DirichletTheta 34、Lib.Analytic.PolyaVinogradov 9、Lib.Analytic.Landau 7 ほか |
| 2 | `New.eventually_primeRemainder_le_rpow` | 25839 | `New.eventually_primeRemainder_natCast_le` | 3 | New.Reduction.OneSidedBound 3 |
| 3 | `New.eventually_primeRemainder_natCast_le` | 25835 | `New.Data.primeRemainder_le` | 181 | New.Reduction.Data.Existence 108、Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth 18、Lib.Analytic.Primes 12、Lib.Analytic.PrimeNumberTheorem.Tauberian 12 ほか |
| 4 | `New.Data.primeRemainder_le` | 25653 | `New.star_inequality` | 15 | New.Reduction.PrimeSums 10、New.Reduction.Zeros.PrimeError 4、New.Reduction.Data.FieldsAndPlaces 1 |
| 5 | `New.star_inequality` | 25637 | `New.Data.integral_forms_long` | 2313 | New.UpperBound.ElementaryDivisors.RootLemma 98、New.UpperBound.Seesaw.NeighbourLattice 91、New.UpperBound.Seesaw.EdgePairEvaluation 78、New.UpperBound.Objects.LiftLawsModuloN 75 ほか |
| 6 | `New.Data.integral_forms_long` | 23323 | `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 1182 | New.Determinant.AuxiliaryForms.PathData 85、New.Determinant.AuxiliaryForms.Turns 79、New.Determinant.AuxiliaryForms.LastPath 58、New.Determinant.Chain.TriangleLifts 54 ほか |
| 7 | `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 22140 | `New.exists_isRegularFamily` | 5474 | New.Spanning.Unfolding.Setup 145、New.OneLift.FalseLifts.BottomOfTower 103、New.Spanning.Bessel.Basic 101、Lib.DiscreteSeries.Bruhat.FloorGroups 91 ほか |
| 8 | `New.exists_isRegularFamily` | 16665 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 60 | New.Congruences.FitTwistsExist 10、New.Reduction.Data.AdmissibleData 7、New.Reduction.Data.LevelAndTwists 7、New.Determinant.Twist.FitTwists 6 ほか |
| 9 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 16604 | `New.Selmer.denominatorLe_range_goodLift` | 2934 | New.Congruences.Selmer.SelmerData 77、Lib.CM.Sigma.ThetaSections 65、Lib.SiegelWeil.SingularForms.CentreCoefficients 58、Lib.Weil.Construction.ThetaDictionary 57 ほか |
| 10 | `New.Selmer.denominatorLe_range_goodLift` | 13669 | `New.Selmer.denominatorLe_clearingBound` | 965 | Lib.Adelic.TraceFormula.LineStabiliser 82、Lib.Adelic.TraceFormula.CoprimeFactors 49、Lib.Adelic.TraceFormula.FibreIntegral 46、Lib.DiscreteSeries.Character.WeylCharacterFormula 46 ほか |
| 11 | `New.Selmer.denominatorLe_clearingBound` | 12703 | `New.Selmer.exists_operator_det_clearingBound` | 55 | Lib.GLn.Dual 26、New.UpperBound.Objects.AuxiliaryPair 9、Lib.GLn.SchurModule.GramMatrix 6、Lib.General.Algebra.LevelModulus 2 ほか |
| 12 | `New.Selmer.exists_operator_det_clearingBound` | 12647 | `New.Selmer.exists_operator_ellVal_le_liftValuationBound` | 20 | Lib.Adelic.AutomorphicForms.PAdicGauge 5、Lib.GLn.SchurModule.TensorModel 4、New.Congruences.FirstOrder.TraceRelations 4、Lib.GLn.SchurModule.WeylKernel 1 ほか |
| 13 | `New.Selmer.exists_operator_ellVal_le_liftValuationBound` | 12626 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForms` | 5 | New.Congruences.FirstOrder.HeckeStrings 2、New.Congruences.FirstOrder.DenominatorBound 2、Lib.General.Algebra.SeriesBounds 1 |
| 14 | `New.Selmer.exists_linearMap_eq_smul_mem_integralForms` | 12620 | `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` | 485 | Lib.General.Groups.CharacterTheory 59、Lib.LocalGL.Green.HallAlgebra 47、Lib.LocalGL.Green.TauFunctions 31、Lib.Adelic.AutomorphicForms.PAdicGauge 31 ほか |
| 15 | `New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms` | 12134 | `New.Selmer.exists_taylorWilesPlaces_hasRootChain` | 1808 | Lib.PadicHodge.Kisin.Modules 91、New.Congruences.Lifting.ExponentLattices 84、New.Congruences.FirstOrder.RibetMatrices 69、New.Congruences.FirstOrder.OnePrime 67 ほか |
| 16 | `New.Selmer.exists_taylorWilesPlaces_hasRootChain` | 10325 | `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 446 | New.Congruences.FirstOrder.KummerMaps 73、Lib.ClassField.GreenbergWiles.Relations 48、Lib.ClassField.GreenbergWiles.SelmerLevels 39、New.Congruences.FirstOrder.TrianglePrimes 38 ほか |
| 17 | `New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt` | 9878 | `New.Selmer.eventually_exists_hasRootChain` | 88 | Lib.GaloisRep.TaylorWiles 24、Lib.Adelic.Unitary.CongruenceLevels 11、New.Congruences.GaloisRepresentations.SelmerHypotheses 10、Lib.GaloisRep.Main.SelmerModules 10 ほか |
| 18 | `New.Selmer.eventually_exists_hasRootChain` | 9789 | `New.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 11 | New.Congruences.FirstOrder.HeckeStrings 6、Lib.GaloisRep.Main.AllRanks 3、New.Congruences.GaloisRepresentations.SelmerHypotheses 1、Lib.GaloisRep.Main.SelmerModules 1 |
| 19 | `New.Selmer.prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | 9777 | `New.Selmer.isRoot_hecke_chain` | 0 |  |
| 20 | `New.Selmer.isRoot_hecke_chain` | 9776 | `New.Patching.Isotypic.attached_galRep` | 462 | Lib.CM.Sigma.Basic 66、New.Reduction.Data.FieldsAndPlaces 55、New.Reduction.Data.AdmissibleData 49、New.Derivatives.Field.PrimeDecomposition 42 ほか |
| 21 | `New.Patching.Isotypic.attached_galRep` | 9313 | `New.Patching.Isotypic.exists_attached` | 2 | Lib.GaloisRep.Main.AllRanks 2 |
| 22 | `New.Patching.Isotypic.exists_attached` | 9310 | `New.GaloisRep.sphericalCompat_std` | 9 | Lib.GaloisRep.Main.AllRanks 9 |
| 23 | `New.GaloisRep.sphericalCompat_std` | 9300 | `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 26 | Lib.ClassField.HeckeCharacter.Basic 17、Lib.GaloisRep.Main.AllRanks 7、Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations 1、Lib.GaloisRep.Main.AttachedRepresentations 1 |
| 24 | `_private.Lib.GaloisRep.Main.AllRanks.0.New.GaloisRep.exists_attached_mul_prod_X_sub_C` | 9273 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 2088 | Lib.Weil.MixedModel.IsotropicSplitting 106、Lib.DiscreteSeries.Theta.FockDualPair 67、Lib.Weil.Construction.AdelicRepresentation 63、Lib.Weil.Construction.VacuumProjections 52 ほか |
| 25 | `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040` | 7184 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 3 | Lib.ClassField.Local.ArtinMap 2、Lib.ClassField.Avatar.LocalGlobalCompatibility 1 |
| 26 | `New.GaloisRep.avatarCompatAt_of_isSplit` | 7180 | `New.GaloisRep.sphericalCompat_of_odd` | 46 | Lib.Adelic.Unitary.CongruenceLevels 16、Lib.GaloisRep.Main.AttachedRepresentations 10、Lib.PadicHodge.Characters 4、Lib.Adelic.AutomorphicForms.HeckeEigenforms 3 ほか |
| 27 | `New.GaloisRep.sphericalCompat_of_odd` | 7133 | `New.GaloisRep.sphericalCompat_of_split` | 334 | Lib.GaloisRep.BaseChange.CommutingHeckeFamilies 52、Lib.GaloisRep.BaseChange.CongruenceLevelMatching 45、Lib.GaloisRep.BaseChange.GlobalRoot 30、Lib.GaloisRep.BaseChange.PrimeDegreeTransfer 24 ほか |
| 28 | `New.GaloisRep.sphericalCompat_of_split` | 6798 | `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 91 | Lib.GaloisRep.WeightCongruence 18、Lib.GaloisRep.Main.SplitCase 14、Lib.Adelic.AutomorphicForms.HeckeEigenforms 11、Lib.GaloisRep.Main.AttachedRepresentations 10 ほか |
| 29 | `_private.Lib.GaloisRep.Main.SplitCase.0.New.GaloisRep.exists_rep_of_free_weight` | 6706 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 178 | Lib.Adelic.Reduction.FirstMinimumShortBases 36、Lib.GLn.SchurModule.TensorModel 16、Lib.GLn.SchurModule.WeylKernel 13、Lib.GLn.SchurModule.Basic 13 ほか |
| 30 | `New.GaloisRep.exists_rep_of_cuspidal_type` | 6527 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 251 | Lib.PadicHodge.Kisin.PeriodMatrixBasis 44、Lib.PadicHodge.Limit.TraceLimit 31、Lib.PadicHodge.Limit.CrystallineLimit 24、Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations 23 ほか |
| 31 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding` | 6275 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 1530 | Lib.Weil.Construction.FiniteMultiplier 81、Lib.Weil.Construction.HeisenbergModel 77、Lib.Shimura.TraceFormula.MarkedDefiniteSums 61、Lib.ClassField.GaloisCohomology.ContinuousCocycles 60 ほか |
| 32 | `_private.Lib.GaloisRep.Main.SeedRepresentation.0.New.GaloisRep.exists_padicRep_of_pel` | 4744 | `New.Variety.Model.exists_galois_rep` | 1396 | Lib.Shimura.ThetaModuli.PELThetaTori 105、Lib.Shimura.ComplexTheta.AppellHumbertData 69、Lib.Shimura.Uniformisation.HolomorphicFamilies 67、Lib.Shimura.ThetaModuli.ThetaFamilyRigidity 54 ほか |
| 33 | `New.Variety.Model.exists_galois_rep` | 3347 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 248 | Lib.PadicComparison.Crystalline.ComparisonMap 42、Lib.PadicComparison.ToricTower 26、Lib.ClassField.Places.ValuationSubrings 23、Lib.PadicComparison.CrystallineFrobenius 19 ほか |
| 34 | `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` | 3098 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 41 | Lib.PadicHodge.Crystalline.HodgeTateJumps 15、Lib.PadicHodge.Crystalline.Basic 5、Lib.PadicHodge.Crystalline.HodgeTateForms 4、Lib.Shimura.HeckeTower.Model 3 ほか |
| 35 | `New.Variety.Model.isNullHecke_mul_of_kills_weight` | 3056 | `New.Variety.exists_hasHodgeTateWeight` | 1045 | Lib.Adelic.Adeles.Basic 120、Lib.General.Geometry.LineBundles 78、Lib.Shimura.Uniformisation.AdelicFrames 53、Lib.Cohomology.Hodge.GrothendieckSymbol 53 ほか |
| 36 | `New.Variety.exists_hasHodgeTateWeight` | 2010 | `New.Variety.exists_period_map` | 667 | Lib.PadicHodge.PeriodRings.CrystallineRings 85、Lib.PadicHodge.Kisin.Charts 65、Lib.PadicHodge.PeriodRings.Ainf 42、Lib.PadicComparison.HodgeTate.Map 40 ほか |
| 37 | `New.Variety.exists_period_map` | 1342 | `New.Variety.finite_padic_cohomology` | 58 | Lib.PadicComparison.Primitive.Periods 15、Lib.PadicComparison.Completion 11、Lib.PadicComparison.Primitive.PeriodCoefficients 8、Lib.PadicComparison.HodgeTate.PeriodMap 7 ほか |
| 38 | `New.Variety.finite_padic_cohomology` | 1283 | `New.Variety.finite_and_primitive_comparison` | 14 | Lib.ClassField.Places.GaloisDefs 5、Lib.PadicComparison.Completion 3、Lib.Cohomology.Etale.EllAdicCohomology 3、Lib.PadicComparison.Descent.TestCategory 2 ほか |
| 39 | `New.Variety.finite_and_primitive_comparison` | 1268 | `New.Variety.hasLineFormula_locallyConstant` | 166 | Lib.PadicComparison.Duality.LineIntegration 42、Lib.PadicComparison.Duality.GoodPairs 22、Lib.General.Geometry.EtaleCharts 16、Lib.PadicComparison.Completion 13 ほか |
| 40 | `New.Variety.hasLineFormula_locallyConstant` | 1101 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 217 | Lib.PadicComparison.Descent.AlmostDescent 38、Lib.Cohomology.ProjectiveLine.PerfectLine 34、Lib.General.Algebra.PerfectAlgebras 27、Lib.PadicComparison.Descent.TestCategory 26 ほか |
| 41 | `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero` | 883 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 277 | Lib.PadicHodge.PeriodRings.Ainf 48、Lib.Cohomology.ProjectiveLine.ChernClass 30、Lib.PadicComparison.Descent.TestCategory 27、Lib.PadicHodge.PeriodRings.AxTheorem 26 ほか |
| 42 | `New.Variety.etaOneClass_residueTest_bot_eq_zero` | 605 | `New.Variety.isDetectedAtPoints_projLine` | 115 | Lib.Cohomology.Hodge.CupProduct 28、Lib.Cohomology.ProjectiveLine.ChernClass 25、Lib.Cohomology.TorsionTheories 22、Lib.PadicComparison.HodgeTate.ExtCocycles 10 ほか |
| 43 | `New.Variety.isDetectedAtPoints_projLine` | 489 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 10 | Lib.Cohomology.ProjectiveLine.ChernClass 8、Lib.Cohomology.ProperBaseChange.Theorem 1、Lib.PadicComparison.HodgeTate.ExtCocycles 1 |
| 44 | `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` | 478 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 25 | Lib.Cohomology.TorsionTheories 15、Lib.Cohomology.ProperBaseChange.Theorem 6、Lib.Cohomology.ProjectiveLine.ChernClass 1、Lib.General.Algebra.MultivariatePolynomials 1 ほか |
| 45 | `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero` | 452 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 4 | Lib.Cohomology.ProperBaseChange.Theorem 3、Lib.Cohomology.Etale.DenseSubfunctors 1 |
| 46 | `_private.Lib.Cohomology.ProperBaseChange.Theorem.0.New.Variety.exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero` | 447 | `New.Variety.IsProperOver.injective_map_residue` | 3 | Lib.Cohomology.ProperBaseChange.Theorem 3 |
| 47 | `New.Variety.IsProperOver.injective_map_residue` | 443 | `New.Variety.IsProperOver.proper_base_change` | 4 | Lib.Cohomology.Etale.ProperFunctors 2、Lib.Cohomology.Etale.FilteredLimits 1、Lib.Cohomology.Etale.Basic 1 |
| 48 | `New.Variety.IsProperOver.proper_base_change` | 438 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 4 | Lib.Cohomology.Etale.ProperFunctors 3、Lib.PadicComparison.Descent.TestCategory 1 |
| 49 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` | 433 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 1 | Lib.Cohomology.ProperBaseChange.Theorem 1 |
| 50 | `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` | 431 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 3 | Lib.Cohomology.Etale.FilteredLimits 2、Lib.Cohomology.Etale.DenseSubfunctors 1 |
| 51 | `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` | 427 | `New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem` | 63 | Lib.Cohomology.ProperBaseChange.SubringSplitting 29、Lib.Cohomology.ProperBaseChange.LineCharts 17、Lib.Cohomology.ProperBaseChange.Theorem 4、Lib.General.Algebra.AbsIntegrallyClosed 3 ほか |
| 52 | `New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem` | 363 | `New.Variety.ResiduePlace.isProperOver_placeSpace` | 3 | Lib.General.Algebra.AbsIntegrallyClosed 1、Lib.Cohomology.Etale.Basic 1、Lib.Cohomology.ProperBaseChange.PlaceSpace 1 |
| 53 | `New.Variety.ResiduePlace.isProperOver_placeSpace` | 359 | `New.Variety.ResiduePlace.baseRingMap_mem_placeGraph` | 1 | Lib.Cohomology.ProperBaseChange.PlaceSpace 1 |
| 54 | `New.Variety.ResiduePlace.baseRingMap_mem_placeGraph` | 357 | `New.Variety.ResiduePlace.fractionGraph` | 0 |  |
| 55 | `New.Variety.ResiduePlace.fractionGraph` | 356 | `New.Variety.ResiduePlace.toFieldProd` | 0 |  |
| 56 | `New.Variety.ResiduePlace.toFieldProd` | 356 | `New.Variety.ResiduePlace` | 0 |  |
| 57 | `New.Variety.ResiduePlace` | 356 | `New.Variety.ResiduePlace.ValuativeLift.absolutely_flat` | 0 |  |
| 58 | `New.Variety.ResiduePlace.ValuativeLift.absolutely_flat` | 356 | `New.Variety.ResiduePlace.ValuativeLift` | 0 |  |
| 59 | `New.Variety.ResiduePlace.ValuativeLift` | 356 | （ここで枝分かれ） | 355 | Lib.Cohomology.Etale.Basic 108、Lib.Cohomology.Etale.BijectiveComparisons 51、Lib.General.Algebra.LongExactSequences 40、Lib.Cohomology.ProperBaseChange.PlaceSpace 37 ほか |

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

<details><summary>段 8 `New.exists_isRegularFamily` で新しく加わる 60 宣言</summary>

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

<details><summary>段 11 `New.Selmer.denominatorLe_clearingBound` で新しく加わる 55 宣言</summary>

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
- thm `New.Selmer.exp_le_norm_det_smul_of_ellVal_le`（New.Congruences.FirstOrder.DenominatorBound）
- thm `New.Selmer.pow_finrank_le_nnnorm_det`（New.Congruences.FirstOrder.HeckeStrings）
- thm `New.Selmer.add_denominatorError_le_mul_clearingBound`（New.Congruences.FirstOrder.TraceRelations）
- def `New.Selmer.clearingBound`（New.Congruences.FirstOrder.TraceRelations）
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

<details><summary>段 23 `New.GaloisRep.sphericalCompat_std` で新しく加わる 26 宣言</summary>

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

<details><summary>段 34 `New.Variety.Model.jumpsRelAt_of_isEigenQuotient` で新しく加わる 41 宣言</summary>

- def `New.GaloisRep.JumpsRelAt`（Lib.GaloisRep.Main.LocalConditions）
- def `New.GaloisRep.OccursIn`（Lib.GaloisRep.Main.LocalConditions）
- inductive `New.PadicIso`（Lib.General.Algebra.AdicCompletion）
- def `New.PadicIso.ιℓ`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.exists_words_comb_eq_zero`（Lib.General.LinearAlgebra.Eigenvalues）
- thm `New.exists_eigenvector_of_commute`（Lib.General.LinearAlgebra.Eigenvalues）
- thm `New.exists_eigenvector_of_functional`（Lib.General.LinearAlgebra.Eigenvalues）
- thm `New.exists_GL_col_mem_of_span`（Lib.General.Measure.HaarModulus）
- thm `New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp`（Lib.PadicComparison.Primitive.ComparisonTheorem）
- def `New.Period.HasJumps`（Lib.PadicHodge.Crystalline.Basic）
- thm `New.Period.IsAdmissible.mono`（Lib.PadicHodge.Crystalline.Basic）
- def `New.Period.IsCrystalline`（Lib.PadicHodge.Crystalline.Basic）
- thm `New.Period.IsCrystalline.isPotentiallyCrystalline`（Lib.PadicHodge.Crystalline.Basic）
- thm `New.Period.mem_fixedPeriods_iff`（Lib.PadicHodge.Crystalline.Basic）
- thm `New.Period.finite_hodgeTateMaps`（Lib.PadicHodge.Crystalline.HodgeTateForms）
- thm `New.Period.hasJumps_of_basis`（Lib.PadicHodge.Crystalline.HodgeTateForms）
- thm `New.Period.hodgeTateMaps.mem_span_same_weight`（Lib.PadicHodge.Crystalline.HodgeTateForms）
- thm `New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_lib`（Lib.PadicHodge.Crystalline.HodgeTateForms）
- thm `Matrix.det_eq_mul_det_updateCol_of_mulVec_eq_smul_of_apply_eq_one`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- inductive `New.Period.IsHodgeFrame`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.IsHodgeFrame.eventually_mul_smul_eq`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.IsHodgeFrame.isUnit`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.IsHodgeTateFrame.mulVec_twist`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.IsPotentiallyCrystalline.top_le_span_fixed`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.exists_eq_hodgeMatrix`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.exists_isHodgeFrame`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.hasJumps_of_rows`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- def `New.Period.hodgeMatrix`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.hodgeMatrix_mul_map_updateCol`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.inv_mul_apply_of_isHodgeTateFrame`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.isHodgeTateFrame_of_hodgeMatrix`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.jump_eq_zero_iff`（Lib.PadicHodge.Crystalline.HodgeTateJumps）
- thm `New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus`（Lib.PadicHodge.PeriodRings.DeRhamPeriods）
- thm `New.Period.le_of_hodgeTate_stable`（Lib.PadicHodge.TateSen）
- inductive `New.Variety.IsEigenQuotient`（Lib.Shimura.Eigenspace）
- thm `New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`（Lib.Shimura.Eigenspace）
- inductive `New.Variety.Model.IsHeckeAction`（Lib.Shimura.HeckeTower.Model）
- thm `New.Variety.Model.IsHeckeAction.commute`（Lib.Shimura.HeckeTower.Model）
- thm `New.Variety.Model.IsHeckeAction.eventually_cosetSum_mul_prod`（Lib.Shimura.HeckeTower.Model）
- def `New.Variety.OccursInWeight`（Lib.Shimura.Transfer.Lefschetz）

</details>

<details><summary>段 37 `New.Variety.exists_period_map` で新しく加わる 58 宣言</summary>

- thm `New.Variety.Comparison.isBijective_iff_of_coeff_iso`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `New.Variety.ellAdicCohom`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `New.Variety.ellAdicCohom.galoisAction`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `New.Variety.ellAdicPull`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.ellAdicPull.comp`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Adic.exists_approx`（Lib.General.Algebra.AdicCompletion）
- def `New.adicMap`（Lib.General.Algebra.AdicCompletion）
- thm `New.adicMap_algebraMap`（Lib.General.Algebra.AdicCompletion）
- thm `New.evalₐ_adicMap`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`（Lib.General.Algebra.CohomologyBaseChange）
- thm `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsCompleteTorsionFree.isSMulRegular_natCast`（Lib.PadicComparison.Completion）
- def `New.Variety.IsCompletionBijective`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsCompletionBijective.of_dvd_sub_of_pow_dvd`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.baseChange`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsReductionMod.comp_algebraMap`（Lib.PadicComparison.Completion）
- def `New.Variety.algCompletion.of`（Lib.PadicComparison.Completion）
- thm `New.Variety.isCompletionBijective_completion`（Lib.PadicComparison.Completion）
- def `New.Variety.moduleCompletionIso`（Lib.PadicComparison.Completion）
- thm `_private.Lib.PadicComparison.Completion.0.New.Variety.exists_dvd_sub_algebraMap`（Lib.PadicComparison.Completion）
- def `_private.Lib.PadicComparison.Completion.0.New.Variety.partialSums`（Lib.PadicComparison.Completion）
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
- thm `New.Period.flat_padicInt_of_algebra_padic`（Lib.PadicHodge.Crystalline.Basic）
- thm `New.smul_coe_Cp`（Lib.PadicHodge.PeriodRings.AxTheorem）

</details>

<details><summary>段 38 `New.Variety.finite_padic_cohomology` で新しく加わる 14 宣言</summary>

- thm `New.instCharZeroΩ`（Lib.ClassField.Places.GaloisDefs）
- def `New.instFieldΩ`（Lib.ClassField.Places.GaloisDefs）
- thm `New.instIsAlgClosedΩ`（Lib.ClassField.Places.GaloisDefs）
- thm `New.instIsAlgebraicRatΩ`（Lib.ClassField.Places.GaloisDefs）
- def `New.Ω`（Lib.ClassField.Places.GaloisDefs）
- def `New.Variety.ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.exists_ellAdicCoeff_modShortExact`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.Variety.finite_H_ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `New.isAdicComplete_over_base`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.IsCompleteTorsionFree.isDerivedComplete`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsDerivedComplete.pi`（Lib.PadicComparison.Completion）
- thm `New.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`（Lib.PadicComparison.Completion）
- thm `New.Variety.IsCompleteTorsionFree.complete`（Lib.PadicComparison.Descent.TestCategory）
- thm `New.Variety.perfectRing_locConstAlg`（Lib.PadicComparison.Descent.TestCategory）

</details>

<details><summary>段 43 `New.Variety.isDetectedAtPoints_projLine` で新しく加わる 10 宣言</summary>

- def `New.Variety.projLine`（Lib.Cohomology.ProjectiveLine.ChernClass）
- thm `New.Variety.projLine.exists_unit_smul_unimodularRow`（Lib.Cohomology.ProjectiveLine.ChernClass）
- thm `New.Variety.projLine.map_eq_mk_map_out`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLine.rowUnit`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLine.unimodularRow`（Lib.Cohomology.ProjectiveLine.ChernClass）
- thm `New.Variety.projLine.unimodularRow_map`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLinePow`（Lib.Cohomology.ProjectiveLine.ChernClass）
- def `New.Variety.projLineSetoid`（Lib.Cohomology.ProjectiveLine.ChernClass）
- thm `New.Variety.isProperOver_projLinePow`（Lib.Cohomology.ProperBaseChange.Theorem）
- def `New.Variety.Gm`（Lib.PadicComparison.HodgeTate.ExtCocycles）

</details>

<details><summary>段 44 `New.Variety.IdealFamily.isDetectedAtPoints_of_proper` で新しく加わる 25 宣言</summary>

- def `New.Variety.CommAlg.homOfRingHom`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`（Lib.Cohomology.Etale.FilteredLimits）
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

<details><summary>段 47 `New.Variety.IsProperOver.injective_map_residue` で新しく加わる 4 宣言</summary>

- def `New.Variety.baseChangeOf`（Lib.Cohomology.Etale.Basic）
- def `New.Variety.baseChangeTransition`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.IsProperOver.baseChange`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.isProperOver_id_reprBy`（Lib.Cohomology.Etale.ProperFunctors）

</details>

<details><summary>段 48 `New.Variety.IsProperOver.proper_base_change` で新しく加わる 4 宣言</summary>

- thm `New.Variety.IsProperOver.exists_valuativeLift_hasCohomDenseImage`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.IsProperOver.of_isPullback`（Lib.Cohomology.Etale.ProperFunctors）
- thm `New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib`（Lib.PadicComparison.Descent.TestCategory）

</details>

<details><summary>段 49 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre` で新しく加わる 1 宣言</summary>

- thm `New.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces`（Lib.Cohomology.ProperBaseChange.Theorem）

</details>

<details><summary>段 50 `New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces` で新しく加わる 3 宣言</summary>

- thm `New.Variety.mono_of_app_injective`（Lib.Cohomology.Etale.DenseSubfunctors）
- thm `New.Variety.IsAcyclicOver.isCohomEquiv`（Lib.Cohomology.Etale.FilteredLimits）
- thm `New.Variety.bijective_const_of_isDomain`（Lib.Cohomology.Etale.FilteredLimits）

</details>

<details><summary>段 51 `New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn` で新しく加わる 63 宣言</summary>

- thm `New.Variety.instIsAlgClosedResidueField_lib`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.IsCohomContinuous.of_isRelAffine`（Lib.Cohomology.Etale.FilteredLimits）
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
- thm `New.Variety.ResiduePlace.isRelAffine_killingPlaces`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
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
- def `New.Variety.ResiduePlace.valueMap`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup`（Lib.Cohomology.ProperBaseChange.Theorem）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_sub_mul_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`（Lib.General.Algebra.AbsIntegrallyClosed）
- thm `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`（Lib.General.Algebra.AbsIntegrallyClosed）
- inductive `New.ThePrime`（Lib.General.Algebra.AdicCompletion）
- thm `New.ThePrime.toFact`（Lib.General.Algebra.AdicCompletion）
- thm `New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel`（Lib.General.Algebra.MultivariatePolynomials）
- thm `New.Variety.exists_ringHom_of_locallyConstant`（Lib.PadicComparison.Descent.TestCategory）

</details>

<details><summary>段 52 `New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem` で新しく加わる 3 宣言</summary>

- thm `New.Variety.exists_map_dvd_of_mem_map`（Lib.Cohomology.Etale.Basic）
- thm `New.Variety.ResiduePlace.exists_eq_projHom_comp_of_le_finiteValueSubring`（Lib.Cohomology.ProperBaseChange.PlaceSpace）
- thm `New.Variety.IsAbsIntegrallyClosed.exists_pow_eq`（Lib.General.Algebra.AbsIntegrallyClosed）

</details>

<details><summary>段 53 `New.Variety.ResiduePlace.isProperOver_placeSpace` で新しく加わる 1 宣言</summary>

- thm `New.Variety.ResiduePlace.mem_fractionGraph_projHom`（Lib.Cohomology.ProperBaseChange.PlaceSpace）

</details>

