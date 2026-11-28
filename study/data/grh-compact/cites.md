# 引用数と、主定理から下る構造：`study/data/grh-compact/decls`

生成：`study/tools/cite_counts.py`。機械の集計。

## 1. よく引用される宣言

### New・Main の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `Data.c_ge` | New.Data.Magnitudes | 126 | 0 | 126 | 110 | 634 | 634 |
| `Data.scale` | New.Data.AdmissibleData | 123 | 0 | 123 | 123 | 633 | 633 |
| `Data.m_eq_two_mul_varrho_add_two` | New.Trace.GoodIdempotent | 75 | 0 | 75 | 70 | 245 | 245 |
| `Data.le_of_hasLogBound` | New.Data.Magnitudes | 71 | 0 | 71 | 70 | 600 | 600 |
| `Data.r_add` | New.Data.Magnitudes | 65 | 0 | 65 | 62 | 586 | 586 |
| `Data.k_even` | New.Data.Magnitudes | 55 | 0 | 55 | 55 | 363 | 363 |
| `Data.hundred_mul_m_le_k` | New.Data.Magnitudes | 54 | 0 | 54 | 54 | 279 | 279 |
| `Data.k_pos` | New.Data.Magnitudes | 53 | 0 | 53 | 53 | 368 | 368 |
| `Data.nat_le_of_hasLogBound` | New.Data.Magnitudes | 53 | 0 | 53 | 48 | 599 | 599 |
| `Filling.N_prime` | New.Filling.Setup | 42 | 0 | 42 | 36 | 184 | 184 |
| `Data.r_odd` | New.Data.Magnitudes | 40 | 0 | 40 | 37 | 396 | 396 |
| `Data.k_add_t_add_one_le_h₂` | New.Data.Magnitudes | 37 | 0 | 37 | 37 | 221 | 221 |
| `Data.k_le_r` | New.Data.Magnitudes | 36 | 0 | 36 | 36 | 568 | 568 |
| `Data.card_rowIndex` | New.Seesaw.IndexTypes | 27 | 0 | 27 | 25 | 303 | 303 |
| `Data.m_even` | New.Data.Magnitudes | 26 | 0 | 26 | 24 | 398 | 398 |
| `Filling.levelPrime_prime` | New.Filling.Setup | 23 | 0 | 23 | 19 | 191 | 191 |
| `Parameters.isPrimitiveRoot_zeta` | New.Data.Different | 20 | 0 | 20 | 10 | 1071 | 1071 |
| `Data.HasLogBound.of_mem_Icc` | New.Data.Magnitudes | 20 | 0 | 20 | 6 | 634 | 634 |
| `Data.twist_one_spec` | New.Exchange.LValueRatio | 19 | 0 | 19 | 19 | 57 | 57 |
| `Data.card_X` | New.Columns.ColumnDefs | 19 | 0 | 19 | 18 | 85 | 85 |
| `Data.r_add_six_le_t` | New.Data.Magnitudes | 19 | 0 | 19 | 19 | 230 | 230 |
| `IntegralPlace.IsStdLevel.toIsLatticeLevel` | New.Filling.StandardLevel | 18 | 0 | 18 | 13 | 68 | 68 |
| `Data.t_odd` | New.Data.Magnitudes | 18 | 0 | 18 | 18 | 198 | 198 |
| `Data.nat_lt_of_hasLogBound` | New.Data.Magnitudes | 17 | 0 | 17 | 16 | 602 | 602 |
| `Data.isSplitLevel_piPlaces` | New.Columns.ColumnDefs | 16 | 0 | 16 | 15 | 177 | 177 |

### Lib の定理（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `one_classical` | Lib.General.LinearAlgebra.Base | 555 | 2 | 553 | 554 | 4990 | 2336 |
| `reindex_equiv` | Lib.General.Groups.ValuationPair | 169 | 0 | 169 | 169 | 2580 | 1501 |
| `entrywise` | Lib.General.Groups.ValuationPair | 112 | 0 | 112 | 112 | 3169 | 1814 |
| `map_star_complex` | Lib.Adelic.Adeles.CoprimeValuation | 89 | 0 | 89 | 88 | 2912 | 1687 |
| `mem_intGL` | Lib.General.Groups.ValuationPair | 86 | 2 | 84 | 82 | 2838 | 1547 |
| `mem_levelSpace` | Lib.General.LinearAlgebra.PartialDerivComm | 84 | 0 | 84 | 83 | 453 | 244 |
| `Gf.mem_supportedOn` | Lib.Adelic.Adeles.LocalComponents | 81 | 0 | 81 | 74 | 1633 | 1171 |
| `det_classical` | Lib.General.LinearAlgebra.Base | 80 | 0 | 80 | 80 | 2709 | 1767 |
| `besselFrame_castSucc` | Lib.Adelic.Witt.FrameAction | 72 | 0 | 72 | 67 | 649 | 600 |
| `pairChar_apply` | Lib.Weil.DualPair.PairSplitting | 67 | 0 | 67 | 61 | 413 | 293 |
| `mem_Ô` | Lib.Adelic.Adeles.CoprimeValuation | 65 | 0 | 65 | 64 | 4215 | 1821 |
| `besselFrame_last` | Lib.Adelic.Witt.FrameAction | 65 | 0 | 65 | 60 | 657 | 607 |
| `rep_apply_apply` | Lib.General.Analysis.OstrowskiTaussky | 59 | 0 | 59 | 59 | 582 | 337 |
| `star_algebraMap_finAdele` | Lib.Adelic.Adeles.AdeleTopology | 58 | 2 | 56 | 57 | 2872 | 1639 |
| `toAdele_apply_snd` | Lib.Adelic.Adeles.CoprimeValuation | 52 | 0 | 52 | 52 | 2703 | 1611 |
| `freeAb.hom_ext` | Lib.Cohomology.Hodge.WitnessCocycles | 51 | 0 | 51 | 47 | 273 | 37 |
| `Function.Injective.of_ker` | Lib.General.LinearAlgebra.Base | 51 | 0 | 51 | 51 | 2566 | 1344 |
| `FinPlace.q_bounds` | Lib.Adelic.Adeles.CoprimeValuation | 51 | 0 | 51 | 51 | 4306 | 1872 |
| `v_uniformizer` | Lib.Adelic.Adeles.CoprimeValuation | 51 | 0 | 51 | 51 | 2315 | 1317 |
| `G.mat_one` | Lib.Adelic.Unitary.SpaceDefs | 49 | 0 | 49 | 49 | 515 | 318 |
| `star_mem_Ô` | Lib.Adelic.Adeles.AdeleTopology | 49 | 0 | 49 | 49 | 2514 | 1618 |
| `Space.Splitting.coord_mul_frame` | Lib.Weil.MixedModel.ZeroTerm | 48 | 0 | 48 | 28 | 546 | 313 |
| `Gf.mem_trivialOn` | Lib.Adelic.Adeles.LocalComponents | 48 | 0 | 48 | 44 | 1562 | 1153 |
| `diagonal_classical` | Lib.General.LinearAlgebra.Base | 47 | 0 | 47 | 47 | 2223 | 1445 |
| `toAdele_apply_fst` | Lib.Adelic.Adeles.CoprimeValuation | 45 | 0 | 45 | 45 | 2703 | 1611 |

### instance（New・Main と Lib）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `CMType.toNumberField` | Lib.Adelic.Adeles.CoprimeValuation | 2803 | 2400 | 403 | 2802 | 3740 | 1843 |
| `CMType.toIsCMField` | Lib.Adelic.Adeles.CoprimeValuation | 2177 | 1718 | 459 | 2177 | 3646 | 1838 |
| `instMulOneClassSubtypeMemSubgroup_lib` | Lib.General.LinearAlgebra.Base | 1468 | 789 | 679 | 1467 | 4939 | 2339 |
| `instGroupGf` | Lib.Adelic.Unitary.SpaceDefs | 1336 | 931 | 405 | 1289 | 3072 | 1662 |
| `ThePrime.toFact` | Lib.General.Algebra.AdicRingHomExt | 1316 | 1162 | 154 | 1316 | 1605 | 330 |
| `instStarRing𝔸f` | Lib.Adelic.Adeles.AdeleTopology | 1232 | 507 | 725 | 1227 | 3931 | 1813 |
| `Shape.fintypeIndex` | Lib.General.LinearAlgebra.ExtendColumns | 944 | 872 | 72 | 937 | 1220 | 985 |
| `Parameters.instFieldE` | New.Data.Different | 818 | 680 | 138 | 767 | 1121 | 1121 |
| `instCommRingOFlat` | Lib.PadicHodge.PeriodRings.Ainf | 695 | 508 | 187 | 660 | 1048 | 220 |
| `instFieldResField` | Lib.Adelic.Adeles.CoprimeValuation | 671 | 382 | 289 | 669 | 4324 | 1870 |
| `CMType.toPlaceEmbedding` | Lib.Adelic.Adeles.CoprimeValuation | 647 | 215 | 432 | 647 | 3536 | 1783 |
| `instNormedAddCommGroup𝒮` | Lib.Weil.Construction.PairDefs | 548 | 401 | 147 | 511 | 1546 | 1138 |
| `instNormedSpaceComplex𝒮` | Lib.Weil.Construction.PairDefs | 544 | 393 | 151 | 509 | 1544 | 1138 |
| `Parameters.instCMTypeE` | New.Data.Different | 531 | 422 | 109 | 516 | 1066 | 1066 |
| `instInvolutiveStarFinPlace` | Lib.Adelic.Adeles.CoprimeValuation | 522 | 168 | 354 | 517 | 3250 | 1847 |
| `instMeasurableSpaceMatrix_lib` | Lib.General.Groups.ValuationPair | 516 | 288 | 228 | 514 | 2785 | 1862 |
| `Data.instNumberFieldE` | New.Data.AdmissibleData | 502 | 273 | 229 | 497 | 728 | 728 |
| `instTopologicalSpaceGf` | Lib.Adelic.Unitary.SpaceDefs | 487 | 227 | 260 | 468 | 2536 | 1586 |
| `instFieldΩ` | Lib.ClassField.Places.GaloisDefs | 469 | 429 | 40 | 464 | 1660 | 1235 |
| `instSecondCountableTopologyComplex_lib` | Lib.General.LinearAlgebra.Base | 409 | 77 | 332 | 407 | 2766 | 1442 |
| `instMonoidSubtypeMemSubgroup_lib` | Lib.General.LinearAlgebra.Base | 394 | 103 | 291 | 394 | 3335 | 2136 |
| `FinComplexSpace.toNormedAddCommGroup` | Lib.Shimura.Uniformisation.LieExponential | 388 | 286 | 102 | 329 | 1600 | 1069 |
| `Heisenberg.instAddCommGroupModel` | Lib.Weil.Construction.Model | 372 | 214 | 158 | 339 | 1719 | 1144 |
| `Heisenberg.instModuleComplexModel` | Lib.Weil.Construction.Model | 369 | 211 | 158 | 339 | 1716 | 1144 |
| `Data.instIsCMFieldE` | New.Data.AdmissibleData | 351 | 168 | 183 | 351 | 642 | 642 |

### New・Main の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `Parameters` | New.Data.Different | 1148 | 1147 | 1 | 1068 | 1155 | 1155 |
| `Data` | New.Data.AdmissibleData | 977 | 976 | 1 | 918 | 985 | 985 |
| `Data.s` | New.Data.AdmissibleData | 734 | 590 | 144 | 711 | 864 | 864 |
| `Data.E` | New.Data.AdmissibleData | 675 | 568 | 107 | 667 | 789 | 789 |
| `Filling` | New.Filling.Setup | 403 | 399 | 4 | 268 | 441 | 441 |
| `Parameters.E` | New.Data.Different | 344 | 130 | 214 | 292 | 1122 | 1122 |
| `Data.m` | New.Data.AdmissibleData | 328 | 196 | 132 | 325 | 728 | 728 |
| `Parameters.d` | New.Data.Different | 291 | 63 | 228 | 255 | 1146 | 1146 |
| `Data.t` | New.Data.AdmissibleData | 274 | 139 | 135 | 272 | 563 | 563 |
| `Data.Φ` | New.Data.AdmissibleData | 234 | 141 | 93 | 228 | 662 | 662 |
| `Data.RowIndex` | New.Seesaw.IndexTypes | 231 | 184 | 47 | 220 | 378 | 378 |
| `Level` | New.RealPlace.LevelGauge | 229 | 225 | 4 | 155 | 293 | 293 |
| `Parameters.N₀` | New.Data.Different | 207 | 19 | 188 | 173 | 1150 | 1150 |
| `Data.n` | New.Data.AdmissibleData | 202 | 112 | 90 | 202 | 467 | 467 |
| `AuxPair` | New.Rows.StackedDeterminants | 191 | 162 | 29 | 140 | 361 | 361 |
| `AuxPair.toLevelPlaces` | New.Rows.StackedDeterminants | 181 | 140 | 41 | 162 | 268 | 268 |
| `Filling.G` | New.Filling.Setup | 180 | 162 | 18 | 151 | 251 | 251 |
| `Data.r` | New.Data.AdmissibleData | 178 | 54 | 124 | 173 | 710 | 710 |
| `Filling.GFin` | New.Filling.Setup | 160 | 86 | 74 | 130 | 301 | 301 |
| `Filling.N` | New.Filling.Setup | 159 | 59 | 100 | 133 | 371 | 371 |
| `Data.logB` | New.Data.AdmissibleData | 158 | 31 | 127 | 153 | 727 | 727 |
| `Data.TameChar` | New.Seesaw.IndexTypes | 157 | 120 | 37 | 140 | 393 | 393 |
| `Data.InitIndex` | New.Seesaw.IndexTypes | 153 | 106 | 47 | 149 | 442 | 442 |
| `Data.logX` | New.Data.AdmissibleData | 146 | 21 | 125 | 141 | 713 | 713 |
| `Filling.Classes` | New.Filling.Setup | 142 | 124 | 18 | 126 | 207 | 207 |

### Lib の定義（instance を除く）：直接使う宣言の数の上位 25

| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |
|---|---|---:|---:|---:|---:|---:|---:|
| `𝔸f` | Lib.Adelic.Adeles.CoprimeValuation | 2443 | 1711 | 732 | 2422 | 4467 | 1835 |
| `CMType` | Lib.Adelic.Adeles.CoprimeValuation | 2417 | 2355 | 62 | 2413 | 3781 | 1850 |
| `FinPlace` | Lib.Adelic.Adeles.CoprimeValuation | 1876 | 1479 | 397 | 1829 | 4852 | 1938 |
| `Gf` | Lib.Adelic.Unitary.SpaceDefs | 1455 | 1139 | 316 | 1390 | 3072 | 1662 |
| `U` | Lib.General.Groups.ValuationPair | 1434 | 657 | 777 | 1406 | 4097 | 2097 |
| `ThePrime` | Lib.General.Algebra.AdicRingHomExt | 1424 | 1415 | 9 | 1423 | 1646 | 330 |
| `Space` | Lib.Adelic.Unitary.SpaceDefs | 1228 | 1139 | 89 | 1216 | 2831 | 1716 |
| `Shape` | Lib.General.LinearAlgebra.ExtendColumns | 1190 | 1151 | 39 | 1167 | 1540 | 1255 |
| `𝔸` | Lib.Adelic.Adeles.CoprimeValuation | 1142 | 692 | 450 | 1138 | 3430 | 1766 |
| `Shape.ϱ` | Lib.General.LinearAlgebra.ExtendColumns | 1069 | 924 | 145 | 1055 | 1517 | 1250 |
| `Shape.κ` | Lib.General.LinearAlgebra.ExtendColumns | 1037 | 895 | 142 | 1024 | 1510 | 1233 |
| `SubmoduleElem` | Lib.General.LinearAlgebra.Base | 1013 | 645 | 368 | 1012 | 3749 | 1529 |
| `Shape.MiddleIndex` | Lib.General.LinearAlgebra.ExtendColumns | 1011 | 883 | 128 | 999 | 1501 | 1232 |
| `USign` | Lib.General.Groups.ValuationPair | 991 | 708 | 283 | 991 | 2861 | 1660 |
| `Shape.BesselIndex` | Lib.General.LinearAlgebra.ExtendColumns | 950 | 891 | 59 | 940 | 1485 | 1229 |
| `WeilData` | Lib.General.NumberTheory.UpsilonValues | 878 | 851 | 27 | 863 | 1952 | 1205 |
| `GInf` | Lib.Adelic.Unitary.SpaceDefs | 815 | 588 | 227 | 798 | 2639 | 1622 |
| `G` | Lib.Adelic.Unitary.SpaceDefs | 797 | 637 | 160 | 782 | 2600 | 1612 |
| `LocField` | Lib.Adelic.Adeles.CoprimeValuation | 755 | 420 | 335 | 738 | 4574 | 1880 |
| `OFlat` | Lib.PadicHodge.PeriodRings.Ainf | 701 | 516 | 185 | 662 | 1050 | 220 |
| `ResField` | Lib.Adelic.Adeles.CoprimeValuation | 679 | 393 | 286 | 676 | 4325 | 1870 |
| `Ô` | Lib.Adelic.Adeles.CoprimeValuation | 649 | 214 | 435 | 647 | 4247 | 1822 |
| `𝒮` | Lib.Weil.Construction.PairDefs | 609 | 454 | 155 | 558 | 1682 | 1145 |
| `Shape.Form.splitGram` | Lib.General.LinearAlgebra.ExtendColumns | 584 | 348 | 236 | 582 | 1085 | 865 |
| `Ainf` | Lib.PadicHodge.PeriodRings.Ainf | 564 | 398 | 166 | 554 | 920 | 220 |

## 2. 引用数の分布（定理）

| 直接使う宣言の数 | New・Main の定理 | Lib の定理 |
|---|---:|---:|
| 0 | 22 | 106 |
| 1 | 564 | 812 |
| 2〜4 | 1024 | 3236 |
| 5〜19 | 362 | 2182 |
| 20〜99 | 52 | 314 |
| 100 以上 | 7 | 34 |

使われる数が 0 の定理は、主定理か、どこからも使われない定理。1 の定理は、一つの証明のための補題。

## 3. 主定理からの距離（ファイル・ディレクトリ）

宣言の辺をまとめた辺で、ファイルの根 `Main`（`src/Main.lean`。どこからも import されない唯一のファイル）から何段で届くか。

- ファイル：距離 0：1、距離 1：2、距離 2：22、距離 3：154、距離 4：250、距離 5：145、距離 6：84、距離 7：47、距離 8：50、距離 9：34、距離 10：3、距離 11：1、距離 12：1
- ディレクトリ：距離 0：1、距離 1：2、距離 2：11、距離 3：22、距離 4：4

ディレクトリ（距離 1 と 2）：

- 距離 1：`New.Main`、`Statements`
- 距離 2：`Lib.General`、`Lib.Adelic`、`Lib.Shimura`、`New.Filling`、`New.Seesaw`、`New.Exchange`、`New.Data`、`New.Rows`、`New.Curve`、`New.Trace`、`New.Endgame`

## 4. 背骨：根から、閉包の一番大きい子をたどる

各段の「新しく加わる」は、その宣言の閉包から、一つ下の段（閉包の一番大きい子）の閉包を引いたもの。その段の証明が、主な材料のほかに新しく持ち込むもの。

| 段 | 宣言 | 閉包 | 一番大きい子 | 新しく加わる | そのモジュール |
|---:|---|---:|---|---:|---|
| 0 | `riemannHypothesis` | 12326 | `New.grh` | 1 | New.Main 1 |
| 1 | `New.grh` | 12324 | `eventually_primeError_le_rpow` | 16 | Lib.Analytic.QuadraticTwist.ZeroFreeTwist 7、Lib.Analytic.DirichletTheta.MellinTheta 3、Statements 2、Lib.Analytic.PolyaVinogradov.PolyaVinogradov 2 ほか |
| 2 | `eventually_primeError_le_rpow` | 12307 | `star_inequality` | 41 | Lib.Analytic.DirichletTheta.MellinTheta 15、New.Endgame.PrimeError 7、Lib.Analytic.Landau.PolarLandau 6、Lib.Analytic.Primes.AuxiliaryPrimes 4 ほか |
| 3 | `star_inequality` | 12265 | `Data.integral_forms_long` | 269 | New.TwistedHecke.TwistingData 43、New.Seesaw.NamesAtSplitLevel 35、New.Columns.JetExponentBound 26、New.Seesaw.LiftCharacters 15 ほか |
| 4 | `Data.integral_forms_long` | 11995 | `Data.heightLe_volume_ratio_sq` | 1431 | Lib.PadicHodge.WachGamma.KisinModuleDefs 67、New.Selmer.Corepresentable 51、New.Exchange.GridMove 49、Lib.Adelic.CuspForms.BaseLevel 45 ほか |
| 5 | `Data.heightLe_volume_ratio_sq` | 10563 | `Data.heightLe_liftVolume_ratio` | 10 | New.Rows.RowVolume 4、New.Trace.GoodFormTransfer 2、New.Exchange.TriangleNorms 1、New.Exchange.ChainNorms 1 ほか |
| 6 | `Data.heightLe_liftVolume_ratio` | 10552 | `exists_comparison_forms` | 164 | New.Exchange.AlgebraicPartDefs 14、New.Exchange.TriangleLevelExponent 12、Lib.General.Algebra.DepthBounds 9、New.Rows.HeckeValueHeight 8 ほか |
| 7 | `exists_comparison_forms` | 10387 | `Data.finrank_rows_ne_zero` | 409 | New.Rows.LineCoordinates 37、New.Rows.StackedDeterminants 30、New.Rows.GluedFormTheta 21、New.Rows.ComparisonForms 16 ほか |
| 8 | `Data.finrank_rows_ne_zero` | 9977 | `Data.ramifiedColumns_fill_rows` | 0 |  |
| 9 | `Data.ramifiedColumns_fill_rows` | 9976 | `Data.finrank_rows_le_mass` | 778 | New.Filling.Setup 124、New.Filling.BoxPartition 54、Lib.Adelic.Adeles.FinitePlaceDensity 51、New.Filling.TopFloor 46 ほか |
| 10 | `Data.finrank_rows_le_mass` | 9197 | `Data.finrank_rows_eq_finrank_goodForms` | 837 | Lib.DiscreteSeries.Bruhat.BigCell 86、New.RealPlace.LevelGauge 75、Lib.General.Measure.Place 64、Lib.DiscreteSeries.Bruhat.FloorGroups 57 ほか |
| 11 | `Data.finrank_rows_eq_finrank_goodForms` | 8359 | `Data.hasRigidLabels_spaceY_zero` | 113 | Lib.DiscreteSeries.Character.LaurentAlternants 22、Lib.LocalGL.TraceFormula.TraceComparison 11、New.Exchange.CharacterLiftNorm 10、New.Selmer.FitTwists 8 ほか |
| 12 | `Data.hasRigidLabels_spaceY_zero` | 8245 | `Data.occurringLabels_subsingleton` | 1023 | New.Seesaw.IndexTypes 62、New.Rows.StackedDeterminants 39、Lib.ClassField.HeckeCharacter.LineParabolic 39、Lib.General.Topology.LocalDefs 33 ほか |
| 13 | `Data.occurringLabels_subsingleton` | 7221 | `Attached.isLabelledAt` | 505 | New.Data.Different 76、Lib.CM.Sigma.CurveTheta 71、New.Data.AdmissibleData 44、New.Data.Magnitudes 37 ほか |
| 14 | `Attached.isLabelledAt` | 6715 | `Attached.local_global_of_eigencharacter` | 233 | Lib.LocalGL.Shintani.LabelCharacters 54、Lib.LocalGL.Green.MackeyFormula 52、Lib.LocalGL.Green.CuspidalFunction 16、Lib.General.Combinatorics.Average 15 ほか |
| 15 | `Attached.local_global_of_eigencharacter` | 6481 | `sphericalCompat_std` | 63 | Lib.LocalGL.Iwahori.HeckeCounts 13、Lib.Adelic.Unitary.CongruenceLevel 8、Lib.GaloisRep.LocalGlobal.LocalTranslates 7、Lib.GaloisRep.BaseChange.ParahoricColumns 7 ほか |
| 16 | `sphericalCompat_std` | 6417 | `avatarCompatAt_of_stablyUnram` | 1590 | Lib.Weil.MixedModel.ZeroTerm 91、Lib.Weil.Construction.PairDefs 61、Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs 52、Lib.General.LinearAlgebra.ExpSurjective 44 ほか |
| 17 | `avatarCompatAt_of_stablyUnram` | 4826 | `sphericalCompat_of_odd` | 28 | Lib.Adelic.Unitary.CongruenceLevel 15、Lib.PadicHodge.Characters.LocalCharacters 2、Lib.Adelic.Unitary.SpaceDefs 2、Lib.Weil.Unramified.SphericalHecke 1 ほか |
| 18 | `sphericalCompat_of_odd` | 4797 | `sphericalCompat_of_split` | 171 | Lib.GaloisRep.BaseChange.BaseChangePlaces 34、Lib.GaloisRep.BaseChange.UnitaryRoots 13、Lib.GaloisRep.Main.AttachedDeterminant 8、Lib.ClassField.Places.Conjugation 7 ほか |
| 19 | `sphericalCompat_of_split` | 4625 | `exists_rep_of_cuspidal_type` | 234 | Lib.General.Algebra.ZerosCostDegree 20、Lib.GLn.SchurModule.Gram 18、Lib.Adelic.Unitary.SpaceDefs 18、Lib.General.Groups.ValuationPair 16 ほか |
| 20 | `exists_rep_of_cuspidal_type` | 4390 | `Model.exists_galois_rep` | 1768 | Lib.Shimura.Uniformisation.LieExponential 56、Lib.Shimura.ThetaModuli.ThetaTorus 55、Lib.Shimura.Uniformisation.HolomorphicFamily 54、Lib.Shimura.AbelianScheme.ThetaFamily 48 ほか |
| 21 | `Model.exists_galois_rep` | 2621 | `ellAdicCohom.isCrystalline_and_linearFrob_rel` | 1066 | Lib.Adelic.Adeles.CoprimeValuation 63、Lib.General.Geometry.OpenSubfunctors 38、Lib.General.Geometry.ProjectiveSpace 34、Lib.Adelic.Adeles.AdeleTopology 33 ほか |
| 22 | `ellAdicCohom.isCrystalline_and_linearFrob_rel` | 1554 | `exists_period_map` | 508 | Lib.PadicHodge.PeriodRings.AmaxStructure 68、Lib.PadicHodge.WachKisin.HodgeFrame 54、Lib.PadicHodge.PeriodRings.BdRPlus 30、Lib.ClassField.Places.GaloisDefs 29 ほか |
| 23 | `exists_period_map` | 1045 | `finite_padic_cohomology` | 48 | Lib.PadicComparison.Completion.RootSystems 17、Lib.PadicComparison.Descent.ReductionModP 5、Lib.General.Algebra.RingActions 4、Lib.Cohomology.Etale.EllAdicCohomology 4 ほか |
| 24 | `finite_padic_cohomology` | 996 | `finite_and_primitive_comparison` | 26 | Lib.PadicComparison.Completion.RootSystems 10、Lib.ClassField.Places.GaloisDefs 5、Lib.Cohomology.Etale.EllAdicCohomology 3、Lib.Cohomology.Etale.BijectiveComparisons 2 ほか |
| 25 | `finite_and_primitive_comparison` | 969 | `hasLineFormula_locallyConstant` | 108 | Lib.PadicComparison.Duality.IntegrationOverLine 30、Lib.Cohomology.ProjectiveLine.NormalizationPullback 17、Lib.PadicComparison.Duality.MovingKernel 6、Lib.General.Geometry.OpenSubfunctors 5 ほか |
| 26 | `hasLineFormula_locallyConstant` | 860 | `hasLineFormula_tiltTheory` | 245 | Lib.Cohomology.ProperBaseChange.ValuativeDensity 56、Lib.PadicComparison.Descent.VDescent 18、Lib.Cohomology.Etale.AcyclicTests 16、Lib.Cohomology.Duality.Contraction 15 ほか |
| 27 | `hasLineFormula_tiltTheory` | 614 | `tiltTheory` | 252 | Lib.Cohomology.Duality.Contraction 48、Lib.Cohomology.ProjectiveLine.LineChernClass 44、Lib.Cohomology.Hodge.CupProduct 39、Lib.Cohomology.ProjectiveLine.PerfectLine 22 ほか |
| 28 | `tiltTheory` | 361 | `hasZariskiDescent_genericOver` | 133 | Lib.PadicHodge.PeriodRings.Ainf 28、Lib.PadicHodge.PeriodRings.CpIntegers 20、Lib.PadicHodge.PeriodRings.ThetaKernel 14、Lib.Cohomology.Etale.ConnectedComponents 11 ほか |
| 29 | `hasZariskiDescent_genericOver` | 227 | `HasPartitions.hasZariskiDescent` | 69 | Lib.PadicComparison.Descent.ReductionModP 23、Lib.General.Algebra.AdicRingHomExt 12、Lib.PadicComparison.HodgeTate.GenericFibreTests 10、Lib.PadicHodge.PeriodRings.CpIntegers 6 ほか |
| 30 | `HasPartitions.hasZariskiDescent` | 157 | `HasPartitions.isCohomDense_partition` | 9 | Lib.Cohomology.Etale.Partitions 6、Lib.Cohomology.Etale.Defs 3 |
| 31 | `HasPartitions.isCohomDense_partition` | 147 | `HasPartitions.eq_zero_of_zero_ring` | 12 | Lib.Cohomology.Etale.Partitions 6、Lib.General.Algebra.CechDescent 2、Lib.Cohomology.Etale.Defs 2、Lib.Cohomology.Etale.Functoriality 1 ほか |
| 32 | `HasPartitions.eq_zero_of_zero_ring` | 134 | `H.push_bijective_of_points` | 3 | Lib.Cohomology.Etale.Defs 3 |
| 33 | `H.push_bijective_of_points` | 130 | `Comparison.HasUnivPoints.isBijective` | 1 | Lib.Cohomology.Etale.Functoriality 1 |
| 34 | `Comparison.HasUnivPoints.isBijective` | 128 | `Comparison.HasUnivPoints.isBijective_of_isPullback` | 0 |  |
| 35 | `Comparison.HasUnivPoints.isBijective_of_isPullback` | 127 | `Comparison.isBijective_of_fibres` | 9 | Lib.Cohomology.Etale.BijectiveComparisons 6、Lib.Cohomology.Hodge.WitnessCocycles 2、Lib.General.LinearAlgebra.Base 1 |
| 36 | `Comparison.isBijective_of_fibres` | 117 | `Comparison.bijectiveUpTo_of_cech_pred` | 35 | Lib.Cohomology.Etale.Defs 11、Lib.Cohomology.Etale.BijectiveComparisons 9、Lib.Cohomology.Etale.Functoriality 8、Lib.General.Algebra.CechDescent 5 ほか |
| 37 | `Comparison.bijectiveUpTo_of_cech_pred` | 81 | `Comparison.devissage` | 31 | Lib.Cohomology.Hodge.WitnessCocycles 15、Lib.Cohomology.Etale.Defs 8、Lib.General.Algebra.CechDescent 6、Lib.Cohomology.Etale.BijectiveComparisons 1 ほか |
| 38 | `Comparison.devissage` | 49 | `Comparison.pull_hom_contravariant` | 20 | Lib.General.Algebra.CechDescent 16、Lib.Cohomology.Etale.Functoriality 2、Lib.Cohomology.Etale.Defs 1、Lib.General.LinearAlgebra.Base 1 |
| 39 | `Comparison.pull_hom_contravariant` | 28 | `LongExactSeq.contravariant` | 9 | Lib.Cohomology.Etale.Defs 6、Lib.Cohomology.Etale.Functoriality 2、Lib.General.Algebra.CechDescent 1 |
| 40 | `LongExactSeq.contravariant` | 18 | （ここで枝分かれ） | 17 | Lib.General.Algebra.CechDescent 12、Lib.Cohomology.Etale.Defs 5 |

<details><summary>段 0 `riemannHypothesis` で新しく加わる 1 宣言</summary>

- thm `New.zeta_zeros_on_line`（New.Main）

</details>

<details><summary>段 1 `New.grh` で新しく加わる 16 宣言</summary>

- thm `norm_gaussianTheta_functional_equation`（Lib.Analytic.DirichletTheta.MellinTheta）
- def `thetaTailIntegral`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `thetaTailIntegral_zero_le_two_mul`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `IsPolar.landau`（Lib.Analytic.Landau.PolarLandau）
- thm `norm_gaussSum_of_isPrimitive`（Lib.Analytic.PolyaVinogradov.PolyaVinogradov）
- thm `polya_vinogradov`（Lib.Analytic.PolyaVinogradov.PolyaVinogradov）
- thm `exists_entireL_quadTwist_ne_zero`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `norm_mul_moebius_le_one`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `norm_sum_jacobiSym_le`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `sum_sq_gaussianTheta_jacobiSym_le`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `sum_thetaTailIntegral_le`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `three_lines_bound_of_LFunction_eq_zero`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `zero_density_quadTwist`（Lib.Analytic.QuadraticTwist.ZeroFreeTwist）
- thm `entireL_ne_zero_of_primeError_le`（New.Endgame.OneSidedCriterion）
- def `DirichletLNonvanishingRightOfHalf`（Statements）
- def `RiemannZetaZerosOnLine`（Statements）

</details>

<details><summary>段 2 `eventually_primeError_le_rpow` で新しく加わる 41 宣言</summary>

- thm `exists_pos_le_norm_gaussianMellin`（Lib.Analytic.DirichletTheta.MellinTheta）
- def `gaussianMellin`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `gaussianMellin_differentiableOn_and_bdd`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `gaussianMellin_eq`（Lib.Analytic.DirichletTheta.MellinTheta）
- def `gaussianMonomial`（Lib.Analytic.DirichletTheta.MellinTheta）
- def `gaussianTheta`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `gaussianTheta_poisson_summation`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `mellin_differentiableOn_and_bounded`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `mellin_gaussianTheta`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `mellin_gaussianTheta_char`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `norm_gaussianMonomial_le`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `norm_gaussianTheta_char_le`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `poisson_summation_gaussianMonomial`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `summable_and_norm_gaussianTheta_le`（Lib.Analytic.DirichletTheta.MellinTheta）
- thm `two_mul_gaussianTheta`（Lib.Analytic.DirichletTheta.MellinTheta）
- def `IsPolar`（Lib.Analytic.Landau.PolarLandau）
- thm `LSeriesHasSum_mul_vonMangoldt`（Lib.Analytic.Landau.PolarLandau）
- thm `entireL_ne_zero`（Lib.Analytic.Landau.PolarLandau）
- thm `integrableOn_laplace_of_abs_le`（Lib.Analytic.Landau.PolarLandau）
- thm `summable_taylor_of_removable`（Lib.Analytic.Landau.PolarLandau）
- thm `tendsto_sub_mul_logDeriv_entireL`（Lib.Analytic.Landau.PolarLandau）
- thm `entireL.fun_cases_unfolding`（Lib.Analytic.Primes.AuxiliaryPrimes）
- thm `eventually_mul_norm_deriv_entireL_lt`（Lib.Analytic.Primes.AuxiliaryPrimes）
- thm `exists_norm_LFunction_le`（Lib.Analytic.Primes.AuxiliaryPrimes）
- thm `exists_prime_modEq_one_log_mem`（Lib.Analytic.Primes.AuxiliaryPrimes）
- thm `PrimeSevenModEight.mod_eight`（Lib.General.NumberTheory.QuadField）
- thm `exists_data`（New.Data.DataExist）
- thm `exists_mul_principal`（New.Data.DataExist）
- thm `exists_three_term_free`（New.Data.DataExist）
- thm `Parameters.card_placeClass_eq`（New.Data.Different）
- thm `Parameters.placeClass_placeOfInt_eq_neg_one`（New.Data.Different）
- thm `IsPolar.eventually_moment_le`（New.Endgame.OneSidedCriterion）
- thm `IsPolar.exists_window_sub_mul_le`（New.Endgame.OneSidedCriterion）
- thm `abs_lambdaSum_exp_le`（New.Endgame.PrimeError）
- thm `isPolar_primeError`（New.Endgame.PrimeError）
- def `lambdaSum`（New.Endgame.PrimeError）
- def `logDerivMean`（New.Endgame.PrimeError）
- def `primeError`（New.Endgame.PrimeError）
- thm `primeError_eq_sum`（New.Endgame.PrimeError）
- thm `re_logDerivMean_one`（New.Endgame.PrimeError）
- thm `Data.remainder_eq`（New.Endgame.ShortAndEnough）

</details>

<details><summary>段 5 `Data.heightLe_volume_ratio_sq` で新しく加わる 10 宣言</summary>

- def `Data.mainHeight`（New.Endgame.ShortAndEnough）
- thm `Data.stdLevelIndex_lastResLevel_eq`（New.Exchange.ChainNorms）
- thm `IsTriangle.inner_weightedChain_eq`（New.Exchange.TriangleNorms）
- thm `Data.volume_iota_eq_prod_liftVolume`（New.Rows.RowVolume）
- def `Data.Θ`（New.Rows.RowVolume）
- def `Data.𝔷`（New.Rows.RowVolume）
- thm `normDet_sq_eq_pow_mul_det`（New.Rows.RowVolume）
- thm `card_parabolic_blockNumber`（New.Seesaw.GradingsOfY）
- thm `Data.det_heckeOnGood_eq`（New.Trace.GoodFormTransfer）
- thm `Data.exists_common_hecke_rallis`（New.Trace.GoodFormTransfer）

</details>

<details><summary>段 15 `Attached.local_global_of_eigencharacter` で新しく加わる 63 宣言</summary>

- thm `v_inv`（Lib.Adelic.Adeles.AdeleIdempotent）
- thm `instPolishSpaceLocField`（Lib.Adelic.Adeles.AdeleTopology）
- thm `genIndex_eq_inv_norm`（Lib.Adelic.Adeles.AdelicModulus）
- thm `valuation_star`（Lib.Adelic.Adeles.CoprimeValuation）
- def `IsIwahoriEigen`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `diagGL_mul_permGL`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `mem_proIwahori_iff_of_unitriangular`（Lib.Adelic.Unitary.CongruenceLevel）
- def `normAbsChar`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `permGL_mem_intGL`（Lib.Adelic.Unitary.CongruenceLevel）
- def `torusChar`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `torusChar_mulSingle`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `grunwald`（Lib.ClassField.Grunwald.Grunwald）
- thm `exists_baseChange_isIwahoriEigen`（Lib.GaloisRep.BaseChange.BaseChangeEigenchar）
- thm `isLocalMatching_proIwahori`（Lib.GaloisRep.BaseChange.BaseChangeEigenchar）
- thm `exists_coboundary_proIwahori`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `exists_line_orbit_sums`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `exists_v_entry_eq_one_of_mem_intGL`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `map_mem_proIwahori_iff_of_isometry`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `proIwahori_doubleCoset_match`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `sum_by_last_nonzero_coord`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `v_ringHom_pow_apply`（Lib.GaloisRep.BaseChange.ParahoricColumns）
- thm `isLocalRetraction_atSplit`（Lib.GaloisRep.BaseChange.TwistedTraceSum）
- thm `nonempty_weilData_of_unramified`（Lib.GaloisRep.BaseChange.WeilDataExtension）
- thm `IsIwahoriEigen.apply_eq_one_of_principal_unit`（Lib.GaloisRep.LocalGlobal.EigencharCompatibility）
- thm `IsIwahoriEigen.char_pow_q_sub_one_eq_one`（Lib.GaloisRep.LocalGlobal.EigencharCompatibility）
- thm `IsEigenform.of_mem_cyclicSpan`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- def `embedAtSplit`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- thm `hasHeckePolyAt_iff_localFormRep`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- thm `instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- thm `instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- thm `isUnitary_localFormRep`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- def `localFormRep`（Lib.GaloisRep.LocalGlobal.LocalTranslates）
- thm `exists_step_of_local_char`（Lib.GaloisRep.Main.AttachedDeterminant）
- thm `IsUnitary.adjoint_eq_inv`（Lib.General.Groups.CompactMean）
- thm `IsUnitary.compactMean_adjoint`（Lib.General.Groups.CompactMean）
- thm `compactMean_mem_cyclicSpan`（Lib.General.Groups.CyclicSubrep）
- thm `FinPlace.exists_q_eq_pow`（Lib.General.NumberTheory.QuadFieldSplitting）
- thm `algebraMap_pow_card_pred_eq_one`（Lib.LocalGL.Green.FrobeniusOrbits）
- thm `IsExponent.apply_partialHecke`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `coe_normAbsChar_locField`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `hasFiniteCosets_partialCosets`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `hecke_dominant_eq_iwahoriDegree_smul`（Lib.LocalGL.Iwahori.HeckeCounts）
- def `iwahoriDegree`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `mul_mem_partialCosets_iff`（Lib.LocalGL.Iwahori.HeckeCounts）
- def `partialCosets`（Lib.LocalGL.Iwahori.HeckeCounts）
- def `partialHecke`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `partialHecke_hyperplane_count`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `partialHecke_mem_levelSpace`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `partialHecke_top_eq_zero`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `partialHecke_zero_eq_heckeGL`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `partialHecke_zero_right`（Lib.LocalGL.Iwahori.HeckeCounts）
- thm `eventually_pow_mul_mem_dominantTorus`（Lib.LocalGL.Iwahori.IwahoriConjugation）
- thm `eventually_v_mul_pow_le_one`（Lib.LocalGL.Iwahori.IwahoriConjugation）
- thm `map_mem_proIwahori_iff_of_isEquiv`（Lib.LocalGL.Iwahori.IwahoriConjugation）
- thm `IsExponent.apply_compactMean`（Lib.LocalGL.Iwahori.IwahoriInjective）
- thm `IsExponent.apply_diagGL_unit`（Lib.LocalGL.Iwahori.IwahoriInjective）
- thm `IsExponent.apply_monomial_translate`（Lib.LocalGL.Iwahori.IwahoriInjective）
- thm `IsExponent.apply_proIwahori`（Lib.LocalGL.Iwahori.IwahoriInjective）
- thm `proIwahori_le_blockParahoric`（Lib.LocalGL.Iwahori.IwahoriInjective）
- thm `IsIwahoriEigen.exists_isExponent`（Lib.LocalGL.Iwahori.SortedExponents）
- thm `IsExponent.eq_zero_of_eq_zero_on_spherical`（Lib.LocalGL.Tadic.ChainLemma）
- thm `eval₂_eq_zero_of_pos_pow`（Lib.PadicHodge.Characters.UnramifiedPeriods）

</details>

<details><summary>段 17 `avatarCompatAt_of_stablyUnram` で新しく加わる 28 宣言</summary>

- def `freeLevelEquiv`（Lib.Adelic.CuspForms.DeltaForms）
- thm `Kf.map_eq_one`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `Kf.reduceAt_eq_of_atPlace`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `Kf.reduceAt_eq_one_of_atPlace`（Lib.Adelic.Unitary.CongruenceLevel）
- def `Kf.reduceFamily`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `inf_trivialOn_le_levelOf`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `instIsLevelLevelOf`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `isOpen_levelOf`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `isOpen_principalLevel`（Lib.Adelic.Unitary.CongruenceLevel）
- def `levelOf`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `levelOf_le_Kf`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `map_eq_one_of_principalLevel`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `mem_levelOf`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `mem_prod_finPlace_iff`（Lib.Adelic.Unitary.CongruenceLevel）
- def `principalLevel`（Lib.Adelic.Unitary.CongruenceLevel）
- thm `principalLevel_le_levelOf`（Lib.Adelic.Unitary.CongruenceLevel）
- def `Kf.map`（Lib.Adelic.Unitary.SpaceDefs）
- def `Kf.reduceAt`（Lib.Adelic.Unitary.SpaceDefs）
- def `instDivisibleByDiscreteUnitsInt`（Lib.ClassField.GaloisCohomology.CupProduct）
- thm `exists_monoidHom_extend`（Lib.ClassField.GreenbergWiles.ExtendCharacter）
- def `divStar`（Lib.ClassField.HeckeCharacter.CharacterDefs）
- thm `Attached.exists_det_eq_avatar`（Lib.GaloisRep.Main.AttachedDeterminant）
- thm `AlgHeckeChar.avatar_frob`（Lib.PadicHodge.Characters.LocalCharacters）
- thm `AlgHeckeChar.eventually_avatar_frob`（Lib.PadicHodge.Characters.LocalCharacters）
- thm `classAut_eq_bot`（Lib.Shimura.IntegralModel.NeatLevel）
- def `scalarFin`（Lib.Weil.DualPair.PairSumNegation）
- thm `heckeGL_dual`（Lib.Weil.Unramified.HeckeGL）
- thm `heckeSplit_dual`（Lib.Weil.Unramified.SphericalHecke）

</details>

<details><summary>段 23 `exists_period_map` で新しく加わる 48 宣言</summary>

- thm `Comparison.isBijective_iff_of_coeff_iso`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `ellAdicCohom`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `ellAdicCohom.galoisAction`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `ellAdicPull`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `ellAdicPull.comp`（Lib.Cohomology.Etale.EllAdicCohomology）
- def `adicMap`（Lib.General.Algebra.RingActions）
- thm `adicMap_algebraMap`（Lib.General.Algebra.RingActions）
- thm `evalₐ_adicMap`（Lib.General.Algebra.RingActions）
- thm `exists_approx`（Lib.General.Algebra.RingActions）
- thm `Comparison.IsBijective.baseChangeMap_bijective_iff`（Lib.General.Algebra.TensorCohomology）
- thm `reindex_equiv`（Lib.General.Groups.ValuationPair）
- thm `Comparison.IsBijective.of_mod`（Lib.PadicComparison.Completion.RootSystems）
- thm `FP.isBijective_of_isReductionMod`（Lib.PadicComparison.Completion.RootSystems）
- def `IsBijOnCompletion`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsBijOnCompletion.of_dvd_sub_of_pow_dvd`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsCompleteTorsionFree.isSMulRegular_natCast`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.baseChange`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.pi`（Lib.PadicComparison.Completion.RootSystems）
- inductive `IsPeriodRingPair`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsPeriodRingPair.dvd_xi`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsPeriodRingPair.isCompleteTorsionFree`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsPeriodRingPair.isUnit_tau`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsPeriodRingPair.pFlat_smul_eq_zero`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsReductionMod.comp_algebraMap`（Lib.PadicComparison.Completion.RootSystems）
- def `algCompletion.of`（Lib.PadicComparison.Completion.RootSystems）
- thm `isBijOnCompletion_completion`（Lib.PadicComparison.Completion.RootSystems）
- def `moduleCompletion`（Lib.PadicComparison.Completion.RootSystems）
- def `moduleCompletionIso`（Lib.PadicComparison.Completion.RootSystems）
- thm `isCompleteTorsionFree_completion`（Lib.PadicComparison.Crystalline.CrystallineTests）
- thm `CoeffCompBij.periodAlg_of_almostCoeff`（Lib.PadicComparison.Crystalline.PeriodLifting）
- thm `instCompatibleSMulPadicIntPadicCarrier_lib`（Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology）
- def `toTwistAlg`（Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology）
- thm `IsReductionMod.bijective_rTensor`（Lib.PadicComparison.Descent.ReductionModP）
- thm `IsReductionMod.lTensor`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.twist`（Lib.PadicComparison.Descent.ReductionModP）
- def `algCompletion`（Lib.PadicComparison.Descent.ReductionModP）
- def `periodAlg`（Lib.PadicComparison.Descent.ReductionModP）
- thm `PadicTest.structMap_twist`（Lib.PadicComparison.HodgeTate.GaloisTwist）
- thm `exists_primitive_period_comparison`（Lib.PadicComparison.Primitive.PrimitivePeriods）
- def `instAlgebraPadicInt_lib`（Lib.PadicComparison.Primitive.PrimitivePeriods）
- thm `instIsScalarTowerPadicIntZMod_lib`（Lib.PadicComparison.Primitive.PrimitivePeriods）
- def `nsmulRange`（Lib.PadicHodge.PeriodRings.AmaxStructure）
- thm `nsmulRange.mem_span_pow_smul_top_iff`（Lib.PadicHodge.PeriodRings.AmaxStructure）
- thm `Lift.mem_wittMaxIdeal`（Lib.PadicHodge.PeriodRings.BdR）
- thm `Lift.teichmuller_mem_wittMaxIdeal`（Lib.PadicHodge.PeriodRings.BdR）
- def `Lift.wittMaxIdeal`（Lib.PadicHodge.PeriodRings.BdR）
- thm `smul_coe_Cp`（Lib.PadicHodge.PeriodRings.CpIntegers）
- thm `flat_padicInt_of_algebra_padic`（Lib.PadicHodge.TateSen.NearOne）

</details>

<details><summary>段 24 `finite_padic_cohomology` で新しく加わる 26 宣言</summary>

- thm `instCharZeroΩ`（Lib.ClassField.Places.GaloisDefs）
- def `instFieldΩ`（Lib.ClassField.Places.GaloisDefs）
- thm `instIsAlgClosedΩ`（Lib.ClassField.Places.GaloisDefs）
- thm `instIsAlgebraicRatΩ`（Lib.ClassField.Places.GaloisDefs）
- def `Ω`（Lib.ClassField.Places.GaloisDefs）
- thm `H.pi_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `piAbFunctor.lift`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `piAbFunctor`（Lib.Cohomology.Etale.Defs）
- def `piAbFunctor.π`（Lib.Cohomology.Etale.Defs）
- def `ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `exists_ellAdicCoeff_modShortExact`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `finite_H_ellAdicCoeff`（Lib.Cohomology.Etale.EllAdicCohomology）
- thm `isAdicComplete_over_base`（Lib.General.Algebra.AdicRingHomExt）
- thm `IsCompleteTorsionFree.isDerivedComplete`（Lib.PadicComparison.Completion.RootSystems）
- def `IsDerivedComplete`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.cohomology`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.congr`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.exists_eq_of_approx`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.of_isAdicComplete`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsDerivedComplete.of_retract`（Lib.PadicComparison.Completion.RootSystems）
- def `ModShortExact`（Lib.PadicComparison.Completion.RootSystems）
- thm `ModShortExact.exists_smul_eq_of_push_eq_zero`（Lib.PadicComparison.Completion.RootSystems）
- thm `modShortExact_of_isReductionMod`（Lib.PadicComparison.Completion.RootSystems）
- thm `IsCompleteTorsionFree.complete`（Lib.PadicComparison.Crystalline.CrystallineTests）
- thm `perfectRing_locConstAlg`（Lib.PadicComparison.Descent.ReductionModP）
- thm `instIsPrecompleteOfFinite_lib`（Lib.PadicHodge.PeriodRings.AmaxStructure）

</details>

<details><summary>段 29 `hasZariskiDescent_genericOver` で新しく加わる 69 宣言</summary>

- thm `PadicTest.isLeftRegular_p`（Lib.Cohomology.Etale.ConnectedComponents）
- thm `PadicTest.isTest`（Lib.Cohomology.Etale.ConnectedComponents）
- inductive `IsTest`（Lib.Cohomology.Etale.TestCohomology）
- thm `IsTest.isComparableRing`（Lib.Cohomology.Etale.TestCohomology）
- thm `IsTest.isReduced`（Lib.Cohomology.Etale.TestCohomology）
- thm `IsTest.toIsAIC`（Lib.Cohomology.Etale.TestCohomology）
- thm `IsTest.isComparableRing_of_associated`（Lib.Cohomology.Etale.TestRings）
- thm `IsTest.pi`（Lib.Cohomology.Etale.TestRings）
- thm `exists_associated_localization`（Lib.Cohomology.Etale.TestRings）
- thm `isTest_of_preValuationRing`（Lib.Cohomology.Etale.TestRings）
- inductive `IsAIC`（Lib.General.Algebra.AdicRingHomExt）
- thm `IsAIC.exists_eval₂_eq_zero`（Lib.General.Algebra.AdicRingHomExt）
- thm `IsAIC.exists_root`（Lib.General.Algebra.AdicRingHomExt）
- inductive `PadicField`（Lib.General.Algebra.AdicRingHomExt）
- def `PadicField.toNormedAlgebra`（Lib.General.Algebra.AdicRingHomExt）
- inductive `ThePrime`（Lib.General.Algebra.AdicRingHomExt）
- thm `ThePrime.toFact`（Lib.General.Algebra.AdicRingHomExt）
- thm `eq_of_forall_pow_dvd_sub`（Lib.General.Algebra.AdicRingHomExt）
- def `instPadicFieldPadicComplex`（Lib.General.Algebra.AdicRingHomExt）
- thm `norm_p_eq_inv`（Lib.General.Algebra.AdicRingHomExt）
- thm `norm_p_lt_one`（Lib.General.Algebra.AdicRingHomExt）
- thm `smodEq_span_pow_iff_dvd`（Lib.General.Algebra.AdicRingHomExt）
- def `CommAlg`（Lib.General.Geometry.LocalTerms）
- def `CommAlg.homOfRingHom`（Lib.General.Geometry.LocalTerms）
- def `restrictAlg`（Lib.General.Geometry.LocalTerms）
- def `PadicTest.GenericRing`（Lib.PadicComparison.Crystalline.TestGenericFibre）
- thm `PadicTest.eq_zero_of_algebraMap_genericRing`（Lib.PadicComparison.Crystalline.TestGenericFibre）
- thm `powers_le_comap_powers`（Lib.PadicComparison.Crystalline.TestGenericFibre）
- inductive `IsCell`（Lib.PadicComparison.Descent.ReductionModP）
- thm `IsCell.p_ne_zero`（Lib.PadicComparison.Descent.ReductionModP）
- thm `IsCell.toIsAIC`（Lib.PadicComparison.Descent.ReductionModP）
- thm `IsCell.toIsAdicComplete`（Lib.PadicComparison.Descent.ReductionModP）
- thm `IsCell.toIsDomain`（Lib.PadicComparison.Descent.ReductionModP）
- thm `IsCell.toValuationRing`（Lib.PadicComparison.Descent.ReductionModP）
- inductive `PadicTest`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.Cell`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.Index`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.ProdRing`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.TiltRing`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.algFunctor`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.commRing`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.instAlgebraOCProdRing`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.instAlgebraOFlatTiltRing`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.instCategory`（Lib.PadicComparison.Descent.ReductionModP）
- thm `PadicTest.instNontrivialProdRing`（Lib.PadicComparison.Descent.ReductionModP）
- thm `PadicTest.isAdicComplete_prodRing`（Lib.PadicComparison.Descent.ReductionModP）
- thm `PadicTest.isCell`（Lib.PadicComparison.Descent.ReductionModP）
- thm `PadicTest.nonempty`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.ringFunctor`（Lib.PadicComparison.Descent.ReductionModP）
- def `PadicTest.structureMap`（Lib.PadicComparison.Descent.ReductionModP）
- thm `not_isUnit_p`（Lib.PadicComparison.Descent.ReductionModP）
- inductive `EmbeddedInQpBar`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `EmbeddedInQpBar.toAlgebra`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- thm `EmbeddedInQpBar.toThePrime`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `PadicTest.algebraGenericRing`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `PadicTest.genericAlg`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `PadicTest.mapGeneric`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- thm `PadicTest.mapGeneric_algebraMap`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `PadicTest.thetaGeneric`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `genericOver`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `instAlgebraPadicComplex_lib`（Lib.PadicComparison.HodgeTate.GenericFibreTests）
- def `OFlat`（Lib.PadicHodge.PeriodRings.Ainf）
- def `instCommRingOFlat`（Lib.PadicHodge.PeriodRings.Ainf）
- def `OC`（Lib.PadicHodge.PeriodRings.CpIntegers）
- thm `OC.dvd_iff_norm_le`（Lib.PadicHodge.PeriodRings.CpIntegers）
- thm `instAwayOCCastPadicComplex`（Lib.PadicHodge.PeriodRings.CpIntegers）
- thm `instFactNotIsUnitOCCast`（Lib.PadicHodge.PeriodRings.CpIntegers）
- thm `mem_OC`（Lib.PadicHodge.PeriodRings.CpIntegers）
- def `tiltMap`（Lib.PadicHodge.PeriodRings.CpIntegers）

</details>

<details><summary>段 30 `HasPartitions.hasZariskiDescent` で新しく加わる 9 宣言</summary>

- def `HasZariskiDescent`（Lib.Cohomology.Etale.Defs）
- def `IsComparableRing`（Lib.Cohomology.Etale.Defs）
- def `IsLocallyEverything`（Lib.Cohomology.Etale.Defs）
- thm `IsCohomDense.inf`（Lib.Cohomology.Etale.Partitions）
- thm `IsCohomDense.mono`（Lib.Cohomology.Etale.Partitions）
- thm `IsCohomDense.of_preimage_le`（Lib.Cohomology.Etale.Partitions）
- thm `IsCohomDense.preimage`（Lib.Cohomology.Etale.Partitions）
- thm `IsCohomDense.trans`（Lib.Cohomology.Etale.Partitions）
- thm `exists_idempotent_dvd_of_notMem`（Lib.Cohomology.Etale.Partitions）

</details>

<details><summary>段 31 `HasPartitions.isCohomDense_partition` で新しく加わる 12 宣言</summary>

- thm `Comparison.IsBijective.eqv`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `HasPartitions.exists_quotient`（Lib.Cohomology.Etale.Defs）
- def `IsCohomDense`（Lib.Cohomology.Etale.Defs）
- thm `IsCohomEquiv.comp_iff`（Lib.Cohomology.Etale.Functoriality）
- thm `IsCohomDense.isCohomEquiv`（Lib.Cohomology.Etale.Partitions）
- thm `IsCohomDense.of_top_le`（Lib.Cohomology.Etale.Partitions）
- def `elemKillingMaps`（Lib.Cohomology.Etale.Partitions）
- thm `isCohomEquiv_iff_range`（Lib.Cohomology.Etale.Partitions）
- thm `mayer_vietoris_shortExact`（Lib.Cohomology.Etale.Partitions）
- thm `pointMap_bijective_of_existsUnique`（Lib.Cohomology.Etale.Partitions）
- thm `LongExactSeq.f_injective_of_g_surjective`（Lib.General.Algebra.CechDescent）
- thm `isCohomEquiv_quotient_of_acyclic`（Lib.General.Algebra.CechDescent）

</details>

<details><summary>段 32 `HasPartitions.eq_zero_of_zero_ring` で新しく加わる 3 宣言</summary>

- inductive `HasPartitions`（Lib.Cohomology.Etale.Defs）
- thm `HasPartitions.bijective_prod`（Lib.Cohomology.Etale.Defs）
- def `IsIdemQuotient`（Lib.Cohomology.Etale.Defs）

</details>

<details><summary>段 33 `H.push_bijective_of_points` で新しく加わる 1 宣言</summary>

- thm `Comparison.pull_id_eq_push`（Lib.Cohomology.Etale.Functoriality）

</details>

<details><summary>段 35 `Comparison.HasUnivPoints.isBijective_of_isPullback` で新しく加わる 9 宣言</summary>

- def `Comparison.HasUnivPoints`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `Comparison.homOfValue`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `Comparison.homOfValue_app`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `Comparison.isBijective_of_repr`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `Comparison.isBijective_reprBy_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `projective_and_eval_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `homReprEquiv`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `instProjectiveFunctorAbObjTypeFreeAbReprBy`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `Function.Bijective.of_existsUnique`（Lib.General.LinearAlgebra.Base）

</details>

<details><summary>段 36 `Comparison.isBijective_of_fibres` で新しく加わる 35 宣言</summary>

- thm `Comparison.IsBijective.precomp_of_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `Comparison.IsBijective.trans`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `Comparison.IsBijective.trans_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `IsCohomEquiv.bij`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `IsCohomEquiv.of_bijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `isCohomEquiv_iff_isBijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `isPullback_fibreProd`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `isPullback_iff`（Lib.Cohomology.Etale.BijectiveComparisons）
- thm `pointMap_comp`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `Comparison.id`（Lib.Cohomology.Etale.Defs）
- def `IsPointwiseSurjective`（Lib.Cohomology.Etale.Defs）
- def `fibreProd`（Lib.Cohomology.Etale.Defs）
- def `fibreProd.fst`（Lib.Cohomology.Etale.Defs）
- def `fibreProd.snd`（Lib.Cohomology.Etale.Defs）
- def `pointMap`（Lib.Cohomology.Etale.Defs）
- def `reprBy`（Lib.Cohomology.Etale.Defs）
- def `reprFunctor`（Lib.Cohomology.Etale.Defs）
- def `sigma`（Lib.Cohomology.Etale.Defs）
- def `sigma.desc`（Lib.Cohomology.Etale.Defs）
- def `sigma.ι`（Lib.Cohomology.Etale.Defs）
- thm `Comparison.id_pull`（Lib.Cohomology.Etale.Functoriality）
- thm `Comparison.pull_trans`（Lib.Cohomology.Etale.Functoriality）
- def `Comparison.trans`（Lib.Cohomology.Etale.Functoriality）
- thm `H.dimension_shift_induction`（Lib.Cohomology.Etale.Functoriality）
- thm `H.mapExactFunctor_restrictAlong_id`（Lib.Cohomology.Etale.Functoriality）
- thm `IsCohomEquiv.of_isIso`（Lib.Cohomology.Etale.Functoriality）
- thm `instIsGrothendieckAbelianAbFunctor`（Lib.Cohomology.Etale.Functoriality）
- thm `mapExactFunctor_mapExactFunctor`（Lib.Cohomology.Etale.Functoriality）
- def `freeAb.homEquiv`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `Comparison.bijective_iff_of_comm_sq`（Lib.General.Algebra.CechDescent）
- thm `Comparison.pull_hom_covariant`（Lib.General.Algebra.CechDescent）
- thm `IsPointwiseSurjective.isCover`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.bijective_succ_family`（Lib.General.Algebra.CechDescent）
- def `LongExactSeq.covariant`（Lib.General.Algebra.CechDescent）
- thm `H.sigma_bijective`（Lib.General.Algebra.DisjointUnions）

</details>

<details><summary>段 37 `Comparison.bijectiveUpTo_of_cech_pred` で新しく加わる 31 宣言</summary>

- def `Comparison.IsBijective`（Lib.Cohomology.Etale.BijectiveComparisons）
- def `IsCohomEquiv`（Lib.Cohomology.Etale.Defs）
- def `cech`（Lib.Cohomology.Etale.Defs）
- def `cech.proj`（Lib.Cohomology.Etale.Defs）
- def `cechFunctor`（Lib.Cohomology.Etale.Defs）
- def `freeAb`（Lib.Cohomology.Etale.Defs）
- def `freeAbMap`（Lib.Cohomology.Etale.Defs）
- def `isoOfAppBijective`（Lib.Cohomology.Etale.Defs）
- def `toArrowFunctor`（Lib.Cohomology.Etale.Defs）
- thm `Comparison.map_pull_eq_pull_map`（Lib.Cohomology.Etale.Functoriality）
- def `abCoker`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `abCoker.desc`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `abCoker.π`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `exact_of_app`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `freeAb.hom_ext`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `instEpiFunctorAbπ`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `shortExact_of_app`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `sum_app_apply`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `witnessed`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `witnessed.boundary`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `witnessed.cokerBoundary`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `witnessed.noWitness`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `witnessed.proj_boundary_of_eq_zero`（Lib.Cohomology.Hodge.WitnessCocycles）
- def `witnessed.reindexWitness`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `witnessed.shortExact_cokerBoundary`（Lib.Cohomology.Hodge.WitnessCocycles）
- thm `BijectiveUpTo.congr`（Lib.General.Algebra.CechDescent）
- thm `Devissage.toStepwiseFourLemma`（Lib.General.Algebra.CechDescent）
- def `IsCover`（Lib.General.Algebra.CechDescent）
- thm `StepwiseFourLemma.step`（Lib.General.Algebra.CechDescent）
- thm `cech_descent_step`（Lib.General.Algebra.CechDescent）
- thm `instIsIsoFunctorTypeProjOfNatNatFinHAdd`（Lib.General.Algebra.CechDescent）

</details>

<details><summary>段 38 `Comparison.devissage` で新しく加わる 20 宣言</summary>

- def `AllBijective`（Lib.Cohomology.Etale.Defs）
- thm `IsExactFunctor.toPreservesFiniteColimits`（Lib.Cohomology.Etale.Functoriality）
- thm `IsExactFunctor.toPreservesFiniteLimits`（Lib.Cohomology.Etale.Functoriality）
- def `BijectiveUpTo`（Lib.General.Algebra.CechDescent）
- inductive `Devissage`（Lib.General.Algebra.CechDescent）
- thm `H.subsingleton_of_id_eq_zero`（Lib.General.Algebra.CechDescent）
- def `IsClosedClass`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.comm_delta`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.comm_f`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.comm_g`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.eq_zero_of_delta_eq_zero`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.exists_preimage`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.exists_preimage_mod_f`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.five_lemma`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.four_lemma`（Lib.General.Algebra.CechDescent）
- thm `LongExactSeq.Hom.rotate`（Lib.General.Algebra.CechDescent）
- def `LongExactSeq.rotate`（Lib.General.Algebra.CechDescent）
- inductive `StepwiseFourLemma`（Lib.General.Algebra.CechDescent）
- thm `forall_bijective_iff_bijectiveUpTo`（Lib.General.Algebra.CechDescent）
- thm `Function.Injective.of_ker`（Lib.General.LinearAlgebra.Base）

</details>

<details><summary>段 39 `Comparison.pull_hom_contravariant` で新しく加わる 9 宣言</summary>

- inductive `Comparison`（Lib.Cohomology.Etale.Defs）
- def `Comparison.coeffHom`（Lib.Cohomology.Etale.Defs）
- def `Comparison.pull`（Lib.Cohomology.Etale.Defs）
- def `Comparison.φ`（Lib.Cohomology.Etale.Defs）
- def `H.push`（Lib.Cohomology.Etale.Defs）
- def `restrictAlong`（Lib.Cohomology.Etale.Defs）
- inductive `IsExactFunctor`（Lib.Cohomology.Etale.Functoriality）
- thm `IsExactFunctor.toAdditive`（Lib.Cohomology.Etale.Functoriality）
- inductive `LongExactSeq.Hom`（Lib.General.Algebra.CechDescent）

</details>

