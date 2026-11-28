## grh

主不等式 `New.star_inequality`（New.Reduction.MainInequality）。上界の根：`New.Data.span_short_integralRamified_eq_top`、`New.Data.indexLe_normalizedPoincare`、`New.Data.enough_forms`。下界の根：`New.Data.integral_forms_long`

### 主不等式が直接使う宣言

| 宣言 | モジュール | 種類 | どちらの閉包 |
|---|---:|---:|---:|
| `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | thm | 上界・下界 |
| `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | thm | 上界・下界 |
| `New.Data` | New.Reduction.Data.AdmissibleData | inductive | 上界・下界 |
| `New.Data.E` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.HasLogBound.pos` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.InitIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.MFoldTwist` | New.Reduction.Data.LevelAndTwists | inductive | 上界・下界 |
| `New.Data.MFoldTwist.toTwist` | New.Reduction.Data.LevelAndTwists | def | 上界・下界 |
| `New.Data.RowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.SourceForm` | New.UpperBound.Objects.Columns | def | 上界・下界 |
| `New.Data.Twist.toTameChar` | New.Reduction.Data.LevelAndTwists | def | 上界・下界 |
| `New.Data.X` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.Y` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.a` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.b` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.chosenGL` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.columnCount` | New.UpperBound.Objects.Weights | def | 上界・下界 |
| `New.Data.columnsY` | New.UpperBound.Objects.Weights | def | 上界・下界 |
| `New.Data.enough_forms` | New.Reduction.ShortAndEnough | thm | 上界（根） |
| `New.Data.errorUnit` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.f` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.hasGap_signsY_paramW` | New.UpperBound.Objects.Rows | thm | 上界・下界 |
| `New.Data.hasLogBound_add` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.hasLogBound_f` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.hasLogBound_mul` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.indexLe_normalizedPoincare` | New.Reduction.ShortAndEnough | thm | 上界（根） |
| `New.Data.instDecidableEqRowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms` | New.UpperBound.Objects.Rows | thm | 上界・下界 |
| `New.Data.instFintypeRowIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.instHasLogBoundCastRealAHAddLogBLogX` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogBoundExp` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogBoundHDivRealHAddOfInv` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogBoundHPowRealNatHMulCast` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogBoundLogBLog` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogBoundOfNatReal` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogBoundOfNatRealIteEqBoolTrue` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogLowerInvRealNegOfHasLogUpper` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogUpperAbsReal` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogUpperInvRealNegOfHasLogLower` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.instOneMFoldTwist` | New.Reduction.Data.LevelAndTwists | def | 上界・下界 |
| `New.Data.integralRamified` | New.Reduction.ShortAndEnough | def | 上界 |
| `New.Data.integral_forms_long` | New.Determinant.Twist.LongForms | thm | 下界（根） |
| `New.Data.lastEntry` | New.UpperBound.Objects.Weights | def | 上界・下界 |
| `New.Data.lastLevelChar` | New.UpperBound.Objects.RowChain | def | 上界・下界 |
| `New.Data.lastResidueLevel` | New.UpperBound.Objects.RowChain | def | 上界・下界 |
| `New.Data.le_constantBound` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.le_of_hasLogBound` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.levelPlaces` | New.UpperBound.Objects.Rows | def | 上界・下界 |
| `New.Data.logB` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.logX` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.logX₁` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.m` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.mainAmount` | New.Reduction.PrimeSums | def | 上界・下界 |
| `New.Data.mainAmount_nonneg` | New.Reduction.PrimeSums | thm | どちらでもない |
| `New.Data.n` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.normSqAt_targetLattice` | New.Reduction.IntegralTargetForms | thm | 下界 |
| `New.Data.normalizedPoincare` | New.Reduction.ShortAndEnough | def | 上界 |
| `New.Data.paramW` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.Data.principalForms` | New.UpperBound.Objects.Rows | def | 上界・下界 |
| `New.Data.ramifiedSourceForms` | New.UpperBound.Size.ShortColumns | def | 上界 |
| `New.Data.scale_inequalities` | New.Reduction.Data.Magnitudes | thm | 上界・下界 |
| `New.Data.signsY` | New.UpperBound.Objects.Parameters | def | 上界・下界 |
| `New.Data.spaceY` | New.UpperBound.Objects.Rows | def | 上界・下界 |
| `New.Data.span_short_integralRamified_eq_top` | New.Reduction.ShortAndEnough | thm | 上界（根） |
| `New.Data.t` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.targetDim` | New.UpperBound.Objects.Rows | def | 上界・下界 |
| `New.Data.targetForms` | New.UpperBound.Objects.Rows | def | 上界・下界 |
| `New.Data.targetLattice` | New.Reduction.IntegralTargetForms | def | 上界・下界 |
| `New.Data.totalRemainder` | New.Reduction.PrimeSums | def | 上界 |
| `New.Data.towerExp` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Data.Θ` | New.Determinant.Chain.NormOfChain | def | 上界・下界 |
| `New.Gf` | Lib.Adelic.Unitary.Defs | def | 上界・下界 |
| `New.LevelPlaces.LevelForm` | Lib.Adelic.AutomorphicForms.PAdicGauge | def | 上界・下界 |
| `New.LevelPlaces.LevelForm.normSqAt` | Lib.Adelic.AutomorphicForms.PAdicGauge | def | 上界・下界 |
| `New.LevelPlaces.instAddCommGroupLevelForm` | Lib.Adelic.AutomorphicForms.PAdicGauge | def | 上界・下界 |
| `New.LevelPlaces.instModuleComplexLevelForm` | Lib.Adelic.AutomorphicForms.PAdicGauge | def | 上界・下界 |
| `New.Parameters` | New.Reduction.Data.FieldsAndPlaces | inductive | 上界・下界 |
| `New.Parameters.constantBound` | New.Reduction.Data.AdmissibleData | def | 上界・下界 |
| `New.Parameters.d` | New.Reduction.Data.FieldsAndPlaces | def | 上界・下界 |
| `New.Parameters.instCMTypeE` | New.Reduction.Data.FieldsAndPlaces | def | 上界・下界 |
| `New.Parameters.instFieldE` | New.Reduction.Data.FieldsAndPlaces | def | 上界・下界 |
| `New.Parameters.q₀` | New.Reduction.Data.FieldsAndPlaces | def | 上界・下界 |
| `New.SmoothForm` | Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms | def | 上界・下界 |
| `New.Space.Form` | Lib.Adelic.AutomorphicForms.Basic | def | 上界・下界 |
| `New.Space.J` | Lib.Adelic.Unitary.Defs | def | 上界・下界 |
| `New.Space.embFin` | Lib.Adelic.Unitary.Defs | def | 上界・下界 |
| `New.Space.instAddCommGroupForm` | Lib.Adelic.AutomorphicForms.Basic | def | 上界・下界 |
| `New.Space.instModuleComplexForm` | Lib.Adelic.AutomorphicForms.Basic | def | 上界・下界 |
| `New.Space.weightRep` | Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms | def | 上界・下界 |
| `New.TwistedLattice.CovolumeLe` | New.Reduction.Lattices.TwistedLattice | def | 下界 |
| `New.TwistedLattice.IndexLe` | New.Reduction.Lattices.TwistedLattice | def | 上界・下界 |
| `New.TwistedLattice.IndexLe.mono` | New.Reduction.Lattices.TwistedLattice | thm | どちらでもない |
| `New.TwistedLattice.covolumeLe_of_normSqAt_le` | New.Reduction.Lattices.TwistedLattice | thm | 下界 |
| `New.TwistedLattice.normSqAt` | New.Reduction.Lattices.TwistedLattice | def | 下界 |
| `New.U` | Lib.General.Groups.CongruenceSubgroups | def | 上界・下界 |
| `New.WeylIndex` | Lib.GLn.SchurModule.Basic | def | 上界・下界 |
| `New.decEqBlockIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.instFintypeBlockIndex` | New.UpperBound.Objects.LabelsAndIndexTypes | def | 上界・下界 |
| `New.instGroupGf` | Lib.Adelic.Unitary.Defs | def | 上界・下界 |
| `New.instIsTopologicalGroupGf` | Lib.Adelic.Unitary.Defs | thm | 上界・下界 |
| `New.instTopologicalSpaceGf` | Lib.Adelic.Unitary.Defs | def | 上界・下界 |
| `New.isIntegral_rat` | Lib.Adelic.Adeles.Basic | thm | 上界・下界 |
| `New.stdSpace` | Lib.Adelic.Unitary.Defs | def | 上界・下界 |
| `New.typeKernel` | Lib.Adelic.AutomorphicForms.Basic | def | 上界・下界 |

### 閉包の大きさ

|  | 全部 | New |
|---|---:|---:|
| 上界 | 13819 | 5916 |
| 下界 | 23161 | 7864 |
| 共通 | 11584 | 3967 |
| 上界だけ | 2235 | 1949 |
| 下界だけ | 11577 | 3897 |

上界が下界の根を使うか：使わない。下界が上界の根を使うか：使わない

### 共通部分（New）の多いフォルダ

| フォルダ | 数 |
|---|---:|
| New.Spanning.Unfolding | 825 |
| New.Spanning.RemainingTerms | 625 |
| New.Spanning.Frames | 604 |
| New.Spanning.Bessel | 385 |
| New.UpperBound.Objects | 300 |
| New.Appendix.DiscreteSeries | 285 |
| New.Reduction.Data | 284 |
| New.Derivatives.Vacuum | 170 |
| New.Derivatives.Field | 133 |
| New.Derivatives.FormalGroup | 92 |
| New.UpperBound.Seesaw | 46 |
| New.UpperBound.Kernels | 42 |

主不等式の閉包 25412、上界 ∪ 下界の閉包 25396、その外（主不等式の段だけが使う）16：`New.Data.card_aPlaces`、`New.Data.directionAmount_mem_Icc`、`New.Data.jetSize_sub_primeSum_mem_Icc`、`New.Data.lambdaKResidueClass_mul_posPart_le_ite`、`New.Data.le_mainAmount`、`New.Data.mainAmount_nonneg`、`New.Data.primeSum_le`、`New.Data.primeSum_mem_Icc`、`New.Data.towerDeg_le_card_bPlaces_mul`、`New.Parameters.card_placeClass_eq_one_eq_towerDeg`、`New.TwistedLattice.IndexLe.mono`、`New.lambdaKResidueClass_le_two_mul_vonMangoldt`、`New.lambdaKResidueClass_nonneg`、`New.one_sub_chiK_mem_Icc`、`New.star_inequality`、`New.sum_vonMangoldt_div_le`

## grh-compact

主不等式 `star_inequality`（New.Main）。上界の根：`Data.exists_family_covolumeSq_le`。下界の根：`Data.integral_forms_long`

### 主不等式が直接使う宣言

| 宣言 | モジュール | 種類 | どちらの閉包 |
|---|---:|---:|---:|
| `Data` | New.Data.AdmissibleData | inductive | 上界・下界 |
| `Data.E` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.HasLogBound.pos` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.IndexLe` | New.Endgame.ShortAndEnough | def | 上界・下界 |
| `Data.MFoldTwist` | New.Exchange.LValueRatio | inductive | 上界・下界 |
| `Data.MFoldTwist.toTwist` | New.Exchange.LValueRatio | def | 上界・下界 |
| `Data.RowIndex` | New.Seesaw.IndexTypes | def | 上界・下界 |
| `Data.Twist.toTameChar` | New.Seesaw.IndexTypes | def | 上界・下界 |
| `Data.Y` | New.Seesaw.IndexTypes | def | 上界・下界 |
| `Data.a` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.abs_mainHeight_add_remainder_le` | New.Endgame.ShortAndEnough | thm | どちらでもない |
| `Data.b` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.budget` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.c_ge` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.columnsY` | New.Curve.LiveSum | def | 上界・下界 |
| `Data.exists_family_covolumeSq_le` | New.Endgame.LongForms | thm | 上界（根） |
| `Data.f` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.finrank_rows_ne_zero` | New.Filling.FillingTheorem | thm | 上界・下界 |
| `Data.hasGap_signsY_paramW` | New.Trace.GoodIdempotent | thm | 上界・下界 |
| `Data.hasLogBound_add` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.hasLogBound_f` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.hasLogBound_mul` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms` | New.Trace.GoodIdempotent | thm | 上界・下界 |
| `Data.instFintypeRowIndex` | New.Seesaw.IndexTypes | def | 上界・下界 |
| `Data.instHasLogBoundCastRealAHAddLogBLogXIteEqBoolTrueOfNat` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instHasLogBoundExp` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instHasLogBoundHPowRealNatHMulCast` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instHasLogBoundLogBLog` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instHasLogBoundOfNatReal` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instHasLogBoundOfNatRealIteEqBoolTrue` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.instOneTws` | New.Exchange.LValueRatio | def | 上界・下界 |
| `Data.integral_forms_long` | New.Endgame.LongForms | thm | 下界（根） |
| `Data.lastEntry` | New.Curve.LiveSum | def | 上界・下界 |
| `Data.lastLevelChar` | New.Seesaw.GradingsOfY | def | 上界・下界 |
| `Data.lastResLevel` | New.Seesaw.GradingsOfY | def | 上界・下界 |
| `Data.le_of_hasLogBound` | New.Data.Magnitudes | thm | 上界・下界 |
| `Data.levelPlaces` | New.Trace.GoodIdempotent | def | 上界・下界 |
| `Data.logB` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.logX` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.logX₁` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.m` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.mainHeight` | New.Endgame.ShortAndEnough | def | 上界・下界 |
| `Data.paramW` | New.Seesaw.IndexTypes | def | 上界・下界 |
| `Data.principalForms` | New.Trace.GoodIdempotent | def | 上界・下界 |
| `Data.remainder` | New.Endgame.ShortAndEnough | def | 上界 |
| `Data.rowDim` | New.Trace.GoodIdempotent | def | 上界・下界 |
| `Data.rows` | New.Trace.GoodIdempotent | def | 上界・下界 |
| `Data.s` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.scale` | New.Data.AdmissibleData | thm | 上界・下界 |
| `Data.signsY` | New.Exchange.GridParameters | def | 上界・下界 |
| `Data.spaceY` | New.Trace.GoodIdempotent | def | 上界・下界 |
| `Data.t` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.x` | New.Data.AdmissibleData | def | 上界・下界 |
| `Data.Θ` | New.Rows.RowVolume | def | 上界・下界 |
| `LevelPlaces.LevelForm` | Lib.Adelic.CuspForms.LevelForms | def | 上界・下界 |
| `LevelPlaces.LevelForm.covolumeSq` | Lib.Adelic.CuspForms.LevelForms | def | 上界・下界 |
| `LevelPlaces.instAddCommGroupLevelForm` | Lib.Adelic.CuspForms.LevelForms | def | 上界・下界 |
| `LevelPlaces.instModuleComplexLevelForm` | Lib.Adelic.CuspForms.LevelForms | def | 上界・下界 |
| `Parameters` | New.Data.Different | inductive | 上界・下界 |
| `Parameters.N₀` | New.Data.Different | def | 上界・下界 |
| `Parameters.c` | New.Data.AdmissibleData | def | 上界・下界 |
| `Parameters.d` | New.Data.Different | def | 上界・下界 |
| `Parameters.instCMTypeE` | New.Data.Different | def | 上界・下界 |
| `Parameters.instFieldE` | New.Data.Different | def | 上界・下界 |
| `Space.Form` | Lib.Adelic.Reduction.Defs | def | 上界・下界 |
| `Space.instAddCommGroupForm` | Lib.Adelic.Reduction.Defs | def | 上界・下界 |
| `Space.instModuleComplexForm` | Lib.Adelic.Reduction.Defs | def | 上界・下界 |
| `SubmoduleElem` | Lib.General.LinearAlgebra.Base | def | 上界・下界 |
| `instFintypeYT` | New.Seesaw.IndexTypes | def | 上界・下界 |
| `typeKernel` | Lib.Adelic.Reduction.Defs | def | 上界・下界 |

### 閉包の大きさ

|  | 全部 | New |
|---|---:|---:|
| 上界 | 10755 | 2222 |
| 下界 | 11995 | 2758 |
| 共通 | 10488 | 1964 |
| 上界だけ | 267 | 258 |
| 下界だけ | 1507 | 794 |

上界が下界の根を使うか：使わない。下界が上界の根を使うか：使わない

### 共通部分（New）の多いフォルダ

| フォルダ | 数 |
|---|---:|
| New.Filling.Setup | 134 |
| New.Seesaw.IndexTypes | 91 |
| New.Data.Different | 80 |
| New.RealPlace.LevelGauge | 75 |
| New.Data.Magnitudes | 75 |
| New.Data.AdmissibleData | 59 |
| New.Filling.BoxPartition | 54 |
| New.Filling.TopFloor | 46 |
| New.Rows.StackedDeterminants | 40 |
| New.Filling.BesselSystem | 37 |
| New.Filling.NearTerms | 37 |
| New.RealPlace.LocalTheorem | 35 |

主不等式の閉包 12265、上界 ∪ 下界の閉包 12262、その外（主不等式の段だけが使う）3：`Data.abs_mainHeight_add_remainder_le`、`lambdaClass_nonneg_and_abs_le`、`star_inequality`

