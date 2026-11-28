## grh

根：主 = `New.star_inequality`、上界 = `New.Data.span_short_integralRamified_eq_top`、下界 = `New.Data.integral_forms_long`

| 段 | 宣言 | モジュール | 主の閉包 | 上界の閉包 | 下界の閉包 | 主からの段数 |
|---|---:|---:|---:|---:|---:|---:|
| 定義 | New.Data.totalRemainder | New.Reduction.PrimeSums | ○ | ○ |  | 1 |
| 定義 | New.Data.mainPrimeSum | New.Reduction.PrimeSums | ○ | ○ |  | 2 |
| アルキ | New.Data.jetSize_sub_mainPrimeSum_le | New.UpperBound.Size.ArchimedeanSize | ○ | ○ |  | 7 |
| アルキ | New.Data.card_aPlaces_mul_excess_le | New.UpperBound.Size.ArchimedeanSize | ○ | ○ |  | 5 |
| アルキ | New.Data.weylNormSq_restrictToY_le | New.UpperBound.Divisibility.ChainValuation | ○ | ○ |  | 4 |
| アルキ | New.Data.chainSize_sub_le | New.UpperBound.Size.ArchimedeanSize | ○ | ○ |  | 4 |
| アルキ | New.Data.weylNormSq_compositeLift_le | New.UpperBound.Size.ArchimedeanSize | ○ | ○ |  | 2 |
| p進 | New.Data.gain | New.UpperBound.Size.ShortColumns | ○ | ○ |  | 2 |
| p進 | New.Data.IsCollision | New.UpperBound.Size.ShortColumns | ○ | ○ |  | 6 |
| p進 | New.Data.IsExceptional | New.UpperBound.Size.ShortColumns | ○ | ○ |  | 5 |
| p進 | New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum | New.UpperBound.Divisibility.LocalDivisibility | ○ | ○ |  | 5 |
| p進 | New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark | New.UpperBound.Divisibility.LocalDivisibility | ○ | ○ |  | 6 |
| p進 | New.FrobeniusCycle.elementary_divisors | New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem | ○ | ○ |  | 8 |
| p進 | New.Data.exists_err_gaugeLe_compositeLift | New.UpperBound.Divisibility.LocalDivisibility | ○ | ○ |  | 3 |
| 打消 | New.Data.two_mul_sum_gain_mul_log | New.UpperBound.Size.ArchimedeanSize | ○ | ○ |  | 6 |
| 打消 | New.Data.mainAmount_sub_add_two_mul_sum_gain | New.UpperBound.Size.ArchimedeanSize | ○ | ○ |  | 5 |
| 打消 | New.Data.span_short_integralRamified_eq_top | New.Reduction.ShortAndEnough | ○ | ○ |  | 1 |
| 言い換え | New.Data.totalRemainder_eq | New.Reduction.PrimeSums |  |  |  |  |
| 言い換え | New.Data.sum_aPlaces_primeSum | New.Reduction.PrimeSums |  |  |  |  |
例外的な素数の枝（`New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark`, `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`）を除くと、上界の閉包の New の宣言 4054 のうち 615 が消える（その枝だけが使う）。消えるものの多いフォルダ：
| フォルダ | 数 |
|---|---:|
| New.UpperBound.ElementaryDivisors | 477 |
| New.UpperBound.Divisibility | 123 |
| New.Reduction.Data | 7 |
| New.Reduction.Lattices | 4 |
| New.Derivatives.Field | 2 |
| New.Derivatives.Vacuum | 1 |
| New.UpperBound.Size | 1 |

## grh-compact

根：主 = `star_inequality`、上界 = `Data.short_forms`、下界 = `Data.integral_forms_long`

| 段 | 宣言 | モジュール | 主の閉包 | 上界の閉包 | 下界の閉包 | 主からの段数 |
|---|---:|---:|---:|---:|---:|---:|
| 定義 | Data.remainder | New.Endgame.ShortAndEnough | ○ | ○ |  | 1 |
| 定義 | Data.mainAsk | New.Endgame.ShortAndEnough | ○ | ○ |  | 2 |
| 定義 | Data.heightPerRow | New.Columns.SizeEstimates | ○ | ○ |  | 3 |
| アルキ | Data.heightPerRow_le | New.Endgame.ShortAndEnough | ○ | ○ |  | 3 |
| アルキ | Data.weylNormSq_restrictToY_le | New.Seesaw.LiftCharacters | ○ | ○ |  | 4 |
| アルキ | Data.weylNormSq_Bmu_le | New.Columns.LocalStatement | ○ | ○ |  | 3 |
| p進 | Data.gain | New.Curve.LiveSum | ○ | ○ |  | 3 |
| p進 | Data.IsCollision | New.Curve.LiveSum | ○ | ○ |  | 5 |
| p進 | Data.IsServed | New.Curve.LiveSum | ○ | ○ |  | 4 |
| p進 | Data.mul_collisionSum_le_loss | New.Columns.JetExponentBound | ○ | ○ |  | 4 |
| p進 | Data.IsFullMark.collisionSum_evenPlaces_eq_zero | New.Columns.JetExponentBound | ○ | ○ |  | 5 |
| p進 | Data.IsGoodDatum.gaugeLe_collisionSum | New.Columns.LocalStatement | ○ | ○ |  | 4 |
| p進 | Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked | New.Columns.LocalStatement | ○ | ○ |  | 4 |
| p進 | Data.IsMarked.hasType_prod_markOperator_pow | New.Columns.LocalStatement | ○ | ○ |  | 4 |
| p進 | Data.exists_indexDvd_Bmu_divisible | New.Columns.LocalStatement | ○ | ○ |  | 3 |
| 打消 | Data.short_forms | New.Endgame.ShortAndEnough | ○ | ○ |  | 2 |
| 言い換え | Data.remainder_eq | New.Endgame.ShortAndEnough |  |  |  |  |
例外的な素数の枝（`Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked`, `Data.IsMarked.hasType_prod_markOperator_pow`）を除くと、上界の閉包の New の宣言 1634 のうち 107 が消える（その枝だけが使う）。消えるものの多いフォルダ：
| フォルダ | 数 |
|---|---:|
| New.TwistedHecke.TwistingData | 43 |
| New.TwistedHecke.RootLemma | 12 |
| New.TwistedHecke.FrobeniusFactors | 10 |
| New.TwistedHecke.Counting | 10 |
| New.TwistedHecke.InterlacingCone | 8 |
| New.TwistedHecke.ElementaryDivisors | 6 |
| New.TwistedHecke.ClassMeans | 5 |
| New.Columns.JetExponentBound | 3 |

