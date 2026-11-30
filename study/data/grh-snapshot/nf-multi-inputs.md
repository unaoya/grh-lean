## grh-snapshot：一変数 `New.CMLattice.exists_exponent_tsum` から多変数 `New.Parameters.exists_hasNormalForm` へ

この段の New の宣言 105（一変数の正規形は除く）。モジュールごと：

| モジュール | 宣言 | 行数 |
|---|---:|---:|
| `Derivatives.FormalGroup.ThetaProducts` | 17 | 359 |
| `Reduction.Data.FieldsAndPlaces` | 43 | 212 |
| `Foundation.Fields.PrimeDecomposition` | 22 | 171 |
| `Derivatives.FormalGroup.Resolution` | 9 | 81 |
| `Derivatives.Divisibility.NormalForm` | 9 | 79 |
| `Derivatives.FormalGroup.Exponent` | 4 | 25 |
| `Derivatives.Vacuum.TightFrames` | 1 | 4 |

この段の閉包の Lib の宣言 786、そのうち一変数の正規形の閉包に無いもの **93**。フォルダごと：`Lib.ClassField.Places`（48）、`Lib.General.Algebra`（17）、`Lib.General.NumberTheory`（12）、`Lib.CM.FormalGroup`（5）、`Lib.GLn.SchurModule`（4）、`Lib.CM.Integrality`（3）、`Lib.ClassField.GaloisCohomology`（2）、`Lib.General.Topology`（1）、`Lib.Adelic.Adeles`（1）

この段の New の宣言が直接使う、新しい Lib の定理（届く新しい宣言の多い順）：

| Lib の定理 | モジュール | 届く新しい宣言 | 使う New の宣言 |
|---|---:|---:|---:|
| `instIsCyclotomicExtensionSingletonNatSetRatSubtypeΩMemIntermediateFieldCycloField` | Lib.ClassField.Places.DecompositionCyclotomic | 26 | `Parameters.instIsAbelianGaloisRatE`、`Parameters.irreducible_cyclotomic`、`Parameters.toCycloField` |
| `instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf` | Lib.ClassField.Places.ProfiniteGalois | 26 | `Parameters.irreducible_cyclotomic` |
| `jet_subst_linearSeries` | Lib.General.Algebra.IntegralPowerSeries | 10 | `coeff_subst_linearSeries` |
| `isOpen_ker_cyclotomicCharMod` | Lib.ClassField.Places.DecompositionCyclotomic | 8 | `Parameters.irreducible_cyclotomic` |
| `isEquiv_placeOfEmb` | Lib.ClassField.Places.ValuationSubrings | 7 | `IsIntegralAbove.norm_le_one` |
| `instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 6 | `Parameters.irreducible_cyclotomic` |
| `CMLattice.hasSubst_translatedY_subst` | Lib.CM.Integrality.LogTheta | 4 | `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` |
| `instIsGaloisGroupRingOfIntegers_lib` | Lib.ClassField.Places.ValuationSubrings | 4 | `Parameters.forall_map_galOfPlaceInt_eq_pow_iff` |
| `CMType.toIsCMField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 4 | `Parameters.norm_conj_pow_sub_partner_le`、`Parameters.norm_pow_sub_conj_partner_le`、`Parameters.star_sqrtNegDInE` |
| `map_star_CM` | Lib.Adelic.Adeles.Basic | 4 | `Parameters.star_sqrtNegDInE` |
| `instIsAlgClosedΩ` | Lib.ClassField.Places.GaloisDefs | 3 | `Parameters.irreducible_cyclotomic` |
| `CMType.toNumberField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 3 | `IsIntegralAbove`、`IsIntegralAbove.exists_mul_eq`、`IsIntegralAbove.norm_le_one` |
| `instCharZeroΩ` | Lib.ClassField.Places.GaloisDefs | 3 | `Parameters.instIsAbelianGaloisRatE`、`Parameters.irreducible_cyclotomic`、`Parameters.toCycloField` |
| `jet_monomial` | Lib.GLn.SchurModule.Basic | 3 | `coeff_subst_linearSeries` |
| `norm_coeff_expSubst_le_one` | Lib.General.Algebra.SeriesBounds | 3 | `norm_coeff_expSubst_smul_le_one` |

