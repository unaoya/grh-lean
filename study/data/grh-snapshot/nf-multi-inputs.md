## grh-snapshot：一変数 `New.CMLattice.exponentAtRoot_spec` から多変数 `New.Parameters.hasNormalForm_atRoot` へ

この段の New の宣言 181（一変数の正規形は除く）。モジュールごと：

| モジュール | 宣言 | 行数 |
|---|---:|---:|
| `ThetaFunction.CurveTheta.Exponent` | 44 | 513 |
| `ThetaFunction.ThetaProducts.NormalForm` | 14 | 314 |
| `ThetaFunction.CurveTheta.FrobeniusCongruence` | 10 | 155 |
| `Setting.Parameters.FieldTower` | 28 | 128 |
| `NumberTheory.Field.QuadraticPrimeValuations` | 15 | 122 |
| `NumberTheory.Field.CyclotomicDifferent` | 15 | 105 |
| `ThetaFunction.ThetaProducts.Resolution` | 11 | 98 |
| `ThetaFunction.General.CouplingNormalForm` | 11 | 96 |
| `Setting.Parameters.FieldsAndPlaces` | 15 | 84 |
| `NumberTheory.Field.PrimeDecomposition` | 7 | 66 |
| `ThetaFunction.General.LinearSubstitution` | 5 | 41 |
| `NumberTheory.Field.PrimeScaleNorm` | 2 | 30 |
| `ThetaFunction.General.DaggerForms` | 2 | 8 |
| `NumberTheory.Field.PrimePartners` | 1 | 7 |
| `ThetaFunction.CMConstants.CMCurve` | 1 | 5 |

この段の閉包の Lib の宣言 870、そのうち一変数の正規形の閉包に無いもの **129**。フォルダごと：`Lib.ClassField.Places`（34）、`Lib.Adelic.FiniteAdeles`（31）、`Lib.General.Algebra`（21）、`Lib.General.NumberTheory`（18）、`Lib.ClassField.GaloisActions`（16）、`Lib.CM.FormalGroup`（5）、`Lib.CM.Integrality`（3）、`Lib.General.Topology`（1）

この段の New の宣言が直接使う、新しい Lib の定理（届く新しい宣言の多い順）：

| Lib の定理 | モジュール | 届く新しい宣言 | 使う New の宣言 |
|---|---:|---:|---:|
| `minimumCommonDenominator_spec` | Lib.Adelic.FiniteAdeles.Basic | 33 | `finiteAdeleCoprimeDenominator_spec` |
| `instIsCyclotomicExtensionSingletonNatSetRatSubtypeΩMemIntermediateFieldCycloField` | Lib.ClassField.Places.DecompositionCyclotomic | 26 | `Parameters.instIsAbelianGaloisRatE`、`Parameters.irreducible_cyclotomic`、`Parameters.toCycloField` |
| `instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf` | Lib.ClassField.Places.ProfiniteGalois | 26 | `Parameters.irreducible_cyclotomic` |
| `jet_subst_linearSeries` | Lib.General.Algebra.IntegralPowerSeries | 10 | `coeff_subst_linearSeries` |
| `isOpen_ker_cyclotomicCharMod` | Lib.ClassField.Places.DecompositionCyclotomic | 8 | `Parameters.irreducible_cyclotomic` |
| `isEquiv_placeOfEmb` | Lib.ClassField.Places.ValuationSubrings | 7 | `IsIntegralAbove.norm_le_one` |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic | 7 | `IsIntegralAbove.coprimeDenominator_spec` |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic | 6 | `div_pow_padicValNat_coprime_and_mul_mem_Ô` |
| `instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 6 | `Parameters.irreducible_cyclotomic` |
| `instIsGaloisGroupRingOfIntegers_lib` | Lib.ClassField.Places.ValuationSubrings | 4 | `Parameters.forall_map_galOfPlaceInt_eq_pow_iff` |
| `CMLattice.hasSubst_translatedY_subst` | Lib.CM.Integrality.LogTheta | 4 | `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` |
| `map_star_CM` | Lib.Adelic.FiniteAdeles.Basic | 4 | `Parameters.star_sqrtNegDInE` |
| `v_algebraMap_eq_one` | Lib.Adelic.FiniteAdeles.Basic | 4 | `div_pow_padicValNat_coprime_and_mul_mem_Ô` |
| `CMType.toIsCMField` | Lib.General.NumberTheory.NumberFieldEmbeddings | 4 | `Parameters.IsIdOrConjWithSign`、`Parameters.norm_conj_pow_sub_partner_le`、`Parameters.norm_pow_sub_conj_partner_le` |
| `jet_monomial` | Lib.General.Algebra.FockPolynomialOperations | 3 | `coeff_subst_linearSeries` |

