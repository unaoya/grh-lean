## grh-compact：一変数 `CMLattice.exists_formal_parameter` から多変数 `Parameters.thetaProducts_normal_form` へ

この段の New の宣言 76（一変数の正規形は除く）。モジュールごと：

| モジュール | 宣言 | 行数 |
|---|---:|---:|
| `Data.Different` | 61 | 177 |
| `Curve.ThetaProducts` | 5 | 120 |
| `Data.WeilDataOfE` | 8 | 65 |
| `Curve.FormalParameter` | 1 | 7 |
| `Curve.PeriodDefs` | 1 | 3 |

この段の閉包の Lib の宣言 956、そのうち一変数の正規形の閉包に無いもの **738**。フォルダごと：`Lib.ClassField.Places`（198）、`Lib.Adelic.Adeles`（184）、`Lib.ClassField.GaloisCohomology`（76）、`Lib.ClassField.HeckeL`（55）、`Lib.General.Groups`（35）、`Lib.ClassField.Global`（35）、`Lib.Adelic.QuotientMeasure`（18）、`Lib.General.NumberTheory`（18）、`Lib.General.Measure`（18）、`Lib.ClassField.LocalDuality`（14）

この段の New の宣言が直接使う、新しい Lib の定理（届く新しい宣言の多い順）：

| Lib の定理 | モジュール | 届く新しい宣言 | 使う New の宣言 |
|---|---:|---:|---:|
| `nonempty_splittingChar` | Lib.ClassField.HeckeCharacter.SplittingCharExists | 706 | `Parameters.instWeilDataE` |
| `exists_eq_principalIdele_mul_norm` | Lib.ClassField.Global.CMNorms | 676 | `Parameters.instWeilDataE` |
| `star_algebraMap_finAdele` | Lib.Adelic.Adeles.AdeleTopology | 60 | `Parameters.instWeilDataE` |
| `instIsCyclotomicExtensionSingletonNatSetRatSubtypeΩMemIntermediateFieldCycloField` | Lib.ClassField.Places.CyclotomicCharacter | 27 | `Parameters.exists_zeta_pow_eq`、`Parameters.instIsAbelianGaloisRatE`、`Parameters.irreducible_cyclotomic` |
| `instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf` | Lib.ClassField.Places.ProfiniteGalois | 23 | `Parameters.exists_zeta_pow_eq`、`Parameters.irreducible_cyclotomic` |
| `valuation_star` | Lib.Adelic.Adeles.CoprimeValuation | 16 | `Parameters.v_alpha_mul_relDifferentGen` |
| `v_conjLoc` | Lib.Adelic.Adeles.CoprimeValuation | 15 | `Parameters.v_alpha_mul_relDifferentGen` |
| `rescale_subst_linearSeries` | Lib.General.Algebra.DepthBounds | 9 | `Parameters.thetaProducts_normal_form` |
| `algebraMap_mem_Ô` | Lib.Adelic.Adeles.AdeleTopology | 9 | `Parameters.exists_frame_rows_frob` |
| `isOpen_ker_cycCharMod` | Lib.ClassField.Places.CyclotomicCharacter | 8 | `Parameters.exists_zeta_pow_eq`、`Parameters.irreducible_cyclotomic` |
| `mem_Ô` | Lib.Adelic.Adeles.CoprimeValuation | 8 | `Parameters.N₁_mul_α_mem` |
| `instIsAlgClosureΩOfCharZero` | Lib.ClassField.Places.ProfiniteGalois | 6 | `Parameters.exists_zeta_pow_eq`、`Parameters.irreducible_cyclotomic` |
| `v_algebraMap_eq_intValuation` | Lib.Adelic.Adeles.CoprimeValuation | 5 | `Parameters.instWeilDataE` |
| `idem_mul_self` | Lib.Adelic.Adeles.AdeleIdempotent | 5 | `Parameters.α` |
| `QuadField.different_eq_span_and_adjoin_c₀` | Lib.General.NumberTheory.QuadField | 4 | `Parameters.different_eq_span_relDifferentGen_mul`、`Parameters.frob_ext`、`Parameters.relDifferent_spec` |

大きいもの（届く新しい宣言が 100 以上）に根から届く道：

- `Parameters.thetaProducts_normal_form` → `Parameters.instWeilDataE` → `nonempty_splittingChar`
- `Parameters.thetaProducts_normal_form` → `Parameters.instWeilDataE` → `exists_eq_principalIdele_mul_norm`

