## grh-compact：② 大きさ＝L 値の部品

根 `Pair.log_norm_map_norm_sq_trivialLift`（Exchange.AlgebraicPartConjugates:49、33 行）。For σ in Aut(ℂ/K) and fixed n, one c serves all pairs (ν, z) with ｜n｜ = 2z ≥ 4: untwisted, log｜σ(‖Ξ‖²)｜ = c + r + ∑_τ (log λ_τ! − λ_τ log(Ω/g)), λ_τ = c_τ − z, with r ≥ −4f, and r ≤ 4f if all λ_τ = 0.

閉包：New の宣言 333（行数 1385）、Lib の宣言 3094。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.inner_trivialLift_self_eq_L` | Exchange.CharacterLiftNorm:186 | 67 | 68 | 345 | 2644 | 23 | 716 | `Lib.GLn.SchurModule`（68）、`Lib.DiscreteSeries.Haar`（58）、`Lib.Adelic.Reduction`（52）、`Lib.General.LinearAlgebra`（52） | For even rank n ≥ 4, ⟨Ξ, Ξ⟩ = C·`hookNumber`·d·L^S(n/2, μ⁻¹)·(∏_{w ∈ Q} Nw)^{n−1}, where d is the dimension of the weight, S the set of the places of M and Q, and C ≠ 0 depends on X only through the places of M. |
| `LValueData.map_trivialLift` | Exchange.AlgebraicPartConjugates:8 | 40 | 148 | 779 | 2368 | 11 | 37 | `Lib.ClassField.HeckeCharacter`（10）、`Lib.CM.Reciprocity`（4）、`Lib.Adelic.QuotientMeasure`（4）、`Lib.Weil.DualPair`（4） | Galois action on Ξ. |
| `twist_one_spec` | Exchange.LValueRatio:42 | 2 | 187 | 675 | 1655 | 92 | 0 |  |  |
| `norm_map_star_piG_sq` | Columns.SizeEstimates:50 | 2 | 98 | 511 | 1649 | 3 | 0 |  |  |
| `kappa₀_ne_zero` | Curve.IntegralVacuum:62 | 2 | 90 | 468 | 1649 | 0 | 0 |  | The scaling factor κ₀ of the vacuum, attached to the parameters P and s, is nonzero. |
| `LValueData.hookNumber_eq_prod_factorial` | Exchange.AlgebraicPartDefs:216 | 7 | 15 | 53 | 107 | 1 | 1 | `Lib.General.Algebra`（1） | The hook constant of the weight κ of the auxiliary pair data of X, in rank ｜n｜ at every place, equals the product over infinite places τ of (dg τ)!. |
| `LValueData.hasWeight` | Exchange.AlgebraicPartDefs:94 | 1 | 5 | 13 | 83 | 0 | 0 |  |  |
| `LValueData.unramified` | Exchange.AlgebraicPartDefs:96 | 1 | 4 | 17 | 83 | 0 | 0 |  |  |
| `LValueData.one_lt_card` | Exchange.AlgebraicPartDefs:95 | 1 | 2 | 10 | 83 | 0 | 0 |  |  |
| `placePerm_spec` | Data.Different:226 | 6 | 26 | 64 | 51 | 0 | 0 |  | Let σ be a ring automorphism of ℂ fixing K pointwise. |
| `bigOmega_pos` | Curve.ConjugateGenerator:13 | 3 | 13 | 31 | 10 | 0 | 0 |  | The real number Ω = `Parameters.bigOmega` attached to the parameters P and the exponent s is positive. |

主張の材料（直接使う定義・構造体）：`AuxPair`、`AuxPair.FormV`、`AuxPair.auxLevelChar`、`AuxPair.b`、`AuxPair.colsMinus`、`AuxPair.colsPlus`、`AuxPair.detExp`、`AuxPair.incl`、`AuxPair.signs`、`AuxPair.toLevelPlaces`、`AuxPair.κ`、`Data`、`E`、`E`、`K`、`LValueData`、`LValueData.auxPair`、`LValueData.jetDeg`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`LValueData.μ`、`LValueData.ψ`、`MFoldTwist`、`MFoldTwist.toTwist`、`Pair`、`Pair.HasLiftRank`、`Pair.IsFlat`、`Pair.c`、`Pair.lValueData`、`Pair.trivialLift`、`Pair.z`、`Pair.ψ`、`Parameters`、`TameChar.Q`、`TameChar.one`、`TameChar.toAutChar`、`TameChar.ψ`、`Twist`、`Twist.toTameChar`、`auxLevel`、`bigOmega`、`d`、`f`、`gProd`、`jetScale`、`jetSize`、`levelPlaces`、`piG`、`placePerm`、`s`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`LevelPlaces.map_inner_self_eq`（Adelic.CuspForms.LevelForms、閉包 518）、`Space.isFiniteMeasure_quotMeasure`（Adelic.Reduction.Defs、閉包 427）、`map_finMultiplier_mul_conj`（CM.Reciprocity.SemilinearWeilLaw、閉包 200）、`instIsHaarMeasureGVolume`（Adelic.Reduction.Defs、閉包 170）、`Space.discreteTopology_Gamma`（Adelic.Adeles.RationalPoints、閉包 165）、`AutChar.HasWeight.exists_conj`（ClassField.HeckeCharacter.CharacterConjugates、閉包 145）、`finMultiplier_ne_zero`（Weil.Construction.FiniteMultiplier、閉包 125）、`AutChar.HasWeight.isHeckeOfType`（ClassField.HeckeL.AutCharLFunction、閉包 100）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 326 |
| `Lib.Adelic.Adeles` | 278 |
| `Lib.Weil.MixedModel` | 208 |
| `Lib.ClassField.Places` | 200 |
| `Lib.General.LinearAlgebra` | 180 |
| `Lib.Adelic.Unitary` | 133 |
| `Lib.General.Groups` | 129 |
| `Lib.GLn.SchurModule` | 126 |
| `Lib.CM.Sigma` | 118 |
| `Lib.Weil.DualPair` | 95 |
| `Lib.Shimura.Uniformisation` | 79 |
| `Lib.ClassField.GaloisCohomology` | 76 |
| `Lib.Adelic.Reduction` | 75 |
| `Lib.Adelic.CuspForms` | 73 |
| `Lib.General.NumberTheory` | 71 |

