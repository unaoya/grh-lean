## grh-compact：一変数から多変数へ（compact）

根 `Parameters.thetaProducts_normal_form`（New.Curve.ThetaProducts:79）。閉包：New の宣言 77（定理 49、行数の合計 496）、Lib の宣言 956、New のモジュール：`Curve.FormalParameter`、`Curve.PeriodDefs`、`Curve.ThetaProducts`、`Data.Different`、`Data.WeilDataOfE`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`CMLattice.exists_formal_parameter`。）

```mermaid
flowchart TD
  subgraph s0["FormalParameter：準備"]
    d0(["箱：exists_formal_parameter"])
    d1["IsIntegralOnNullCone"]
  end
  subgraph s1["PeriodDefs：準備"]
    d7["cmCurve"]
  end
  subgraph s2["ThetaProducts：準備"]
    d10["exists_frame_rows_frob"]
    d24["thetaProducts"]
    d25[["thetaProducts_normal_form"]]
  end
  subgraph s3["Different：準備"]
    d2["Parameters"]
    d3["E"]
    d4["K"]
    d5["N₀"]
    d6["N₁"]
    d8["c₀InE"]
    d9["d"]
    d11["galOfPlace"]
    d13["instAlgebraSubtypeComplexMemIntermediateFieldRatKE"]
    d14["instCMTypeE"]
    d15["instCommGroupΦ"]
    d16["instFieldE"]
    d18["placeClass"]
    d19["placeMulEquiv"]
    d20["placeOfInt"]
    d21["relDifferentGen"]
    d22["relDifferent_spec"]
    d23["sqrtNegDInE"]
    d26["toCycloField"]
    d27["zetaInt"]
    d28["Φ"]
    d30["ζ"]
    d31["towerDeg"]
  end
  subgraph s4["WeilDataOfE：準備"]
    d12["galOfPlaceInt"]
    d17["instWeilDataE"]
    d29["α"]
  end
  d3 --> d4
  d3 --> d6
  d4 --> d9
  d5 --> d2
  d6 --> d5
  d6 --> d31
  d7 --> d9
  d8 --> d13
  d9 --> d2
  d10 --> d12
  d10 --> d17
  d10 --> d18
  d10 --> d20
  d11 --> d15
  d12 --> d11
  d13 --> d16
  d14 --> d11
  d15 --> d13
  d15 --> d26
  d15 --> d28
  d16 --> d3
  d17 --> d14
  d17 --> d19
  d17 --> d29
  d18 --> d19
  d19 --> d11
  d20 --> d19
  d21 --> d27
  d22 --> d23
  d22 --> d26
  d23 --> d13
  d24 --> d7
  d24 --> d17
  d25 --> d0
  d25 --> d1
  d25 --> d10
  d25 --> d24
  d26 --> d16
  d27 --> d30
  d28 --> d16
  d29 --> d8
  d29 --> d21
  d29 --> d22
  d30 --> d13
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。15 行未満の定理（45 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `IsIntegralOnNullCone` | Curve.FormalParameter:99 | def | 7 | Θ(ϖZ) is integral in degrees ≤ B whenever Z are series over 𝔬 without constant term whose couplings ∑ Z_{σ,c}^{p^j} Z_{pr_j σ,c}, j ∈ S, vanish modulo p and θ. |
| `exists_formal_parameter` | Curve.FormalParameter:125 | thm | 124 | Let p ≥ 13 if (p/d) ≠ 1. |
| `cmCurve` | Curve.PeriodDefs:32 | def | 3 | A chosen CM datum whose lattice is a complex multiple Ω₀𝓞_K of 𝓞_K: the curve 𝓔 = ℂ/Ω₀𝓞_K. |
| `thetaProducts` | Curve.ThetaProducts:45 | def | 7 | The set of series ∏ι(U_{y_{j,k}}θ)(ι(b w_j†)z_k) over ℂ_p, over j and k ∈ c, with (w_j) a tight frame of length M, ｜ιb｜ = r, nδy_{j,k} ∈ Λ, p prime to Mn; U_y = `CMLattice.twistedTranslate` 1 y, and θ, Λ are those of `Parameters.cmCurve`. |
| `exists_frame_rows_frob` | Curve.ThetaProducts:53 | thm | 25 | Let (p/d) ≠ 1, (w_i) a tight frame of length M, β ∈ 𝔬. |
| `thetaProducts_normal_form` | Curve.ThetaProducts:79 | thm | 65 | For (p/d) ≠ 1, some ϖ, π with ｜ϖ｜ = p^{−ρ_p} (ρ_p = `nonsplitWeight`), ｜π｜ = p^{((p/d)−1)/2} serve all r ≤ 1 and Θ in `Parameters.thetaProducts` (δ = 1): `IsIntegralOnNullCone` holds for each B, with couplings j ≤ log_p B, j odd or p = d. |
| `Parameters` | Data.Different:21 | inductive | 8 | The fixed parameters: a positive multiple N₀ of 18480 and a prime d ≡ N₀/2 − 1 mod N₀ (stated as: N₀ divides 2(d + 1), not d + 1). |
| `N₀` | Data.Different:24 | def | 1 |  |
| `d` | Data.Different:24 | def | 1 |  |
| `towerDeg` | Data.Different:39 | def | 3 | The natural number 3^c 2^s with c = ⌊log₃ s⌋ + 5, so that 81s < 3^c ≤ 243s for s ≥ 1; c = 5 for s = 0. |
| `N₁` | Data.Different:43 | def | 2 | The natural number N₁ = 3^c 2^s N₀, where 3^c 2^s = `towerDeg` s. |
| `K` | Data.Different:63 | def | 2 | The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. |
| `E` | Data.Different:77 | def | 3 | The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order N₁ = 3^c 2^s N₀. |
| `instAlgebraSubtypeComplexMemIntermediateFieldRatKE` | Data.Different:79 | def | 1 |  |
| `instFieldE` | Data.Different:79 | def | 1 |  |
| `Φ` | Data.Different:81 | def | 3 | The infinite places of the field E = K(ζ) of exponent s; they carry the group structure of Gal(E/K) (`Parameters.galOfPlace`). |
| `toCycloField` | Data.Different:102 | def | 7 | A chosen ℚ-algebra embedding of E = K(ζ), ζ of order N₁, into the cyclotomic field ℚ(ζ_{N₁d}). |
| `instCommGroupΦ` | Data.Different:119 | def | 5 | `Gal(E/K)` acts simply transitively on the infinite places. |
| `galOfPlace` | Data.Different:125 | def | 3 | The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K): the place named by a goes to the automorphism ζ ↦ ζ^a. |
| `placeMulEquiv` | Data.Different:129 | def | 3 | The group isomorphism from the group Φ of infinite places of E to (ℤ/N₁)^×: the identification Φ = Gal(E/K) (`Parameters.galOfPlace`) followed by the cyclotomic character. |
| `placeOfInt` | Data.Different:133 | def | 3 | The infinite place of E named by the class of the integer ν modulo N₁ if ν is prime to N₁, and the identity place otherwise. |
| `placeClass` | Data.Different:137 | def | 3 | For a divisor m of N₁, the homomorphism from the group of infinite places of E, identified with (ℤ/N₁)^×, to (ℤ/m)^× given by reduction modulo m. |
| `ζ` | Data.Different:141 | def | 2 | A chosen primitive N₁-th root of unity ζ in E. |
| `instCMTypeE` | Data.Different:144 | def | 3 | The embeddings over `K`. |
| `zetaInt` | Data.Different:258 | def | 3 | The chosen primitive N₁-th root of unity of E, regarded as an element of the ring of integers of E. |
| `c₀InE` | Data.Different:267 | def | 2 | The image of c₀ = (1+√−d)/2 under the inclusion of the ring of integers of K into that of E. |
| `sqrtNegDInE` | Data.Different:270 | def | 2 | The element 2c₀ − 1 = √−d of the ring of integers of E. |
| `relDifferent_spec` | Data.Different:297 | thm | 17 | Let z ∈ 𝓞_E be a primitive N₁-th root of unity and y the derivative of the N₁-th cyclotomic polynomial at z. |
| `relDifferentGen` | Data.Different:315 | def | 3 | The integer P'(ζ) of E, P the N₁-th cyclotomic polynomial and ζ the chosen root; it generates the different of E/K. |
| `galOfPlaceInt` | Data.WeilDataOfE:22 | def | 3 | The ring endomorphism of 𝓞_E given by the element σ_v of Gal(E/K) attached to the infinite place v. |
| `α` | Data.WeilDataOfE:198 | def | 5 | The finite idele α with component 1/P'(ζ) at the places dividing c₀ = (1 + √−d)/2 and 1 elsewhere, P'(ζ) = `Parameters.relDifferentGen`. |
| `instWeilDataE` | Data.WeilDataOfE:222 | def | 22 | `-1/√(-d)`, `P.α s` and a splitting character `υ` are Weil data for `E`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 151。フォルダごと：`Lib.General.NumberTheory`（30）、`Lib.CM.LocalHeight`（27）、`Lib.Adelic.Adeles`（27）、`Lib.CM.Sigma`（22）、`Lib.ClassField.Places`（13）、`Lib.General.Algebra`（13）、`Lib.CM.KroneckerLimit`（6）、`Lib.General.Analysis`（4）、`Lib.Weil.Construction`（2）、`Lib.ClassField.HeckeCharacter`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `norm_p_eq_inv` | Lib.General.Algebra.AdicRingHomExt:98 | 3 |
| `QuadField.different_eq_span_and_adjoin_c₀` | Lib.General.NumberTheory.QuadField:132 | 3 |
| `map_star_CM` | Lib.Adelic.Adeles.CoprimeValuation:214 | 2 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.QuadField:108 | 2 |
| `mem_star_place` | Lib.Adelic.Adeles.CoprimeValuation:226 | 2 |
| `chiK_cases` | Lib.General.NumberTheory.QuadFieldSplitting:69 | 2 |
| `QuadField.sqrtNegDInt_sq` | Lib.General.NumberTheory.QuadField:130 | 2 |
| `map_star_complex` | Lib.Adelic.Adeles.CoprimeValuation:211 | 2 |
| `totient_mul_totient_le_finrank` | Lib.General.NumberTheory.QuadField:45 | 2 |
| `eq_sum_pow_of_sub_pow_eq` | Lib.CM.LocalHeight.IsogenyIntegrality:131 | 2 |
| `expSubst_sum` | Lib.CM.LocalHeight.IntegralParameter:42 | 2 |
| `subst_rescale_eq_subst_smul` | Lib.CM.LocalHeight.IntegralParameter:61 | 2 |
| `nonempty_splittingChar` | Lib.ClassField.HeckeCharacter.SplittingCharExists:14 | 1 |
| `ne_zero_of_differentIdeal_eq_span` | Lib.General.Analysis.ZpowSum:27 | 1 |
| `v_algebraMap_eq_intValuation` | Lib.Adelic.Adeles.CoprimeValuation:125 | 1 |

