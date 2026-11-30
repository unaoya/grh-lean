## grh-snapshot：一変数から多変数へ（定理 5）

根 `New.Parameters.exists_hasNormalForm`（New.Derivatives.FormalGroup.ThetaProducts:439）。閉包：New の宣言 106（定理 73、行数の合計 986）、Lib の宣言 786、New のモジュール：`Derivatives.Divisibility.NormalForm`、`Derivatives.FormalGroup.Exponent`、`Derivatives.FormalGroup.Resolution`、`Derivatives.FormalGroup.ThetaProducts`、`Derivatives.Vacuum.TightFrames`、`Foundation.Fields.PrimeDecomposition`、`Reduction.Data.FieldsAndPlaces`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.CMLattice.exists_exponent_tsum`。）

```mermaid
flowchart TD
  subgraph s0["NormalForm：準備"]
    d4["HasNormalForm"]
    d5["HasNormalForm.of_dvd_sub"]
    d47["coupling"]
    d48["couplingSum"]
  end
  subgraph s1["Exponent：Step 3: solving the functional equation"]
    d52["reducePiPrime"]
  end
  subgraph s2["Exponent：Step 4: the unit"]
    d0(["箱：exists_exponent_tsum"])
  end
  subgraph s3["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d3["thetaProd"]
    d6["IsIntegralAbove"]
    d7["IsIntegralAbove.exists_mul_eq"]
    d8["IsResolution"]
    d9["IsResolution.sum_smul_linearSeries"]
    d49["dagger"]
    d50["daggerForms"]
  end
  subgraph s4["ThetaProducts：Substitution of a linear form"]
    d46["coeff_subst_linearSeries"]
  end
  subgraph s5["ThetaProducts：Partners of places and couplings"]
    d20["dvd_pow_sub_sum_partner"]
    d31["norm_conj_pow_sub_partner_le"]
    d32["norm_pow_sub_conj_partner_le"]
    d33["norm_pow_succ_div_mul_piPrimeInt"]
    d34["partner"]
    d35["piPrimeInt_dvd_sum_linearSeries_sub_coupling"]
  end
  subgraph s6["ThetaProducts：The normal form of products of theta functions"]
    d1["rescale_mem_range_of_mem_multiSeriesRing"]
    d2["rescale_thetaProd_eq_mul_expSubst"]
    d21[["exists_hasNormalForm"]]
    d51["dvd_sum_subst_sub_couplingSum"]
  end
  subgraph s7["TightFrames：The CM curve and the constants fixing the scale"]
    d16["cmCurve"]
  end
  subgraph s8["PrimeDecomposition：The different of E and an imaginary generator"]
    d14["betaKInE"]
    d18["differentIdeal_eq_span_and_adjoin_eq_top"]
    d30["map_differentIdeal_adjoin_eq_span"]
    d40["span_derivative_cyclotomic_dvd_differentIdeal"]
    d41["sqrtNegDInE"]
    d43["zetaInt"]
  end
  subgraph s9["PrimeDecomposition：Decomposition of rational primes in E"]
    d12["IsIdOrConjWithSign"]
    d22["forall_map_galOfPlaceInt_eq_pow_iff"]
    d24["galOfPlaceInt"]
  end
  subgraph s10["FieldsAndPlaces：The parameters q₀, d, the field E and its group Φ of infinite places"]
    d10["Parameters"]
    d11["E"]
    d13["K"]
    d15["chiK_eq_one_of_dvd"]
    d17["d"]
    d19["dvd_d_add_one_div_four_of_dvd_q₁"]
    d23["galOfPlace"]
    d25["instAlgebraSubtypeComplexMemIntermediateFieldRatKE"]
    d26["instCMTypeE"]
    d27["instCommGroupΦ"]
    d28["instFieldE"]
    d29["irreducible_cyclotomic"]
    d36["placeMulEquiv"]
    d37["placeOfInt"]
    d38["q₀"]
    d39["q₁"]
    d42["toCycloField"]
    d44["Φ"]
    d45["ζ"]
    d53["towerDeg"]
  end
  d1 --> d46
  d2 --> d3
  d2 --> d46
  d4 --> d48
  d5 --> d4
  d7 --> d6
  d8 --> d49
  d9 --> d8
  d9 --> d50
  d11 --> d13
  d11 --> d39
  d12 --> d28
  d13 --> d17
  d14 --> d25
  d15 --> d19
  d16 --> d17
  d16 --> d38
  d17 --> d10
  d18 --> d40
  d19 --> d17
  d19 --> d39
  d20 --> d31
  d20 --> d49
  d21 --> d0
  d21 --> d1
  d21 --> d2
  d21 --> d5
  d21 --> d16
  d21 --> d33
  d21 --> d35
  d21 --> d51
  d22 --> d12
  d22 --> d14
  d22 --> d18
  d22 --> d24
  d22 --> d26
  d22 --> d37
  d22 --> d43
  d23 --> d27
  d24 --> d23
  d25 --> d28
  d26 --> d23
  d27 --> d25
  d27 --> d42
  d27 --> d44
  d28 --> d11
  d29 --> d13
  d29 --> d15
  d30 --> d42
  d31 --> d7
  d31 --> d32
  d32 --> d22
  d32 --> d34
  d32 --> d52
  d33 --> d17
  d33 --> d38
  d34 --> d37
  d35 --> d9
  d35 --> d20
  d35 --> d47
  d36 --> d23
  d36 --> d29
  d37 --> d36
  d38 --> d10
  d39 --> d38
  d39 --> d53
  d40 --> d15
  d40 --> d30
  d40 --> d41
  d41 --> d25
  d42 --> d28
  d43 --> d45
  d44 --> d28
  d45 --> d25
  d48 --> d47
  d50 --> d49
  d51 --> d48
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。15 行未満の定理（合わせて 52 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `coupling` | Derivatives.Divisibility.NormalForm:39 | def | 4 | The coupling `Γ_e = ∑ z_(τ,i) ^ p ^ e * z_(τ',i)`, summed over all `(τ, i) : Φ × c`, where `τ' = pr e τ` is the partner of `τ`. |
| `couplingSum` | Derivatives.Divisibility.NormalForm:44 | def | 5 | The series `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and `Γ_e` is the coupling for the partner rule `pr`. |
| `HasNormalForm` | Derivatives.Divisibility.NormalForm:50 | def | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.of_dvd_sub` | Derivatives.Divisibility.NormalForm:143 | thm | 25 | To prove that `F` has the normal form `F(ϖ z) = W exp (c_ϖ Ξ₀)`, where `W` is integral, `c_ϖ = ϖ ^ (p + 1) / p` and `Ξ₀ = couplingSum S pr l`, it is enough to know the exponent modulo a `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`: it suffices t |
| `reducePiPrime` | Derivatives.FormalGroup.Exponent:580 | def | 4 | The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. |
| `exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:779 | thm | 55 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of integers of `ℚ(√-d)`, and `p` a prime that does not split there. |
| `dagger` | Derivatives.FormalGroup.Resolution:54 | def | 4 | The coefficient at the coordinate `x = (w, c)` of the linear form `y† z = ∑ conj (Φ w (y c)) z (w, c)`, where `Φ w` is the embedding of the CM type at the infinite place `w` and the sum is over all pairs `(w, c)`. |
| `IsResolution` | Derivatives.FormalGroup.Resolution:59 | def | 8 | The vectors `u j` of `Eⁿ`, taken `m j` times, are a resolution of the identity: `z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by the pairs `(w, c)`, written in coordinates. |
| `IsIntegralAbove` | Derivatives.FormalGroup.Resolution:68 | def | 5 | The element `y` of the number field `E` is integral at all places above `p`. |
| `IsIntegralAbove.exists_mul_eq` | Derivatives.FormalGroup.Resolution:76 | thm | 26 | Let `E` be a CM number field with a CM type (`CMType E`) and `p` a prime number. |
| `daggerForms` | Derivatives.FormalGroup.Resolution:114 | def | 4 | The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. |
| `IsResolution.sum_smul_linearSeries` | Derivatives.FormalGroup.Resolution:119 | thm | 16 | Let `∑ m_j u_j u_j† = 1` (`IsResolution u m`), where `u j` in `Eⁿ` is read as the complex vector with coordinates `Φ w (u j c)`, and fix `x = (w, c)`. |
| `thetaProd` | Derivatives.FormalGroup.Resolution:136 | def | 9 | The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`, as a power series with coefficients in `ℂ_p`. |
| `coeff_subst_linearSeries` | Derivatives.FormalGroup.ThetaProducts:56 | thm | 17 | The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = ｜D｜`, where `c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. |
| `partner` | Derivatives.FormalGroup.ThetaProducts:106 | def | 7 | The partner `-p ^ e τ` of an infinite place `τ` of `E`. |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:114 | thm | 21 | Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation `ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if `p = d`. |
| `norm_pow_sub_conj_partner_le` | Derivatives.FormalGroup.ThetaProducts:136 | thm | 43 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `norm_conj_pow_sub_partner_le` | Derivatives.FormalGroup.ThetaProducts:180 | thm | 30 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `dvd_pow_sub_sum_partner` | Derivatives.FormalGroup.ThetaProducts:211 | thm | 22 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `e` in `I_p° = partnerExponents P.d p` and `y` a vector over `E` integral above `p`. |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:243 | thm | 34 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | thm | 53 | Let `π ∣ p`, let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with `Γ_e = coupl |
| `rescale_mem_range_of_mem_multiSeriesRing` | Derivatives.FormalGroup.ThetaProducts:377 | thm | 26 | Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - |
| `rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:404 | thm | 30 | Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the embedding `ιₚ` of `ℂ`. |
| `exists_hasNormalForm` | Derivatives.FormalGroup.ThetaProducts:439 | thm | 39 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `cmCurve` | Derivatives.Vacuum.TightFrames:85 | def | 4 | The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`. |
| `zetaInt` | Foundation.Fields.PrimeDecomposition:86 | def | 3 | The chosen primitive `q₁`-th root of unity as an element of `𝓞 E`. |
| `betaKInE` | Foundation.Fields.PrimeDecomposition:96 | def | 2 | The number `β_K = (1 + √-d) / 2` as an integer of `E`. |
| `sqrtNegDInE` | Foundation.Fields.PrimeDecomposition:99 | def | 3 | The integer `√-d = 2 β_K - 1` of `K`, as an element of `𝓞 E`. |
| `map_differentIdeal_adjoin_eq_span` | Foundation.Fields.PrimeDecomposition:171 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `span_derivative_cyclotomic_dvd_differentIdeal` | Foundation.Fields.PrimeDecomposition:197 | thm | 17 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`. |
| `differentIdeal_eq_span_and_adjoin_eq_top` | Foundation.Fields.PrimeDecomposition:215 | thm | 15 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `galOfPlaceInt` | Foundation.Fields.PrimeDecomposition:452 | def | 4 | The ring endomorphism of `𝓞 E` given by the element `σ_v = galOfPlace s v` of `Gal(E/K)` attached to the infinite place `v`. |
| `IsIdOrConjWithSign` | Foundation.Fields.PrimeDecomposition:479 | def | 4 | The pair `(c, e)` is the identity of `𝓞 E` with the sign `1`, or complex conjugation with the sign `-1`. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | Foundation.Fields.PrimeDecomposition:515 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `Parameters` | Reduction.Data.FieldsAndPlaces:61 | inductive | 17 | The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with `d ≡ q₀/2 - 1 mod q₀`. |
| `q₀` | Reduction.Data.FieldsAndPlaces:69 | def | 1 |  |
| `d` | Reduction.Data.FieldsAndPlaces:71 | def | 1 |  |
| `towerDeg` | Reduction.Data.FieldsAndPlaces:105 | def | 3 | The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`; see `towerDeg_eq`. |
| `q₁` | Reduction.Data.FieldsAndPlaces:112 | def | 2 | The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ` that generates `E` over `K`. |
| `dvd_d_add_one_div_four_of_dvd_q₁` | Reduction.Data.FieldsAndPlaces:119 | thm | 18 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `chiK_eq_one_of_dvd` | Reduction.Data.FieldsAndPlaces:144 | thm | 19 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `K` | Reduction.Data.FieldsAndPlaces:173 | def | 2 | The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. |
| `E` | Reduction.Data.FieldsAndPlaces:196 | def | 4 | The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c 2^s q₀. |
| `instAlgebraSubtypeComplexMemIntermediateFieldRatKE` | Reduction.Data.FieldsAndPlaces:199 | def | 1 |  |
| `instFieldE` | Reduction.Data.FieldsAndPlaces:199 | def | 1 |  |
| `Φ` | Reduction.Data.FieldsAndPlaces:201 | def | 3 | The infinite places of the field E = K(ζ) at level s; they carry the group structure of Gal(E/K) (`New.Parameters.galOfPlace`). |
| `irreducible_cyclotomic` | Reduction.Data.FieldsAndPlaces:211 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `toCycloField` | Reduction.Data.FieldsAndPlaces:237 | def | 9 | A chosen ℚ-algebra embedding of E = K(ζ), ζ of order q₁, into the cyclotomic field ℚ(ζ_{q₁d}). |
| `instCommGroupΦ` | Reduction.Data.FieldsAndPlaces:270 | def | 13 | The infinite places of E form a commutative group. |
| `galOfPlace` | Reduction.Data.FieldsAndPlaces:284 | def | 3 | The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K). |
| `placeMulEquiv` | Reduction.Data.FieldsAndPlaces:288 | def | 4 | The group isomorphism from the group of infinite places of E to (ℤ/q₁)^×. |
| `placeOfInt` | Reduction.Data.FieldsAndPlaces:293 | def | 4 | The infinite place of E named by the class of the integer ν modulo q₁ if ν is prime to q₁, and the identity place otherwise. |
| `ζ` | Reduction.Data.FieldsAndPlaces:303 | def | 2 | A chosen primitive q₁-th root of unity ζ in E. |
| `instCMTypeE` | Reduction.Data.FieldsAndPlaces:306 | def | 5 | The CM type of E: the embedding at the place v is a fixed embedding of E over K composed with the automorphism `New.Parameters.galOfPlace` s v. |

Lib の入り口：New の宣言が直接使う Lib の宣言 118。フォルダごと：`Lib.General.NumberTheory`（36）、`Lib.General.Algebra`（26）、`Lib.CM.FormalGroup`（25）、`Lib.ClassField.Places`（16）、`Lib.CM.Sigma`（6）、`Lib.CM.GoodReduction`（3）、`Lib.Adelic.Adeles`（2）、`Lib.CM.Integrality`（2）、`Lib.Cohomology.Etale`（1）、`Lib.GLn.SchurModule`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `piPrimeInt_dvd_natCast` | Lib.CM.FormalGroup.PrimeNotation:347 | 4 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 3 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.IntegralPowerSeries:102 | 3 |
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 3 |
| `summable_smul_pow_pow` | Lib.General.Algebra.SeriesCongruences:311 | 2 |
| `expSubst_sum` | Lib.General.Algebra.IntegralPowerSeries:230 | 2 |
| `PrimeSevenModEight.mod_eight` | Lib.General.NumberTheory.ImaginaryQuadraticField:100 | 2 |
| `QuadField.different_eq_span_and_adjoin_betaK` | Lib.General.NumberTheory.ImaginaryQuadraticField:244 | 2 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 2 |
| `dvd_iff_norm_le` | Lib.General.Algebra.SeriesCongruences:332 | 2 |
| `dvd_sum_pow_sub_sum` | Lib.General.Algebra.SeriesCongruences:250 | 2 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:315 | 1 |
| `differentIdeal_eq_span_of_dvd` | Lib.General.NumberTheory.EmbeddingsAndDifferent:45 | 1 |
| `C_dvd_iff_forall_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:260 | 1 |
| `expSubst_add` | Lib.General.Algebra.IntegralPowerSeries:207 | 1 |

