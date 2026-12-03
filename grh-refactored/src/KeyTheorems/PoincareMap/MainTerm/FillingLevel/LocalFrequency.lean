module

public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLevelData
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.BesselVector

/-!
# Frequencies at the selected places

Pass between a skew frequency at the selected places and a self-adjoint adelic frequency.

## Relation to the literature

Source: new. Passage between local and adelic frequencies for the filling data, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Floors

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

variable (S T) in
/-- A skew frequency `b` at the places of `T`, as a self-adjoint finite adele: extend by zero and
multiply by `-ϖ⁻¹`, where `ϖ = S.deltaE` generates the different. -/
noncomputable def adelicFrequency (b : skewAdjoint (LocProd T)) : selfAdjoint (𝔸f E) :=
  ⟨(-S.deltaE.val⁻¹ : E) * adeleOfLocal T b.1, by
    simp [selfAdjoint.mem_iff, ← adeleOfLocal_star, skewAdjoint.star_val_eq,
      ← coe_star_ringOfIntegers, S.star_deltaE]⟩

variable (S T) in
/-- The part at the places of `T` of a self-adjoint finite adele, multiplied by `-ϖ`, where `ϖ =
S.deltaE` generates the different. -/
noncomputable def localFrequency (z : selfAdjoint (𝔸f E)) : skewAdjoint (LocProd T) :=
  ⟨evalPlaces T ((-S.deltaE.val : E) * z.1), by
    simp [skewAdjoint.mem_iff, star_evalPlaces, ← coe_star_ringOfIntegers, S.star_deltaE]⟩

@[fun_prop] lemma continuous_adelicFrequency : Continuous (S.adelicFrequency T) :=
  .subtype_mk (by fun_prop) _

@[fun_prop] lemma continuous_localFrequency : Continuous (S.localFrequency T) :=
  .subtype_mk (by fun_prop) _

lemma adelicFrequency_add (b b' : skewAdjoint (LocProd T)) :
    S.adelicFrequency T (b + b') = S.adelicFrequency T b + S.adelicFrequency T b' :=
  Subtype.ext (by simp [adelicFrequency, mul_add])

/-- `adelicFrequency` is a section of `localFrequency`, compatibly with translations. -/
lemma localFrequency_adelicFrequency_add (b : skewAdjoint (LocProd T)) (z : selfAdjoint (𝔸f E)) :
    S.localFrequency T (S.adelicFrequency T b + z) = b + S.localFrequency T z := by
  ext1
  simp [localFrequency, adelicFrequency, mul_add, ← mul_assoc, ← map_mul (algebraMap E (𝔸f E))]

/-- The difference of a self-adjoint adele `z` and `adelicFrequency (localFrequency z)` vanishes at
`T`, so it kills the adeles that vanish off `T`. -/
lemma sub_adelicFrequency_mul_adeleOfLocal (z : selfAdjoint (𝔸f E)) (a : LocProd T) :
    (z.1 - S.adelicFrequency T (S.localFrequency T z)) * adeleOfLocal T a = 0 := by
  have h_inv : ((-S.deltaE.val⁻¹ : E) : 𝔸f E) * (-S.deltaE.val : E) = 1 := by simp [← map_mul]
  have h_eval : evalPlaces T (z.1 - S.adelicFrequency T (S.localFrequency T z)) = 0 := by
    simp only [adelicFrequency, localFrequency, map_sub, map_mul (evalPlaces T),
      evalPlaces_adeleOfLocal, ← mul_assoc]
    rw [← map_mul, h_inv, map_one, one_mul, sub_self]
  rw [← adeleOfLocal_evalPlaces_mul, h_eval, zero_mul, map_zero]

section

variable [P : IntegralPlace (LocProd T)]

/-- Let `b` be skew in `LocProd T`, let `b̃ = S.adelicFrequency T b` be `-ϖ⁻¹ b` extended by zero,
and let `y` be a self-adjoint finite adele. Then `ψf E (b̃ y / 2) = P.ψ (τ b y_T)`, where `y_T` is
the part of `y` at `T` and `τ = P.element` has `τ + τ̄ = 1`. `P` is a place structure on `LocProd T`
whose character `P.ψ` is `x ↦ ψf E (-x / ϖ)` (`S.charOnPlaces T`). -/
lemma ψf_adelicFrequency_mul (hψ : P.ψ = S.charOnPlaces T) (b : skewAdjoint (LocProd T)) {y : 𝔸f E}
    (hy : star y = y) :
    (ψf E ((2⁻¹ : E) * (S.adelicFrequency T b * y)) : ℂ) = P.ψ
      (P.element * b * evalPlaces T y) := by
  let x : 𝔸f E := (-S.deltaE.val⁻¹ : E) * adeleOfLocal T (P.element * b * evalPlaces T y)
  have h_local : P.element * b * evalPlaces T y - star (P.element * b * evalPlaces T y) =
      evalPlaces T y * b := by
    rw [star_mul', star_mul', star_evalPlaces, hy, skewAdjoint.star_val_eq]
    linear_combination (evalPlaces T y * b) * P.element_add_star
  have h_trace : x + star x = S.adelicFrequency T b * y := by
    rw [star_mul', star_neg_inv_deltaE, ← adeleOfLocal_star, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      ← map_sub, h_local, adeleOfLocal_evalPlaces_mul, adelicFrequency, mul_assoc, mul_comm y]
  rw [← h_trace, ψf_inv_two_mul_add_star, hψ, charOnPlaces_apply_eq_ψf]

end

variable (S T) in
/-- The finite idele `π = S.piN`, with `π π̄ = N`, read at the places of `T`. -/
noncomputable abbrev piNAt : (LocProd T)ˣ := S.piN.map (evalPlaces T)

lemma piNAt_mul_star : S.piNAt T * star (S.piNAt T).1 = (S.N : LocProd T) := by
  simpa [star_evalPlaces] using congrArg (evalPlaces T) S.piN_mul_star

end PoincareMap.BesselSeriesData
