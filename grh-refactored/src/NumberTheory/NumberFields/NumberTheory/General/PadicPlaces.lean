module

public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-!
# Transport of p-adic places

Transport along a field isomorphism and the corresponding map on completions.
-/

open MatrixAlgebra NumberFields

namespace NumberFields.PadicPlace
end NumberFields.PadicPlace

@[expose] public section

namespace NumberFields

open NumberFields.PadicPlace in
/-- The `ℓ`-adic place of `ℂ` given by an isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, followed by `ℚ̄_ℓ ⊆ ℂ_ℓ`. -/
noncomputable abbrev _root_.NumberFields.PadicPlace.ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    PadicPlace ℓ :=
  ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

open NumberFields.PadicPlace in
/-- The place `PadicPlace.ofIso ι` is `ι` followed by `ℚ̄_ℓ ⊆ ℂ_ℓ`. -/
lemma _root_.NumberFields.PadicPlace.ιₚ_ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (z : ℂ) :
    (PadicPlace.ofIso ι).ιₚ z = algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ι z) :=
  rfl

end NumberFields
