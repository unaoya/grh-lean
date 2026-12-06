module

public import NumberTheory.ClassField.Global.AlbertBrauerHasseNoether

/-!
# Complex conjugation in the Galois group of a CM field

For the chosen complex conjugation `c` of `Ω`, the map `g ↦ c g c` preserves `Gal(Ω/E)`
when `E` is a CM field.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section


noncomputable section

namespace ClassField

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

/-- Here `Ω` is the fixed algebraic closure of ℚ into which `E` is embedded, and `cmConj` is the
chosen element of Gal(Ω/ℚ). The lemma says `cmConj` is a complex conjugation: for some embedding
`j : Ω → ℂ`, `j (cmConj x)` is the complex conjugate of `j x` for all `x`. -/
lemma isComplexConj_cmConj : IsComplexConj cmConj :=
  (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose_spec

/-- The chosen complex conjugation `cmConj` of `Ω` is an involution. -/
@[simp]
lemma cmConj_cmConj (x : Ω) : cmConj (cmConj x) = x := by
  rw [← AlgEquiv.mul_apply, isComplexConj_cmConj.mul_self, AlgEquiv.one_apply]

/-- On the CM field `E ⊆ Ω`, the chosen complex conjugation `cmConj` of `Ω` restricts to the complex
conjugation `star` of `E`. -/
@[simp]
lemma cmConj_algebraMap (x : E) : cmConj (algebraMap E Ω x) = algebraMap E Ω (star x) := by
  -- Compare both sides under a complex embedding `j` that turns `cmConj` into complex conjugation.
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* ℂ, ∀ y : Ω, j (cmConj y) = star (j y) := isComplexConj_cmConj
  have h_star : j (algebraMap E Ω (star x)) = star (j (algebraMap E Ω x)) :=
    map_star_complex (j.comp (algebraMap E Ω)) x
  exact j.injective (by rw [hj, h_star])

/-- The endomorphism `g ↦ c g c` of `Gal(Ω/E)`, where `c` is the chosen complex conjugation
`ClassField.cmConj`. -/
def conjGal : Gal(Ω/E) →* Gal(Ω/E) :=
  MonoidHom.mk' (fun g ↦ { cmConj * g.restrictScalars ℚ * cmConj with commutes' := by simp })
    (by aesop)

end ClassField

end
