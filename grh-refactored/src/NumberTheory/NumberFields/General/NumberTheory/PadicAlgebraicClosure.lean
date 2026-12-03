module

public import Foundations.LinearAlgebra.Base

/-! # The algebraic closure of the p-adic field and its valuation -/

open MatrixAlgebra

@[expose] public section

namespace NumberFields

variable {p : ℕ} [Fact p.Prime]

instance : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  ⟨fun a ↦ uniformContinuous_const_smul a.val⟩

end NumberFields

noncomputable section

namespace NumberFields

variable {p : ℕ} [Fact p.Prime]

/-- The ring homomorphism from `ℂ` to `ℂ_p` obtained by composing an isomorphism `ι` from `ℂ` onto
the algebraic closure of `ℚ_p` with the inclusion into `ℂ_p`. -/
abbrev complexToCp (ι : ℂ ≃+* PadicAlgCl p) : ℂ →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp ι.toRingHom

end NumberFields

end

namespace NumberFields.Period

open Cardinal

/-- The complex numbers and the algebraic closure of ℚ_p have the same cardinality. -/
lemma _root_.NumberFields.mk_complex_eq_mk_padicAlgCl {p : ℕ} [Fact p.Prime] : #ℂ = #(PadicAlgCl p) := by
  -- `PadicAlgCl p` is algebraic over `ℚ_[p]`, a quotient of a set of rational sequences, so it has
  -- at most continuum many elements
  have h_padic : #ℚ_[p] ≤ continuum := mk_quotient_le.trans ((mk_set_le _).trans (by simp))
  refine mk_complex.trans ((continuum_le_cardinal_of_module ℚ_[p] _).antisymm ?_)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
    (max_le h_padic aleph0_le_continuum)

end NumberFields.Period

noncomputable section

namespace NumberFields

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The valuation −log_ℓ|x| in [0, ∞], normalised by v(ℓ) = 1; it is ∞ at 0, and 0 for |x| ≥ 1. -/
def ellVal (x : PadicAlgCl ℓ) : ENNReal := if ‖x‖ = 0 then ⊤ else ENNReal.ofReal (-Real.logb ℓ ‖x‖)

end NumberFields

end

noncomputable section

namespace NumberFields

/-- The absolute Galois group G_p = Gal(Q̄_p over Q_p). -/
abbrev Gp (p : ℕ) [Fact p.Prime] : Type := Gal(PadicAlgCl p/ℚ_[p])

/-- The valuation ring of ℚ̄_p. -/
abbrev intQpBar (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (PadicAlgCl.valued p).v.valuationSubring

end NumberFields

end
