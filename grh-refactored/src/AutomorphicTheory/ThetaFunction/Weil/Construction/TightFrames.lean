module

public import NumberTheory.CyclotomicTower.Weil.Construction.WeilData

/-!
# Tight frames in the lattice of the Weil data

The finite image is scaled by the inverse of the Weil idele. Tight frames in the associated
lattice can be indexed with multiplicities or by repeating each vector.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


/-!
## Tight frames in the lattice 𝔞₀

For a CM field `E` with CM type `Φ` (`NumberFields.CMType`) and the finite idele `α` of `Weil.WeilData`,
`𝔞₀ = E ∩ α Ô` is a lattice in `ℂ^Φ`; `NumberFields.Ô` is the ring of integral finite adeles.
-/

namespace ThetaFunction

variable {E I : Type} [Field E] [CMType E] [WeilData E] (w : I → E) [Fintype I]

/-- The finite image of a family w of elements of E: the finite adelic vector α⁻¹w, with α the
idele of the Weil data. -/
noncomputable def finiteImage : (I → E) →ₗ[E] I → 𝔸f E :=
  ((WeilData.α (E := E))⁻¹.val • Algebra.linearMap E (𝔸f E)).compLeft I

/-- The w_i lie in the lattice E ∩ αÔ and, taken m_i times, form a tight frame with frame bound M.
That is, ∑ m_i Φσ(w_i)·conj(Φτ(w_i)) = Mδ_{στ} for all infinite places σ, τ of E, with Φ the CM
type. -/
structure IsTightFrame (m : I → ℕ) (M : ℕ) : Prop where
  /-- Each w_i lies in the lattice E ∩ αÔ. -/
  finiteImage_mem : ∀ i : I, finiteImage w i ∈ Ô E
  /-- The matrix ∑ m_i Φσ(w_i)·conj(Φτ(w_i)) is M times the identity. -/
  sum_mul_conj : ∀ σ τ : NumberField.InfinitePlace E,
    ∑ i : I, m i * (Φ σ (w i) * starRingEnd ℂ (Φ τ (w i))) = if σ = τ then (M : ℂ) else 0

/-- Let E be a CM field with CM type Φ and Weil data. If the w_i, taken with multiplicities m_i, are
a tight frame with bound M (they lie in the lattice E ∩ αÔ and ∑ m_i Φσ(w_i)·conj(Φτ(w_i)) = Mδ_στ),
then so is the family with each w_i repeated m_i times, all with multiplicity one. -/
lemma IsTightFrame.repeat_vectors {m : I → ℕ} {M : ℕ} (hw : IsTightFrame w m M) :
    IsTightFrame (fun x : Σ i : I, Fin (m i) ↦ w x.1) 1 M :=
  ⟨fun x ↦ hw.finiteImage_mem x.1, fun σ τ ↦ by simpa [Fintype.sum_sigma] using hw.sum_mul_conj σ τ⟩

end ThetaFunction
