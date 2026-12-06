module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedSpaces

/-! # Hermitian spaces and lattice bases at a grading cutoff -/

open ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace AutomorphicForm

open Seesaw

/-- Use the specified equivalence at stage zero and choose by cardinality at
each later stage. -/
def stageIndexEquiv {A B : ℕ → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    {m : ℕ} (base : A 0 ≃ B 0)
    (h_card : ∀ j, j + 1 < m → Fintype.card (A (j + 1)) = Fintype.card (B (j + 1))) :
    ∀ j < m, A j ≃ B j
  | 0, _ => base
  | j + 1, hj => Fintype.equivOfCardEq (h_card j hj)

/-- A space can be chosen standard above the grading cutoff and with the
specified graded Gram matrix and lattice basis below it. -/
lemma exists_space_isStd_above_and_gradedGram_below
    {E ι X I : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {j m s N : ℕ} {ε : ι → ℤˣ}
    (e : j < m → (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (Fintype.card X))
    (hN : 0 < N) (h_std : m ≤ j → ε = 1)
    (h_neg : j < m → Exchange.negCount ε = (s + 1) / 2)
    (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (hπ : algebraMap E (𝔸f E) (N : E) = π * star (π : 𝔸f E))
    (w : I → FinPlace E) [Finite I] [IsConjApart w] :
    ∃ V : Space E ι ε, (m ≤ j → V.IsStd) ∧
      ∀ hj : j < m, V.J = gradedGram (e hj) (N : E) ∧
        ∃ k : intGL ι (Ô E),
          (∀ i, intGL.map (reduceAt (w i)) k = 1) ∧
          V.xFin.val = gradedLatticeBasis (e hj) a π u * (k : GL ι (𝔸f E)).val := by
  by_cases hj : m ≤ j
  · exact ⟨signedSpace E ε, fun h ↦ isStd_signedSpace (h_std h),
      fun h ↦ (h.not_ge hj).elim⟩
  · have hj' : j < m := Nat.lt_of_not_ge hj
    obtain ⟨V, h_gram, h_basis⟩ :=
      exists_space_gradedGram_and_latticeBasis (e hj') orderX hN (h_neg hj') a π u hπ w
    exact ⟨V, fun h ↦ (hj h).elim, fun _ ↦ ⟨h_gram, h_basis⟩⟩

/-- Use the signed space at and above the cutoff, and the space with the
prescribed Gram matrix and lattice below the cutoff. -/
def spaceAtGradingCutoff
    {E ι X I : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {j m s N : ℕ} {ε : ι → ℤˣ}
    (e : j < m → (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (Fintype.card X))
    (hN : 0 < N) (h_std : m ≤ j → ε = 1)
    (h_neg : j < m → Exchange.negCount ε = (s + 1) / 2)
    (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (hπ : algebraMap E (𝔸f E) (N : E) = π * star (π : 𝔸f E))
    (w : I → FinPlace E) [Finite I] [IsConjApart w] :
    Space E ι ε :=
  if m ≤ j then signedSpace E ε
  else (exists_space_isStd_above_and_gradedGram_below e orderX hN h_std h_neg a π u hπ w).choose

/-- Below the cutoff, the chosen space has the prescribed Gram matrix and lattice basis. -/
lemma spaceAtGradingCutoff_gram_and_lattice_basis
    {E ι X I : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {j m s N : ℕ} {ε : ι → ℤˣ}
    (e : j < m → (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (Fintype.card X))
    (hN : 0 < N) (h_std : m ≤ j → ε = 1)
    (h_neg : j < m → Exchange.negCount ε = (s + 1) / 2)
    (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (hπ : algebraMap E (𝔸f E) (N : E) = π * star (π : 𝔸f E))
    (w : I → FinPlace E) [Finite I] [IsConjApart w]
    (hj : j < m) :
    let V := spaceAtGradingCutoff e orderX hN h_std h_neg a π u hπ w
    V.J = gradedGram (e hj) (N : E) ∧
      ∃ k : intGL ι (Ô E),
        (∀ i, intGL.map (reduceAt (w i)) k = 1) ∧
        V.xFin.val = gradedLatticeBasis (e hj) a π u * (k : GL ι (𝔸f E)).val := by
  simpa only [spaceAtGradingCutoff, ite_eq_right hj.not_ge] using
    ((exists_space_isStd_above_and_gradedGram_below e orderX hN h_std h_neg a π u hπ w).choose_spec.2 hj)

/-- If the finite basis is a reference basis times an integral matrix reducing
to one at the chosen places, its change from the reference basis has the same properties. -/
lemma inv_mul_mem_intGL_and_reduce_eq_one_of_eq_mul
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (w : I → FinPlace E) {L x : GL n (𝔸f E)} (k : intGL n (Ô E))
    (h_red : ∀ i : I, intGL.map (reduceAt (w i)) k = 1)
    (h_basis : x.val = L.val * k.val.val) :
    (L⁻¹ * x ∈ intGL n (Ô E)) ∧
      ∀ (hk : L⁻¹ * x ∈ intGL n (Ô E)) (i : I),
        intGL.map (reduceAt (w i)) ⟨_, hk⟩ = 1 := by
  have h_x : x = L * (k : GL n (𝔸f E)) := Units.ext h_basis
  have h_eq : L⁻¹ * x = (k : GL n (𝔸f E)) := by rw [h_x, inv_mul_cancel_left]
  refine ⟨h_eq.symm ▸ k.property, fun hk i ↦ ?_⟩
  exact (congrArg (intGL.map (reduceAt (w i))) (Subtype.ext h_eq)).trans (h_red i)

end AutomorphicForm

end
