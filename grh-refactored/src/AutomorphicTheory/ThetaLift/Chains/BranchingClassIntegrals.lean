module

public import AutomorphicTheory.ThetaLift.Chains.RowChainBranchingPairings

/-!
# Class integrals of branching pairings

For two algebraic forms `η` and `φ`, evaluate the second at `U.block σ (g, u)` for a
fixed point `u` on the added line. The branching matrix pairs these values to give a
smooth function invariant under `stdRatPoints`. For interlacing parameters, the
branching class period is the class integral of the weighted sum of these functions.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm.IsBranchingPairing

open Matrix Subgroup

/-- Pair the lower algebraic form `η` at `g` with the upper form `φ` at
`U.block σ (g, u)` by the matrix `B`. The resulting function is smooth
and invariant under `stdRatPoints`. -/
private lemma pairedAlgForm_mem_smoothInvariants {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
    {hσ : (s ⊕ᵥ r) ∘ σ.symm = t}
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ}
    {e e' : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ}
    {l' : NumberField.InfinitePlace E → n' → ℤ}
    {B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ} {C : GInf E t → ℂ}
    (hB : IsBranchingPairing hσ e e' l l' B C)
    (η : AlgForm n κ' e') (φ : AlgForm n' κ e) (u : Gf E Unit) :
    (fun g : Gf E n ↦ η.val g ⬝ᵥ B.map (↑) *ᵥ φ.val (U.block σ (g, u))) ∈
      smoothInvariants stdRatPoints := by
  obtain ⟨h_open, h_aut⟩ := η.2
  obtain ⟨h_open', h_aut'⟩ := φ.2
  constructor
  · rintro _ ⟨γ, rfl⟩ g
    have h_block : U.block σ ((stdSpace E n).embFin γ * g, u) =
        (stdSpace E n').embFin (U.block σ (γ, 1)) * U.block σ (g, u) := by
      simp [← map_mul, ← block_embFin]
    have h_left := (h_aut γ g).trans (stdSpace_weightRep_apply ..)
    have h_right := (h_aut' (U.block σ (γ, 1)) (U.block σ (g, u))).trans
      (stdSpace_weightRep_apply ..)
    dsimp only
    rw [h_block, h_left, h_right]
    exact (hB.equivariant_spec.1 E ℂ _ γ 1 _ _).trans (by simp)
  · let incl : Gf E n →* Gf E n' := (U.block σ).comp (.inl _ _)
    have h_block_continuous : Continuous (fun a : Gf E n ↦
        (G.blockEmb (e := σ) (s := 1) Sum.elim_one_one.symm ⟨⟨1, a⟩, 1⟩).2) := by
      fun_prop
    have h_cont : Continuous incl := h_block_continuous
    refine Subgroup.isOpen_mono (H₁ := rightStabilizer η.val ⊓
      comap incl (rightStabilizer φ.val)) ?_ (.and h_open (h_open'.preimage h_cont))
    rintro a ⟨ha_left, ha_right⟩ g
    have h_right : φ.val (U.block σ (g * a, u)) = φ.val (U.block σ (g, u)) := by
      simpa [incl, ← map_mul] using ha_right (U.block σ (g, u))
    simp [ha_left g, h_right]

end AutomorphicForm.IsBranchingPairing

namespace ThetaLift

open Finset Matrix

/-- For interlacing parameters, the weighted sum of branching class integrals
is the class integral of the weighted pairing. The point in the second
space is `U.block σ (g, u)` with the same fixed `u` for all terms. -/
private lemma branchingClassPeriod_eq_classIntegral_sum
    {E α : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n false → ℤ}
    {l' : NumberField.InfinitePlace E → n true → ℤ}
    (support : Finset α) (Ψ : α → ℂ) (K : Subgroup (Gf E (n false)))
    [HasFiniteType stdRatPoints K]
    (σ : n false ⊕ Unit ≃ n true) (hl : IsHCParam (κ false) (e false) (-l))
    (hl' : IsHCParam (κ true) (e true) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace E) (x : ℤ),
      (#{j : n true | x < l' w j} - #{i : n false | x < l w i} : ℤ) ∈ Icc 0 1)
    (u : Gf E Unit) (terminal : α → (z : Bool) → AlgForm (n z) (κ z) (e z)) :
    branchingClassPeriod (n := n) (κ := κ) (e := e) support Ψ K σ hl
        (fun g ↦ U.block σ (g, u)) terminal =
      classIntegral stdRatPoints K fun g ↦ ∑ S ∈ support, Ψ S *
        branchingPairingBilin σ (κ true) (e true) hl ((terminal S false).val g)
          ((terminal S true).val (U.block σ (g, u))) := by
  have h_signs : ((1 : n false → ℤˣ) ⊕ᵥ (1 : Unit → ℤˣ)) ∘ σ.symm =
      (1 : n true → ℤˣ) := by simp
  have h_branch := branchingPairingMatrix_spec h_signs rfl hl' hl h_interlace
  unfold branchingClassPeriod
  exact (classIntegral_sum support (fun S ↦ .mulLeft (Ψ S)) 1
    (fun S ↦ h_branch.pairedAlgForm_mem_smoothInvariants (terminal S false) (terminal S true) u)
    (by simp [branchingPairingBilin])).symm

end ThetaLift

end
