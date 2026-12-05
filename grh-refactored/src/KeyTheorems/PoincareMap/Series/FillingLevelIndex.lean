module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeleReduction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import KeyTheorems.PoincareMap.Terms.Contributing.ResidueLifts
public import Foundations.LinearAlgebra.General.Groups.IndexOfProduct
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains

/-!
# The lattice stabiliser index at the filling level
-/

open AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Finset Fintype Matrix MulAction Seesaw Subgroup Valued WithZero
open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)

/-- The preimage of the lattice stabiliser under the Bessel inclusion has index `(N^k - 1)^f`
when the level idele is a uniformiser at each of `f` split places and a unit elsewhere. -/
lemma relIndex_latticeStabilizer_of_splitSquarefree {Q : Finset (FinPlace E)}
    (hπ : IsSplitSquarefree Q (S.N : E) S.piN) (hQ : Q.card = Core.numInfPlaces E) :
    ((S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) : ℝ) =
      (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E := by
  classical
  let H (w : Q) : Subgroup (GL 𝔰.κ (ResField w.1)) :=
    (stabilizer _ (Pi.single 𝔰.k₀ 1 : 𝔰.κ → ResField w.1)).comap invTransposeGL.toMonoidHom
  have h_level : S.latticeStabilizer.comap S.inclHFin = levelOf Subtype.val (pi ⊤ H) := by
    ext x
    rw [Subgroup.mem_comap, mem_levelOf, S.inclHFin_mem_latticeStabilizer_iff]
    change (x.1 ∈ intGL 𝔰.κ (Ô E) ∧ ∀ (_ : Unit) (j : 𝔰.κ),
      (x.1.1 - 1) 𝔰.k₀ j ∈ Ô E ∙ S.piN.val) ↔ _
    refine exists_prop.symm.trans (exists_congr fun hx : x.1 ∈ intGL 𝔰.κ (Ô E) ↦ ?_)
    let row (j : 𝔰.κ) : Ô E :=
      ⟨x.1.1 𝔰.k₀ j, hx.isIntMatrix 𝔰.k₀ j⟩ - if j = 𝔰.k₀ then 1 else 0
    have h_row (j : 𝔰.κ) : (row j : 𝔸f E) = (x.1.1 - 1) 𝔰.k₀ j := by
      by_cases hj : j = 𝔰.k₀ <;> simp [row, hj, Ne.symm]
    have h_fix (w : Q) : stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈ H w ↔
        ∀ j : 𝔰.κ, reduceAt w.1 (row j) = 0 := by
      have h_mem_H (M : GL 𝔰.κ (ResField w.1)) : M ∈ H w ↔
          (transposeGL M)⁻¹ ∈ stabilizer _ (Pi.single 𝔰.k₀ 1 : 𝔰.κ → ResField w.1) := .rfl
      rw [h_mem_H]
      have h_entry (j : 𝔰.κ) : (stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w).1 𝔰.k₀ j =
          reduceAt w.1 ⟨x.1.1 𝔰.k₀ j, hx.isIntMatrix 𝔰.k₀ j⟩ := rfl
      simp [row, h_entry, funext_iff, Units.smul_def, Pi.single_apply, -reduceAt_eq_zero, sub_eq_zero]
    simp only [Subgroup.mem_pi, ← h_row, hπ.mem_span_iff_reduceAt_eq_zero, h_fix, forall_const]
    exact ⟨fun h w _ j ↦ h j w.1 w.2, fun h j w hw ↦ h ⟨w, hw⟩ trivial j⟩
  have h_norm (w : Q) : w.1.q = S.N := by
    rcases S.N_split w.1 with h_unit | ⟨hq, _⟩
    · rw [hπ.v_apply w.1, ite_eq_left w.2] at h_unit
      have h_lt : exp (-1) < (1 : ℤᵐ⁰) := by
        rw [← exp_zero]
        exact exp_lt_exp.2 (by decide)
      exact (h_lt.ne h_unit).elim
    · exact hq
  have h_apart : IsConjApart (Subtype.val : Q → FinPlace E) :=
    ⟨by simp, fun w w' h ↦ hπ.star_notMem w.1 w.2 (h.symm ▸ w'.2)⟩
  rw [h_level, relIndex_levelOf (h := h_apart)]
  simp [Seesaw.index_pi_univ, H, index_comap, index_stabilizer_GL_vector, card_ResField,
    h_norm, hQ]
  rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos S.N_prime.pos (Fintype.card 𝔰.κ))),
    Nat.cast_pow, Nat.cast_one]

end PoincareMap.BesselSeriesData
