module

public import AutomorphicTheory.ThetaLift.EdgePairs.Evaluation -- shake: keep
public import AutomorphicTheory.ThetaLift.EdgePairs.FiniteZeroTermVacuum
public import AutomorphicTheory.ThetaLift.EdgePairs.PairScaling
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.ThetaLift.EdgePairs.NeighbourUnitary
public import AutomorphicTheory.ThetaLift.EdgePairs.NeighbourLatticeIndex

/-!
# Residue classes of the neighbour lattices

At the split level prime, residues give translations of the neighbour lattice and describe
the representatives of its quotient by the relevant lattice intersection.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace AutomorphicForm.Seesaw.IsSplitSquarefree
end AutomorphicForm.Seesaw.IsSplitSquarefree
namespace ThetaLift.Seesaw.PairIndex
end ThetaLift.Seesaw.PairIndex

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw
open AutomorphicForm.Seesaw Weil.Seesaw

noncomputable section

open Matrix Space WeilData Kronecker Exchange Finset Weil Valued stdLattice

open PairIndex

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

variable [DecidableEq X] [DecidableEq X'']

omit [WeilData E] in
/-- The conjugate of `residueOverN y` (the adele `y w / N` at `w ∈ P`, `0` elsewhere) is unchanged
by multiplication with the conjugate of `idem P`, so it is supported at the places conjugate to
`P`. -/
private lemma star_idem_mul_star_residueOverN [Fact N.Prime] (y : P → ZMod N) :
    star (idem P) * star (residueOverN y) = star (residueOverN y) := by
  rw [← star_mul', idem_mul_residueOverN]

omit [Fintype X'] [DecidableEq X'] in
/-- Let `π` be split squarefree for `N` at `P`, `j = idem P` the adele `1` at `P` and `0` elsewhere
and `η = normNegOne` of norm `-1`. The matrix `x` has rows indexed by `PairIndex X X''`, with last
indices `e = lastSource` and `e'' = lastTarget`, and columns by `X'`. Let
`γ = neighbourMatrix X X'' P π`, let `ρ = neighbourAxis X X'' P = e + η̄ j̄ e''` and, for residues
`y` modulo `N` at the places of `P`, let `n y = neighbourTranslation X X'' y` be the matrix with row
`η ȳ / N` at `e`, row `-ȳ / N` at `e''` and zero elsewhere. After multiplication by `j̄`, each
column of `γ x + n y` is that of `x` plus `ρ` times `j̄ (π̄⁻¹ x_e + η ȳ / N) - j̄ x_e`. -/
private lemma star_idem_mul_neighbour_add_translation (hπ : IsSplitSquarefree P (N : E) π)
    (x : PairIndex X X'' × X' → 𝔸f E) (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    star (idem P) * ((neighbourMatrix X X'' P π *ᵥ fun l : PairIndex X X'' ↦ x (l, i.2)) i.1 +
        neighbourTranslation X X'' y i) =
      star (idem P) * x i + neighbourAxis X X'' P i.1 *
        (star (idem P) * (star (↑π⁻¹ : 𝔸f E) * x (lastSource, i.2) +
          (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2))) -
            star (idem P) * x (lastSource, i.2)) := by
  obtain ⟨b, a⟩ := i
  simp only [neighbourMatrix_mulVec, neighbourTranslation, neighbourScale]
  have h_star_sq : star (idem P) * star (idem P) = (star (idem P) : 𝔸f E) :=
    star_idem_mul_self _
  have h_disjoint : idem P * star (idem P) = (0 : 𝔸f E) := idem_mul_star hπ.isConjDisjoint
  have h_norm : star (normNegOne (E := E) : 𝔸f E) * (normNegOne (E := E) : 𝔸f E) = -1 :=
    star_normNegOne_mul_self
  rcases b with (b | b) | (b | b)
  -- The four kinds of row index differ only in the entries of `ρ` and of `n y`.
  all_goals
    simp only [neighbourAxis, star_mul', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    grind

/-- The residue class of the twisted conjugate `normNegOne * π⁻¹ * star t` at the places `P`.
The class is computed by `residueTranslation`. -/
noncomputable def starResidueClass [Fact N.Prime] (hP : IsSplitLevel P N) (π : (𝔸f E)ˣ) (t : 𝔸f E) : P → ZMod N :=
  hP.residueTranslation ((normNegOne (E := E) : 𝔸f E) * ↑π⁻¹ * star t)

/-- `π̄⁻¹ t + normNegOne * ȳ / N` is integral at the conjugates of `P` exactly when `t` is
integral there and `starResidueClass hP π t = y`. -/
private lemma starResidueClass_spec [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (t : 𝔸f E) :
    let y₀ := starResidueClass hP π t
    ∀ y : P → ZMod N,
      star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t +
        (normNegOne (E := E) : 𝔸f E) * star (residueOverN y)) ∈ Ô E ↔
      star (idem P) * t ∈ Ô E ∧ y₀ = y := by
  set η : 𝔸f E := ↑(normNegOne (E := E))
  have hη_norm : star η * η = -1 := star_normNegOne_mul_self
  have hη_mem : η ∈ Ô E := normNegOne_mem
  -- The map `w ↦ η w̄` preserves integrality in both directions.
  have h_twist (w : 𝔸f E) : η * star w ∈ Ô E ↔ w ∈ Ô E := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_mem hη_mem (star_mem_Ô h)⟩
    have h_inv : η * star (η * star w) = -w := by grind [star_mul', star_star]
    simpa only [h_inv, neg_mem_iff] using mul_mem hη_mem (star_mem_Ô h)
  -- It turns the left side into `z - y / N` at `P`.
  set z : 𝔸f E := η * ↑π⁻¹ * star t with hz
  let y₀ := hP.residueTranslation z
  have hy₀ := hP.residueTranslation_spec z
  dsimp only
  intro y
  change _ ↔ (_ ∧ y₀ = y)
  have h_sub : η * star (star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t + η * star (residueOverN y))) =
      idem P * (z - residueOverN y) := by
    simp only [hz, star_mul', star_add, star_star]
    grind
  -- `N z = η π̄ t̄`, and `π̄` is a unit at `P`.
  have h_mul : idem P * ((N : 𝔸f E) * z) = star (π : 𝔸f E) * (η * star (star (idem P) * t)) := by
    simp only [hz, hπ.natCast_eq_mul_star, star_mul', star_star]
    grind [π.mul_inv]
  have h_div : η * star (star (idem P) * t) =
      star ((1 - idem P) * (↑π⁻¹ : 𝔸f E)) * (idem P * ((N : 𝔸f E) * z)) := by
    simp only [h_mul, star_sub, star_one, star_mul', star_star]
    grind [idem_mul_star hπ.isConjDisjoint, star_mul_star_inv π]
  rw [← h_twist, h_sub, hy₀, ← h_twist (star (idem (P : Set (FinPlace E))) * t)]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h_div]
    exact mul_mem (star_mem_Ô hπ.one_sub_idem_mul_inv_mem) h
  · rw [h_mul]
    exact mul_mem hπ.star_mem_integralAdeles h

/-- Let the prime `N` be split as `P` and its conjugate and `π` split squarefree for `N` at `P`.
`kroneckerOne` lets the unitary `γ` act on each column. Let `η = normNegOne` have norm `-1`. For
residues `y` modulo `N` at `P`, `n y = neighbourTranslation X X'' y` has row `η ȳ / N` at `e`, row
`-ȳ / N` at `e''` and zero elsewhere. At the places conjugate to `P`, `γ x + n y` is integral for
exactly one `y` if `x` is integral there, and for none otherwise. -/
noncomputable def neighbourResidues [Fact N.Prime] (hP : IsSplitLevel P N) (π : (𝔸f E)ˣ)
    (x : PairIndex X X'' × X' → 𝔸f E) : X' → P → ZMod N :=
  fun a ↦ starResidueClass hP π (x (lastSource, a))

/-- The translated matrix is integral at the conjugates of `P` exactly when `x` is integral there
and `neighbourResidues hP π x = y`. -/
private lemma neighbourResidues_spec [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (x : PairIndex X X'' × X' → 𝔸f E) :
    let y₀ := neighbourResidues hP π x
    ∀ y : X' → P → ZMod N,
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • x +
          neighbourTranslation X X'' y ∈ integralBox (PairIndex X X'' × X')
          (star ⁻¹' (P : Set (FinPlace E))) ↔
        x ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) ∧ y₀ = y := by
  -- In column `a`, take the residues attached to the entry of `x` at `lastSource`.
  let y₀ := neighbourResidues hP π x
  have hy₀ (a : X') := starResidueClass_spec hP hπ (x (lastSource, a))
  dsimp only
  intro y
  change _ ↔ (_ ∧ y₀ = y)
  simp only [mem_integralBox, ← star_idem, Pi.add_apply, kroneckerOne_smul,
    coe_neighbourUnitary, star_idem_mul_neighbour_add_translation hπ]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ i ↦ ?_⟩
  · -- The row at `lastSource` decides the residues; then, times `j̄`, all entries differ from those
    -- of `x` by integral adeles.
    have h_row (a : X') : star (idem P) * (star (↑π⁻¹ : 𝔸f E) * x (lastSource, a) +
        (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y a))) ∈ Ô E := by
      simpa [neighbourAxis] using h (lastSource, a)
    have h_residues (a : X') : star (idem P) * x (lastSource, a) ∈ Ô E ∧ y₀ a = y a :=
      (hy₀ a (y a)).1 (h_row a)
    refine ⟨fun i ↦ ?_, funext fun a ↦ (h_residues a).2⟩
    exact (add_mem_cancel_right
      (mul_mem (neighbourAxis_mem i.1) (sub_mem (h_row i.2) (h_residues i.2).1))).1 (h i)
  · exact add_mem (hx i) (mul_mem (neighbourAxis_mem i.1)
      (sub_mem ((hy₀ i.2 (y i.2)).2 ⟨hx (lastSource, i.2), congrFun hy i.2⟩)
        (hx (lastSource, i.2))))

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in
/-- The translation `n y = neighbourTranslation X X'' y` is supported at the places conjugate to
`P`: multiplication by `star (idem P)`, the idempotent `j̄` of these places, fixes it. -/
lemma star_idem_smul_neighbourTranslation [Fact N.Prime] (y : X' → P → ZMod N) :
    star (idem P : 𝔸f E) • neighbourTranslation X X'' y = neighbourTranslation X X'' y := by
  ext1 ⟨i, a⟩
  rcases i with (i | i) | (i | i) <;>
    simp [neighbourTranslation, mul_left_comm _ (normNegOne (E := E) : 𝔸f E),
      star_idem_mul_star_residueOverN (y a)]

end Unitary

/-- Let the prime `N` be split as `P` and its conjugate, let `N = π π̄` with `π` a uniformiser on
`P` and a unit elsewhere, and let `κ` be row factors that are `1` or `δ`, where `δ` is `1` above `N`
(`IsScalingAtM`). Then every translation `n y` attached to residues `y` modulo `N` at `P` lies in
`neighbourLattice`, the image of the standard lattice under `(γ κ) ⊗ 1` for
`γ = neighbourMatrix X X'' P π`. -/
private lemma neighbourTranslation_mem_neighbourLattice {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (y : X' → P → ZMod N) : neighbourTranslation X X'' y ∈ neighbourLattice X' hπ hκ := by
  -- Write `-n y = γ x`. Then `γ x + n y = 0` is integral, so `x` is integral at the places
  -- conjugate to `P`, and `n y` is the image of the part of `-x` at these places.
  set γ : Gf E (PairIndex X X'' × X') :=
    kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ)
  obtain ⟨x, hx⟩ : ∃ x : PairIndex X X'' × X' → 𝔸f E, γ • x = -neighbourTranslation X X'' y :=
    MulAction.surjective γ (-neighbourTranslation X X'' y)
  let y₀ := neighbourResidues hP π x
  have hy₀ := neighbourResidues_spec hP hπ x
  have hx_box : x ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) :=
    ((hy₀ y).1 (by simp [γ, hx])).1
  have h_scaled : (fun i ↦ κ i.1 * (-(star (idem P) * x i))) = -(star (idem P : 𝔸f E) • x) :=
    funext fun i ↦ by simp [mul_left_comm (κ i.1), ← mul_assoc, hκ.star_idem_mul_apply hP i.1]
  refine ⟨fun i ↦ -(star (idem P) * x i), fun i ↦ neg_mem ?_, ?_⟩
  · rw [star_idem]
    exact mem_integralBox.1 hx_box i
  · -- `γ` is linear, so it commutes with multiplication by the idempotent.
    have h_comm : γ • star (idem P : 𝔸f E) • x = star (idem P : 𝔸f E) • γ • x :=
      mulVec_smul ..
    rw [DistribSMul.toAddMonoidHom_apply, latticeUnitary_smul, h_scaled, smul_neg, h_comm, hx,
      smul_neg, neg_neg, star_idem_smul_neighbourTranslation]

/-- Let `N = π π̄` with `π` a uniformiser on `P` and a unit elsewhere, and let `P` be disjoint from
its conjugate (`IsSplitSquarefree`). An adele is integral at `P` if its product with `idem P`,
which is `1` at `P` and `0` elsewhere, is integral. The matrices have rows indexed by
`PairIndex X X''`, with last indices `e` and `e''`, and columns by `X'`; `kroneckerOne` lets the
unitary `γ` (`neighbourUnitary`, with matrix `neighbourMatrix X X'' P π`) act on each column, and
`n y = neighbourTranslation X X'' y` has row `η ȳ / N` at `e` and `-ȳ / N` at `e''`, both
supported at the places conjugate to `P`. If `z` is integral at `P`, then so is `γ z + n y`: at
`P`, `γ` is integral and `n y` is `0`. -/
private lemma idem_mul_neighbour_add_translation_mem {π : (𝔸f E)ˣ} [DecidableEq X] [DecidableEq X'']
    [Fact N.Prime] (hπ : IsSplitSquarefree P (N : E) π)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : ∀ i : PairIndex X X'' × X', idem P * z i ∈ Ô E)
    (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    idem P * (kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • z +
      neighbourTranslation X X'' y) i ∈ Ô E := by
  have h_translation : idem P * neighbourTranslation X X'' y i = 0 := by
    simpa [← mul_assoc, idem_mul_star hπ.isConjDisjoint] using
      congrArg (idem P * ·) (congrFun (star_idem_smul_neighbourTranslation y) i).symm
  set c : 𝔸f E := idem P * z (lastSource, i.2) +
    (normNegOne (E := E) : 𝔸f E) * (idem P * z (lastTarget, i.2)) with hc
  have h_entry : idem P * (neighbourMatrix X X'' P π *ᵥ fun l ↦ z (l, i.2)) i.1 =
      idem P * z i + ((π : 𝔸f E) - 1) * c * neighbourAxis X X'' P i.1 := by
    rw [neighbourMatrix_mulVec, neighbourScale, hc]
    grind [idem_mul_self (P : Set (FinPlace E)), idem_mul_star hπ.isConjDisjoint]
  rw [Pi.add_apply, mul_add, h_translation, add_zero, kroneckerOne_smul, coe_neighbourUnitary,
    h_entry]
  exact add_mem (hz i) (mul_mem (mul_mem (sub_mem hπ.mem_integralAdeles (one_mem _))
    (add_mem (hz _) (mul_mem normNegOne_mem (hz _)))) (neighbourAxis_mem i.1))

/-- Residue of a lattice vector, read after applying the inverse lattice unitary. -/
noncomputable def neighbourTranslationResidue {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) : X' → P → ZMod N :=
  neighbourResidues hP π fun i ↦ κ i.1 * ((latticeUnitary X' hπ hκ)⁻¹ • x) i

/-- Let the prime `N` be split as `P` and its conjugate, let `N = π π̄` with `π` a uniformiser on
`P` and a unit elsewhere, and let `κ` be row factors that are `1` above `N` (`IsScalingAtM`). Above
`N` the translations `n y` represent `neighbourLattice` modulo its integral points: for each element
`x` there is exactly one family `y` of residues modulo `N` at `P` such that `x + n y` is integral at
`P` and its conjugate, the places above `N`. -/
private lemma neighbourTranslationResidue_spec {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ neighbourLattice X' hπ hκ) :
    ∀ y : X' → P → ZMod N, x + neighbourTranslation X X'' y ∈
      integralBox (PairIndex X X'' × X') (P : Set (FinPlace E)).conjClosure ↔
      neighbourTranslationResidue hP hπ hκ x = y := by
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  set z : PairIndex X X'' × X' → 𝔸f E := fun i ↦ κ i.1 * x₀ i with hz
  -- Above `N` the factors `κ` are `1`, so `z = κ x₀` is integral there.
  have hz_idem (i : PairIndex X X'' × X') : idem P * z i ∈ Ô E := by
    simpa only [hz, ← mul_assoc, hκ.idem_mul_apply hP] using mul_mem (idem_mem_Ô _) (hx₀ i)
  have hz_box : z ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) := by
    simpa only [mem_integralBox, hz, ← star_idem, ← mul_assoc, hκ.star_idem_mul_apply hP] using
      fun i ↦ mul_mem (star_mem_Ô (idem_mem_Ô _)) (hx₀ i)
  -- At the places conjugate to `P`, the sum `γ z + n y` is integral for exactly one family `y₀`.
  let y₀ := neighbourResidues hP π z
  have hy₀ := neighbourResidues_spec hP hπ z
  have h_iff (y : X' → P → ZMod N) :
      latticeUnitary X' hπ hκ • x₀ + neighbourTranslation X X'' y ∈
        integralBox (PairIndex X X'' × X') (P : Set (FinPlace E)).conjClosure ↔ y₀ = y := by
    -- At `P` the sum is integral, so only the conjugate places count.
    have h_conj : kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • z +
        neighbourTranslation X X'' y ∈ integralBox (PairIndex X X'' × X')
          (star ⁻¹' (P : Set (FinPlace E))) ↔ y₀ = y :=
      (hy₀ y).trans (and_iff_right hz_box)
    simp only [← h_conj, latticeUnitary_smul, ← hz, mem_integralBox, add_mul, ← star_idem,
      idem_conjClosure_eq_add_star hπ.isConjDisjoint,
      add_mem_cancel_left (idem_mul_neighbour_add_translation_mem hπ hz_idem y _)]
  intro y
  change _ ↔ neighbourTranslationResidue hP hπ hκ (latticeUnitary X' hπ hκ • x₀) = y
  simpa [neighbourTranslationResidue, y₀, hz] using h_iff y

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X'] in
/-- Under `hπ`, the translations `n y = neighbourTranslation X X'' y` are supported above `N`:
multiplication by the idempotent `idem` of `P` and its conjugate places fixes them. -/
lemma idem_conjClosure_smul_neighbourTranslation {π : (𝔸f E)ˣ} [Fact N.Prime]
    (hπ : IsSplitSquarefree P (N : E) π) (y : X' → P → ZMod N) :
    (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • neighbourTranslation X X'' y =
      neighbourTranslation X X'' y := by
  rw [← star_idem_smul_neighbourTranslation, smul_smul,
    idem_conjClosure_eq_add_star hπ.isConjDisjoint,
    add_mul, idem_mul_star hπ.isConjDisjoint, star_idem_mul_self, zero_add]

/-- The representative `n y + t`, where `n y = neighbourTranslation X X'' y` is attached to residues
`y` at `P` and `t` is the chosen representative of a class in `AwayLatticeQuotient`. -/
def neighbourCosetRep {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}
    [DecidableEq X] [DecidableEq X'']
    {hπ : IsSplitSquarefree P (N : E) π} {hκ : IsScalingAtM N β δ κ}
    (a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ) : PairIndex X X'' × X' → 𝔸f E :=
  neighbourTranslation X X'' a.1 + a.2.out.val

/-- Let `N` be prime, `IsSplitLevel P N`, `IsSplitSquarefree P (N : E) π` and
`IsScalingAtM N β δ κ`. Then `neighbourCosetRep a` lies in `neighbourLattice X' hπ hκ`, the image of
the standard lattice under `latticeUnitary`. -/
lemma neighbourCosetRep_mem_neighbourLattice {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ) :
      neighbourCosetRep a ∈ neighbourLattice X' hπ hκ :=
  add_mem (neighbourTranslation_mem_neighbourLattice hP hπ hκ a.1) a.2.out.property.1

/-- Subtracting the part above the level gives an element of the away lattice. -/
lemma awayRemainder_mem {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : z ∈ neighbourLattice X' hπ hκ) :
    z - (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • z ∈ awayLattice X' hπ hκ := by
  let e : 𝔸f E := idem (P : Set (FinPlace E)).conjClosure
  have h_above : e • z ∈ neighbourLattice X' hπ hκ := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨e • x, smul_mem_stdLattice (idem_mem_Ô _) hx, mulVec_smul ..⟩
  exact AddSubgroup.mem_inf.2 ⟨sub_mem hz h_above, sub_idem_smul_mem_vanishingAbove z⟩

/-- The quotient class of the part of a lattice vector away from the level. -/
noncomputable def awayRemainderClass {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : z ∈ neighbourLattice X' hπ hκ) :
    AwayLatticeQuotient X' hπ hκ :=
  QuotientAddGroup.mk (⟨z - (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • z,
    awayRemainder_mem hπ hκ hz⟩ : awayLattice X' hπ hκ)

/-- Let the prime `N` be split as `P` and its conjugate, let `N = π π̄` with `π` a uniformiser on
`P` and a unit elsewhere, and let `κ` be row factors that are `1` above `N` (`IsScalingAtM`). Then
each `z` in `neighbourLattice` differs by a matrix with integral entries (`stdLattice`) from
`neighbourCosetRep (y, q)` for exactly one pair `(y, q)`. Here `y` is a family of residues modulo
`N` at `P`, `q` is a class of lattice elements vanishing above `N` modulo integral ones, and
`neighbourCosetRep (y, q)` is `neighbourTranslation X X'' y` plus the chosen representative of
`q`. -/
lemma neighbourCosetRep_spec {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : z ∈ neighbourLattice X' hπ hκ) :
    ∀ a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ,
      z - neighbourCosetRep a ∈ stdLattice E (PairIndex X X'' × X') ↔
        a = (neighbourTranslationResidue hP hπ hκ (-z), awayRemainderClass hπ hκ hz) := by
  -- The part of `z` above `N` decides `y`; the part `z'` away from `N` decides the class `q`.
  set e : 𝔸f E := idem (P : Set (FinPlace E)).conjClosure
  let z' : awayLattice X' hπ hκ :=
    ⟨z - e • z, awayRemainder_mem hπ hκ hz⟩
  have hy (y : X' → P → ZMod N) :
      e • (-z + neighbourTranslation X X'' y) ∈ stdLattice E _ ↔
        neighbourTranslationResidue hP hπ hκ (-z) = y :=
    neighbourTranslationResidue_spec hP hπ hκ (neg_mem hz) y
  have h_iff (y : X' → P → ZMod N) (q : AwayLatticeQuotient X' hπ hκ) :
      z - neighbourCosetRep (y, q) ∈ stdLattice E _ ↔
        e • (-z + neighbourTranslation X X'' y) ∈ stdLattice E _ ∧ q = z' := by
    have h_part : e • (z - neighbourCosetRep (y, q)) =
      -(e • (-z + neighbourTranslation X X'' y)) := by
      rw [neighbourCosetRep, smul_sub, smul_add, mem_vanishingAbove.1 q.out.property.2, smul_add,
        smul_neg]
      abel
    have h_split : z - neighbourCosetRep (y, q) =
        -(e • (-z + neighbourTranslation X X'' y)) + (-q.out.val + (z - e • z)) := by
      rw [neighbourCosetRep, smul_add, smul_neg, idem_conjClosure_smul_neighbourTranslation hπ]
      abel
    have h_class : q = z' ↔ -q.out.val + (z - e • z) ∈ stdLattice E _ := by
      conv_lhs => rw [← q.out_eq', QuotientAddGroup.eq]
      rfl
    rw [h_class]
    refine ⟨fun h ↦ ?_, fun ⟨h_int, h_away⟩ ↦ ?_⟩
    · have h_neg : -(e • (-z + neighbourTranslation X X'' y)) ∈ stdLattice E _ :=
        by simpa only [← h_part] using smul_mem_stdLattice (idem_mem_Ô _) h
      rw [h_split, add_mem_cancel_left h_neg] at h
      exact ⟨neg_mem_iff.1 h_neg, h⟩
    · rw [h_split]
      exact add_mem (neg_mem h_int) h_away
  rintro ⟨y, q⟩
  rw [h_iff, hy, Prod.mk.injEq]
  exact and_congr eq_comm Iff.rfl

end

end ThetaLift.Seesaw
