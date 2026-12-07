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

/-!
# Lattices and indices for unitary neighbours

The neighbour matrices act on the standard lattice. Away from the level prime, the resulting
lattice intersection gives a bound on the quotient index.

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

section Vanishing

omit [WeilData E]

/-- The vectors that vanish at the places of `P` and at their conjugates. For a split level `N`
these are the places above `N`. -/
def vanishingAbove (ι : Type) (P : Finset (FinPlace E)) : AddSubgroup (ι → 𝔸f E) :=
  ((idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • AddMonoidHom.id (ι → 𝔸f E)).ker

lemma mem_vanishingAbove {ι : Type} {x : ι → 𝔸f E} :
    x ∈ vanishingAbove ι P ↔ (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x = 0 :=
  .rfl

lemma mulVec_mem_vanishingAbove {ι ι' : Type} {x : ι → 𝔸f E} [Fintype ι] (M : Matrix ι' ι (𝔸f E))
    (hx : x ∈ vanishingAbove ι P) : M *ᵥ x ∈ vanishingAbove ι' P := by
  rw [mem_vanishingAbove, ← mulVec_smul, mem_vanishingAbove.1 hx, mulVec_zero]

/-- The part of a vector off `P` and its conjugate vanishes at these places. -/
lemma sub_idem_smul_mem_vanishingAbove {ι : Type} (x : ι → 𝔸f E) :
    x - (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x ∈ vanishingAbove ι P := by
  rw [mem_vanishingAbove, smul_sub, smul_smul, idem_mul_self, sub_self]

end Vanishing

section Lattices

variable (X')
/-- The homomorphism `g ↦ g ⊗ 1`. Its values act on matrices with columns indexed by `X'` by left
multiplication with `g`. -/
def kroneckerOne (ι : Type) [Fintype ι] [DecidableEq ι] : Gf E ι →* Gf E (ι × X') :=
  (U.kroneckerHom (S := (1 : Matrix X' X' (𝔸f E))) (one_mul 1) (by simp)).comp
    (MonoidHom.inr (U (1 : Matrix X' X' (𝔸f E))) (Gf E ι))

/-- The unitary `(γ κ) ⊗ 1`. It carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to the lattice
that is the neighbour above `N` and has its rows scaled by `κ` elsewhere. -/
def latticeUnitary (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Gf E (PairIndex X X'' × X') :=
  kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ * scalingUnitary hκ)

/-- The image of the standard lattice under `latticeUnitary`. For a pair of edges it is the lattice
`zeroTermLattice` of their splitting, by `DoubleLiftData.zeroTermLattice_splitting_eq`. -/
def neighbourLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  (stdLattice E (PairIndex X X'' × X')).map
    (DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸f E) (latticeUnitary X' hπ hκ))

/-- The elements of the lattice that vanish above `N`. -/
def awayLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  neighbourLattice X' hπ hκ ⊓ vanishingAbove (PairIndex X X'' × X') P

/-- The classes of `awayLattice` modulo its integral points. Only the rows scaled by `δ` can fail
to be integral. -/
abbrev AwayLatticeQuotient (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Type :=
  awayLattice X' hπ hκ ⧸ (stdLattice E (PairIndex X X'' × X')).addSubgroupOf (awayLattice X' hπ hκ)

end Lattices

omit [WeilData E] in
/-- The matrix of `g ⊗ 1` is the Kronecker product of that of `g` with the identity. -/
private lemma coe_kroneckerOne {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) :
    (kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) =
      (g : Matrix ι ι (𝔸f E)) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by
  simp [kroneckerOne]

omit [WeilData E] in
/-- The action of `g ⊗ 1` on a matrix `x` multiplies each column of `x` by `g`. -/
lemma kroneckerOne_smul {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) (x : ι × X' → 𝔸f E)
    (i : ι × X') :
    (kroneckerOne X' ι g • x) i = ((g : Matrix ι ι (𝔸f E)) *ᵥ fun l : ι ↦ x (l, i.2)) i.1 := by
  change ((kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) *ᵥ x) i = _
  simp [coe_kroneckerOne, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

omit [WeilData E] in
/-- The element `scalingUnitary hκ ⊗ 1`, where `scalingUnitary hκ` is the diagonal matrix of the
factors `κ`, multiplies row `i.1` of a matrix `x` by `κ i.1`. -/
private lemma kroneckerOne_scalingUnitary_smul (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) (i : PairIndex X X'' × X') :
    (kroneckerOne X' (PairIndex X X'') (scalingUnitary hκ) • x) i = κ i.1 * x i := by
  rw [kroneckerOne_smul]
  exact mulVec_diagonal κ _ i.1

/-- At a level prime `N` split as `P` and its conjugate, the matrix of `latticeUnitary` is
`(diagonal κ * γ) ⊗ 1`, where `γ = neighbourMatrix X X'' P π`. -/
lemma coe_latticeUnitary (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    (latticeUnitary X' hπ hκ : Matrix (PairIndex X X'' × X') (PairIndex X X'' × X') (𝔸f E)) =
      (diagonal κ * neighbourMatrix X X'' P π) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by
  rw [latticeUnitary, coe_kroneckerOne, ← (commute_neighbourMatrix_diagonal hP hκ).eq]
  rfl

/-- Acting by `latticeUnitary` means scaling the rows by `κ`, then acting by `γ ⊗ 1`. -/
lemma latticeUnitary_smul (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) :
    latticeUnitary X' hπ hκ • x =
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) •
        fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by
  rw [latticeUnitary, map_mul, mul_smul, funext (kroneckerOne_scalingUnitary_smul hκ x)]

instance (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Fintype (AwayLatticeQuotient X' hπ hκ) := by
  -- The integral points have finite index in the whole lattice.
  refine AddSubgroup.fintypeOfIndexNeZero fun h_zero ↦ ?_
  exact relIndex_map_stdLattice_ne_zero (latticeUnitary X' hπ hκ)
    (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_left h_zero)

end Unitary

section AwayFromN

/-- Let `π` be split squarefree for `N` at `P`, and let `κ` be row factors that are `1` or a fixed
adele `δ` of norm one (`IsScalingAtM`). The unitary `latticeUnitary` is `(γ κ) ⊗ 1` for
`γ = neighbourMatrix X X'' P π`. On a matrix `x` that vanishes at `P` and its conjugate, where `γ`
acts trivially, it multiplies row `b` by `κ b`. -/
lemma latticeUnitary_smul_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    latticeUnitary X' hπ hκ • x = fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by
  have h_zero (i : PairIndex X X'' × X') : (idem P + star (idem P)) * x i = 0 := by
    simpa [← idem_conjClosure_eq_add_star hπ.isConjDisjoint] using
      congrFun (mem_vanishingAbove.1 hx) i
  have h_scale (i : PairIndex X X'' × X') : neighbourScale P π * x i = 0 := by
    grind [neighbourScale, h_zero i, idem_mul_self (P : Set (FinPlace E)),
      star_idem_mul_self (P : Set (FinPlace E)), idem_mul_star hπ.isConjDisjoint]
  ext1 i
  simp only [latticeUnitary_smul, kroneckerOne_smul, coe_neighbourUnitary, neighbourMatrix_mulVec]
  grind [h_scale (lastSource, i.2), h_scale (lastTarget, i.2)]

/-- Let `π` be split squarefree for `N` at `P`. Let `κ` be row factors that are `1` or a fixed adele
`δ` of norm one, with denominators bounded by `β` and `β̄` (`IsScalingAtM`). Off `P` and its
conjugate, `neighbourLattice` is the standard lattice with its rows scaled by `κ`: a matrix `x` that
vanishes at `P` and its conjugate lies in it if and only if `κ⁻¹ x = κ̄ x` has integral entries. -/
private lemma mem_neighbourLattice_iff_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    x ∈ neighbourLattice X' hπ hκ ↔ ∀ i : PairIndex X X'' × X', star (κ i.1) * x i ∈ Ô E := by
  -- The matrix `x` is the image of `κ̄ x`.
  have h_vanish : (fun i ↦ star (κ i.1) * x i) ∈ vanishingAbove (PairIndex X X'' × X') P :=
    funext fun i ↦ (mul_left_comm _ _ _).trans (mul_eq_zero_of_right _ (congrFun hx i))
  have h_image : latticeUnitary X' hπ hκ • (fun i ↦ star (κ i.1) * x i) = x := by
    simp only [latticeUnitary_smul_of_mem_vanishingAbove hπ hκ h_vanish, ← mul_assoc,
      hκ.apply_mul_star_eq_one, one_mul]
  refine ⟨fun ⟨x₀, hx₀, h_eq⟩ i ↦ ?_, fun h ↦ ⟨_, h, h_image⟩⟩
  obtain rfl : x₀ = fun i ↦ star (κ i.1) * x i :=
    MulAction.injective (latticeUnitary X' hπ hκ) (h_eq.trans h_image.symm)
  exact hx₀ i

/-- Let `π` be split squarefree for `N` at `P`, and let `κ` be row factors of norm one with
denominator at most `β` in the first block and `β̄` in the second (`IsScalingAtM`). An element of
`awayLattice`, the part of `neighbourLattice` that vanishes at `P` and its conjugate, is `κ` times
an integral matrix. So its rows, times `β` in the first block and `β̄` in the second, are integral
at every place, in particular at those not dividing `n`, as `weightedTranslations n` asks. -/
lemma awayLattice_le_weightedTranslations {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) (n : ℕ) :
    awayLattice X' hπ hκ ≤
      weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1 := by
  rintro x ⟨hx, hx_zero⟩ i w -
  have h_eq : selfOrConj β i.1 * x i = selfOrConj β i.1 * κ i.1 * (star (κ i.1) * x i) := by
    linear_combination -(selfOrConj β i.1 * x i) * hκ.apply_mul_star_eq_one i.1
  rw [h_eq]
  exact mem_Ô.1 (mul_mem (hκ.selfOrConj_mul_mem i.1)
    ((mem_neighbourLattice_iff_of_mem_vanishingAbove hπ hκ hx_zero).1 hx i)) w

/-- Let `π` be split squarefree for `N` at `P` (`IsSplitSquarefree`): `N = π π̄`, `π` is a
uniformiser on `P` and a unit elsewhere, and `P` does not meet its conjugate. Let `κ` be row factors
that are `1` or a fixed adele `δ`, with denominator at most `β̄` (`IsScalingAtM`). The matrices have
rows indexed by `PairIndex X X''`, the basis indices of a sum of two definite spaces, and columns
indexed by `X'`. The group `awayLattice` consists of the matrices in `neighbourLattice` that vanish
at `P` and its conjugate. `AwayLatticeQuotient` is its quotient by the matrices all of whose entries
lie in the integral adeles `Ô E`. The order of this quotient divides the number of such matrices
with entries in `Ô E ⧸ (β)`. -/
lemma card_awayLatticeQuotient_dvd {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Fintype.card (AwayLatticeQuotient X' hπ hκ) ∣
      Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β}) := by
  -- Reduce the conjugate of `κ̄ x` modulo `β`. If it is `0`, then `x` is `β̄ κ` times an integral
  -- matrix, hence integral.
  have h_int (x : awayLattice X' hπ hκ) (i : PairIndex X X'' × X') :
      star (κ i.1) * x.val i ∈ Ô E :=
    (mem_neighbourLattice_iff_of_mem_vanishingAbove hπ hκ x.property.2).1 x.property.1 i
  let reduction : awayLattice X' hπ hκ →+ PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β} :=
    AddMonoidHom.mk' (fun x i ↦ Ideal.Quotient.mk _ (star ⟨_, h_int x i⟩)) fun x y ↦ by
      ext i
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (by simp [mul_add]))
  have h_ker : reduction.ker ≤
      (stdLattice E (PairIndex X X'' × X')).addSubgroupOf (awayLattice X' hπ hκ) := by
    intro x hx i
    obtain ⟨z, hz⟩ : ∃ z : Ô E, star ⟨_, h_int x i⟩ = β * z :=
      (Ideal.Quotient.eq_zero_iff_dvd β _).1 (congrFun hx i)
    have hz_coe : star (star (κ i.1) * x.val i) = (β : 𝔸f E) * z := congrArg Subtype.val hz
    have hx_eq : x.val i = star (β : 𝔸f E) * κ i.1 * star (z : 𝔸f E) := by
      rw [mul_comm _ (κ i.1), mul_assoc, ← star_mul', ← hz_coe, star_star, ← mul_assoc,
        hκ.apply_mul_star_eq_one, one_mul]
    change x.val i ∈ Ô E
    rw [hx_eq]
    exact mul_mem (hκ.star_mul_mem i.1) (star_mem_Ô z.property)
  rw [← Nat.card_eq_fintype_card]
  exact (AddSubgroup.dvd_index_map _ h_ker).trans (AddSubgroup.index_dvd_card _)

end AwayFromN

end

end ThetaLift.Seesaw
