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

/-!
# Unitary neighbour matrices

The denominator conditions and the split level determine the neighbour matrices, their
unitarity, and their relations with the diagonal scaling matrices.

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

section Denominators

open NumberField

variable {E n n₀ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {q : ℕ}

/-- The group `weightedTranslations q d` consists of the vectors `y` with denominators `d` away from
`q`: for every index `i` and every place `w` not dividing `q` one has `v (d i w) * v (y i w) ≤ 1`.
The adjoint of an integral matrix `M` maps this group to the one for `d'`, provided that `M i j`
vanishes at the conjugate place `star w` whenever `d i` and `d' j` have different valuations at
`w`. -/
lemma conjTranspose_mulVec_mem_weightedTranslations {M : Matrix n n₀ (𝔸f E)}
    (hM_int : IsIntMatrix (Ô E) M) {d y : n → 𝔸f E} {d' : n₀ → 𝔸f E}
    (hy : y ∈ weightedTranslations q d) (hM_zero : ∀ (i : n) (j : n₀) (w : FinPlace E),
      v (d i w) ≠ v (d' j w) → M i j (star w) = 0) :
    Mᴴ *ᵥ y ∈ weightedTranslations q d' := by
  -- `Mᴴ y` is the sum over the rows `i` of the conjugate of row `i` times `y i`.
  have h_rows : Mᴴ *ᵥ y = ∑ i, fun j ↦ star (M i j) * y i :=
    funext fun j ↦ by simp [mulVec, dotProduct]
  rw [h_rows]
  refine sum_mem fun i _ ↦ mem_weightedTranslations.2 fun j w hw ↦ ?_
  by_cases h_val : v (d i w) = v (d' j w)
  · calc v (d' j w) * v ((star (M i j) * y i) w)
        = v (M i j (star w)) * (v (d i w) * v (y i w)) := by simp [h_val, mul_left_comm]
      _ ≤ 1 :=
        mul_le_one' (mem_Ô.1 (hM_int i j) (star w)) (mem_weightedTranslations.1 hy i w hw)
  · simp [hM_zero i j w h_val]

end Denominators

open PairIndex

section Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E]

/-- The gluing conditions on a vector `x` of `X⁻ ⊕ X''` and an adele `c`, which in the application
is the coefficient of an isotropic vector: `x` is integral except at `e` and `e''`, where it has
denominator at most `π̄`, and its entries there, divided by `π`, are congruent to `c` and `η̄ c`. -/
structure IsNeighbourVector (π : (𝔸f E)ˣ) (δ c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : Prop where
  /-- The coefficient `c` is unchanged by `δ`. -/
  mul_coeff : δ * c = c
  /-- The entries other than those at `e` and `e''` are integral. -/
  mem_of_ne (i : PairIndex X X'') (h_source : i ≠ lastSource) (h_target : i ≠ lastTarget) :
    x i ∈ Ô E
  /-- All entries have denominator at most `π̄`. -/
  star_mul_mem (i : PairIndex X X'') : star (π : 𝔸f E) * x i ∈ Ô E
  /-- The entry at `e`, divided by `π`, differs from `c` by an integral adele. -/
  sub_source_mem : c - ↑π⁻¹ * x lastSource ∈ Ô E
  /-- The entry at `e''`, divided by `π`, differs from `η̄ c` by an integral adele, where `η` is the
  unit `normNegOne` of norm `-1`. -/
  sub_target_mem : star (normNegOne (E := E) : 𝔸f E) * c - ↑π⁻¹ * x lastTarget ∈ Ô E

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

variable (X X'') (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ)

/-- The vector `ρ = e + η̄ j̄ e''`, where `j` is the idempotent of `P` and `η` the unit of norm
`-1`. It is `e` except at the places conjugate to `P`, where it is `e + η̄ e''`. It has norm one
when `P` is disjoint from its conjugate. -/
def neighbourAxis : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ 1) ⊕ᵥ (0 ⊕ᵥ fun _ ↦ star ((normNegOne (E := E) : 𝔸f E) * idem P))

/-- The adele `A` such that, when `P` is disjoint from its conjugate, `1 + A` is `π` at `P`, `π̄⁻¹`
at the conjugate places and `1` elsewhere. -/
def neighbourScale : 𝔸f E :=
  idem P * ((π : 𝔸f E) - 1) + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)

/-- The matrix `γ = 1 + A ρ ρ*`. When `P` is disjoint from its conjugate, so that `ρ` has norm one,
it scales `ρ` by `1 + A` and fixes its orthogonal complement; its columns then span a neighbour at
`N` of the standard lattice. -/
def neighbourMatrix : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E) :=
  1 + neighbourScale P π • vecMulVec (neighbourAxis X X'' P) (star (neighbourAxis X X'' P))

/-- The coefficient of the isotropic vector that goes with each column of `neighbourMatrix`; it is
zero except for the columns of `e` and `e''`. -/
def neighbourCoeff : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * star (idem P)) ⊕ᵥ
    (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * ((normNegOne (E := E) : 𝔸f E) * idem P))

/-- The translation `n y` attached to residues `y` at `P`: the matrix with row `η ȳ / N` at `e`,
row `-ȳ / N` at `e''` and zero elsewhere. It is supported at the places conjugate to `P`. -/
def neighbourTranslation {P : Finset (FinPlace E)} {N : ℕ} (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') : 𝔸f E :=
  Sum.elim (0 ⊕ᵥ fun _ ↦ (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2)))
    (0 ⊕ᵥ fun _ ↦ -star (residueOverN (y i.2))) i.1

end Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

section Relations

omit [WeilData E] [Fintype X] [Fintype X'] [Fintype X'']

/-- The matrix that scales a unit vector `ρ` by a factor `1 + A` of norm one and fixes its
orthogonal complement is unitary. -/
lemma conjTranspose_mul_one_add_smul_vecMulVec {R n : Type*} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {ρ : n → R} {A : R} (hρ : star ρ ⬝ᵥ ρ = 1) (hA : star (1 + A) * (1 + A) = 1) :
    (1 + A • vecMulVec ρ (star ρ))ᴴ * (1 + A • vecMulVec ρ (star ρ)) = 1 := by
  -- The projection `Q = ρ ρ*` is hermitian and idempotent.
  set Q : Matrix n n R := vecMulVec ρ (star ρ) with hQ
  have h_adj : Qᴴ = Q := by rw [hQ, conjTranspose_vecMulVec, star_star]
  have h_sq : Q * Q = Q := by rw [hQ, vecMulVec_mul_vecMulVec, hρ, one_smul]
  have h_sum : star A + A + star A * A = 0 := by grind [star_one]
  calc (1 + A • Q)ᴴ * (1 + A • Q)
    _ = 1 + (star A + A + star A * A) • Q := by
      simp [h_adj, add_mul, mul_add, smul_smul, h_sq, add_smul, add_assoc, mul_comm]
    _ = 1 := by simp [h_sum]

open AutomorphicForm.Seesaw.IsSplitSquarefree in
lemma _root_.AutomorphicForm.Seesaw.IsSplitSquarefree.isConjDisjoint (hπ : IsSplitSquarefree P (N : E) π) :
    Set.IsConjDisjoint (P : Set (FinPlace E)) :=
  Set.disjoint_left.2 hπ.star_notMem

open AutomorphicForm.Seesaw.IsSplitSquarefree in
lemma _root_.AutomorphicForm.Seesaw.IsSplitSquarefree.natCast_eq_mul_star (hπ : IsSplitSquarefree P (N : E) π) :
    (N : 𝔸f E) = π * star (π : 𝔸f E) := by
  simpa using hπ.algebraMap_eq_mul_star

open AutomorphicForm.Seesaw.IsSplitSquarefree in
lemma _root_.AutomorphicForm.Seesaw.IsSplitSquarefree.mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    (π : 𝔸f E) ∈ Ô E := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [hπ.v_apply]
  split_ifs
  exacts [(WithZero.exp_le_exp.2 (by simp)).trans_eq WithZero.exp_zero, le_rfl]

open AutomorphicForm.Seesaw.IsSplitSquarefree in
lemma _root_.AutomorphicForm.Seesaw.IsSplitSquarefree.star_mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) ∈ Ô E :=
  star_mem_Ô hπ.mem_integralAdeles

open AutomorphicForm.Seesaw.IsSplitSquarefree in
/-- If `π` is a uniformiser on `P` and a unit elsewhere, then `π⁻¹` is integral off `P`. -/
lemma _root_.AutomorphicForm.Seesaw.IsSplitSquarefree.one_sub_idem_mul_inv_mem (hπ : IsSplitSquarefree P (N : E) π) :
    (1 - idem P) * (↑π⁻¹ : 𝔸f E) ∈ Ô E := by
  rw [← idem_compl, idem_mul_mem_Ô]
  intro w (hw : w ∉ P)
  simp [idele_inv_apply_and_ne_zero, hπ.v_apply, hw]

lemma star_idem_mul_self (S : Set (FinPlace E)) :
    star (idem S) * star (idem S) = (star (idem S) : 𝔸f E) := by
  rw [← star_mul', idem_mul_self]

lemma star_mul_star_inv (π : (𝔸f E)ˣ) : star (π : 𝔸f E) * star (↑π⁻¹ : 𝔸f E) = 1 := by
  rw [← star_mul', π.mul_inv, star_one]

/-- Every scaling factor has norm one. -/
lemma IsScalingAtM.apply_mul_star_eq_one (hκ : IsScalingAtM N β δ κ) (i : PairIndex X X'') :
    κ i * star (κ i) = 1 := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.mul_star_self_eq_one]

/-- If the places above `N` are `P` and its conjugate, the scaling adele `δ`, which is `1` above
`N`, is `1` at `P`. -/
lemma IsScalingAtM.idem_mul (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : idem P * δ = idem P := by
  ext w
  by_cases hw : w ∈ P <;> simp [hw, hκ.apply_eq_one, hP.natCast_mem_iff]

/-- If the places above `N` are `P` and its conjugate, the scaling adele `δ`, which is `1` above
`N`, is `1` at the places conjugate to `P`. -/
private lemma IsScalingAtM.star_idem_mul (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : star (idem P) * δ = star (idem P) := by
  rw [star_idem]
  ext w
  by_cases hw : star w ∈ P
  · simp [hκ.apply_eq_one w ((hP.natCast_mem_iff w).2 (Or.inr hw))]
  · simp [hw]

/-- Let `N = π π̄` with `π` a uniformiser on `P` and a unit elsewhere, and let `P` be disjoint from
its conjugate (`IsSplitSquarefree`). The adele `A = neighbourScale P π`, which is `π - 1` at `P`,
`π̄⁻¹ - 1` at the conjugate places and `0` elsewhere, has denominator at most `π̄`: the product
`π̄ A` is integral. -/
private lemma star_mul_neighbourScale_mem (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) * neighbourScale P π ∈ Ô E := by
  have h_eq : star (π : 𝔸f E) * neighbourScale P π =
      star (π : 𝔸f E) * (idem P * (π : 𝔸f E) - idem P - star (idem P)) + star (idem P) := by
    rw [neighbourScale]
    linear_combination star (idem P) * star_mul_star_inv π
  have hj : idem P ∈ Ô E := idem_mem_Ô _
  rw [h_eq]
  exact add_mem (mul_mem hπ.star_mem_integralAdeles
    (sub_mem (sub_mem (mul_mem hj hπ.mem_integralAdeles) hj) (star_mem_Ô hj))) (star_mem_Ô hj)

/-- The adele `neighbourScale P π` vanishes at each place outside `P` and its conjugate. -/
private lemma neighbourScale_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) :
    evalAt w (neighbourScale P π) = 0 := by
  simp [neighbourScale, star_idem, hw, hw_star]

end Relations

section Entries

omit [Fintype X] [Fintype X'] [Fintype X'']

omit [WeilData E] in
/-- Let `π` be split squarefree for `N` at the finite set of places `P` (`IsSplitSquarefree`):
`N = π π̄`, the idele `π` is a uniformiser at each place of `P` and a unit at all others, and no
place of `P` has its conjugate in `P`. For `A = neighbourScale P π` the adele `1 + A`, which is `π`
at `P`, `π̄⁻¹` at the conjugate places and `1` elsewhere, has norm one: its product with its own
conjugate is `1`. -/
private lemma star_one_add_neighbourScale_mul (hπ : IsSplitSquarefree P (N : E) π) :
    star (1 + neighbourScale P π) * (1 + neighbourScale P π) = 1 := by
  -- For an idempotent `e`, the map `u ↦ 1 + e (u - 1)` takes inverses to inverses.
  have h_inv {e u u' : 𝔸f E} (he : e * e = e) (hu : u * u' = 1) :
      (1 + e * (u - 1)) * (1 + e * (u' - 1)) = 1 := by
    linear_combination (u - 1) * (u' - 1) * he + e * hu
  have h_factor : 1 + neighbourScale P π =
      (1 + idem P * ((π : 𝔸f E) - 1)) * (1 + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)) := by
    rw [neighbourScale]
    linear_combination
      -((π : 𝔸f E) - 1) * (star (↑π⁻¹ : 𝔸f E) - 1) * idem_mul_star hπ.isConjDisjoint
  calc star (1 + neighbourScale P π) * (1 + neighbourScale P π)
    _ = (1 + idem P * ((π : 𝔸f E) - 1)) * (1 + idem P * ((↑π⁻¹ : 𝔸f E) - 1)) *
        ((1 + star (idem P) * (star (π : 𝔸f E) - 1)) *
          (1 + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1))) := by
      simp only [h_factor, star_add, star_sub, star_mul', star_one, star_star]
      ring
    _ = 1 := by simp [h_inv, idem_mul_self, star_idem_mul_self, π.mul_inv, star_mul_star_inv π]

lemma normNegOne_mem : (normNegOne (E := E) : 𝔸f E) ∈ Ô E :=
  SetLike.coe_mem _

lemma neighbourAxis_mem (i : PairIndex X X'') : neighbourAxis X X'' P i ∈ Ô E := by
  rcases i with (i | i) | (i | i) <;>
    simp [neighbourAxis, zero_mem, one_mem, star_mem_Ô, mul_mem, idem_mem_Ô]

/-- The entries of `γ = 1 + A ρ ρ*`, where `A = neighbourScale P π` and
`ρ = neighbourAxis X X'' P`. -/
private lemma neighbourMatrix_apply [DecidableEq X] [DecidableEq X''] (i m : PairIndex X X'') :
    neighbourMatrix X X'' P π i m = (if i = m then 1 else 0) +
      neighbourScale P π * (neighbourAxis X X'' P i * star (neighbourAxis X X'' P m)) := by
  simp [neighbourMatrix, vecMulVec_apply, one_apply]

/-- Off `P` and its conjugate, `γ = neighbourMatrix X X'' P π` is the identity. -/
lemma neighbourMatrix_apply_of_notMem [DecidableEq X] [DecidableEq X'']
    {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) (i m : PairIndex X X'') :
    evalAt w (neighbourMatrix X X'' P π i m) = if i = m then 1 else 0 := by
  rw [neighbourMatrix_apply, map_add, map_mul, neighbourScale_apply_of_notMem hw hw_star]
  split_ifs <;> simp

/-- The coefficient `neighbourCoeff X X'' P π m` attached to each column `m` of `neighbourMatrix`
has component `0` at every place `w` outside `P` and its conjugate. -/
lemma neighbourCoeff_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P)
    (m : PairIndex X X'') : evalAt w (neighbourCoeff X X'' P π m) = 0 := by
  rcases m with (m | m) | (m | m) <;>
    simp only [neighbourCoeff, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, map_mul,
      neighbourScale_apply_of_notMem hw hw_star, zero_mul]

/-- Let `P` and its conjugates be the places above the prime `N` (`IsSplitLevel`). Let `δ` be the
scaling adele of `IsScalingAtM`, which is `1` above `N`. Then multiplying by `δ` does not change the
coefficient `neighbourCoeff X X'' P π m` of the isotropic vector that goes with column `m` of
`neighbourMatrix`. -/
private lemma mul_neighbourCoeff (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (m : PairIndex X X'') :
    δ * neighbourCoeff X X'' P π m = neighbourCoeff X X'' P π m := by
  have h_scale : δ * neighbourScale P π = neighbourScale P π := by
    rw [neighbourScale]
    linear_combination ((π : 𝔸f E) - 1) * hκ.idem_mul hP +
      (star (↑π⁻¹ : 𝔸f E) - 1) * hκ.star_idem_mul hP
  rcases m with (m | m) | (m | m) <;> simp [neighbourCoeff, ← mul_assoc, h_scale]

/-- Let `π` be split squarefree for `N` at `P`: `N = π π̄`, `π` is a uniformiser on `P` and a unit
elsewhere, and `P` does not meet its conjugate. The matrix `γ = neighbourMatrix X X'' P π` is
`1 + A ρ ρ*`, with rows and columns indexed by the bases of two spaces with last vectors `e`
(index `lastSource`) and `e''` (index `lastTarget`); here `A = neighbourScale P π`,
`j = idem P` is `1` at `P` and `0` elsewhere, `η = normNegOne` has norm `-1`, and
`ρ = e + η̄ j̄ e''`. The adele `neighbourCoeff X X'' P π m` is `A π⁻¹ j̄` for the column of `e`,
`A π⁻¹ η j` for that of `e''` and `0` for the others. This lemma computes it minus `π⁻¹` times
the entry `γ lastSource m`: it is `-ϖ` if `m` is the index of `e` and `0` otherwise, where
`ϖ = j + (1 - j) π⁻¹` is `1` at `P` and `π⁻¹` elsewhere. -/
private lemma neighbourCoeff_sub_lastSource [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (m : PairIndex X X'') :
    neighbourCoeff X X'' P π m - (↑π⁻¹ : 𝔸f E) * neighbourMatrix X X'' P π lastSource m =
      -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) * if lastSource = m then 1 else 0 := by
  let π' : 𝔸f E := ↑π⁻¹
  have h_corner : neighbourScale P π * π' * star (idem P) - π' * (1 + neighbourScale P π) =
      -(idem P + (1 - idem P) * π') := by
    -- Off the places conjugate to `P`, the adele `A` is `π - 1` at `P` and `0` elsewhere.
    have hA_off : neighbourScale P π * (1 - star (idem P)) = idem P * ((π : 𝔸f E) - 1) := by
      rw [neighbourScale]
      linear_combination (1 - (π : 𝔸f E)) * idem_mul_star hπ.isConjDisjoint +
        (1 - star π') * star_idem_mul_self (P : Set (FinPlace E))
    linear_combination -π' * hA_off - idem P * π.mul_inv
  rw [neighbourMatrix_apply]
  rcases m with (m | m) | (m | m)
  case inl.inr => simpa [neighbourCoeff, neighbourAxis] using h_corner
  all_goals simp [neighbourCoeff, neighbourAxis, mul_assoc, mul_left_comm]

/-- Let `π` be split squarefree for `N` at `P`: `N = π π̄`, `π` is a uniformiser on `P` and a unit
elsewhere, and `P` does not meet its conjugate. The matrix `γ = neighbourMatrix X X'' P π` is
`1 + A ρ ρ*`, with rows and columns indexed by the bases of two spaces with last vectors `e`
(index `lastSource`) and `e''` (index `lastTarget`); here `A = neighbourScale P π`,
`j = idem P` is `1` at `P` and `0` elsewhere, `η = normNegOne` has norm `-1`, and
`ρ = e + η̄ j̄ e''`. The adele `neighbourCoeff X X'' P π m` is `A π⁻¹ j̄` for the column of `e`,
`A π⁻¹ η j` for that of `e''` and `0` for the others. This lemma computes `η̄` times it minus
`π⁻¹` times the entry `γ lastTarget m`: it is `-ϖ` if `m` is the index of `e''` and `0`
otherwise, where `ϖ = j + (1 - j) π⁻¹` is `1` at `P` and `π⁻¹` elsewhere. -/
private lemma star_normNegOne_mul_neighbourCoeff_sub_lastTarget [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (m : PairIndex X X'') :
    star (normNegOne (E := E) : 𝔸f E) * neighbourCoeff X X'' P π m -
        (↑π⁻¹ : 𝔸f E) * neighbourMatrix X X'' P π lastTarget m =
      -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) * if lastTarget = m then 1 else 0 := by
  let η : 𝔸f E := normNegOne (E := E)
  let π' : 𝔸f E := ↑π⁻¹
  have h_corner : star η * (neighbourScale P π * π' * (η * idem P)) -
      π' * (1 + neighbourScale P π * (star η * star (idem P) * (η * idem P))) =
      -(idem P + (1 - idem P) * π') := by
    -- At `P` the adele `neighbourScale P π` is `π - 1`.
    have hA_on : neighbourScale P π * idem P = idem P * ((π : 𝔸f E) - 1) := by
      rw [neighbourScale]
      linear_combination ((π : 𝔸f E) - 1) * idem_mul_self (P : Set (FinPlace E)) +
        (star π' - 1) * idem_mul_star hπ.isConjDisjoint
    linear_combination
      neighbourScale P π * π' * idem P * star_normNegOne_mul_self (E := E) -
        π' * neighbourScale P π * (star η * η) * idem_mul_star hπ.isConjDisjoint -
        π' * hA_on - idem P * π.mul_inv
  rw [neighbourMatrix_apply]
  rcases m with (m | m) | (m | m)
  case inr.inr => simpa [neighbourCoeff, neighbourAxis] using h_corner
  all_goals simp [neighbourCoeff, neighbourAxis, mul_assoc, mul_left_comm]

/-- The coefficients of the isotropic vector are supported above `N`. -/
lemma idem_conjClosure_mul_neighbourCoeff (hπ : IsSplitSquarefree P (N : E) π)
    (m : PairIndex X X'') :
    idem (P : Set (FinPlace E)).conjClosure * neighbourCoeff X X'' P π m =
      neighbourCoeff X X'' P π m := by
  rw [idem_conjClosure_eq_add_star hπ.isConjDisjoint]
  rcases m with (m | m) | (m | m) <;>
    simp only [neighbourCoeff, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;>
    grind [idem_mul_self (P : Set (FinPlace E)), star_idem_mul_self (P : Set (FinPlace E)),
      idem_mul_star hπ.isConjDisjoint]

/-- Suppose that the places above the prime `N` are `P` and its conjugate, that `N = π π̄` with `π`
a uniformiser on `P` and a unit elsewhere, and that `κ` are factors `1` or `δ` for an adele `δ` of
norm one that is `1` above `N`, with the denominators bounded by `β` and `β̄` (`IsScalingAtM`). Let
`x` be column `m` of `γ = neighbourMatrix X X'' P π = 1 + A ρ ρ*` and `c` its coefficient
`neighbourCoeff`. Then `δ c = c`; `x` is integral except at `e` and `e''`; all of `π̄ x` is
integral; and `c - π⁻¹ x_e` and `η̄ c - π⁻¹ x_e''` are integral, with `η = normNegOne` of norm `-1`.
These are the conditions `IsNeighbourVector`. -/
lemma isNeighbourVector_col_neighbourMatrix [DecidableEq X] [DecidableEq X'']
    (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) (m : PairIndex X X'') :
    IsNeighbourVector π δ (neighbourCoeff X X'' P π m) ((neighbourMatrix X X'' P π).col m) := by
  have h_one (i : PairIndex X X'') : (if i = m then 1 else 0) ∈ Ô E := by
    split_ifs <;> simp [one_mem, zero_mem]
  have hϖ_mem : -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) ∈ Ô E :=
    neg_mem (add_mem (idem_mem_Ô _) hπ.one_sub_idem_mul_inv_mem)
  have h_entry (i : PairIndex X X'') : (neighbourMatrix X X'' P π).col m i =
      (if i = m then 1 else 0) +
        neighbourScale P π * (neighbourAxis X X'' P i * star (neighbourAxis X X'' P m)) :=
    neighbourMatrix_apply i m
  refine
    { mul_coeff := mul_neighbourCoeff hP hκ m
      mem_of_ne := fun i hi_source hi_target ↦ ?_
      star_mul_mem := fun i ↦ ?_
      sub_source_mem := ?_
      sub_target_mem := ?_ }
  · have h_axis : neighbourAxis X X'' P i = 0 := by
      rcases i with (i | i) | (i | i) <;> simp_all [neighbourAxis]
    simpa [neighbourMatrix_apply, h_axis] using h_one i
  · rw [h_entry, mul_add, ← mul_assoc]
    exact add_mem (mul_mem hπ.star_mem_integralAdeles (h_one i))
      (mul_mem (star_mul_neighbourScale_mem hπ)
      (mul_mem (neighbourAxis_mem i) (star_mem_Ô (neighbourAxis_mem m))))
  · rw [Matrix.col_apply, neighbourCoeff_sub_lastSource hπ]
    exact mul_mem hϖ_mem (h_one _)
  · rw [Matrix.col_apply, star_normNegOne_mul_neighbourCoeff_sub_lastTarget hπ]
    exact mul_mem hϖ_mem (h_one _)

end Entries

/-- The inner product of `ρ = e + η̄ j̄ e''` with a vector `x` is the sum of the entry at `e` and
`η j` times the entry at `e''`, where `j` is the idempotent of `P` and `η` the unit of norm `-1`. -/
private lemma star_neighbourAxis_dotProduct (x : PairIndex X X'' → 𝔸f E) :
    star (neighbourAxis X X'' P) ⬝ᵥ x =
      x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget := by
  simp [neighbourAxis, dotProduct, Fintype.sum_sum_type]

/-- The vector `ρ = neighbourAxis X X'' P` satisfies `star ρ ⬝ᵥ ρ = 1` when `π` is a split
squarefree idele for `N` at `P` (`hπ`), so that `P` is disjoint from its conjugate. -/
lemma star_neighbourAxis_dotProduct_self (hπ : IsSplitSquarefree P (N : E) π) :
    star (neighbourAxis X X'' P) ⬝ᵥ neighbourAxis X X'' P = 1 := by
  rw [star_neighbourAxis_dotProduct]
  simp only [neighbourAxis, Sum.elim_inl, Sum.elim_inr, star_mul']
  -- The product at `e''` has the factor `j j̄ = 0`.
  grind [idem_mul_star hπ.isConjDisjoint]

/-- Multiplication by `γ = neighbourMatrix X X'' P π` adds to a vector `x` the multiple `A ⟨ρ, x⟩ ρ`
of `ρ`. Here `A` is `neighbourScale P π`, `ρ` is `neighbourAxis X X'' P`, and `⟨ρ, x⟩ = x
lastSource + normNegOne * idem P * x lastTarget`. -/
lemma neighbourMatrix_mulVec [DecidableEq X] [DecidableEq X'']
    (x : PairIndex X X'' → 𝔸f E) (i : PairIndex X X'') :
    (neighbourMatrix X X'' P π *ᵥ x) i = x i + neighbourScale P π *
      (x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget) *
        neighbourAxis X X'' P i := by
  simp [neighbourMatrix, add_mulVec, smul_mulVec, vecMulVec_mulVec, star_neighbourAxis_dotProduct,
    mul_comm, mul_left_comm]

variable (X X'') in
/-- The matrix `γ` (`neighbourMatrix`) as a finite point of the unitary group, for a split
squarefree idele `π` for `N` at `P`. -/
def neighbourUnitary [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (neighbourMatrix X X'' P π) <| by
    rw [mul_one]
    exact conjTranspose_mul_one_add_smul_vecMulVec (star_neighbourAxis_dotProduct_self hπ)
      (star_one_add_neighbourScale_mul hπ)

/-- The matrix of `neighbourUnitary` is `γ`. -/
lemma coe_neighbourUnitary [DecidableEq X] [DecidableEq X''] (hπ : IsSplitSquarefree P (N : E) π) :
    (neighbourUnitary X X'' hπ : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E)) =
      neighbourMatrix X X'' P π :=
  rfl

omit [Fintype X] [Fintype X''] [WeilData E] in
/-- If `N` is prime, `P` is a split level for `N` (`IsSplitLevel P N`) and `κ` satisfies
`IsScalingAtM N β δ κ`, then each factor `κ i` is `1` at the places of `P`:
`idem P * κ i = idem P`. -/
lemma IsScalingAtM.idem_mul_apply (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : idem P * κ i = idem P := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.idem_mul hP]

omit [Fintype X] [Fintype X''] [WeilData E] in
/-- If `N` is prime, `P` is a split level for `N` (`IsSplitLevel P N`) and `κ` satisfies
`IsScalingAtM N β δ κ`, then each factor `κ i` is `1` at the places conjugate to `P`:
`star (idem P) * κ i = star (idem P)`. -/
lemma IsScalingAtM.star_idem_mul_apply (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : star (idem P) * κ i = star (idem P) := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.star_idem_mul hP]

variable [DecidableEq X] [DecidableEq X'']

/-- At a level prime `N` split as `P` and its conjugate, the matrix `γ` commutes with the diagonal
matrix of the scaling factors `κ`: it differs from `1` only above `N`, where all of these factors
are `1`. -/
lemma commute_neighbourMatrix_diagonal (hP : IsSplitLevel P N)
    (hκ : IsScalingAtM N β δ κ) : Commute (neighbourMatrix X X'' P π) (diagonal κ) := by
  have h_scale (i : PairIndex X X'') : neighbourScale P π * κ i = neighbourScale P π := by
    grind [neighbourScale, hκ.idem_mul_apply hP i, hκ.star_idem_mul_apply hP i]
  ext i m : 1
  rw [mul_diagonal, diagonal_mul]
  simp only [neighbourMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
  grind [h_scale i, h_scale m]

/-- The diagonal matrix of the factors `κ`, each of which has norm one, as a finite point of the
unitary group. -/
def scalingUnitary (hκ : IsScalingAtM N β δ κ) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (diagonal κ) <| by simp [mul_comm (star _), hκ.apply_mul_star_eq_one]

end Unitary

end

end ThetaLift.Seesaw
