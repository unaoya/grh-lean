module

public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains

/-!
# Lift laws for the direct and mirror data and the operator `Up`

Let `P` contain one place of each conjugate pair above the split prime `N` of the CM field `E`. A
marked lattice at `P` is a lattice `L` with a vector `ε` of `L / N L` that is non-zero at every
place. Everything here is written in a basis of `L` whose last vector lifts `ε`, at all places of
`P` at once:
* the stabiliser of `(L, ε)` is `mirabolic`, and `diagNInv` takes `L` to `L⁺ = L + 𝒪 ε / N`;
* the direct datum `1[S L ⊆ L', S ε = ε']` is `directDatum`; in bases of `L⁺` and `L'⁺` it is
  `lastRowDatum`;
* the mirror datum `1[S L ⊆ L'⁺] ψ_N (u' (S ε))`, where `u'` is the linear form on `L'⁺` with kernel
  `L'` and `u' (ε' / N) = 1`, is `mirrorDatum` in bases of `L` and `L'⁺`;
* the operator `Up`, which replaces `L` by `L⁺` and sums against `ψ_N` over the primitive vectors
  with unit last entry, is `upOperator`.

A `LiftLaw` records how a lift depends on its datum. On ramified vectors the following hold. A
mirror lift, moved by `diagNInv`, is `Up` after a direct lift, and `Up` moves through a direct lift
up to the factor `γ` of its law. A glued double lift is the number of primitive vectors times a
mirror lift after a direct lift; hence, moved by `diagNInv`, it is a scalar times two direct lifts
after `Up`. So a chain of glued double lifts is a scalar times a chain of direct lifts after a power
of `Up`.

Notions from other files:
* `FinPlace E` is the set of finite places of `E`, `star w` the conjugate place, `LocField w` the
  completion `E_w` with valuation `v` (integral means `v x ≤ 1`) and `ResField w` its residue field.
* `LocProd P` is the product of the `E_w` over `w ∈ P`, and `O` is its ring of integers.
* `stdLattice.selfDualAddChar E` is the additive character of the finite adeles `𝔸f E` fixed by the
  Weil data.
* `liftIntegralFn r f` is `S ↦ f (r S)` on integral matrices `S` and zero elsewhere.
* `compUpTo f j` is the composite `f (j - 1) ∘ ⋯ ∘ f 0` of a chain of linear maps.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AutomorphicForm.IsSplitLevel.LiftLaw
end AutomorphicForm.IsSplitLevel.LiftLaw

@[expose] public section


open Exchange

open Exchange

noncomputable section

section

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

variable [WeilData E]

section  -- declarations of `AutomorphicForm.IsSplitLevel`
open AutomorphicForm.IsSplitLevel

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

/-- The rules for a lift `L Ψ` from `π` to `π'` that is linear in its datum `Ψ`, a function on
matrices at `P`; the constant `γ` is the cost of the change of lattices `diagNInv`. -/
structure _root_.AutomorphicForm.IsSplitLevel.LiftLaw (L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π') (γ : ℂ) :
    Prop where
  /-- Integral invertible matrices move between the datum and the two representations with no
  factor. -/
  integral_equivariant (a : GL (n ⊕ Unit) (O (F := LocProd P)))
    (b : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ) (φ : π) :
    π'.ρ (inclGL b) (L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      f ((reductionGL b).val * T * (reductionGL a).val)) (π.ρ (inclGL a) φ)) = L (liftFn f) φ
  /-- Passing in the direct datum from bases of the enlarged lattices (`lastRowDatum`) to bases of
  the original lattices (`directDatum`) costs the factor `γ`. -/
  diagNInv_lastRowDatum (φ : π) :
    π'.ρ diagNInv (L lastRowDatum φ) = γ • L directDatum (π.ρ diagNInv φ)

variable {π π'} {φ : π}
  {L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π'} {γ : ℂ}

/-! ## Cutting a datum into pieces, and consequences of the lift law -/

omit [WeilData E] in
/-- Let `L` be linear in its datum. If the datum is `g (r T)` for a function `r` of the matrix `T`
modulo `N` with finitely many values, then the lift is the sum over the values `y` of `g y` times
the lift by the indicator of `r T = y`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.liftFn_comp_eq_sum_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ι) (g : ι → ℂ) :
    L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦ g (r T)) φ =
      ∑ y : ι, g y • L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
        if r T = y then 1 else 0) φ := by
  have h_sort : (fun T ↦ g (r T)) = ∑ y : ι, g y • fun T ↦ if r T = y then 1 else 0 := by ext; simp
  simp only [h_sort, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The first index in `order` where the coordinate of `v` is nonzero, as returned by
`List.find?`. -/
def _root_.AutomorphicForm.IsSplitLevel.primitiveColumnPivot {ι R : Type*} [Zero R] [DecidableEq R]
    (order : List ι) (v : ι → R) : Option ι :=
  order.find? fun a ↦ decide (v a ≠ 0)

/-- The ordered search succeeds if the list contains an index with nonzero coordinate. -/
lemma _root_.AutomorphicForm.IsSplitLevel.primitiveColumnPivot_isSome {ι R : Type*} [Zero R] [DecidableEq R]
    {order : List ι} {v : ι → R} (h : ∃ a ∈ order, v a ≠ 0) :
    (primitiveColumnPivot order v).isSome := by
  obtain ⟨a, ha, hv⟩ := h
  exact List.find?_isSome.mpr ⟨a, ha, decide_eq_true hv⟩

/-- The coordinate at the index returned by a successful search is nonzero. -/
lemma _root_.AutomorphicForm.IsSplitLevel.primitiveColumnPivot_ne_zero {ι R : Type*} [Zero R] [DecidableEq R]
    {order : List ι} {v : ι → R} (h : (primitiveColumnPivot order v).isSome) :
    v ((primitiveColumnPivot order v).get h) ≠ 0 := by
  have h_find : order.find? (fun a ↦ decide (v a ≠ 0)) =
      some ((primitiveColumnPivot order v).get h) :=
    Option.eq_some_of_isSome h
  exact of_decide_eq_true (List.find?_some (p := fun a : ι ↦ decide (v a ≠ 0)) h_find)

/-- An invertible matrix modulo the level whose last column is `y`. At each place `w`, use
`pivot w` to complete the column `y · w`. -/
def _root_.AutomorphicForm.IsSplitLevel.primitiveLastColumnGL (y : n ⊕ Unit → P → ZMod N) (pivot : P → n ⊕ Unit)
    (h_pivot : ∀ w, y (pivot w) w ≠ 0) : GL (n ⊕ Unit) (P → ZMod N) :=
  let g (w : P) : GL (n ⊕ Unit) (ZMod N) :=
    pivotColumnGL (fun a ↦ y a w) (.inr ()) (pivot w) (.mk0 _ (h_pivot w)) rfl
  Units.map piRingEquiv.symm.toMonoidHom
    { val := fun w ↦ (g w).val
      inv := fun w ↦ (g w)⁻¹.val
      val_inv := funext fun w ↦ (g w).val_inv
      inv_val := funext fun w ↦ (g w).inv_val }

omit [CMType E] [WeilData E] [IsSplitLevel P N] in
/-- The assembled matrix has the specified last column. -/
lemma _root_.AutomorphicForm.IsSplitLevel.primitiveLastColumnGL_smul (y : n ⊕ Unit → P → ZMod N) (pivot : P → n ⊕ Unit)
    (h_pivot : ∀ w, y (pivot w) w ≠ 0) :
    primitiveLastColumnGL y pivot h_pivot • lastBasisVector = y := by
  funext a w
  simpa [primitiveLastColumnGL, Units.smul_def] using
    congrFun (pivotColumnGL_smul_single (fun a ↦ y a w)
      (.inr ()) (pivot w) (.mk0 _ (h_pivot w)) rfl) a

section  -- declarations of `AutomorphicForm.IsSplitLevel.LiftLaw`
open AutomorphicForm.IsSplitLevel.LiftLaw

section

omit [WeilData E]

/-- Let the lift `L Ψ : π → π'`, linear in its datum `Ψ`, obey the lift law. Then the lift by any
function `f` of matrices modulo `N`, extended by zero off the integral matrices (`liftFn f`),
preserves ramified vectors, because scalars pass through it.
The name `mem_ramified` described preservation under the lift. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.mem_scalarDifferenceVectors (H : LiftLaw π π' L γ)
    (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ)
    (hφ : φ ∈ scalarDifferenceVectors π) : L (liftFn f) φ ∈ scalarDifferenceVectors π' := by
  refine map_mem_scalarDifferenceVectors _ (fun x ψ ↦ ?_) hφ
  rw [← H.integral_equivariant (scalar (n ⊕ Unit) x)⁻¹ (scalar (n' ⊕ Unit) x) f
    (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ)]
  simp [← smul_eq_diagonal_mul, smul_eq_mul_diagonal, Matrix.mul_assoc]

/-- Let the lift `L Ψ : π → π'`, linear in its datum `Ψ`, obey the lift law, and let the function
`f` of matrices modulo `N` be invariant under the unit scalars that are `1` away from the place `w`.
Then the lift by `f`, extended by zero off the integral matrices (`liftFn f`), annihilates ramified
vectors: such a vector is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away from
`w`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.apply_liftFn_eq_zero_of_smul_invariant (H : LiftLaw π π' L γ)
    (hφ : φ ∈ scalarDifferenceVectors π) (w : P)
    {f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ}
    (hf : ∀ c : P → ZMod N, IsUnit c → (∀ w' : P, w' ≠ w → c w' = 1) →
      ∀ T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N), f (c • T) = f T) :
    L (liftFn f) φ = 0 := by
  obtain ⟨x, hx_one, ψ, rfl⟩ := hφ w
  have h_fix : L (liftFn f) (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ) = L (liftFn f) ψ := by
    simp [← smul_eq_mul_diagonal, ← H.integral_equivariant (scalar (n ⊕ Unit) x) 1 f ψ,
      hf _ (x.isUnit.map reduction) hx_one]
  simp [h_fix]

/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ`, a function on matrices at `P`, and obey
the lift law; in particular integral invertible matrices move freely between the datum and the two
representations. Let `φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` away from `w`. Let `r` map matrices modulo `N` to vectors modulo
`N` and commute with scalars, and let the vector `y` vanish at some place `w`. Then `φ` is
annihilated by the lift whose datum is the indicator of the integral matrices with reduction `T`
satisfying `r T = y`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.apply_liftFn_indicator_eq_zero (H : LiftLaw π π' L γ)
    (hφ : φ ∈ scalarDifferenceVectors π) {ι : Type}
    [DecidableEq (ι → P → ZMod N)] (r : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ι → P → ZMod N)
    (hr : ∀ (c : P → ZMod N) (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)), r (c • T) = c • r T)
    {y : ι → P → ZMod N} {w : P} (hy : ∀ a : ι, y a w = 0) :
    L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦ if r T = y then 1 else 0) φ =
      0 := by
  refine H.apply_liftFn_eq_zero_of_smul_invariant hφ w fun c hc hc_one T ↦ ?_
  have h_fix : c • y = y := funext₂ fun a w' ↦ by
    by_cases hw : w' = w <;> simp [*]
  have h_iff : c • r T = y ↔ r T = y := by rw [← hc.smul_left_cancel (x := r T), h_fix]
  simp only [hr, h_iff]

/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ` and obey the lift law `H`; in particular
integral invertible matrices move freely between the datum and the two representations. Let `k` be
an integral invertible matrix at `P`, and let `lastColDatum y` be the indicator of the integral
matrices with last column `y` modulo `N`. For every vector `φ` of `π`, the action of `inclGL k` on
`π'` takes the lift of `φ` by `lastColDatum y` to the lift of `φ` by
`lastColDatum (reductionGL k • y)`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.inclGL_lastColDatum (H : LiftLaw π π' L γ) (k : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (y : n' ⊕ Unit → P → ZMod N) :
    π'.ρ (inclGL k) (L (lastColDatum y) φ) = L (lastColDatum (reductionGL k • y)) φ := by
  -- The last column of `k T` is `k y` exactly if that of `T` is `y`.
  have h_col (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      ((reductionGL k).val * T)ᵀ (.inr ()) = reductionGL k • y ↔ Tᵀ (.inr ()) = y := by
    change reductionGL k • Tᵀ (.inr ()) = reductionGL k • y ↔ _
    rw [smul_left_cancel_iff]
  refine .trans ?_ (H.integral_equivariant 1 k _ φ)
  simp only [lastColDatum, map_one, Units.val_one, Matrix.mul_one, h_col, Module.End.one_apply]

end

/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ` and obey the lift law `H`; in particular
integral invertible matrices move freely between the datum and the two representations. Let `k` be
an integral invertible matrix at `P`, with reduction `reductionGL k` modulo `N` and image `inclGL k`
among all invertible matrices. Let `charDatum y` be `ψ_N` of the last row paired with `y` modulo `N`
on integral matrices and zero elsewhere. For every vector `φ` of `π`, the lift of `π.ρ (inclGL k) φ`
by `charDatum (reductionGL k • y)` is the lift of `φ` by `charDatum y`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.charDatum_inclGL (H : LiftLaw π π' L γ) (k : GL (n ⊕ Unit) (O (F := LocProd P)))
    (y : n ⊕ Unit → P → ZMod N) :
    L (charDatum (reductionGL k • y)) (π.ρ (inclGL k) φ) = L (charDatum y) φ := by
  have h_pair (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      (T * (reductionGL k).val) (.inr ()) ⬝ᵥ y = T (.inr ()) ⬝ᵥ reductionGL k • y :=
    (dotProduct_mulVec (T (.inr ())) (reductionGL k).val y).symm
  refine .trans ?_ (H.integral_equivariant k 1 _ φ)
  simp only [charDatum, map_one, Units.val_one, Matrix.one_mul, h_pair, Module.End.one_apply]

open scoped Classical in
/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ` and obey the lift law; in particular
integral invertible matrices move freely between the datum and the two representations. Let `φ` be
ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1`
modulo `N` away from `w`. Then the lift of `φ` does not change if `mirrorDatum` is restricted to the
matrices whose corner entry is a unit modulo `N`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.mirrorDatum_eq_unitCorner (H : LiftLaw π π' L γ) (hφ : φ ∈ scalarDifferenceVectors π) :
    L mirrorDatum φ = L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      if IsUnit (T (.inr ()) (.inr ())) then psiN (T (.inr ()) (.inr ())) else 0) φ := by
  -- The datum is `ψ_N` of the corner entry `t`; sort both sides by `t`.
  simp only [mirrorDatum, charDatum, dotProduct_single_one]
  rw [liftFn_comp_eq_sum_smul _ psiN,
    liftFn_comp_eq_sum_smul _ fun t ↦ if IsUnit t then psiN t else 0]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with ht
  · rfl
  obtain ⟨w, hw⟩ : ∃ w : P, t w = 0 := by simpa [Pi.isUnit_iff] using ht
  suffices h_zero : L (liftFn fun T ↦ if T (.inr ()) (.inr ()) = t then 1 else 0) φ = 0 by
    simp [h_zero]
  simpa [funext_iff (α := Unit)] using H.apply_liftFn_indicator_eq_zero hφ
    (fun T _ ↦ T (.inr ()) (.inr ())) (fun _ _ ↦ rfl) (y := fun _ : Unit ↦ t) fun _ ↦ hw

/-- **Mirror data through direct data, on the target.** Let the lift `L Ψ : π → π'` be linear in its
datum `Ψ` and obey the lift law; in particular integral invertible matrices move freely between the
datum and the two representations. Let `φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for
an integral unit scalar `x` that is `1` modulo `N` away from `w`. Then the mirror lift of `φ`, moved
by `D = diagNInv = diag (1, …, 1, N⁻¹)`, is `Up` of the direct lift of `φ`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.mirror_eq_upOperator_direct (H : LiftLaw π π' L γ) (hφ : φ ∈ scalarDifferenceVectors π) :
    π'.ρ Λ.diagNInv (L mirrorDatum φ) = upOperator π' (L directDatum φ) := by
  classical
  -- Sort by the last column `y`; its term is the translate of the direct lift by `lastRowColGL y`.
  have h_term (y : n' ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      L (lastColDatum y) φ = π'.ρ (inclGL (lastRowColGL y)) (L directDatum φ) := by
    rw [H.inclGL_lastColDatum, lastRowColGL_smul_lastBasisVector hy]
  have h_sort : L mirrorDatum φ = ∑ y : n' ⊕ Unit → P → ZMod N,
      (if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0) • L (lastColDatum y) φ :=
    (H.mirrorDatum_eq_unitCorner hφ).trans (liftFn_comp_eq_sum_smul (fun T ↦ Tᵀ (.inr ()))
      fun y ↦ if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0)
  rw [h_sort, upOperator, Module.End.mul_apply]
  congr 1
  simp only [ite_smul, zero_smul, ← sum_filter, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_congr rfl fun y hy ↦ by rw [h_term y (mem_filter.1 hy).2]

/-- **Mirror data through direct data, on the source.** Let `π`, `π'` be representations (action
`ρ`) of `GL (n ⊕ Unit)`, `GL (n' ⊕ Unit)` over `LocProd P`. Let the lift `L Ψ : π → π'` be linear in
its datum `Ψ` and obey the lift law `H : LiftLaw`. Also, `D = diagNInv = diag (1, …, 1, N⁻¹)` moves
from `π'` to `π` at the cost `γ`, turning `lastRowDatum` into `directDatum`. Let `φ` be ramified: at
each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away
from `w`. Then the lift of `φ` by `mirrorDatum`, moved by `D`, is `γ` times the direct lift
`L directDatum` of `Up φ`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.mirror_eq_direct_upOperator (H : LiftLaw π π' L γ) (hφ : φ ∈ scalarDifferenceVectors π) :
    π'.ρ Λ.diagNInv (L mirrorDatum φ) = γ • L directDatum (upOperator π φ) := by
  classical
  -- Sort by the last row `y`; its term is the lift by `lastRowDatum` after `lastRowColGL y`.
  have h_term (y : n ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      L (liftFn fun T ↦ if T (.inr ()) = y then 1 else 0) φ =
        L lastRowDatum (π.ρ (inclGL (lastRowColGL y)) φ) := by
    have h_row (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
        (T * (reductionGL (lastRowColGL y)).val) (.inr ()) = y ↔ T (.inr ()) = lastBasisVector :=
      (vecMul_injective_of_isUnit (reductionGL (lastRowColGL y)).isUnit).eq_iff'
        (lastBasisVector_vecMul_lastRowColGL hy)
    rw [← H.integral_equivariant (lastRowColGL y) 1]
    simp only [lastRowDatum, map_one, Units.val_one, Matrix.one_mul, h_row, Module.End.one_apply]
  have h_sort : L mirrorDatum φ = ∑ y : n ⊕ Unit → P → ZMod N,
      (if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0) •
        L (liftFn fun T ↦ if T (.inr ()) = y then 1 else 0) φ :=
    (H.mirrorDatum_eq_unitCorner hφ).trans (liftFn_comp_eq_sum_smul (fun T ↦ T (.inr ()))
      fun y ↦ if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0)
  rw [h_sort, upOperator, Module.End.mul_apply, ← H.diagNInv_lastRowDatum]
  congr 1
  simp only [ite_smul, zero_smul, ← sum_filter, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  exact sum_congr rfl fun y hy ↦ by rw [h_term y (mem_filter.1 hy).2]

/-- Let the lift `L Ψ : π → π'`, linear in its datum `Ψ`, obey the lift law with factor `γ`, and let
`φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is
`1` modulo `N` away from `w`. Then `Up` (`upOperator`) moves through the lift by `directDatum`, the
indicator of the integral matrices whose last column is the last basis vector modulo `N`, at the
cost of the factor `γ`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.upOperator_direct (H : LiftLaw π π' L γ) (hφ : φ ∈ scalarDifferenceVectors π) :
    upOperator π' (L directDatum φ) = γ • L directDatum (upOperator π φ) :=
  (H.mirror_eq_upOperator_direct hφ).symm.trans (H.mirror_eq_direct_upOperator hφ)

open scoped Classical in
/-- Let the lifts `L Ψ : π → π'` and `L' Ψ : π' → π''` be linear in their data and obey the lift
law; in particular integral invertible matrices move freely between the datum and the two
representations. Let `φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` away from `w`. Then the sum over `y` of
`L' (charDatum y) (L (lastColDatum y) φ)` equals the number of primitive vectors times
`L' mirrorDatum (L directDatum φ)`. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.sum_charDatum_lastColDatum (H : LiftLaw π π' L γ) [DecidableEq n'']
    {π'' : Rep ℂ (GL (n'' ⊕ Unit) (LocProd P))}
    {L' : (Matrix (n'' ⊕ Unit) (n' ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π' →ₗ[ℂ] π''} {γ' : ℂ}
    (H' : LiftLaw π' π'' L' γ') (hφ : φ ∈ scalarDifferenceVectors π) :
    ∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ) =
      #(primitiveVectors (P := P) (N := N) (n' ⊕ Unit)) • L' mirrorDatum (L directDatum φ) := by
  -- A term whose `y` vanishes at some place is zero.
  have h_support (y : n' ⊕ Unit → P → ZMod N)
      (hy : L' (charDatum y) (L (lastColDatum y) φ) ≠ 0) (w : P) :
      ∃ a : n' ⊕ Unit, IsUnit (y a w) := by
    by_contra! h_nonunit
    refine hy ?_
    rw [lastColDatum, H.apply_liftFn_indicator_eq_zero hφ (fun T ↦ Tᵀ (.inr ())) (fun _ _ ↦ rfl)
      (fun a ↦ by simpa using h_nonunit a), map_zero]
  -- The integral invertible matrices permute the primitive vectors transitively and cancel between
  -- the two lifts.
  have h_term (y : n' ⊕ Unit → P → ZMod N) (hy : y ∈ primitiveVectors (n' ⊕ Unit)) :
      L' (charDatum y) (L (lastColDatum y) φ) = L' mirrorDatum (L directDatum φ) := by
    obtain ⟨order, -, h_order⟩ := ValuationPairOps.exists_fullOrder (n' ⊕ Unit)
    have h_found (w : P) : (primitiveColumnPivot order (y · w)).isSome := by
      obtain ⟨a, ha⟩ := mem_primitiveVectors.1 hy w
      exact primitiveColumnPivot_isSome ⟨a, h_order a, ha.ne_zero⟩
    let pivot (w : P) := (primitiveColumnPivot order (y · w)).get (h_found w)
    have h_pivot (w : P) : y (pivot w) w ≠ 0 := primitiveColumnPivot_ne_zero (h_found w)
    let k := primitiveLastColumnGL y pivot h_pivot
    have hk : k • lastBasisVector = y := primitiveLastColumnGL_smul y pivot h_pivot
    rw [← hk, ← reductionGL_liftGL k, ← H.inclGL_lastColDatum, H'.charDatum_inclGL]
  rw [← sum_eq_card_nsmul h_term, primitiveVectors, sum_filter_of_ne fun y _ ↦ h_support y]

open scoped Classical in
/-- Let the lifts `L Ψ : π → π'` and `L' Ψ : π' → π''` be linear in their data and obey the lift law
with factors `γ`, `γ'`: integral invertible matrices move freely between the datum and the two
representations, and `D = diagNInv = diag (1, …, 1, N⁻¹)` moves from target to source at the cost of
the factor, turning `lastRowDatum` into `directDatum`. Let `φ` be ramified: at each place `w` of `P`
it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away from `w`. Then the
double lift of `φ` by `∑ y, lastColDatum y ⊗ charDatum y`, moved by `D`, is a scalar times the two
direct lifts of `Up φ` (`upOperator`). The scalar is `γ' γ` times the number of primitive
vectors. -/
lemma _root_.AutomorphicForm.IsSplitLevel.LiftLaw.glued_eq_direct_direct_upOperator (H : LiftLaw π π' L γ) [DecidableEq n'']
    {π'' : Rep ℂ (GL (n'' ⊕ Unit) (LocProd P))}
    {L' : (Matrix (n'' ⊕ Unit) (n' ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π' →ₗ[ℂ] π''} {γ' : ℂ}
    (H' : LiftLaw π' π'' L' γ') (hφ : φ ∈ scalarDifferenceVectors π) :
    π''.ρ Λ.diagNInv (∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ)) =
      (#(primitiveVectors (P := P) (N := N) (n' ⊕ Unit)) • (γ' * γ)) •
        L' directDatum (L directDatum (upOperator π φ)) := by
  -- Separate into a mirror lift after a direct lift, replace the mirror lift by a direct lift after
  -- `Up`, and move `Up` through the first lift.
  let c : ℕ := #(primitiveVectors (P := P) (N := N) (n' ⊕ Unit))
  have h_diff : L directDatum φ ∈ scalarDifferenceVectors π' := H.mem_scalarDifferenceVectors _ hφ
  calc π''.ρ Λ.diagNInv (∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ))
      = c • π''.ρ Λ.diagNInv (L' mirrorDatum (L directDatum φ)) := by
        rw [H.sum_charDatum_lastColDatum H' hφ, map_nsmul]
    _ = c • γ' • L' directDatum (γ • L directDatum (upOperator π φ)) := by
        rw [H'.mirror_eq_direct_upOperator h_diff, H.upOperator_direct hφ]
    _ = (c • (γ' * γ)) • L' directDatum (L directDatum (upOperator π φ)) := by
        rw [map_smul, smul_smul γ' γ, smul_assoc]

end

end

end

/-! ## Chains of lifts -/

end
namespace AutomorphicForm.IsSplitLevel
open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

/-- The scalar of the composite of `p` glued double lifts at the places `P` above the prime `N`.
For the `i`-th double lift it multiplies the gluing factor `d i`, the number of primitive vectors
of the middle rank `n (2 i + 1)`, and the product of the Up commutation factors `γ l` for
`l < 2 i + 2`. The name `AdmissibleData.gluedDoubleLiftChainFactor` denoted this scalar for the
standard tower. -/
def gluedDoubleLiftChainFactor {E : Type} [Field E] [NumberField E]
    (P : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime] (n : ℕ → Type)
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] (d γ : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∏ i ∈ range p, d i * #(primitiveVectors (P := P) (N := N) (n (2 * i + 1))) •
    ∏ l ∈ range (2 * i + 2), γ l

variable {E : Type} [Field E] [CMType E] [WeilData E] {P : Finset (FinPlace E)}
  {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]

-- A chain: `L j` is a lift from `π j` to `π (j + 1)`, with factor `γ j` in its lift law.
variable {X : ℕ → Type} [∀ j : ℕ, Fintype (X j)] [∀ j : ℕ, DecidableEq (X j)]
  (π : ∀ j : ℕ, Rep ℂ (GL (X j ⊕ Unit) (LocProd P)))
  {L : ∀ j : ℕ,
    (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1)}
  {γ : ℕ → ℂ}

omit [WeilData E] in
/-- If each `L j`, a lift from `π j` to `π (j + 1)` for places `P` above the split prime `N`, obeys
the lift law, then the composite of the first `j` direct lifts preserves ramified vectors.
The name `compUpTo_direct_mem_ramified` described preservation under the composite. -/
lemma compUpTo_direct_mem_scalarDifferenceVectors
    (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ scalarDifferenceVectors (π 0)) (j : ℕ) :
    compUpTo (fun l : ℕ ↦ L l directDatum) j φ ∈ scalarDifferenceVectors (π j) := by
  induction j with
  | zero => exact hφ
  | succ j ih => exact (law j).mem_scalarDifferenceVectors _ ih

/-- Let each lift `L j Ψ : π j → π (j + 1)` obey the lift law with factor `γ j`. On ramified vectors
`Up` (`upOperator`) moves through the composite `L (j - 1) Ψ ∘ ⋯ ∘ L 0 Ψ` of the first `j` lifts by
`Ψ = directDatum` at the cost of `∏ l < j, γ l`. -/
lemma upOperator_compUpTo_direct (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ scalarDifferenceVectors (π 0)) (j : ℕ) :
    upOperator (π j) (compUpTo (fun l : ℕ ↦ L l directDatum) j φ) =
      (∏ l ∈ range j, γ l) •
        compUpTo (fun l : ℕ ↦ L l directDatum) j (upOperator (π 0) φ) := by
  induction j with
  | zero => simp [compUpTo]
  | succ j ih =>
    simp only [compUpTo, LinearMap.comp_apply]
    rw [(law j).upOperator_direct (compUpTo_direct_mem_scalarDifferenceVectors π law hφ j),
      ih, map_smul,
      smul_smul, prod_range_succ_comm]

/-- The `i`-th glued double lift of a chain of lifts `L j` between representations `π j`: it is
`d i` times the sum over the vectors `y` modulo `N` of the lift `L (2 i + 1)` by `charDatum y` after
the lift `L (2 i)` by `lastColDatum y`, moved by `diagNInv`. -/
def gluedLift
    (L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1))
    (d : ℕ → ℂ) (i : ℕ) : π (2 * i) →ₗ[ℂ] π (2 * (i + 1)) :=
  open scoped Classical in
  d i • (π (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
    ∑ y : X (2 * i + 1) ⊕ Unit → P → ZMod N,
      L (2 * i + 1) (charDatum y) ∘ₗ L (2 * i) (lastColDatum y)

open scoped Classical in
/-- To apply the glued lift, sum the two successive lifts over the intermediate residue vector and
apply the output rescaling with factor `d i`. -/
lemma gluedLift_apply
    (L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1))
    (d : ℕ → ℂ) (i : ℕ) (φ : π (2 * i)) :
    gluedLift π L d i φ =
      d i • (π (2 * i + 1 + 1)).ρ diagNInv
        (∑ y : X (2 * i + 1) ⊕ Unit → P → ZMod N,
          L (2 * i + 1) (charDatum y) (L (2 * i) (lastColDatum y) φ)) := by
  simp only [gluedLift, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply]

open scoped Classical in
/-- **All lifts become direct.** Let each lift `L j Ψ : π j → π (j + 1)` be linear in its datum `Ψ`
and obey the lift law with factor `γ j`: integral invertible matrices move freely between the datum
and the two representations, and `D = diagNInv = diag (1, …, 1, N⁻¹)` moves from target to source at
the cost `γ j`, turning `lastRowDatum` into `directDatum`. The glued double lift
`gluedLift π L d i : π (2 i) → π (2 i + 2)` is `d i` times `D` after `∑ y, L (2 i + 1) (charDatum y)
∘ L (2 i) (lastColDatum y)`, and `compUpTo f j` is `f (j - 1) ∘ ⋯ ∘ f 0`. Let `φ` be ramified: at
each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away
from `w`. Then the composite of the first `p` glued double lifts takes `φ` to a scalar times the
composite of `2 p` direct lifts of `Up ^ p φ`. The scalar is the product over `i < p` of `d i`, the
number of primitive vectors in the middle and `∏ l < 2 i + 2, γ l`. -/
lemma compUpTo_gluedLift_eq_smul (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j)) {φ : π 0}
    {d : ℕ → ℂ} (hφ : φ ∈ scalarDifferenceVectors (π 0)) (p : ℕ) :
    compUpTo (M := fun i : ℕ ↦ π (2 * i)) (gluedLift π L d) p φ =
    gluedDoubleLiftChainFactor P N (fun j ↦ X j ⊕ Unit) d γ p •
      compUpTo (fun l : ℕ ↦ L l directDatum) (2 * p) ((upOperator (π 0) ^ p) φ) := by
  unfold gluedDoubleLiftChainFactor
  induction p with
  | zero => simp [compUpTo]
  | succ q ih =>
    let directLifts (j : ℕ) : π j :=
      compUpTo (fun l ↦ L l directDatum) j ((upOperator (π 0) ^ q) φ)
    have h_diff (j : ℕ) : directLifts j ∈ scalarDifferenceVectors (π j) :=
      compUpTo_direct_mem_scalarDifferenceVectors π law
        (upOperator_pow_mem_scalarDifferenceVectors hφ q) j
    -- Move the `Up` of the last double lift through the earlier lifts to the source.
    have h_up : upOperator (π (2 * q)) (directLifts (2 * q)) = (∏ l ∈ range (2 * q), γ l) •
        compUpTo (fun l ↦ L l directDatum) (2 * q) ((upOperator (π 0) ^ (q + 1)) φ) := by
      rw [pow_succ', Module.End.mul_apply]
      exact upOperator_compUpTo_direct π law
        (upOperator_pow_mem_scalarDifferenceVectors hφ q) (2 * q)
    -- The scalar of the last double lift, with the cost of moving its `Up` to the source.
    have h_scalar : (d q * #(primitiveVectors (P := P) (N := N) (X (2 * q + 1) ⊕ Unit)) •
          (γ (2 * q + 1) * γ (2 * q))) * ∏ l ∈ range (2 * q), γ l =
        d q * #(primitiveVectors (P := P) (N := N) (X (2 * q + 1) ⊕ Unit)) •
          ∏ l ∈ range (2 * q + 2), γ l := by
      simp only [prod_range_succ, nsmul_eq_mul]
      ring
    -- Separate the last double lift into two direct lifts after `Up`.
    have h_pair : gluedLift π L d q (directLifts (2 * q)) =
        (d q * #(primitiveVectors (P := P) (N := N) (X (2 * q + 1) ⊕ Unit)) •
          ∏ l ∈ range (2 * q + 2), γ l) •
          compUpTo (fun l ↦ L l directDatum) (2 * (q + 1)) ((upOperator (π 0) ^ (q + 1)) φ) := by
      rw [gluedLift_apply, (law (2 * q)).glued_eq_direct_direct_upOperator (law (2 * q + 1))
        (h_diff (2 * q)), smul_smul (d q), h_up, map_smul, map_smul, smul_smul, h_scalar]
      -- The composite of `2 (q + 1)` lifts is by definition two lifts after the first `2 q`.
      rfl
    rw [compUpTo, LinearMap.comp_apply, ih, map_smul, prod_range_succ, mul_smul, h_pair]

end AutomorphicForm.IsSplitLevel
end
