module

public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Composition of chains with matrix data

At each step of a chain, select a matrix from the finite interval of steps.
The ascending and descending maps use the same indexing of their matrices.

## Relation to the literature

Source: undetermined.
-/

open Finset Matrix MatrixAlgebra

@[expose] public section

namespace LinearMap

variable {F : ℕ → Type*} [∀ j, AddCommMonoid (F j)] [∀ j, Module ℂ (F j)]
    {m j : ℕ}

/-- Compose the successive maps from stage `m` down to stage `j`. At stage `m` this is the
identity, and above stage `m` it is zero. -/
def descendingChain (step : ∀ i, F (i + 1) →ₗ[ℂ] F i) (m j : ℕ) :
    F m →ₗ[ℂ] F j :=
  if j < m then
    (step j).comp (descendingChain step m (j + 1))
  else if h : m = j then
    h ▸ (LinearMap.id : F m →ₗ[ℂ] F m)
  else
    0

/-- Below the top of the chain, the composite first descends to the next stage. -/
lemma descendingChain_of_lt (step : ∀ i, F (i + 1) →ₗ[ℂ] F i) (hj : j < m) :
    descendingChain step m j = (step j).comp (descendingChain step m (j + 1)) := by
  rw [descendingChain, ite_eq_left hj]

/-- At the top stage no maps have been applied. -/
lemma descendingChain_self (step : ∀ i, F (i + 1) →ₗ[ℂ] F i) (m : ℕ) :
    descendingChain step m m = LinearMap.id := by
  rw [descendingChain, ite_eq_right (lt_irrefl _), dite_eq_left rfl]

/-- Compose the steps of a chain with the matrix supplied for each step before stage `m`. -/
abbrev compUpToWithMatrices {R : Type*} [Zero R] {n F : ℕ → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {m : ℕ}
    (step : ∀ i, Matrix (n (i + 1)) (n i) R → F i →ₗ[ℂ] F (i + 1))
    (X : (i : ↥(Ico 0 m)) → Matrix (n (i.val + 1)) (n i.val) R) : F 0 →ₗ[ℂ] F m :=
  compUpTo (fun i ↦ step i (if hi : i ∈ Ico 0 m then X ⟨i, hi⟩ else 0)) m

lemma compUpTo_congr_before {F : ℕ → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    (left right : ∀ i, F i →ₗ[ℂ] F (i + 1)) (m : ℕ)
    (h : ∀ i < m, left i = right i) : compUpTo left m = compUpTo right m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [compUpTo, compUpTo, h m m.lt_succ_self, ih (fun i hi ↦ h i (hi.trans m.lt_succ_self))]

lemma compUpToWithMatrices_eq_compUpTo {R : Type*} [Zero R] {n F : ℕ → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {m : ℕ}
    (step : ∀ i, Matrix (n (i + 1)) (n i) R → F i →ₗ[ℂ] F (i + 1))
    (X : ∀ i, Matrix (n (i + 1)) (n i) R) :
    compUpToWithMatrices step (fun i ↦ X i.val) = compUpTo (fun i ↦ step i (X i)) m :=
  compUpTo_congr_before _ _ m fun i hi ↦ by simp [hi]

/-- Compose a descending chain with one matrix for each step in the interval. -/
abbrev descendingChainWithMatrices
    {R : Type*} [Zero R] {n F : ℕ → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {b m : ℕ}
    (step : ∀ i, Matrix (n (i + 1)) (n i) R → F (i + 1) →ₗ[ℂ] F i)
    (X : (i : ↥(Ico b m)) → Matrix (n (i.val + 1)) (n i.val) R) : F m →ₗ[ℂ] F b :=
  descendingChain (fun i ↦ step i (if hi : i ∈ Ico b m then X ⟨i, hi⟩ else 0)) m b

lemma descendingChain_congr_on (left right : ∀ i, F (i + 1) →ₗ[ℂ] F i)
    {b m : ℕ} (hb : b ≤ m) (h : ∀ i ∈ Ico b m, left i = right i) :
    descendingChain left m b = descendingChain right m b := by
  induction hb using Nat.decreasingInduction with
  | self => rw [descendingChain_self, descendingChain_self]
  | of_succ i hi ih =>
    rw [descendingChain_of_lt left hi, descendingChain_of_lt right hi,
      h i (mem_Ico.mpr ⟨le_rfl, hi⟩)]
    exact congrArg (LinearMap.comp (right i)) (ih fun j hj ↦ h j
      (mem_Ico.mpr ⟨i.le_succ.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩))

lemma descendingChainWithMatrices_cons
    {R : Type*} [Zero R] {n F : ℕ → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {b m : ℕ} (hb : b < m)
    (step : ∀ i, Matrix (n (i + 1)) (n i) R → F (i + 1) →ₗ[ℂ] F i)
    (X : (i : ↥(Ico b m)) → Matrix (n (i.val + 1)) (n i.val) R) :
    descendingChainWithMatrices step X =
      (step b (X ⟨b, mem_Ico.mpr ⟨le_rfl, hb⟩⟩)).comp
        (descendingChainWithMatrices step (fun i : ↥(Ico (b + 1) m) ↦
          X ⟨i.val, mem_Ico.mpr ⟨b.le_succ.trans (mem_Ico.mp i.property).1,
            (mem_Ico.mp i.property).2⟩⟩)) := by
  unfold descendingChainWithMatrices
  rw [descendingChain_of_lt _ hb, dite_eq_left (mem_Ico.mpr ⟨le_rfl, hb⟩)]
  congr 1
  apply descendingChain_congr_on _ _ hb
  intro i hi
  have hi' := mem_Ico.mpr ⟨b.le_succ.trans (mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩
  simp only [dite_eq_left hi, dite_eq_left hi']

private abbrev intervalHead {b m : ℕ} (hb : b < m) : ↥(Ico b m) :=
  ⟨b, mem_Ico.mpr ⟨le_rfl, hb⟩⟩

private abbrev intervalTail {b m : ℕ} (i : ↥(Ico (b + 1) m)) : ↥(Ico b m) :=
  ⟨i.val, mem_Ico.mpr ⟨b.le_succ.trans (mem_Ico.mp i.property).1, (mem_Ico.mp i.property).2⟩⟩

private def intervalPiEquiv (G : ℕ → Type*) {b m : ℕ} (hb : b < m) :
    ((i : ↥(Ico b m)) → G i.val) ≃ G b × ((i : ↥(Ico (b + 1) m)) → G i.val) where
  toFun X := (X (intervalHead hb), fun i ↦ X (intervalTail i))
  invFun p i := if h : i.val = b then h.symm ▸ p.1
    else p.2 ⟨i.val, mem_Ico.mpr ⟨
      Nat.succ_le_of_lt (lt_of_le_of_ne (mem_Ico.mp i.property).1 (Ne.symm h)),
      (mem_Ico.mp i.property).2⟩⟩
  left_inv X := by
    funext ⟨i, hi⟩
    by_cases h : i = b
    · subst i
      simp [intervalHead]
    · simp [intervalTail, h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      have hi : i.val ≠ b := ne_of_gt (mem_Ico.mp i.property).1
      simp [intervalTail, hi]

private lemma prod_interval_cons {M : Type*} [CommMonoid M] {b m : ℕ} (hb : b < m)
    (f : ↥(Ico b m) → M) :
    ∏ i, f i = f (intervalHead hb) * ∏ i, f (intervalTail i) := by
  let g (i : ℕ) := if hi : i ∈ Ico b m then f ⟨i, hi⟩ else 1
  have h_head : g b = f (intervalHead hb) := dite_eq_left (intervalHead hb).property
  have h_tail (i : ↥(Ico (b + 1) m)) : g i.val = f (intervalTail i) :=
    dite_eq_left (intervalTail i).property
  have h_all (i : ↥(Ico b m)) : g i.val = f i := dite_eq_left i.property
  simp_rw [← h_head, ← h_tail, ← h_all, Finset.prod_coe_sort]
  exact prod_eq_prod_Ico_succ_bot hb g

/-- Expand the composition of weighted sums as a sum over matrix families on the chain. -/
lemma descendingChain_weighted_matrix_sum
    {R : Type*} [Zero R] [Fintype R] {n F : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {b m : ℕ} (hb : b ≤ m)
    (step : ∀ i, Matrix (n (i + 1)) (n i) R → F (i + 1) →ₗ[ℂ] F i)
    (weight : ∀ i, Matrix (n (i + 1)) (n i) R → ℂ) (c : ℕ → ℂ) :
    descendingChain (fun i ↦ c i • ∑ Y, weight i Y • step i Y) m b =
      (∏ i ∈ Ico b m, c i) •
        ∑ X : (i : ↥(Ico b m)) → Matrix (n (i.val + 1)) (n i.val) R,
          (∏ i : ↥(Ico b m), weight i.val (X i)) • descendingChainWithMatrices step X := by
  classical
  induction hb using Nat.decreasingInduction with
  | self =>
    have : IsEmpty ↥(Ico m m) := ⟨fun i ↦ (lt_irrefl _)
      ((mem_Ico.mp i.property).1.trans_lt (mem_Ico.mp i.property).2)⟩
    have h_weight (X : (i : ↥(Ico m m)) → Matrix (n (i.val + 1)) (n i.val) R) :
        (∏ i, weight i.val (X i)) = 1 := by rw [Finset.univ_eq_empty, Finset.prod_empty]
    simp_rw [h_weight]
    simp [descendingChainWithMatrices, descendingChain_self]
  | of_succ b hb ih =>
    rw [descendingChain_of_lt _ hb, ih, smul_comp, comp_smul,
      prod_eq_prod_Ico_succ_bot hb, smul_smul]
    congr 1
    let e := intervalPiEquiv (fun i ↦ Matrix (n (i + 1)) (n i) R) hb
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    ext x
    simp only [LinearMap.sum_apply, comp_apply, map_sum, smul_apply, map_smul]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have h_pair := e.apply_symm_apply (Y, X)
    have h_head : e.symm (Y, X) (intervalHead hb) = Y := congrArg Prod.fst h_pair
    have h_tail : (fun i ↦ e.symm (Y, X) (intervalTail i)) = X := congrArg Prod.snd h_pair
    rw [prod_interval_cons hb, descendingChainWithMatrices_cons hb]
    simp only [comp_apply]
    have h_prod := congrArg (fun A : (i : ↥(Ico (b + 1) m)) →
      Matrix (n (i.val + 1)) (n i.val) R ↦ ∏ i, weight i.val (A i)) h_tail
    rw [h_head, h_tail, h_prod, smul_smul, mul_comm]

/-- Step equivariance multiplies the descending chain by the product of the step scalars. -/
lemma descendingChain_matrix_equivariance
    {R : Type*} [Zero R] {n F : ℕ → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {b m : ℕ} (hb : b ≤ m)
    (step : ∀ i, Matrix (n (i + 1)) (n i) R → F (i + 1) →ₗ[ℂ] F i)
    (act : ∀ i, Matrix (n (i + 1)) (n i) R → Matrix (n (i + 1)) (n i) R)
    (ρ : ∀ i, F i →ₗ[ℂ] F i) (χ : ℕ → ℂ)
    (X : (i : ↥(Ico b m)) → Matrix (n (i.val + 1)) (n i.val) R)
    (h_step : ∀ i : ↥(Ico b m),
      (ρ i.val).comp (step i.val (act i.val (X i))) =
        χ i.val • ((step i.val (X i)).comp (ρ (i.val + 1)))) :
    (ρ b).comp (descendingChainWithMatrices step (fun i ↦ act i.val (X i))) =
      (∏ i ∈ Ico b m, χ i) • ((descendingChainWithMatrices step X).comp (ρ m)) := by
  induction hb using Nat.decreasingInduction with
  | self => simp [descendingChainWithMatrices, descendingChain_self]
  | of_succ b hb ih =>
    rw [descendingChainWithMatrices_cons hb, descendingChainWithMatrices_cons hb,
      prod_eq_prod_Ico_succ_bot hb]
    rw [← comp_assoc, h_step (intervalHead hb), smul_comp, comp_assoc,
      ih (fun i ↦ X (intervalTail i)) (fun i ↦ h_step (intervalTail i)), comp_smul, smul_smul, ← comp_assoc]

/-- Pair two descending chains of weighted sums by summing over both chains' matrices. -/
lemma pairing_descending_weighted_matrix_sums
    {R : Type*} [Zero R] [Fintype R] {n F : Bool → ℕ → Type}
    [∀ z i, Fintype (n z i)] [∀ z i, DecidableEq (n z i)]
    [∀ z i, AddCommGroup (F z i)] [∀ z i, Module ℂ (F z i)] (m : ℕ)
    (step : ∀ z i, Matrix (n z (i + 1)) (n z i) R → F z (i + 1) →ₗ[ℂ] F z i)
    (weight : ∀ z i, Matrix (n z (i + 1)) (n z i) R → ℂ) (c : Bool → ℕ → ℂ)
    (P : F false 0 →ₗ[ℂ] F true 0 →ₗ[ℂ] ℂ) (y : F false m) (φ : F true m) :
    P (descendingChain (fun i ↦ c false i • ∑ Y, weight false i Y • step false i Y) m 0 y)
      (descendingChain (fun i ↦ c true i • ∑ Y, weight true i Y • step true i Y) m 0 φ) =
      (∏ z : Bool, ∏ i ∈ Ico 0 m, c z i) *
        ∑ X : ∀ z (i : ↥(Ico 0 m)), Matrix (n z (i.val + 1)) (n z i.val) R,
          (∏ z : Bool, ∏ i : ↥(Ico 0 m), weight z i.val (X z i)) *
            P (descendingChainWithMatrices (step false) (X false) y)
              (descendingChainWithMatrices (step true) (X true) φ) := by
  classical
  let G (z : Bool) := (i : ↥(Ico 0 m)) → Matrix (n z (i.val + 1)) (n z i.val) R
  let e : ((z : Bool) → G z) ≃ G true × G false :=
    { toFun := fun X ↦ (X true, X false)
      invFun := fun X z ↦ z.rec X.2 X.1
      left_inv := fun X ↦ funext fun z ↦ by cases z <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [descendingChain_weighted_matrix_sum m.zero_le (step false) (weight false),
    descendingChain_weighted_matrix_sum m.zero_le (step true) (weight true),
    ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.prod_bool, smul_apply, map_smul, smul_eq_mul]
  simp only [LinearMap.sum_apply, map_sum, smul_apply, map_smul, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun X _ ↦ ?_
  have h_false : e.symm (Y, X) false = X := rfl
  have h_true : e.symm (Y, X) true = Y := rfl
  rw [h_false, h_true]
  ac_rfl

end LinearMap
