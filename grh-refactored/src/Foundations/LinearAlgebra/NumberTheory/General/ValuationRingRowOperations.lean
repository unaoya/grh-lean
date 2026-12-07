module

public import Foundations.PowerSeries.General.Algebra.SeriesCongruences

/-! # Row operations over the p-adic valuation ring -/

open FormalSeries MatrixAlgebra

@[expose] public section

open Finset Matrix

open scoped Classical in
/-- Divide values in the ambient field, returning an integral coefficient when possible. -/
noncomputable def MatrixAlgebra.integralDirectionQuotient {p : ℕ} [Fact p.Prime]
    (a b : PadicComplexInt p) : PadicComplexInt p :=
  if h : (a : ℂ_[p]) / b ∈ PadicComplexInt p then ⟨_, h⟩ else 0

/-- Eliminate the values of a single form, with the first largest pivot in row order. -/
noncomputable def MatrixAlgebra.directionRowOperation {p : ℕ} [Fact p.Prime] {m : ℕ}
    (a : Fin m → PadicComplexInt p) (α : PadicComplexInt p) : Matrix (Fin m) (Fin m) (PadicComplexInt p) :=
  match (List.finRange m).argmax fun k ↦ ‖(a k : ℂ_[p])‖ with
  | none => 1
  | some k₀ => updateCol 1 k₀ fun k ↦ if k = k₀ then α else -integralDirectionQuotient (a k) (a k₀)

/-- The row operation has determinant dividing the modulus and imposes divisibility on the form. -/
lemma MatrixAlgebra.directionRowOperation_spec {p : ℕ} [Fact p.Prime] {m : ℕ} (a : Fin m → PadicComplexInt p)
    (α : PadicComplexInt p) :
    let u := directionRowOperation a α
    u.det ∣ α ∧ ∀ k : Fin m, α ∣ (u *ᵥ a) k := by
  let weight (k : Fin m) := ‖(a k : ℂ_[p])‖
  have h_all (k : Fin m) : k ∈ List.finRange m := List.mem_finRange k
  cases h_arg : (List.finRange m).argmax weight with
  | none =>
    have h_empty : List.finRange m = [] := List.argmax_eq_none.1 h_arg
    refine ⟨?_, fun k ↦ ?_⟩
    · have h_none : (List.finRange m).argmax (fun k ↦ ‖(a k : ℂ_[p])‖) = none := h_arg
      simp [directionRowOperation, h_none]
    · have h := h_all k
      rw [h_empty] at h
      simp at h
  | some k₀ =>
    have h_pivot : k₀ ∈ (List.finRange m).argmax weight := by simp [h_arg]
    have h_max (k : Fin m) : weight k ≤ weight k₀ := List.le_of_mem_argmax (h_all k) h_pivot
    let c (k : Fin m) := integralDirectionQuotient (a k) (a k₀)
    have hc (k : Fin m) : a k = a k₀ * c k := by
      obtain ⟨t, ht⟩ := dvd_iff_norm_le.2 (h_max k)
      by_cases h₀ : (a k₀ : ℂ_[p]) = 0
      · apply Subtype.ext
        simp [c, integralDirectionQuotient, ht, h₀]
      · have h_quot : (a k : ℂ_[p]) / a k₀ = (t : ℂ_[p]) := by simp [ht, h₀]
        have h_mem : (a k : ℂ_[p]) / a k₀ ∈ PadicComplexInt p := h_quot.symm ▸ t.property
        have h_c : c k = t := by
          apply Subtype.ext
          change (integralDirectionQuotient (a k) (a k₀) : ℂ_[p]) = _
          rw [integralDirectionQuotient, dite_eq_left h_mem]
          exact h_quot
        rwa [h_c]
    let b (k : Fin m) : PadicComplexInt p := if k = k₀ then α else -c k
    let u : Matrix (Fin m) (Fin m) (PadicComplexInt p) := updateCol 1 k₀ b
    have h_u : directionRowOperation a α = u := by
      have h_some : (List.finRange m).argmax (fun k ↦ ‖(a k : ℂ_[p])‖) = some k₀ := h_arg
      simp [directionRowOperation, h_some, u, b, c]
    have h_det : u.det = α := by simp [u, b, ← cramer_apply, cramer_one]
    have h_value (k : Fin m) : (u *ᵥ a) k = b k * a k₀ + if k = k₀ then 0 else a k := by
      have h_rest : ∑ l ∈ univ.erase k₀, u k l * a l =
          ∑ l ∈ univ.erase k₀, if k = l then a l else 0 :=
        sum_congr rfl fun l hl ↦ by simp [u, ne_of_mem_erase hl, Matrix.one_apply]
      rw [mulVec, dotProduct, ← add_sum_erase univ _ (mem_univ k₀), h_rest]
      simp [u]
    change (directionRowOperation a α).det ∣ α ∧ ∀ k, α ∣ (directionRowOperation a α *ᵥ a) k
    rw [h_u]
    refine ⟨h_det.dvd, fun k ↦ ?_⟩
    obtain rfl | hk := eq_or_ne k k₀
    · simp [h_value, b]
    · simp [h_value, b, hk, hc k, mul_comm]

/-- Impose the congruences on a supplied list of forms by composing the row operations. -/
noncomputable def MatrixAlgebra.directionRowOperations {p : ℕ} [Fact p.Prime] {ι : Type*} {m : ℕ}
    (indices : List ι) (A : ι → Fin m → PadicComplexInt p) (α : ι → PadicComplexInt p) :
    Matrix (Fin m) (Fin m) (PadicComplexInt p) :=
  indices.foldr (fun i g ↦ directionRowOperation (g *ᵥ A i) (α i) * g) 1

/-- The composed operations impose every congruence on the list. -/
lemma MatrixAlgebra.directionRowOperations_spec {p : ℕ} [Fact p.Prime] {ι : Type*} {m : ℕ}
    (indices : List ι) (A : ι → Fin m → PadicComplexInt p) (α : ι → PadicComplexInt p) :
    let g := directionRowOperations indices A α
    g.det ∣ (indices.map α).prod ∧ ∀ i ∈ indices, ∀ k : Fin m, α i ∣ (g *ᵥ A i) k := by
  induction indices with
  | nil => simp [directionRowOperations]
  | cons i indices ih =>
    let g := directionRowOperations indices A α
    let u := directionRowOperation (g *ᵥ A i) (α i)
    obtain ⟨hg_det, hg_dvd⟩ := ih
    obtain ⟨hu_det, hu_dvd⟩ := directionRowOperation_spec (g *ᵥ A i) (α i)
    change (u * g).det ∣ ((i :: indices).map α).prod ∧
      ∀ j ∈ i :: indices, ∀ k, α j ∣ ((u * g) *ᵥ A j) k
    refine ⟨?_, fun j hj k ↦ ?_⟩
    · simpa only [det_mul, List.map_cons, List.prod_cons] using mul_dvd_mul hu_det hg_det
    · rw [← mulVec_mulVec]
      obtain rfl | hj_old := List.mem_cons.1 hj
      · exact hu_dvd k
      · rw [mulVec, dotProduct]
        exact dvd_sum fun l _ ↦ (hg_dvd j hj_old l).mul_left (u k l)

/-- Let `π` divide `p`, and let `root x` be a `p ^ e`-th root of `x`. If `root π` divides the linear
form `∑ root (y' a) * β a`, then `π` divides the pairing `∑ β a ^ p ^ e * y' a`, as `p ^ e`-th
powers are additive modulo `p`. -/
lemma MatrixAlgebra.dvd_sum_pow_mul_of_root_dvd {p : ℕ} [Fact p.Prime] {O n : Type*} [CommRing O] [Fintype n]
    {π : O} (hπ : π ∣ (p : O)) {e : ℕ} {root : O → O} (h_root : ∀ x : O, root x ^ p ^ e = x)
    {β y' : n → O} (h_dvd : root π ∣ ∑ a : n, root (y' a) * β a) :
    π ∣ ∑ a : n, β a ^ p ^ e * y' a := by
  have h_pow : π ∣ (∑ a, root (y' a) * β a) ^ p ^ e := by
    simpa only [h_root] using pow_dvd_pow_of_dvd h_dvd (p ^ e)
  have h_additive : π ∣ (∑ a, root (y' a) * β a) ^ p ^ e - ∑ a, β a ^ p ^ e * y' a := by
    simpa only [mul_pow, h_root, mul_comm] using
      dvd_sum_pow_sub_sum hπ univ (fun a ↦ root (y' a) * β a) e
  exact (dvd_sub_right h_pow).1 h_additive

/-- The value of the form with coefficients `∑ a, x a * y a k` on a row `u` is the pairing of `x`
with the combination of the vectors `y · k` given by `u`. -/
lemma MatrixAlgebra.dotProduct_sum_mul {O n : Type*} [CommRing O] [Fintype n] {h : ℕ} (u : Fin h → O)
    (x : n → O) (y : n → ℕ → O) :
    (u ⬝ᵥ fun k : Fin h ↦ ∑ a : n, x a * y a k) =
      ∑ a : n, x a * (u ⬝ᵥ fun k : Fin h ↦ y a k) := by
  simp only [dotProduct, mul_sum, mul_left_comm]
  exact sum_comm
