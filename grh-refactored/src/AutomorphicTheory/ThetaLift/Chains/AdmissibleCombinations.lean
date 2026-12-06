module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains

/-!
# Admissible linear combinations

The coefficients of an admissible combination have prescribed support, a denominator bound
away from specified primes, and a bound for the sum of the absolute values of their conjugates.
These conditions give rules for linear maps, substitution, and tensor products.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

/-- The subring of complex numbers whose image under every ring homomorphism `ℂ → ℂ_p` is
integral (has norm at most `1`), for every prime `p` coprime to `n`. -/
def integralAway (n : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∀ (p : ℕ) [Fact p.Prime], p.Coprime n → ∀ ι : ℂ →+* ℂ_[p], ‖ι z‖ ≤ 1}
  mul_mem' hx hy p _ hp ι := by
    simpa using (mul_le_of_le_one_left (norm_nonneg _) (hx p hp ι)).trans (hy p hp ι)
  one_mem' := by simp
  add_mem' hx hy p _ hp ι := by
    grw [map_add, IsUltrametricDist.norm_add_le_max, hx p hp ι, hy p hp ι, max_self]
  zero_mem' := by simp
  neg_mem' := by simp

/-- The conditions on finitely supported coefficients `r`: the support lies in `A`, each `d * r x`
is integral away from `n` (`ThetaLift.Seesaw.integralAway`) and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for
all automorphisms `σ` of `ℂ`. -/
structure IsAdmissibleCoeffs {X : Type*} (A : Set X) (n d : ℕ) (p : Prop) (B : ℝ) (r : X →₀ ℂ) :
    Prop where
  /-- The points with a nonzero coefficient lie in `A`. -/
  support_subset : ∀ x ∈ r.support, x ∈ A
  /-- Every coefficient, multiplied by `d`, is integral away from `n`. -/
  integral (x : X) : d * r x ∈ integralAway n
  /-- If `p` holds, then for every field automorphism `σ` of `ℂ` the sum of the absolute values of
  the `σ`-conjugates of the coefficients is at most `B`. -/
  sum_norm_le : p → ∀ σ : ℂ ≃+* ℂ, r.sum (fun (_ : X) (c : ℂ) ↦ ‖σ c‖) ≤ B

variable {q c d k : ℕ} in
/-- For natural numbers `c`, `d`, `q` and `k`: if `c` divides `d * q ^ k`, then the complex number
`d / c` lies in `integralAway q`. -/
lemma div_mem_integralAway (h_dvd : c ∣ d * q ^ k) : (d / c : ℂ) ∈ integralAway q := by
  -- If `d * q ^ k = c * m` then `‖d‖ = ‖c‖ * ‖m‖` in `ℂ_[p]`, since `q` is a unit at `p`.
  -- So `‖d / c‖` is `‖m‖ ≤ 1`, or `0` if `c = 0`.
  obtain ⟨m, hm⟩ := h_dvd
  intro p _ hp ι
  have h_norm : ‖(d : ℂ_[p])‖ = ‖(c : ℂ_[p])‖ * ‖(m : ℂ_[p])‖ := by
    simpa [hp.norm_natCast_eq_one] using congrArg (fun a : ℕ ↦ ‖(a : ℂ_[p])‖) hm
  by_cases hc : c = 0 <;> simp [h_norm, hc, IsUltrametricDist.norm_natCast_le_one]

end ThetaLift.Seesaw

section AdmissibleComb

open Finsupp Function

variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  (v : α → Z)

/-- The statement that `z = ∑ r x • v x` for some finitely supported `r` with support in `A`,
denominator `d` away from `n` and, if `p` holds, size at most `B`
(`ThetaLift.Seesaw.IsAdmissibleCoeffs`). -/
def ThetaLift.Seesaw.IsAdmissibleCombination (A : Set α) (n d : ℕ) (p : Prop) (B : ℝ) (z : Z) : Prop :=
  ∃ r : α →₀ ℂ, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun (x : α) (c : ℂ) ↦ c • v x

namespace ThetaLift.Seesaw.IsAdmissibleCombination

variable {v} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}

open scoped Classical in
/-- The coefficient family of the sum over `s` is `c i` on `s` and zero elsewhere.
It is admissible and evaluates to `∑ i ∈ s, c i • v i`. -/
lemma sumCoeffs_spec {s : Finset α} {c : α → ℂ} (hc : ∀ i ∈ s, (d : ℂ) * c i ∈ integralAway n)
    (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) :
    let r := indicator s fun i _ ↦ c i
    IsAdmissibleCoeffs (s : Set α) n d p B r ∧ (∑ i ∈ s, c i • v i) = linearCombination ℂ v r := by
  dsimp only
  refine ⟨⟨support_indicator_subset _ _, fun x ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ s <;> simp [hx, hc]
  · exact (sum_indicator_index _ (by simp)).trans_le (hB hp σ)
  · rw [linearCombination_apply, sum_indicator_index _ (by simp)]

open scoped Classical in
/-- A finite sum `∑ i ∈ s, c i • v i` is an admissible combination over `s`, with denominator `d`
away from `n` and size `B` under `p`, if each `d * c i` is integral at the primes coprime to `n`
and, if `p` holds, `∑ i ∈ s, ‖σ (c i)‖ ≤ B` for all automorphisms `σ` of `ℂ`. -/
lemma of_sum {s : Finset α} {c : α → ℂ} (hc : ∀ i ∈ s, (d : ℂ) * c i ∈ integralAway n)
    (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) :
    IsAdmissibleCombination v s n d p B (∑ i ∈ s, c i • v i) := by
  exact ⟨_, sumCoeffs_spec hc hB⟩

/-- The family `Finsupp.single x c` is admissible and evaluates to `c • v x`. -/
lemma singleCoeffs_spec {c : ℂ} {x : α} (hx : x ∈ A) (hc_int : (d : ℂ) * c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) :
    IsAdmissibleCoeffs A n d p 1 (Finsupp.single x c) ∧
      c • v x = linearCombination ℂ v (.single x c) := by
  classical
  refine ⟨⟨fun y hy ↦ ?_, fun y ↦ ?_, by simpa using hc_size⟩, by simp⟩
  · rwa [Finset.mem_singleton.1 (support_single_subset hy)]
  · by_cases hy : x = y <;> simp [hy, hc_int]

/-- A single term `c • v x` with `x ∈ A` is an admissible combination of size `1` if `d · c` is
integral away from `n` and, under `p`, all conjugates `σ c` have absolute value at most `1`. -/
lemma smul_single {c : ℂ} {x : α} (hx : x ∈ A) (hc_int : (d : ℂ) * c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleCombination v A n d p 1 (c • v x) := by
  exact ⟨_, singleCoeffs_spec hx hc_int hc_size⟩

/-- Each vector `v x` with `x ∈ A` is an admissible combination of size `1`, for any
denominator `d`. -/
lemma single (x : α) (hx : x ∈ A) : IsAdmissibleCombination v A n d p 1 (v x) := by
  simpa using smul_single (v := v) (c := 1) hx (by simp) (by simp)

/-- Substitution gives the coefficient family `∑ x ∈ c.support, c x • r x`. -/
noncomputable def bindCoeffs (c : α →₀ ℂ) (r : α → α' →₀ ℂ) : α' →₀ ℂ :=
  linearCombination ℂ r c

/-- Admissibility and evaluation of the substituted coefficients. -/
lemma bindCoeffs_spec {v' : α' → Z} {e : ℕ} {B' C : ℝ} {d' : ℕ} {c : α →₀ ℂ}
    {r : α → α' →₀ ℂ} (hc : IsAdmissibleCoeffs A n d p B c)
    (hr : ∀ x ∈ c.support, IsAdmissibleCoeffs A' n d' p B' (r x))
    (hv_eq : ∀ x ∈ c.support, v x = linearCombination ℂ v' (r x))
    (hd : d * d' ∣ e) (hB : p → B * |B'| ≤ C) :
    IsAdmissibleCoeffs A' n e p C (bindCoeffs c r) ∧
      linearCombination ℂ v c = linearCombination ℂ v' (bindCoeffs c r) := by
  classical
  obtain ⟨k, rfl⟩ := hd
  set t := bindCoeffs c r
  have h_sum : t = ∑ x ∈ c.support, c x • r x :=
    linearCombination_apply ℂ (v := r) c
  refine ⟨⟨fun y hy ↦ ?_, fun y ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · -- A point `y` of the support lies in the support of some `r x`, so `y ∈ A'`.
    rw [h_sum] at hy
    obtain ⟨x, hx, hy_mem⟩ := mem_support_finsetSum y hy
    exact (hr x hx).support_subset y (support_smul hy_mem)
  · have h_eq : ↑(d * d' * k) * t y = ∑ x ∈ c.support, k * (d * c x * (d' * r x y)) := by
      simp [h_sum, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [h_eq]
    exact sum_mem fun x hx ↦ mul_mem (by simp) (mul_mem (hc.integral x) ((hr x hx).integral y))
  · -- Triangle inequality, then the size bounds of the `r x` and of `c`.
    let T : Finset α' := t.support
    have h_size (x : α) (hx : x ∈ c.support) : ∑ y ∈ T, ‖σ (r x y)‖ ≤ |B'| := by
      grw [← le_abs_self, ← (hr x hx).sum_norm_le hp σ, ← Finset.sum_filter_ne_zero, sum]
      gcongr
      simp [Finset.subset_iff]
    calc ∑ y ∈ T, ‖σ (t y)‖
      _ ≤ ∑ y ∈ T, ∑ x ∈ c.support, ‖σ (c x)‖ * ‖σ (r x y)‖ :=
        T.sum_le_sum fun y _ ↦ by simpa [h_sum] using norm_sum_le c.support fun x ↦ σ (c x * r x y)
      _ = ∑ x ∈ c.support, ‖σ (c x)‖ * ∑ y ∈ T, ‖σ (r x y)‖ := by simp [Finset.mul_sum, T.sum_comm]
      _ ≤ ∑ x ∈ c.support, ‖σ (c x)‖ * |B'| := Finset.sum_le_sum fun x hx ↦ by grw [h_size x hx]
      _ ≤ C := by grw [← Finset.sum_mul, ← hB hp, ← hc.sum_norm_le hp σ, sum]
  · calc linearCombination ℂ v c
      _ = linearCombination ℂ (linearCombination ℂ v' ∘ r) c := by
        simp only [linearCombination_apply, Finsupp.sum, Function.comp_apply]
        exact Finset.sum_congr rfl fun x hx ↦ congrArg (c x • ·) (hv_eq x hx)
      _ = linearCombination ℂ v' t :=
        (apply_linearCombination ℂ (linearCombination ℂ v') r c).symm

/-- Substitution. Fix a natural number `n` and a proposition `p`. A vector is an admissible
combination of the `v x`, `x ∈ A`, with denominator `d` and size `B` if it is a finite sum
`∑ r x • v x` over points of `A` in which each `d * r x` is integral at the primes coprime to `n`
and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let `z` be such a
combination, and let each `v x`, `x ∈ A`, be an admissible combination of the `v' y`, `y ∈ A'`, with
denominator `d'` and size `B'`. Then `z` is an admissible combination of the `v' y`, `y ∈ A'`, with
any denominator `e` divisible by `d d'` and any size `C` that is at least `B |B'|` if `p` holds. -/
lemma bind {v' : α' → Z} {e : ℕ} {C : ℝ} (hz : IsAdmissibleCombination v A n d p B z) (d' : ℕ)
    (B' : ℝ) (hv : ∀ x ∈ A, IsAdmissibleCombination v' A' n d' p B' (v x)) (hd : d * d' ∣ e)
    (hB : p → B * |B'| ≤ C) : IsAdmissibleCombination v' A' n e p C z := by
  classical
  -- If `z = ∑ c x • v x` and `v x = ∑ r x y • v' y`, take the coefficients `∑ c x • r x`.
  obtain ⟨c, hc, rfl⟩ := hz
  have h_coeffs : ∀ x ∈ c.support, ∃ r : α' →₀ ℂ, IsAdmissibleCoeffs A' n d' p B' r ∧
      v x = linearCombination ℂ v' r := fun x hx ↦ hv x (hc.support_subset x hx)
  choose! r hr hv_eq using h_coeffs
  exact ⟨_, bindCoeffs_spec hc hr hv_eq hd hB⟩

/-- Substitution without loss: if each `v x`, `x ∈ A`, is an admissible combination of the `v' y`,
`y ∈ A'`, with denominator `1` and size `1`, then an admissible combination of the `v x` is one of
the `v' y`, with the same denominator and size. -/
lemma bind_one {v' : α' → Z} (hz : IsAdmissibleCombination v A n d p B z)
    (hv : ∀ x ∈ A, IsAdmissibleCombination v' A' n 1 p 1 (v x)) :
    IsAdmissibleCombination v' A' n d p B z :=
  hz.bind 1 1 hv (by simp) (by simp)

/-- A linear map `L` sends an admissible combination of the `v x` to one of the `L (v x)`, with the
same coefficients. -/
lemma map (hz : IsAdmissibleCombination v A n d p B z) (L : Z →ₗ[ℂ] Z') :
    IsAdmissibleCombination (L ∘ v) A n d p B (L z) := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, by simp [sum]⟩

/-- Admissible combinations are stable under a scalar `c` that is integral away from `n` and, if
`p` holds, has all conjugates `σ c` of absolute value at most `1`. -/
lemma smul (hz : IsAdmissibleCombination v A n d p B z) {c : ℂ} (hc_int : c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleCombination v A n d p B (c • z) :=
  (hz.map (LinearMap.lsmul ℂ Z c)).bind_one fun _ hx ↦
    smul_single hx (by simpa using hc_int) hc_size

/-- Admissible combinations are stable under a scalar that is `0` or a root of unity. -/
lemma smul_of_eq_zero_or_isOfFinOrder (hz : IsAdmissibleCombination v A n d p B z) {ζ : ℂ}
    (hζ : ζ = 0 ∨ IsOfFinOrder ζ) : IsAdmissibleCombination v A n d p B (ζ • z) := by
  obtain rfl | hζ := hζ
  · exact hz.smul (zero_mem _) (by simp)
  · -- Every ring homomorphism sends a root of unity to a root of unity, which has norm `1`.
    exact hz.smul (fun _ _ _ ι ↦ (ι.toMonoidHom.isOfFinOrder hζ).norm_eq_one.le)
      fun _ σ ↦ (σ.toMonoidHom.isOfFinOrder hζ).norm_eq_one.le

/-- If each `v x`, `x ∈ A`, is a root of unity times some `v' y`, `y ∈ A'`, then an admissible
combination of the `v x` is one of the `v' y`, with the same denominator and size. -/
lemma of_eq_isOfFinOrder_smul {v' : α' → Z} (hz : IsAdmissibleCombination v A n d p B z)
    (hv : ∀ x ∈ A, ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A', v x = ζ • v' y) :
    IsAdmissibleCombination v' A' n d p B z := by
  refine hz.bind_one fun x hx ↦ ?_
  obtain ⟨ζ, hζ, y, hy, hxy⟩ := hv x hx
  simpa only [hxy] using (single y hy).smul_of_eq_zero_or_isOfFinOrder (.inr hζ)

/-- Fix a natural number `n` and a proposition `p`. A vector is an admissible combination of the
`v x`, `x ∈ A`, with denominator `d` and size `B` if it is a finite sum `∑ r x • v x` over points of
`A` in which each `d * r x` is integral at the primes coprime to `n` and, if `p` holds,
`∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let `z` be such a combination, and let `z'` be
one of the `v' y`, `y ∈ A'`, with denominator `d'` and size `B'`. For a bilinear map `b`, the value
`b z z'` is an admissible combination of the `b (v x) (v' y)`, `(x, y) ∈ A × A'`, with denominator
`d d'` and size `B |B'|`. -/
lemma map_bilinear {v' : α' → Z'} {d' : ℕ} {B' : ℝ} {z' : Z'}
    (hz : IsAdmissibleCombination v A n d p B z) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : Z →ₗ[ℂ] Z' →ₗ[ℂ] W) (hz' : IsAdmissibleCombination v' A' n d' p B' z') :
    IsAdmissibleCombination (fun x : α × α' ↦ b (v x.1) (v' x.2)) (A ×ˢ A') n (d * d') p (B * |B'|)
      (b z z') := by
  -- Expand `z` in the first variable, then `z'` in the second.
  have h_left : IsAdmissibleCombination (fun x ↦ b (v x) z') A n d p B (b z z') :=
    hz.map (b.flip z')
  refine h_left.bind d' B' (fun x hx ↦ ?_) dvd_rfl fun _ ↦ le_rfl
  exact (hz'.map (b (v x))).bind_one fun y hy ↦ single (x, y) ⟨hx, hy⟩

variable {bounded : Prop} in
/-- Let `z` be an admissible combination of the `v x`, `x ∈ A`, with denominator `d` away from `n`,
and let `p` be a prime coprime to `n`. Then `d z` lies in every module `M` that contains these `v x`
over `AutomorphicForm.embValRing`, the ring of complex numbers whose image under the chosen homomorphism
`ιₚ : ℂ → ℂ_p` is integral. -/
lemma smul_mem (hz : IsAdmissibleCombination v A n d bounded B z) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : p.Coprime n) {M : Submodule embValRing Z} (hv : ∀ x ∈ A, v x ∈ M) : (d : ℂ) • z ∈ M := by
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [smul_sum, smul_smul]
  exact sum_mem fun x hx ↦
    M.smul_mem ⟨d * r x, hr.integral x p hp ιₚ⟩ (hv x (hr.support_subset x hx))

/-- Let `d ≠ 0` and let `z` be an admissible combination of the `C • v x`, `x ∈ A`, with denominator
`d` and size `B`. Then `a • z`, multiplied by `normUnit (a * C / d)` (which is `d / (a C)`, or `1`
if `a C = 0`), is an admissible combination of the `v x`, `x ∈ A`, with denominator `1` and size
`d B`. -/
lemma normUnit_smul {C : ℂ} (a : ℂ) (hd : d ≠ 0)
    (hz : IsAdmissibleCombination (fun x : α ↦ C • v x) A n d p B z) :
    IsAdmissibleCombination v A n 1 p (d * B) ((normUnit (a * C / d)).val • a • z) := by
  -- If `z` has coefficients `r`, the rescaled vector is `0` when `a * C = 0`, and otherwise the
  -- combination of the `v x` with coefficients `d • r`.
  obtain ⟨r, ⟨h_supp, h_int, h_size⟩, rfl⟩ := hz
  let z₀ : Z := r.sum fun x c ↦ c • v x
  have h_comb : IsAdmissibleCombination v A n 1 p (d * B) ((d : ℂ) • z₀) := by
    refine ⟨d • r, ⟨fun x hx ↦ h_supp x (support_smul hx), fun x ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
    · simpa using h_int x
    · simpa [sum_smul_index', ← mul_sum, hd.pos] using h_size hp σ
    · simp [z₀, sum_smul_index', smul_sum, smul_smul]
  have h_vec : (normUnit (a * C / d)).val • a • (r.sum fun x c ↦ c • C • v x) =
      ((normUnit (a * C / d)).val * (a * C)) • z₀ := by
    simp [z₀, smul_sum, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  rw [h_vec]
  by_cases haC : a * C = 0
  · simpa [haC] using h_comb.smul (zero_mem _) (c := 0) (by simp)
  · simpa [normUnit, haC, hd] using h_comb

end ThetaLift.Seesaw.IsAdmissibleCombination

end AdmissibleComb

open Function in
/-- Fix a natural number `n` and a proposition `p`. A vector is an admissible combination of vectors
`w x`, over a set of indices `x`, with denominator `d` and size `B` if it is a finite sum
`∑ r x • w x` over that set in which each `d * r x` is integral at the primes coprime to `n` and, if
`p` holds, `∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let each `f i`, `i < m`, be such a
combination of the vectors `v i (s, t)` with `s ∈ A (2 i)` and `t ∈ A (2 i + 1)`. Then the pure
tensor `f (m - 1) ⊗ ⋯ ⊗ f 0` is an admissible combination, over the families `y` with all
`y j ∈ A j`, of the pure tensors of the `v i (y (2 i), y (2 i + 1))`, with denominator `d ^ m` and
size `|B| ^ m`. -/
lemma ThetaLift.Seesaw.IsAdmissibleCombination.pure {n : ℕ} {p : Prop} {α : ℕ → Type*} {F : ℕ → Type}
    [∀ j : ℕ, AddGroup (α j)] [∀ j : ℕ, AddCommGroup (F j)] [∀ j : ℕ, Module ℂ (F j)]
    {v : ∀ i : ℕ, α (2 * i) × α (2 * i + 1) → F i} {A : ∀ j : ℕ, AddSubgroup (α j)}
    {f : ∀ i : ℕ, F i} (d : ℕ) (B : ℝ) (m : ℕ)
    (hf : ∀ i < m, IsAdmissibleCombination (v i) (A (2 * i) ×ˢ A (2 * i + 1)) n d p B (f i)) :
    IsAdmissibleCombination
      (fun y : ∀ j : ℕ, α j ↦ TensorChain.pure (fun i : ℕ ↦ v i (y (2 * i), y (2 * i + 1))) m)
      {y : (j : ℕ) → α j | ∀ j : ℕ, y j ∈ A j} n (d ^ m) p (|B| ^ m) (TensorChain.pure f m) := by
  induction m with
  | zero =>
    -- The empty tensor is `1` for every family, in particular for `y = 0`.
    rw [pow_zero, pow_zero]
    exact single 0 (by simp)
  | succ m ih =>
    -- Tensor the first `m` factors with the last (`map_bilinear`), then merge a point `s` for the
    -- former and a pair `t` for the latter by updating the coordinates `2 m`, `2 m + 1` of `s`.
    let w (y : ∀ j : ℕ, α j) : TensorChain F m :=
      TensorChain.pure (fun i : ℕ ↦ v i (y (2 * i), y (2 * i + 1))) m
    have h_tensor : IsAdmissibleCombination
        (fun x : (∀ j : ℕ, α j) × α (2 * m) × α (2 * m + 1) ↦ v m x.2 ⊗ₜ[ℂ] w x.1)
        ({y | ∀ j : ℕ, y j ∈ A j} ×ˢ A (2 * m) ×ˢ A (2 * m + 1)) n (d ^ m * d) p (|B| ^ m * |B|)
        (f m ⊗ₜ[ℂ] TensorChain.pure f m) :=
      (ih fun i hi ↦ hf i (by lia)).map_bilinear (TensorProduct.mk ℂ _ _).flip (hf m (by lia))
    -- By definition, the pure tensor of length `m + 1` is `f m ⊗ₜ` the one of length `m`.
    rw [pow_succ, pow_succ]
    refine h_tensor.of_eq_isOfFinOrder_smul fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_
    let y : ∀ j : ℕ, α j := update (update s (2 * m) t.1) (2 * m + 1) t.2
    have h_init : w y = w s := TensorChain.pure_congr (by grind)
    refine ⟨1, .one, y, by grind [SetLike.mem_coe], ?_⟩
    change v m t ⊗ₜ[ℂ] w s = (1 : ℂ) • v m (y (2 * m), y (2 * m + 1)) ⊗ₜ[ℂ] w y
    simp [h_init, y]
