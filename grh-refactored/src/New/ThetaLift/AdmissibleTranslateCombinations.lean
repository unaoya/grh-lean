module

public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Weil.DualPair.WeilAction
public import Lib.Weil.DualPair.TwoEdges
public import Lib.Weil.Construction.AlgebraicMultiplier

/-!
# Admissible combinations of translates

Weighted translates give the admissible combinations of Weil vectors. Substitution multiplies the denominator and size bounds, and the vacuum and Schrödinger operators supply admissible combinations.
-/

@[expose] public section

noncomputable section

section LatticeAndTorsionDefs

open Matrix Valued

namespace New

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

namespace Seesaw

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
is integral away from `n` (`New.Seesaw.integralAway`) and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for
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

section

variable {E : Type*} [Field E] [NumberField E]

/-- The group of finite adelic vectors `x` such that `d i * x i` is integral at every place `w` not
dividing `q`, for every index `i`. There is no condition at the places dividing `q`. -/
def weightedTranslations (q : ℕ) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) where
  carrier := {x : ι → 𝔸f E | ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v ((d i * x i) w) ≤ 1}
  add_mem' {x y} hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  zero_mem' := by simp
  neg_mem' := by simp

/-- The group of finite adelic vectors `x` indexed by `ι` such that `d * x i` is integral at every
place `w` not dividing `q`, for every index `i`. -/
abbrev translations (ι : Type*) (q : ℕ) (d : 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedTranslations (E := E) q fun _ : ι ↦ d

end

end Seesaw

end New

end LatticeAndTorsionDefs

namespace New

variable {E : Type} [Field E] [CMType E] {q p c d k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  [Fact p.Prime]

/-- For natural numbers `c`, `d`, `q` and `k`: if `c` divides `d * q ^ k`, then the complex number
`d / c` lies in `integralAway q`. -/
lemma Seesaw.div_mem_integralAway (h_dvd : c ∣ d * q ^ k) : (d / c : ℂ) ∈ integralAway q := by
  -- If `d * q ^ k = c * m` then `‖d‖ = ‖c‖ * ‖m‖` in `ℂ_[p]`, since `q` is a unit at `p`.
  -- So `‖d / c‖` is `‖m‖ ≤ 1`, or `0` if `c = 0`.
  obtain ⟨m, hm⟩ := h_dvd
  intro p _ hp ι
  have h_norm : ‖(d : ℂ_[p])‖ = ‖(c : ℂ_[p])‖ * ‖(m : ℂ_[p])‖ := by
    simpa [hp.norm_natCast_eq_one] using congrArg (fun a : ℕ ↦ ‖(a : ℂ_[p])‖) hm
  by_cases hc : c = 0 <;> simp [h_norm, hc, IsUltrametricDist.norm_natCast_le_one]

omit [Fact p.Prime] in
/-- If `p` is coprime to `q`, a finite adelic unitary point that is integral at all places not
dividing `q` is integral at the places above `p`. -/
lemma Seesaw.localLevel_le_integralAbove_of_coprime (hp : p.Coprime q) :
    localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal} ≤ integralAbove n p :=
  -- A place above `p` is not above `q`.
  fun _ hg w hw ↦ hg w (w.isPrime.notMem_of_isCoprime_of_mem hp.cast hw)

/-- Let the automorphic character `a` of the norm-one adeles have weight `e` (its exponents at the
infinite places) and tame part `ψ` (its characters of the residue fields), and let the finite adelic
unitary point `g` be integral above `p`. Then the value of `a` at `New.detFin s g`, the determinant
of `(1, g)` in the unitary group of signature `s`, has norm `1` under every ring homomorphism
`ι : ℂ → ℂ_p`. -/
lemma AutChar.HasWeight.norm_apply_detFin_eq_one {ι : ℂ →+* ℂ_[p]} {g : Gf E n} {a : AutChar E}
    {e : NumberField.InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {s : n → ℤˣ} [ha : a.HasWeight e ψ] (hg : g ∈ integralAbove n p) :
    ‖ι (a.val (detFin s g))‖ = 1 := by
  -- By `norm_padic_eq_prod` the norm is a product of powers of the norms of `det g` at primes above
  -- `p`, where `det g` is a unit.
  have h_unit (τ : NumberField.InfinitePlace E) :
      ‖adeleExtension (ι.comp (Φ τ)) (detFin s g).val.2‖ = 1 := by
    let w : FinPlace E := placeOfEmb (ι.comp (Φ τ))
    have h_val : Valued.v ((detFin s g).val.2 w) = Valued.v ((1 : 𝔸f E) w) := by
      simp [mem_intGL_iff_det.1 (hg w (natCast_mem_placeOfEmb _))]
    simpa using (norm_adeleExtension_eq_iff _ 1).2 h_val
  simp only [ha.norm_padic_eq_prod ι (detFin s g) (by simp [funext_iff]), h_unit, one_zpow,
    Finset.prod_const_one]

end New

section AdmissibleComb

open Finsupp Function

variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  (v : α → Z)

/-- The statement that `z = ∑ r x • v x` for some finitely supported `r` with support in `A`,
denominator `d` away from `n` and, if `p` holds, size at most `B`
(`New.Seesaw.IsAdmissibleCoeffs`). -/
def New.Seesaw.IsAdmissibleCombination (A : Set α) (n d : ℕ) (p : Prop) (B : ℝ) (z : Z) : Prop :=
  ∃ r : α →₀ ℂ, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun (x : α) (c : ℂ) ↦ c • v x

namespace New.Seesaw.IsAdmissibleCombination

variable {v} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}

open scoped Classical in
/-- Coefficients of a finite sum. -/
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

/-- Coefficients of a single term. -/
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

/-- Coefficients after substituting one finite linear combination into another. -/
noncomputable def bindCoeffs (c : α →₀ ℂ) (r : α → α' →₀ ℂ) : α' →₀ ℂ :=
  ∑ x ∈ c.support, c x • r x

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
  let t : α' →₀ ℂ := ∑ x ∈ c.support, c x • r x
  change IsAdmissibleCoeffs _ _ _ _ _ t ∧ _ = linearCombination ℂ v' t
  refine ⟨⟨fun y hy ↦ ?_, fun y ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · -- A point `y` of the support lies in the support of some `r x`, so `y ∈ A'`.
    obtain ⟨x, hx, hy_mem⟩ := mem_support_finsetSum y hy
    exact (hr x hx).support_subset y (support_smul hy_mem)
  · have h_eq : ↑(d * d' * k) * t y = ∑ x ∈ c.support, k * (d * c x * (d' * r x y)) := by
      simp [t, Finset.mul_sum, mul_assoc, mul_left_comm]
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
        T.sum_le_sum fun y _ ↦ by simpa [t] using norm_sum_le c.support fun x ↦ σ (c x * r x y)
      _ = ∑ x ∈ c.support, ‖σ (c x)‖ * ∑ y ∈ T, ‖σ (r x y)‖ := by simp [Finset.mul_sum, T.sum_comm]
      _ ≤ ∑ x ∈ c.support, ‖σ (c x)‖ * |B'| := Finset.sum_le_sum fun x hx ↦ by grw [h_size x hx]
      _ ≤ C := by grw [← Finset.sum_mul, ← hB hp, ← hc.sum_norm_le hp σ, sum]
  · calc c.sum (fun x a ↦ a • v x)
      _ = ∑ x ∈ c.support, c x • linearCombination ℂ v' (r x) :=
        Finset.sum_congr rfl fun x hx ↦ congrArg (c x • ·) (hv_eq x hx)
      _ = t.sum fun y a ↦ a • v' y := by simp only [← linearCombination_apply, t, map_sum, map_smul]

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
over `New.embValRing`, the ring of complex numbers whose image under the chosen homomorphism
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

end New.Seesaw.IsAdmissibleCombination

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
lemma New.Seesaw.IsAdmissibleCombination.pure {n : ℕ} {p : Prop} {α : ℕ → Type*} {F : ℕ → Type}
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

section MovedVacuumComb

open Matrix Complex AddSubgroup Finset

/-- Let `E` be a CM field with Weil data, `V` a hermitian space over `E` with coordinates `n` and
signs `s`, and `ω` its Weil representation. Let `g` be a finite adelic unitary matrix, and factor as
`c * C` its multiplier `finMultiplier g = υ(det u) |det u|^(-1/2)`, with `υ` the splitting character
of the Weil data and `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. Translate the vacuum `vacElem` by `x`, with the
Heisenberg operator `finHeisenbergOp x`, and apply `ω (1, g)`. The result is a finite sum
`∑ r y • C • finHeisenbergOp y vacElem` over `y` in `A`, for any set `A` that contains all
`g (x + z)` with `z` in the lattice `Ôⁿ`. If `d c / ‖finMultiplier g‖ ^ 2` is integral at the primes
coprime to `q`, so is each `d * r y`. The proposition `p` is arbitrary: if under `p` all conjugates
`σ c` have absolute value at most `1`, then under `p` all `∑ ‖σ (r y)‖ ≤ 1`. -/
lemma New.Seesaw.isAdmissibleCombination_weil_vacElem {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) {q d : ℕ} {g : Gf E n} {x : n → 𝔸f E}
    {A : Set (n → 𝔸f E)} {p : Prop} {C c : ℂ} (hcC : c * C = finMultiplier g)
    (h_mem : ∀ z ∈ stdLattice E n, (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ A)
    (h_int : (d : ℂ) * (c / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q)
    (h_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ C • V.finHeisenbergOp y V.vacElem) A q d p 1
      (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  -- Let `H` be the group of lattice vectors that `g` keeps in the lattice. Its index is
  -- `‖finMultiplier g‖ ^ 2`, and `ω g vacElem` is a multiple of the sum of the translates of
  -- `vacElem` by `g z`, over representatives `z` of the classes modulo `H`.
  let M : Matrix n n (𝔸f E) := g
  let L : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let H : AddSubgroup L := (L.comap M.mulVecLin).addSubgroupOf L
  have h_index : ‖finMultiplier g‖ ^ 2 = H.index := norm_finMultiplier_sq g
  have h_index_ne : H.index ≠ 0 := fun h_zero ↦ by simp [h_zero, finMultiplier_ne_zero] at h_index
  have : Fintype (L ⧸ H) := fintypeOfIndexNeZero h_index_ne
  -- `ζ z` is the root of unity in the product of the translations by `g x` and `g z`.
  let ζ (z : L ⧸ H) : ℂ :=
    stdLattice.selfDualAddChar E (star stdLattice.traceOneAdele * star (M *ᵥ z.out) ⬝ᵥ M *ᵥ x)
  set a : ℂ := c / (‖finMultiplier g‖ : ℂ) ^ 2 with ha
  have h_sum : V.ω (1, g) (V.finHeisenbergOp x V.vacElem) =
      ∑ z : L ⧸ H, a • ζ z • C • V.finHeisenbergOp (M *ᵥ (x + z.out)) V.vacElem := by
    rw [V.omega_finHeisenbergOp, V.omega_vacElem_sum, finsum_eq_sum_of_fintype, map_smul, map_sum,
      smul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [V.finHeisenbergOp_finHeisenbergOp, mulVec_add, smul_comm (ζ z), smul_smul _ C,
      div_mul_eq_mul_div c, hcC]
  -- There are `‖finMultiplier g‖ ^ 2` terms, so the absolute sum of the coefficients is `‖σ c‖`.
  have h_total (hp : p) (σ : ℂ ≃+* ℂ) : ∑ _z : L ⧸ H, ‖σ a‖ ≤ 1 := by
    calc ∑ _z : L ⧸ H, ‖σ a‖
        = H.index * (‖σ c‖ / H.index) := by
          simp [ha, ← ofReal_pow, h_index, ← Nat.card_eq_fintype_card, ← H.index_eq_card]
      _ = ‖σ c‖ := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_index_ne)
      _ ≤ 1 := h_size hp σ
  have h_comb : IsAdmissibleCombination
      (fun z : L ⧸ H ↦ ζ z • C • V.finHeisenbergOp (M *ᵥ (x + z.out)) V.vacElem)
      (univ : Finset (L ⧸ H)) q d p 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
    simpa only [h_sum] using .of_sum (fun _ _ ↦ h_int) h_total
  exact h_comb.of_eq_isOfFinOrder_smul fun z _ ↦
    ⟨ζ z, isOfFinOrder_ψf _, M *ᵥ (x + z.out), h_mem _ z.out.property, rfl⟩

end MovedVacuumComb

namespace New.Seesaw

open Ideal Fintype NumberField Modulus

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `𝔪` be a modulus of `E` (a nonzero ideal of `𝓞 E` prime to its conjugate) that divides
`g q`, for `g` in `𝓞 E` and a natural number `q`. Then the number of vectors over `𝓞 E / 𝔪` divides
a power of `q` times `N(g) ^ card n`, where `N(g)` is the absolute norm of the ideal `(g)`. -/
lemma card_residueRing_pi_dvd {g : 𝓞 E} {q : ℕ} (𝔪 : Modulus E) (hg : g * q ∈ 𝔪.ideal) :
    card (n → 𝔪.ResidueRing) ∣
      absNorm (span {g}) ^ card n * q ^ (Module.finrank ℤ (𝓞 E) * card n) := by
  have h_norm : absNorm (span {g * q}) = absNorm (span {g}) * q ^ Module.finrank ℤ (𝓞 E) := by
    rw [← span_singleton_mul_span_singleton, map_mul, absNorm_span_natCast]
  have h_card : card 𝔪.ResidueRing = absNorm 𝔪.ideal := by
    simp [absNorm_apply, Submodule.cardQuot_apply]
  rw [card_fun, h_card, pow_mul, ← mul_pow, ← h_norm]
  exact pow_dvd_pow_of_dvd (map_dvd absNorm (dvd_span_singleton.2 hg)) (card n)

omit [Fintype n] [DecidableEq n] in
/-- Let `𝔪` be a modulus of the CM field `E`, with `𝔪.places` the primes dividing it,
`𝔪.reduction : Ô → 𝓞 E / 𝔪` the reduction of integral finite adeles and `𝔪.generator` a chosen
finite idele generating its kernel. Divide a vector `z` of integral finite adeles by `𝔪.generator`,
set the components outside `𝔪.places` to `0` (multiplication by the idempotent `idem 𝔪.places`), and
apply complex conjugation `star`. If `d q ≡ 0` modulo `𝔪`, the result times `star d` is integral at
all places not dividing `q`. -/
lemma star_idem_smul_mem_translations {q : ℕ} (𝔪 : Modulus E) {d : Ô E}
    (hd : 𝔪.reduction (d * q) = 0) (z : n → Ô E) :
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z : n → 𝔸f E) ∈
      translations n q (star (d : 𝔸f E)) := by
  intro i w hw
  have h_dq : (↑𝔪.generator⁻¹ : 𝔸f E) * (d * q) ∈ Ô E := by
    simpa using (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem (d * q)).1 hd
  -- Let `t` be `star d` times the entry. Then `q t` is the conjugate of an integral adele, and
  -- `q` is a unit at `w`.
  let t : 𝔸f E := star (d : 𝔸f E) * star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (z i : 𝔸f E)))
  have h_eq : q * t = star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (d * q) * (z i : 𝔸f E))) := by
    simp only [t, star_mul', star_natCast]
    ring
  have h_int : q * t ∈ Ô E := by
    simpa only [h_eq] using star_mem_Ô (mul_mem (idem_mem_Ô _) (mul_mem h_dq (z i).2))
  have h_unit : Valued.v ((q : 𝔸f E) w) = 1 := by simpa using v_algebraMap_eq_one hw
  calc Valued.v (t w) = Valued.v ((q : 𝔸f E) w * t w) := by rw [map_mul, h_unit, one_mul]
    _ ≤ 1 := mem_Ô.1 h_int w

/-- Let `E` be a CM field with Weil data (the choices that fix the Weil representation), `V` a
hermitian space over `E` with coordinates `n` and signs `s`, and `𝒮 V` the space of its Weil
representation, on which a finite adelic vector `y` acts by the Heisenberg operator
`finHeisenbergOp y`. Let the modulus `𝔪` divide `g q` and `d q`. Let `v` be the image of `u` under
`projOn 𝔪.places`, the mean of the `finHeisenbergOp y` over the integral `y` supported at the primes
dividing `𝔪` and their conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral
away from `q`, read on finite adelic vectors by `liftFn`. The operator `V.schrodingerOp` attached to
it sends `u` to a finite sum `∑ r y • finHeisenbergOp y v` over vectors `y` with `star d • y`
integral away from `q`. Each `N(g) ^ card n * r y` is integral away from `q`, with `N(g)` the
absolute norm of `(g)`. If under the proposition `p` all `∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms
`σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp_of_reduction {g : 𝓞 E} {q : ℕ} [WeilData E]
    {s : n → ℤˣ} (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop}
    {B : ℝ} {u v : 𝒮 V} (hg : g * q ∈ 𝔪.ideal)
    (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) {d : Ô E} (hd : 𝔪.reduction (d * q) = 0) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (d : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
  -- Expand `Ψ` in indicators of points. The vector `δ a` given by the indicator of `a` is a mean
  -- of roots of unity times translates of `v` (`schrodingerOp_single_eq_mean_translate_projOn`).
  obtain ⟨z, hz⟩ : ∃ z : (n → 𝔪.ResidueRing) → n → Ô E, ∀ b, 𝔪.reduction ∘ z b = b :=
    𝔪.reduction_surjective.comp_left.hasRightInverse
  have h_root (c : 𝔪.ResidueRing) : IsOfFinOrder (𝔪.primAddChar c) := by
    obtain ⟨x, rfl⟩ := 𝔪.reduction_surjective c
    simpa only [primAddChar_reduction, stdLattice.selfDualAddChar_apply] using isOfFinOrder_ψf _
  let δ (a : n → 𝔪.ResidueRing) : 𝒮 V := V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) u
  let y (b : n → 𝔪.ResidueRing) : n → 𝔸f E :=
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z b)
  have hy (b : n → 𝔪.ResidueRing) : y b ∈ translations n q (star (d : 𝔸f E)) :=
    star_idem_smul_mem_translations 𝔪 hd (z b)
  let c : ℂ := (card (n → 𝔪.ResidueRing) : ℂ)⁻¹
  have hc_int : ↑(absNorm (span {g}) ^ card n) * c ∈ integralAway q :=
    div_mem_integralAway (card_residueRing_pi_dvd 𝔪 hg)
  have h_point (a : n → 𝔪.ResidueRing) :
      IsAdmissibleCombination (fun y ↦ V.finHeisenbergOp y v) (translations n q (star (d : 𝔸f E))) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
    let w (b : n → 𝔪.ResidueRing) : 𝒮 V := 𝔪.primAddChar (-a ⬝ᵥ b) • V.finHeisenbergOp (y b) v
    have h_mean : δ a = ∑ b : n → 𝔪.ResidueRing, c • w b := by
      simp only [δ, c, w, y, 𝔪.schrodingerOp_single_eq_mean_translate_projOn V u a hz, huv]
    have h_comb : IsAdmissibleCombination w (Finset.univ : Finset (n → 𝔪.ResidueRing)) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
      simpa only [h_mean] using .of_sum (fun _ _ ↦ hc_int) (by simp [c])
    exact h_comb.of_eq_isOfFinOrder_smul fun b _ ↦
      ⟨𝔪.primAddChar (-a ⬝ᵥ b), h_root _, y b, hy b, rfl⟩
  have h_sum : V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u = ∑ a : n → 𝔪.ResidueRing, Ψ a • δ a := by
    conv_lhs => rw [pi_eq_sum_univ' Ψ]
    simp [δ]
  have h_comb : IsAdmissibleCombination δ (Finset.univ : Finset (n → 𝔪.ResidueRing)) q 1 p B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
    simpa only [h_sum] using .of_sum (by simpa using fun a ↦ hΨ_int a) hΨ_size
  exact h_comb.bind _ 1 (fun a _ ↦ h_point a) (by simp) (by simp)

/-- The case `d = g` of `isAdmissibleCombination_schrodingerOp_of_reduction`. Let `V` be a hermitian
space over the CM field `E`, `u` a vector of its Weil representation `𝒮 V`, and `𝔪` a modulus that
divides `g q`. Let `v` be the mean `projOn 𝔪.places u` of the Heisenberg translates
`finHeisenbergOp y u` over the integral `y` supported at the primes dividing `𝔪` and their
conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral away from `q`. The
operator `V.schrodingerOp` attached to `Ψ` sends `u` to a finite sum `∑ r y • finHeisenbergOp y v`
over vectors `y` with `star g • y` integral away from `q`, and each `N(g) ^ card n * r y` is
integral away from `q`, with `N(g)` the absolute norm of `(g)`. If under the proposition `p` all
`∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms `σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp {g : 𝓞 E} {q : ℕ} [WeilData E] {s : n → ℤˣ}
    (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop} {B : ℝ} {u v : 𝒮 V}
    (hg : g * q ∈ 𝔪.ideal) (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (algebraMap (𝓞 E) (Ô E) g : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) :=
  isAdmissibleCombination_schrodingerOp_of_reduction V 𝔪 hg hΨ_int hΨ_size huv
    (by simpa using Quotient.eq_zero_iff_mem.2 hg)

end New.Seesaw

end

@[expose] public section

noncomputable section

namespace New.Parameters

open Finset Complex Matrix Space Submodule NumberField

open Valued in
/-- Let `E` be a CM field with Weil data, of which only the splitting character `υ` (a Hecke
character of `E`) is used. For `g` in the finite adelic unitary group `New.Gf E n` of matrices
indexed by `n`, the multiplier `New.finMultiplier g` is `υ(det u) |det u|^(-1/2)`, where `u` is a
chosen invertible finite adelic matrix with `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. If `g` and `g⁻¹` are integral at
the places above the prime `p`, its image under every ring homomorphism `ι : ℂ → ℂ_p` has norm
`1`. -/
lemma norm_finMultiplier_eq_one {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    {n : Type} [Fintype n] [DecidableEq n] {ι : ℂ →+* ℂ_[p]} {g : Gf E n} [WeilData E]
    (hg : g ∈ integralAbove n p) : ‖ι (finMultiplier g)‖ = 1 := by
  -- The factor is the value of the algebraic character `υ |·|^(-1/2)` at `det u`, with `u` the
  -- saturating matrix chosen by `saturatingElem`, so it is enough that `det u` is a unit above `p`.
  -- At such a place `g` is integral, so `1` is saturating as well, and `det u` has the valuation
  -- of `det 1` (`IsSaturating.v_det_saturatingElem`).
  rw [finMultiplier, glMultiplier, ← WeilData.chiFinAlgebraic_apply]
  refine WeilData.chiFinAlgebraic.norm_padic_eq_one _ ι fun w hw ↦ ?_
  have h_one : IsSaturating (LocInt w).matrix (g.atPlace w) 1 :=
    .of_mem (mem_subring_matrix_iff.2 (mem_intGL.1 (hg w hw)).1)
  simpa using IsSaturating.v_det_saturatingElem (b := g.val) h_one

end New.Parameters

namespace New.Seesaw

open Matrix Space Weil Valued
section Denominators

open NumberField

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {q : ℕ}

/-- The denominators allowed on `X⁻ ⊕ X''`: the integral adele `β` on the first block of indices
and its conjugate on the second. -/
def selfOrConj {ι κ : Type*} (β : Ô E) (j : ι ⊕ κ) : 𝔸f E :=
  if j.isLeft then (β : 𝔸f E) else star (β : 𝔸f E)

omit [IsCMField E] in
/-- A vector `x` lies in `weightedTranslations q d` if and only if, for each index `i` and each
finite place `w` not dividing `q`, the absolute values `v` at `w` of `d i` and `x i` have product at
most one. -/
lemma mem_weightedTranslations {ι : Type*} {d x : ι → 𝔸f E} :
    x ∈ weightedTranslations q d ↔
      ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v (d i w) * v (x i w) ≤ 1 := by
  simp [weightedTranslations]

/-- If `x` lies in `weightedTranslations q d`, then `i ↦ c * star (x (f i))` lies in
`weightedTranslations q` for `i ↦ star (d (f i))`. Here `c` is integral (`hc`) and `f` is any change
of indices. -/
lemma star_mem_weightedTranslations {ι X : Type*} {c : 𝔸f E} (hc : c ∈ Ô E) {d x : ι → 𝔸f E}
    (hx : x ∈ weightedTranslations q d) (f : X → ι) :
    (fun i : X ↦ c * star (x (f i))) ∈ weightedTranslations q fun i : X ↦ star (d (f i)) := by
  refine mem_weightedTranslations.2 fun i w hw ↦ ?_
  calc v (star (d (f i)) w) * v ((c * star (x (f i))) w)
      = v (c w) * v ((d (f i) * x (f i)) (star w)) := by simp [mul_left_comm]
    _ ≤ 1 := mul_le_one' (mem_Ô.1 hc w) (hx (f i) (star w) (by simpa using hw))

end Denominators


variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {q : ℕ} {g : Gf E n}
  {d : 𝔸f E} {x : n → 𝔸f E}

/-- An element `g` of the finite adelic unitary group that is integral away from `q` preserves the
group of vectors `x` with `d x` integral away from `q`. -/
lemma mulVec_mem_translations (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal})
    (hx : x ∈ translations n q d) : (g : Matrix n n (𝔸f E)) *ᵥ x ∈ translations n q d := by
  let M : Matrix n n (𝔸f E) := g
  have h_cols : M *ᵥ x = ∑ j : n, fun i : n ↦ M i j * x j :=
    funext fun i ↦ by rw [Finset.sum_apply, mulVec, dotProduct]
  rw [h_cols]
  refine sum_mem fun j _ i w hw ↦ ?_
  calc v ((d * (M i j * x j)) w)
    _ = v (M i j w) * v ((d * x j) w) := by rw [mul_left_comm, finAdele_mul_apply, map_mul]
    _ ≤ 1 := mul_le_one' ((hg w hw).isIntMatrix i j) (hx j w hw)

omit [Fintype n] [DecidableEq n] in
/-- If `d` is an integral adele and `x` lies in the standard lattice of integral vectors, then
`d x` is integral away from `q`. -/
lemma mem_translations_of_mem_stdLattice (hd : d ∈ Ô E) (hx : x ∈ stdLattice E n) :
    x ∈ translations n q d :=
  fun i w _ ↦ mem_Ô.1 (mul_mem hd (hx i)) w

variable [WeilData E]

/-- Let `g` in the finite adelic unitary group `Gf E n` be integral away from `q`, let `d` be an
integral adele, and let `d x` be integral away from `q`. Then `V.ω (1, g)`, with archimedean
component `1`, takes the translate of the vacuum by `x` to a finite combination of translates by
vectors `y` with `d y` integral away from `q`. The coefficients are integral away from `q`. If `bounded`
holds, which forces `q = 1`, the absolute sum of their images under any automorphism of `ℂ` is at
most `1`. -/
lemma isAdmissibleCombination_weil_of_mem_localLevel {s : n → ℤˣ} (V : Space E n s) {bounded : Prop}
    (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal}) (hd : d ∈ Ô E)
    (hx : x ∈ translations n q d) (hbounded : bounded → q = 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y V.vacElem) (translations n q d)
      q 1 bounded 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  have h_mem (z : n → 𝔸f E) (hz : z ∈ stdLattice E n) :
      (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ translations n q d :=
    mulVec_mem_translations hg (add_mem hx (mem_translations_of_mem_stdLattice hd hz))
  -- The coefficients are roots of unity times `(finMultiplier g⁻¹)⁻¹`, a unit away from `q`.
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← Complex.mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  have h_int :
      ((1 : ℕ) : ℂ) * (finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q := by
    intro p _ hp ι
    rw [Nat.cast_one, one_mul, h_coeff, map_inv₀, norm_inv, Parameters.norm_finMultiplier_eq_one
      (localLevel_le_integralAbove_of_coprime hp (inv_mem hg)), inv_one]
  -- If `q = 1` then `g` is integral at all places, so its multiplier is `1`.
  have h_size (h_p : bounded) (σ : ℂ ≃+* ℂ) : ‖σ (finMultiplier g)‖ ≤ 1 := by
    have hg_int : g ∈ stdLevel E n :=
      mem_stdLevel_iff.2 fun w ↦ hg w (by simp [hbounded h_p, Ideal.one_notMem])
    simp [finMultiplier_eq_one_of_mem hg_int]
  simpa only [one_smul] using
    isAdmissibleCombination_weil_vacElem V (mul_one (finMultiplier g)) h_mem h_int h_size

/-- The product `arrowProduct` of the translates by `t₁` and `t₂` of the vacua of
`Hom(V, V')` and `Hom(V', V'')` is a root of unity times a translate of the vacuum of
`Hom(V', V⁻ ⊕ V'')`, where `V⁻ ⊕ V''` is `flipSum V V''`. If `star β` times each of the two
translations is integral away from `q`, then the joined translation `z` becomes integral away from
`q` after multiplication by `β` on the block of `V⁻` and by `star β` on the block of `V''`
(`selfOrConj β`). -/
noncomputable def arrowTranslation {ι ι' ι'' : Type} (t₁ : ι' × ι → 𝔸f E) (t₂ : ι'' × ι' → 𝔸f E) :
    (ι ⊕ ι'') × ι' → 𝔸f E
  | (.inl a, l) => -(normNegOne (E := E) : 𝔸f E) * star (t₁ (l, a))
  | (.inr b, l) => t₂ (b, l)

/-- The inverse square of the semicharacter of the first translation block of `z`. -/
noncomputable def arrowTranslationPhase {ι ι' ι'' : Type} [Fintype ι] [Fintype ι']
    (z : (ι ⊕ ι'') × ι' → 𝔸f E) : ℂ :=
  (stdLattice.semichar (fun i : ι' × ι ↦ z (.inl i.2, i.1)) ^ 2)⁻¹

/-- The product of the translated vacua is `ζ` times the vacuum translated by
`z = arrowTranslation t₁ t₂`, where `ζ = arrowTranslationPhase z` is a root of unity. -/
lemma arrowTranslation_spec {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    (V : Space E ι ε) (V' : Space E ι' ε') (V'' : Space E ι'' ε'') {β : Ô E} {t₁ : ι' × ι → 𝔸f E}
    {t₂ : ι'' × ι' → 𝔸f E} (ht₁ : t₁ ∈ translations (ι' × ι) q (star (β : 𝔸f E)))
    (ht₂ : t₂ ∈ translations (ι'' × ι') q (star (β : 𝔸f E))) :
    let z := arrowTranslation t₁ t₂
    let ζ := arrowTranslationPhase z
    IsOfFinOrder ζ ∧ z ∈ weightedTranslations q (fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) ∧
        arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
            ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) =
          ζ • (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem := by
  -- The first block of `z` is `-c` times the adjoint of `t₁`, where `c` has norm `-1`; the second
  -- block is `t₂`.
  let c : 𝔸f E := normNegOne (E := E)
  let z := arrowTranslation t₁ t₂
  have hz_mem : z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1 := by
    rintro ⟨a | b, l⟩
    · have hc_mem : -c ∈ Ô E := neg_mem (SetLike.coe_mem (normNegOne (E := E) : Ô E))
      simpa [selfOrConj, z, arrowTranslation, c] using star_mem_weightedTranslations hc_mem ht₁ id (l, a)
    · simpa [selfOrConj, z, arrowTranslation] using ht₂ (b, l)
  have hz_source : (fun i : ι' × ι ↦ c * star (z (.inl i.2, i.1))) = t₁ := by
    funext i
    calc c * star (-c * star (t₁ i)) = -(star c * c) * t₁ i := by
          rw [star_mul', star_neg, star_star]
          ring
      _ = t₁ i := by rw [star_normNegOne_mul_self, neg_neg, one_mul]
  let ζ := (arrowTranslationPhase z)⁻¹
  have hζ : IsOfFinOrder ζ := by
    simpa [ζ, arrowTranslationPhase] using (stdLattice.isOfFinOrder_semichar
      (fun i : ι' × ι ↦ z (.inl i.2, i.1))).pow (n := 2)
  have h_split : (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      ζ • arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
        ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) := by
    rw [← arrowProduct_vacElem, finHeisenbergOp_arrowProduct, hz_source]
    simp only [ζ, arrowTranslationPhase, inv_inv, z, arrowTranslation]
  have h_phase : arrowTranslationPhase z = ζ⁻¹ := by simp [ζ]
  refine ⟨?_, hz_mem, ?_⟩
  · rw [h_phase]
    exact invMonoidHom.isOfFinOrder hζ
  · rw [h_phase, h_split, inv_smul_smul₀ hζ.isUnit.ne_zero]

end New.Seesaw

end
