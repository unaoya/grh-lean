module

public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.SemilocalProducts
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.UnipotentRadical
public import AutomorphicTheory.Weil.Construction.AdelicRepresentation
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.CuspFrames
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RadicalCovering
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.CuspidalOscillation
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Rapid decay and finite dimension of cusp forms

A bounded form reproduced by an integrable minimal idempotent decays rapidly if it is cuspidal.
Cusp forms at a fixed level and type form a finite-dimensional space.

## Relation to the literature

Source: variant of known. A. Borel, *Automorphic forms on reductive groups* (2007), §§7.6–7.9 and
8.3–8.4; S. Miller and W. Schmid, *On the rapid decay of cuspidal automorphic forms* (2012). Here
bounded forms are specified by reproduction under an integrable minimal idempotent.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.CuspFrame
end UnitaryGroups.Space.CuspFrame
namespace UnitaryGroups.Space.IsForm
end UnitaryGroups.Space.IsForm
namespace UnitaryGroups.Space.IsCuspidal
end UnitaryGroups.Space.IsCuspidal

@[expose] public section


/-! ## Rapid decay, finite dimension at each level, and projection to type `e` -/

section FiniteDimension

open NumberField MeasureTheory Set Ideal Matrix Matrix.Norms.L2Operator

namespace AutomorphicForm
end AutomorphicForm
namespace UnitaryGroups.Space
open AutomorphicForm

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {V : Space E n s} {e : GInf E s → ℂ} {F : G E s → ℂ} {B : ℕ}

/-- Conjugation by a real point `z` multiplies the distance to `1` by at most `‖z‖ ^ 2`, where `‖z‖`
is the product over the infinite places of the operator norms. -/
private lemma dist_conj_one_le [Nonempty n] (z x : GInf E s) :
    dist (z⁻¹ * x * z) 1 ≤ (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) ^ 2 * dist x 1 := by
  -- At each place `z⁻¹ x z - 1 = z⁻¹ (x - 1) z`, and `z⁻¹` has the norm of `z`.
  refine dist_pi_le_iff'.2 fun w ↦ ?_
  calc dist ((z⁻¹ * x * z) w) 1
      = ‖(((z w)⁻¹ : USign s) : Matrix n n ℂ) * ((x w : Matrix n n ℂ) - 1) * z w‖ :=
      (dist_eq_norm ((z⁻¹ * x * z) w : Matrix n n ℂ) 1).trans (by simp [mul_sub, sub_mul])
    _ ≤ ‖(z w : Matrix n n ℂ)‖ * ‖(x w : Matrix n n ℂ) - 1‖ * ‖(z w : Matrix n n ℂ)‖ :=
      norm_mul_le_of_le (norm_mul_le_of_le (U.norm_inv (z w)).le le_rfl) le_rfl
    _ = ‖(z w : Matrix n n ℂ)‖ ^ 2 * dist (x w) 1 := by
      rw [← dist_eq_norm, mul_right_comm, ← sq]
      rfl
    _ ≤ (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) ^ 2 * dist x 1 := by
      gcongr
      exacts [(le_prod_opNorm z).2 w, dist_le_pi_dist x 1 w]

/-- The product over the infinite places of the operator norms is submultiplicative. -/
private lemma prod_opNorm_mul_le (z v : GInf E s) :
    ∏ w : InfinitePlace E, ‖((z * v) w : Matrix n n ℂ)‖ ≤
      (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) *
        ∏ w : InfinitePlace E, ‖(v w : Matrix n n ℂ)‖ := by
  rw [← Finset.prod_mul_distrib]
  gcongr with w
  exact norm_mul_le _ _

/-- Small oscillation. For a cusp kernel `e` and `j ≥ 0` there is `δ₀ > 0` with the following
property. If a bounded continuous function `f` is fixed by `e` and `|f (g v)| ≤ C ‖v‖ ^ j` for all
real `v`, where `‖v‖` is the product over the infinite places of the operator norms, then
`|f (g u) - f g| ≤ C / 2` for the real `u` within `δ₀` of `1`. -/
private lemma exists_norm_sub_le_half (he : IsCuspKernel B e) (j : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (f : G E s → ℂ) (T C : ℝ) (g : G E s) (u : GInf E s) (_ : Continuous f)
      (_h_bound : ∀ x : G E s, ‖f x‖ ≤ T) (_h_fix : realConv e f = f) (_hC_nonneg : 0 ≤ C)
      (_h_growth : ∀ v : GInf E s,
        ‖f (g * (v, 1))‖ ≤ C * (∏ w : InfinitePlace E, ‖(v w : Matrix n n ℂ)‖) ^ j)
      (_h_near : dist u 1 ≤ δ₀), ‖f (g * (u, 1)) - f g‖ ≤ C / 2 := by
  -- The bump `α` reproduces `e`, so `f = R(α) f`. The constant `c` bounds the norm on
  -- `Ω = Z_1 · supp α`, and translation by `Z_{δ₀}` moves `α` by at most `c ^ (-j) / 2` in `L¹`.
  let size (z : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖
  obtain ⟨α, -, hα⟩ := he.exists_realConv_realConv_eq
  let Ω : Set (GInf E s) := image2 (fun u x ↦ u * x) (Metric.closedBall 1 1) (tsupport α)
  obtain ⟨c, one_le_c, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ y ∈ size '' Ω, y ≤ c :=
    (((isCompact_closedBall 1 1).mul α.hasCompactSupport).bddAbove_image (by fun_prop)).exists_ge 1
  obtain ⟨r, hr_pos, h_translate⟩ : ∃ r : ℝ, 0 < r ∧ ∀ ⦃u : GInf E s⦄, dist u 1 ≤ r →
      ∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖ < (c ^ j)⁻¹ / 2 :=
    Metric.nhds_basis_closedBall.eventually_iff.1
      ((tendsto_integral_norm_translate_sub α.integrable).eventually_lt_const (by positivity))
  refine ⟨min r 1, by positivity, fun f T C g u h_cont h_bound h_fix hC h_growth h_near ↦ ?_⟩
  have h_fix_α : realConv α f = f := by
    simpa only [h_fix] using hα f (.of_continuous ⟨T, h_bound⟩ h_cont)
  have h_le (v : GInf E s) (hv : α (u⁻¹ * v) ≠ α v) : ‖f (g * (v, 1))‖ ≤ C * c ^ j := by
    suffices hvΩ : v ∈ Ω by grw [h_growth v, ← hc _ (mem_image_of_mem size hvΩ)]
    rcases hv.ne_or_ne 0 with h_left | h_right
    · exact ⟨u, h_near.trans inf_le_right, _, subset_closure h_left, mul_inv_cancel_left u v⟩
    · exact ⟨1, Metric.mem_closedBall_self zero_le_one, v, subset_closure h_right, one_mul v⟩
  calc ‖f (g * (u, 1)) - f g‖ = ‖realConv α f (g * (u, 1)) - realConv α f g‖ := by rw [h_fix_α]
    _ ≤ (∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖) * (C * c ^ j) :=
        norm_realConv_mul_sub_le (.of_continuous ⟨T, h_bound⟩ h_cont) α.integrable g u
          (by positivity) h_le
    _ ≤ (c ^ j)⁻¹ / 2 * (C * c ^ j) := by grw [h_translate (h_near.trans inf_le_left)]
    _ = C / 2 := by field_simp

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Rapid decay in a cusp. For a cusp kernel `e` and `j ≥ 0` there is `δ₀ > 0` with the following
property. Let `J` be a level, `W` a space, and let `A ≠ 0` be a rational isotropic subspace of it,
spanned by the columns of `X`, with `N_A g ⊆ (Γ ∩ N_A) g Z_δ J` (`UnitaryGroups.Space.RadicalCovered`; `N_A`
is the unipotent radical, `Γ` the group of rational points, `Z_δ` the real ball of radius `δ` about
`1`). If a continuous function `f` bounded by `T` is left invariant under `Γ ∩ N_A` and fixed by
`J` and by `e`, then `|f g| ≤ (δ / δ₀) ^ j T`. -/
theorem exists_norm_le_of_radicalCovered (he : IsCuspKernel B e) [Nonempty n] (j : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (J : Subgroup (Gf E n)) [IsLevel J] (W : Space E n s) (g : G E s) (δ : ℝ) (X : Matrix n n E)
      (_hδ : 0 ≤ δ) (_hX_ne : X ≠ 0) (_hX_iso : Xᴴ * (W.J * X) = 0)
      (_h_cover : (W.move g).RadicalCovered X δ J) (f : G E s → ℂ) (T : ℝ) (_h_cont : Continuous f)
      (_h_bound : ∀ x : G E s, ‖f x‖ ≤ T) (_h_fix : realConv e f = f) (_h_level : HasLevel f J)
      (_h_inv : ∀ ν : U W.J, (ν, 1) ∈ dilationGroup (m := n) X →
        ∀ x : G E s, f (W.ratEmbed ν * x) = f x),
      ‖f g‖ ≤ (δ / δ₀) ^ j * T := by
  -- The mean of `f` along the radical vanishes, so `f (g z)` is bounded by an oscillation, which is
  -- small as long as `δ ‖z‖ ^ 2` is; the other real `z` get a small weight. So every bound for
  -- `|f (g z)| ‖z‖ ^ (-2 j)` can be halved until it reaches `(δ / δ₀) ^ j T`.
  let size (z : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖
  have one_le_size (z : GInf E s) : 1 ≤ size z := (le_prod_opNorm z).1
  have size_mul_le (z v : GInf E s) : size (z * v) ≤ size z * size v := prod_opNorm_mul_le z v
  have weight_pos (z : GInf E s) : 0 < size z ^ (2 * j) := by positivity [one_le_size z]
  obtain ⟨δ₀, hδ₀, h_osc⟩ := exists_norm_sub_le_half he (2 * j)
  refine ⟨δ₀, hδ₀, fun J _ W g δ X hδ hX_ne hX h_cover f T h_cont h_bound h_fix h_level h_inv ↦ ?_⟩
  have hT_nonneg : 0 ≤ T := (norm_nonneg _).trans (h_bound 1)
  suffices h_weighted : ∀ z : GInf E s, ‖f (g * (z, 1))‖ / size z ^ (2 * j) ≤ (δ / δ₀) ^ j * T by
    simpa [Prod.mk_one_one, size] using h_weighted 1
  refine le_of_halving (B := T)
    (fun z ↦ (div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_size z))).trans (h_bound _))
    (by positivity) fun C hC₀ hC z ↦ ?_
  rcases le_total (size z ^ 2 * δ) δ₀ with h_small | h_large
  · -- Halving: `g x z = g z u` with `u = z⁻¹ x z` in `Z_{δ₀}`.
    refine .inl ((div_le_iff₀ (weight_pos z)).2 (norm_le_of_oscillation he hX_ne hX h_cover
      h_cont h_bound h_fix h_level h_inv z fun x hx ↦ ?_))
    have h_near : dist (z⁻¹ * x * z) 1 ≤ δ₀ :=
      ((dist_conj_one_le z x).trans (by gcongr)).trans h_small
    have h_conj : g * (x * z, 1) = g * (z, 1) * (z⁻¹ * x * z, 1) := by simp [mul_assoc]
    have h_growth (v : GInf E s) :
        ‖f (g * (z, 1) * (v, 1))‖ ≤ C * size z ^ (2 * j) * size v ^ (2 * j) :=
      calc _ = ‖f (g * (z * v, 1))‖ := by rw [mul_assoc, Prod.mk_mul_mk z, one_mul]
        _ ≤ C * size (z * v) ^ (2 * j) := (div_le_iff₀ (weight_pos _)).1 (hC _)
        _ ≤ C * (size z * size v) ^ (2 * j) := by grw [size_mul_le z v]
        _ = C * size z ^ (2 * j) * size v ^ (2 * j) := by rw [mul_pow, mul_assoc]
    rw [h_conj, div_mul_eq_mul_div]
    exact h_osc f T _ (g * (z, 1)) _ h_cont h_bound h_fix (by positivity) h_growth h_near
  · -- For the other `z` the weight is at most `(δ / δ₀) ^ j`.
    have h_weight : 1 ≤ (δ / δ₀) ^ j * size z ^ (2 * j) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (by rwa [div_mul_eq_mul_div, one_le_div hδ₀, mul_comm])
    refine .inr ((div_le_iff₀ (weight_pos z)).2 ?_)
    grw [h_bound, mul_right_comm, ← h_weight, one_mul]

/-- For an open subgroup `J` there is `κ > 0` such that for every space `V` and point `g` there is
`δ > 0` with `δ ^ n = κ / V.height g` and, if `δ ≤ 1` (the height is at least `κ`), a cusp `A` of
size `δ` at `g` whose radical satisfies `N_A g ⊆ (Γ ∩ N_A) g Z_δ J` (`UnitaryGroups.Space.RadicalCovered`). -/
theorem exists_cuspFrame_of_height [Nonempty n] (J : OpenSubgroup (Gf E n)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Space E n s) (g : G E s), ∃ δ : ℝ, 0 < δ ∧
      δ ^ Fintype.card n * V.height g = κ ∧
      (δ ≤ 1 → ∃ A : (V.move g).CuspFrame δ, (V.move g).RadicalCovered A.isotropicCols δ J) := by
  obtain ⟨M, hM, hMJ⟩ := exists_principalLevel_subset J.mem_nhds_one
  let N : ℕ := absNorm (differentIdeal ℤ (𝓞 E))
  let c : ℝ := M * cuspConst E n N ^ 2
  have hc : 0 < c := by positivity [one_le_cuspConst E n N]
  refine ⟨2 * c ^ Fintype.card n, by positivity, fun V g ↦ ?_⟩
  have h_pos : 0 < V.height g := V.height_pos g
  obtain ⟨δ, hδ_pos, hδ⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ^ Fintype.card n = 2 * c ^ Fintype.card n / V.height g :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero⟩
  refine ⟨δ, hδ_pos, by rw [hδ, div_mul_cancel₀ _ h_pos.ne'], fun hδ_le ↦ ?_⟩
  have h_short : (V.move g).firstMinimum < (δ / c) ^ Fintype.card n :=
    calc _ < 2 * (V.move g).firstMinimum := lt_two_mul_self (V.move g).firstMinimum_pos
      _ = (δ / c) ^ Fintype.card n := by simp [div_pow, hδ, UnitaryGroups.Space.height, field]
  obtain ⟨A, h_cover⟩ := (V.move g).exists_cuspFrame (absNorm_mem _) hM hδ_pos hδ_le h_short
  exact ⟨A, fun u hu ↦ (h_cover u hu).imp fun γ ⟨hγ, h_inf, h_fin⟩ ↦ ⟨hγ, h_inf, hMJ h_fin⟩⟩

/-- Forms of a fixed level decay uniformly against every power of the height. Let `e` be a cusp
kernel of order `B` (a minimal idempotent on `G_∞` with ‖x‖^(B+1) e(x) integrable, ‖x‖^B e(x)
bounded, and α ∗ e = e for some continuous compactly supported α), `K` an open subgroup of `G_f`,
and `A : ℕ`. Then there is `R` such that every form `F` of type `e` (bounded automorphic, fixed by
right convolution with `e`) that is right `K`-invariant and bounded by `c` has
`‖F g‖ * V.height g ^ A ≤ c * R` for all `g`, where `V.height g` is the reciprocal of the first
minimum, cut off at 1, of `V.move g`. -/
private theorem exists_norm_mul_height_pow_le (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n)) (A : ℕ) :
    ∃ R : ℝ, ∀ {F : G E s → ℂ} {c : ℝ} (_h_form : V.IsForm e F) (_h_level : HasLevel F K)
      (_h_bound : ∀ g : G E s, ‖F g‖ ≤ c) (g : G E s), ‖F g‖ * V.height g ^ A ≤ c * R := by
  -- High in the cusp use rapid decay with `δ ^ n = κ / V.height g`; elsewhere the height is at most
  -- `κ`.
  cases isEmpty_or_nonempty n
  · -- If `n` is empty the lattice has no nonzero vector, so the height is `1`.
    exact ⟨1, by simp +contextual [UnitaryGroups.Space.height, firstMinimum, funext_iff]⟩
  let J : OpenSubgroup (Gf E n) := K ⊓ ⟨stdLevel E n, isOpen_stdLevel⟩
  have : IsLevel J.toSubgroup := ⟨inf_le_right, J.isOpen⟩
  obtain ⟨δ₀, hδ₀, h_decay⟩ := exists_norm_le_of_radicalCovered he (Fintype.card n * A)
  obtain ⟨κ, hκ, h_cusp⟩ := exists_cuspFrame_of_height (s := s) J
  refine ⟨(κ / (δ₀ ⊓ 1) ^ Fintype.card n) ^ A, fun {F c} hF h_level hc g ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ, h_frame⟩ := h_cusp V g
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc 1)
  have h_bound : ‖F g‖ ≤ (δ / (δ₀ ⊓ 1)) ^ (Fintype.card n * A) * c := by
    rcases le_total δ 1 with hδ_le | hδ_ge
    · obtain ⟨cusp, h_cover⟩ := h_frame hδ_le
      have h_cusp_bound : ‖F g‖ ≤ (δ / δ₀) ^ (Fintype.card n * A) * c :=
        h_decay J V g δ cusp.isotropicCols hδ_pos.le cusp.ne_zero cusp.isotropic h_cover F c
          hF.continuous hc
          (hF.realConv_eq he.integrable) (fun k hk ↦ h_level k hk.1) fun ν _ ↦ hF.rat_mul _ ⟨ν, rfl⟩
      grw [h_cusp_bound, (inf_le_left : δ₀ ⊓ 1 ≤ δ₀)]
    · refine (hc g).trans (le_mul_of_one_le_left hc₀ (one_le_pow₀ ?_))
      exact (one_le_div (by positivity)).2 (inf_le_right.trans hδ_ge)
  calc ‖F g‖ * V.height g ^ A ≤ (δ / (δ₀ ⊓ 1)) ^ (Fintype.card n * A) * c * V.height g ^ A :=
        mul_le_mul_of_nonneg_right h_bound (pow_nonneg (V.height_pos g).le A)
    _ = c * ((δ ^ Fintype.card n * V.height g) / (δ₀ ⊓ 1) ^ Fintype.card n) ^ A := by ring
    _ = c * (κ / (δ₀ ⊓ 1) ^ Fintype.card n) ^ A := by rw [hδ]

/-- Let `V` be a hermitian space over the CM field `E`, and let `e` be a cusp kernel of order `B` on
`G_∞`. Such a kernel is a minimal idempotent `e` such that (a) `‖x‖^(B+1) e(x)` is integrable, (b)
`α ∗ e = e` for some continuous compactly supported `α`, and (c) `‖x‖^B e(x)` is bounded, where
`‖x‖ = ∏_w ‖x_w‖`. Then every form `F` of type `e` for `V` (a bounded automorphic function on `G`
fixed by right convolution with `e`) lies in `V.RapidAutomorphicForm`, i.e. decays rapidly: `|F|` times
any power of the height is bounded. -/
theorem IsForm.mem_rapidAutomorphicForm (he : IsCuspKernel B e) (hF : V.IsForm e F) :
    F ∈ V.RapidAutomorphicForm := by
  obtain ⟨K, h_level⟩ := hF.exists_level
  let c := formSupNorm F
  have hc : ∀ g, ‖F g‖ ≤ c := hF.norm_le_formSupNorm
  refine ⟨hF.toIsAutomorphic, fun A ↦ ?_⟩
  obtain ⟨R, h_decay⟩ := V.exists_norm_mul_height_pow_le he K A
  exact ⟨c * R, h_decay hF h_level hc⟩

/-- Let `e` be a cusp kernel of order `B` on the archimedean unitary group `G_∞`: a minimal
idempotent with ‖x‖^(B+1) e(x) integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous
compactly supported α. Let `K` be an open subgroup of the finite adelic unitary group `G_f`. Then
the forms of type `e` for `V` (bounded automorphic functions fixed by right convolution with `e`)
that are right invariant under `K` make up a finite-dimensional complex vector space. -/
theorem finite_levelSpace (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n)) :
    Module.Finite ℂ (levelSpace (V.formRep e) K.toSubgroup) := by
  -- A form of level `K` exceeds half its bound only at height at most `2 * R`, so inside `Γ * C`
  -- with `C` compact (`mahler_criterion`). Cover `C` by neighbourhoods of finitely many
  -- points `a⁻¹`, `a ∈ t`, on which such a form is within half its bound of `F a⁻¹`. If it
  -- vanishes at all `a⁻¹`, every bound can be halved, so it is zero.
  obtain ⟨R, h_decay⟩ := V.exists_norm_mul_height_pow_le he K 1
  obtain ⟨C, C_compact, hC⟩ := V.mahler_criterion (2 * R)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates C_compact
    ⟨1, mem_interior_iff_mem_nhds.2 (eventually_norm_realConv_sub_le K he.integrable one_half_pos)⟩
  have h_vanish {F : G E s → ℂ} (hF : V.IsForm e F) (h_level : HasLevel F K)
      (h_zero : ∀ a ∈ t, F a⁻¹ = 0) (g : G E s) : ‖F g‖ ≤ 0 := by
    refine le_of_halving hF.norm_le_formSupNorm le_rfl (fun M hM_nonneg hM g ↦ .inl ?_) g
    by_contra! h_big
    -- From `M / 2 < ‖F g‖` and `‖F g‖ * V.height g ≤ M * R`.
    have h_height : V.height g ≤ 2 * R := by nlinarith [V.height_pos g, h_decay hF h_level hM g]
    obtain ⟨γ, hγ, hγg⟩ : ∃ γ ∈ V.Γ, γ * g ∈ C := hC g h_height
    obtain ⟨a, ha, h_near⟩ := mem_iUnion₂.1 (ht hγg)
    have h_close : ‖realConv e F (a⁻¹ * (a * (γ * g))) - realConv e F a⁻¹‖ ≤ 1 / 2 * ‖M‖ :=
      h_near M hF.isBoundedMeasurable h_level a⁻¹ fun x _ ↦ hM _
    rw [hF.realConv_eq he.integrable, inv_mul_cancel_left, hF.rat_mul γ hγ, h_zero a ha, sub_zero,
      Real.norm_of_nonneg hM_nonneg] at h_close
    linarith
  -- So evaluation at the points `a⁻¹`, `a ∈ t`, is an injective linear map into `t → ℂ`.
  let ev : levelSpace (V.formRep e) K.toSubgroup →ₗ[ℂ] t → ℂ :=
    .pi fun a : t ↦ .proj (a : G E s)⁻¹ ∘ₗ (Submodule.subtype _).domRestrict _
  refine .of_injective ev ((injective_iff_map_eq_zero ev).2 ?_)
  rintro ⟨⟨F, hF⟩, h_level⟩ h_ev
  obtain rfl : F = 0 := funext fun g ↦ norm_le_zero_iff.1
    (h_vanish hF (mem_levelSpace_formRep_iff.1 h_level) (fun a ha ↦ congrFun h_ev ⟨a, ha⟩) g)
  rfl

/-- Let `e` be a cusp kernel of order `B` on `G_∞`: a minimal idempotent with ‖x‖^(B+1) e(x)
integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous compactly supported α. Let `F` be
automorphic for `V` (continuous, left `Γ`-invariant, right invariant under an open subgroup of
`G_f`), with `x ↦ e(x) F(g (x, 1))` integrable for every `g`. Then the convolution `realConv e F`,
`g ↦ ∫ e(x) F(g x) dx`, is a form of type `e`: automorphic, bounded, and fixed by right convolution
with `e`. -/
theorem isForm_realConv (he : IsCuspKernel B e) (hF : V.IsAutomorphic F)
    (h_int : ∀ g : GInf E s × Gf E n, Integrable fun x : GInf E s ↦ e x * F (g * (x, 1))) :
    V.IsForm e (realConv e F) := by
  -- Truncate `F` to the set where `‖F‖ ≤ t`. The averages of the truncations are forms of level `K`
  -- and tend pointwise to `realConv e F`. The forms of level `K` make up a finite-dimensional,
  -- hence closed, space `W` of functions, so `realConv e F` lies in it.
  obtain ⟨h_cont, h_rat, K, h_level⟩ := hF
  let trunc (t : ℝ) : G E s → ℂ := indicator {g : G E s | ‖F g‖ ≤ t} F
  let W : Submodule ℂ (G E s → ℂ) :=
    (Submodule.subtype _ ∘ₗ (levelSpace (V.formRep e) K).subtype).range
  have : Module.Finite ℂ (levelSpace (V.formRep e) K.toSubgroup) := V.finite_levelSpace he K
  have trunc_mem (t : ℝ) : realConv e (trunc t) ∈ W := by
    have h_bound (g : G E s) : ‖trunc t g‖ ≤ |t| := by grind [indicator, norm_zero]
    refine exists_form_eq_realConv K
      ⟨h_cont.stronglyMeasurable.indicator (h_cont.norm.measurable measurableSet_Iic), |t|, h_bound⟩
      (fun γ hγ g ↦ ?_) (fun k hk g ↦ ?_) he.toIsIdempotentKernel
    · simp only [trunc, indicator, mem_ofPred_eq, h_rat γ hγ g]
    · simp only [trunc, indicator, mem_ofPred_eq, h_level k hk g]
  have tendsto_avg :
      Filter.Tendsto (fun t : ℝ ↦ realConv e (trunc t)) .atTop (nhds (realConv e F)) := by
    refine tendsto_pi_nhds.2 fun g ↦ ?_
    -- The sets where `‖F (g * (x, 1))‖ ≤ t` exhaust the group, and the integrand is integrable.
    have h_cover : AECover volume .atTop fun t : ℝ ↦ {x : GInf E s | ‖F (g * (x, 1))‖ ≤ t} :=
      ⟨.of_forall fun x ↦ Filter.eventually_ge_atTop _, by measurability⟩
    refine (h_cover.integral_tendsto_of_countably_generated (h_int g)).congr fun t ↦ ?_
    simp [trunc, realConv, indicator, ← integral_indicator (h_cover.measurableSet t)]
  obtain ⟨⟨⟨Φ, hΦ_form⟩, hΦ_level⟩, rfl : Φ = realConv e F⟩ : realConv e F ∈ W :=
    W.closed_of_finiteDimensional.mem_of_tendsto tendsto_avg (.of_forall trunc_mem)
  exact hΦ_form

end UnitaryGroups.Space
namespace AutomorphicForm
end AutomorphicForm

end FiniteDimension
