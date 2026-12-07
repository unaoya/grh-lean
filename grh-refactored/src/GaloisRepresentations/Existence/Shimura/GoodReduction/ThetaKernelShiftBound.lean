module

public import NumberTheory.NumberFields.ClassField.Places.SUnitsAndClassNumber
public import GaloisRepresentations.Existence.Shimura.GoodReduction.GaussSums
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.ThetaCoordinateValuations
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices

/-!
# Theta shift bounds on multiplication kernels

Use the theta identity and averaged pullback to bound the shift of a theta function by torsion in a multiplication kernel.

## Relation to the literature

Source: variant of known. K.-W. Lan, *Elevators for degenerations of PEL structures* (2011); R. Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §5. The good-reduction argument here is in analytic form.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

/-!
## Shift bounds on kernels of multiplications and the multiplicative norm

Conventions: `h.normShift x` is translation of functions by `x` with the factor of automorphy of
`B`, divided by the multiplier `h.multiplier x`; `h.MulKernel c` is `c⁻¹ L / L`. The size
`ThetaFunction.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is `v (exp (-B x x / 2) * f x)`.
`ThetaFunction.ThetaTori.LatticeForm.sizes` is the set of sizes of theta functions of a given degree `B`, for
every multiplier `χ` such that `(B, χ)` is of ample type (`Existence.ThetaTori.IsAmpleType`:
Appell–Humbert data with positive Riemann form, `χ` of finite order on `L`).
-/

namespace Existence.ThetaTori.IsHermitianAction
open NumberFields.ThetaTori ThetaFunction.ThetaTori

open MeasureTheory Complex NNReal Function Finset LinearMap Ideal Filter FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

/-- The action of `a` on the points of `V` of finite order modulo `L`: `x ↦ F a x`, again of finite
order because `F a` preserves `L`. -/
abbrev torsionAction (a : R) (x : torsionPoints L) : torsionPoints L :=
  ⟨F a x, x.2.imp (by grind [IsHermitianAction])⟩

include h

/-! ### Normalised translations, sizes and torsion points -/

section

omit [IsDomain R] [IsFullRankLattice L]

/-- The commutator of the normalised translations by `x` and `y` is `exp (2 π i E(x, y))`, where
`E` is the Riemann form of `B`. -/
lemma normShift_comm (x y : V) :
    h.normShift x (h.normShift y f) = B.riemannPhase x y • h.normShift y (h.normShift x f) := by
  -- unfolded, both sides are the phase and two multipliers times `thetaShift y (thetaShift x f)`
  simp [normalizedShift, h.isAppellHumbert.thetaShift_comm x]
  module

lemma multiplier_sq (l : V) (hl : l ∈ L) : h.multiplier l ^ 2 = 1 :=
  h.isAppellHumbert.exp_riemannForm_pow_eq_one (nsmul_mem (h.map_mem β l hl) 1) (nsmul_mem hl 1)

lemma isAmpleType : IsAmpleType B h.multiplier where
  isAppellHumbert := h.isAppellHumbert
  isPosRiemann := isPosRiemann_of_re_pos h.pos
  finite_order := ⟨2, two_ne_zero, h.multiplier_sq⟩

/-- The size of `f` at the sum of torsion points `x` and `w` is the valuation of the value at `0` of
the normalised translate of `f` by `w` and then by `x`. -/
lemma sizeAt_add (x w : torsionPoints L) :
    B.sizeAt v f (x + w) = v (h.normShift x (h.normShift w f) 0) := by
  -- The normalising factors `h.multiplier x` and `h.multiplier w` have valuation 1 by
  -- `valuation_exp_riemannForm`.
  rw [← h.isAppellHumbert.sizeAt_thetaShift]
  simp [normalizedShift, LatticeForm.sizeAt,
    h.isAppellHumbert.valuation_exp_riemannForm (h.torsionAction β _), canonicalMultiplier]

lemma sizeAt_eq_normShift (x : torsionPoints L) : B.sizeAt v f x = v (h.normShift x f 0) := by
  simpa [normalizedShift, canonicalMultiplier] using h.sizeAt_add x 0

end

variable [Module.Finite ℤ R]

/-- A point `a` of `c⁻¹ L` (the vectors that `F c` maps into `L`) has finite order modulo `L`. -/
lemma mem_torsionPoints (a : h.divLattice c) : (a : V) ∈ torsionPoints L := by
  -- the index of `L` in `c⁻¹ L` is the order of the finite group `c⁻¹ L / L`
  exact ⟨L.toAddSubgroup.relIndex (h.divLattice c), (Nat.card_pos (α := h.MulKernel c)).ne',
    L.toAddSubgroup.nsmul_relIndex_mem a.prop⟩

/-- For `c ≠ 0`, multiplication by `c` maps the points of finite order modulo `L` onto
themselves. -/
lemma torsionAction_surjective (c : R) [NeZero c] : Surjective (h.torsionAction c) := by
  rintro ⟨y, n, hn, hy⟩
  -- The preimage is `x = (F c).inverse y`. Since `F c (n • x) = n • y ∈ L`, the point `n • x` is
  -- torsion by `mem_torsionPoints`, and hence so is `x`.
  have hnx : n • (F c).inverse y ∈ h.divLattice c := by simp_all [divLattice]
  obtain ⟨m, hm, hmx⟩ : ∃ m ≠ (0 : ℕ), m • n • (F c).inverse y ∈ L :=
    h.mem_torsionPoints ⟨n • (F c).inverse y, hnx⟩
  have hmnx : (m * n) • (F c).inverse y ∈ L := by rwa [mul_smul]
  exact ⟨⟨(F c).inverse y, m * n, mul_ne_zero hm hn, hmnx⟩, Subtype.ext (by simp)⟩

omit [IsFullRankLattice L] [NeZero d] in
/-- Let `d = star c`. Translating `f ∘ F c ∘ (F d)⁻¹` by `d w` gives the translate of `f` by `c w`,
composed with `F c ∘ (F d)⁻¹`. -/
lemma normShift_comp_inverse_eq (hd : star c = d) (w : V) (f : V → ℂ) :
    h.normShift (F d w) (f ∘ F c ∘ (F d).inverse) =
      h.normShift (F c w) f ∘ F c ∘ (F d).inverse := by
  ext
  simp [normalizedShift, riemannForm, h.adjoint, action_comm, ← hd, canonicalMultiplier,
    thetaShift_apply]

/-! ### The theta identity and the kernel of a multiplication -/

/-- The averaged pull-back along `c` and `d`: the operator sending `t : V → ℂ` to the sum, over the
classes `z` of `d⁻¹ L / L` (with chosen representatives `z.out`), of the normalised translates of
`t ∘ F c ∘ (F d)⁻¹` by `d z`. -/
private noncomputable def averagedPullback (c d : R) [NeZero d] : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (∑ z : h.MulKernel d, h.normShift (F d z.out)) ∘ₗ funLeft ℂ ℂ (F c ∘ (F d).inverse)

private lemma averagedPullback_apply {c d : R} [NeZero d] (t : V → ℂ) :
    h.averagedPullback c d t =
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) :=
  rfl

/-- Let `d = star c`. The averaged pull-back of a theta function with the canonical multiplier is
again one. -/
private lemma averagedPullback_mem_thetaSpace (hd : star c = d) {t : V → ℂ}
    (ht : t ∈ B.thetaSpace h.multiplier) :
    h.averagedPullback c d t ∈ B.thetaSpace h.multiplier := by
  -- The pull-back `t ∘ F c ∘ (F d)⁻¹` is fixed by the normalised translations by `d L`, so a
  -- translation by `d x ∈ L` only permutes the terms of the sum over the kernel of `d`.
  obtain ⟨t_diff, t_fixed⟩ : Differentiable ℂ t ∧ ∀ l ∈ L, h.normShift l t = t :=
    mem_thetaSpace_iff_normalizedShift.mp ht
  have pullback_fixed (l : V) (hl : l ∈ L) :
      h.normShift (F d l) (t ∘ F c ∘ (F d).inverse) = t ∘ F c ∘ (F d).inverse := by
    rw [h.normShift_comp_inverse_eq hd l t, t_fixed _ (h.map_mem c l hl)]
  rw [mem_thetaSpace_iff_normalizedShift]
  constructor
  · simp [averagedPullback, normalizedShift, canonicalMultiplier, funLeft]
    fun_prop
  · refine (action_isInvertible (F := F) d).surjective.forall.mpr fun x hx ↦ ?_
    simpa [averagedPullback, funLeft] using
      h.normShift_sum_eq_char_smul d pullback_fixed 1 ⟨x, hx⟩ rfl

/-- Let `d = star c`, and let `c` and `d` act as the identity on the dual lattice modulo `L`. For
`a` in the dual lattice and a theta function `t` with the canonical multiplier, the averaged
pull-back of the normalised translate of `t` by `a` is the normalised translate by `a` of the
averaged pull-back of `t`. -/
private lemma averagedPullback_normShift_of_mem_dualLattice (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    {a : V} (ha : a ∈ B.dualLattice) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) :
    h.averagedPullback c d (h.normShift a t) = h.normShift a (h.averagedPullback c d t) := by
  -- On theta functions `normShift y` equals `normShift a` whenever `y - a ∈ L`, as for `y = c a`
  -- and `y = d a`. In between, `normShift (c a)` passes through the pull-back as `normShift (d a)`,
  -- which commutes with the terms of the sum.
  have shift_eq (y : V) (hy : y - a ∈ L) {s : V → ℂ} (hs : s ∈ B.thetaSpace h.multiplier) :
      h.normShift y s = h.normShift a s := by
    have s_fixed : h.normShift (y - a) s = s :=
      (mem_thetaSpace_iff_normalizedShift.mp hs).2 _ hy
    have phase : B.riemannPhase (F β a) (y - a) = 1 :=
      h.riemannPhase_eq_one ha (h.map_mem (star β) _ hy)
    calc h.normShift y s = h.normShift (a + (y - a)) s := by rw [add_sub_cancel]
      _ = h.normShift a (h.normShift (y - a) s) := by
        simp only [normShift, h.isAppellHumbert.normalizedShift_normalizedShift
          h.riemannForm_apply_beta_eq_sub,
          phase, one_smul]
      _ = h.normShift a s := by rw [s_fixed]
  have phase_one (z : h.MulKernel d) : B.riemannPhase (F d a) (F d z.out) = 1 := by
    refine h.riemannPhase_eq_one ha ?_
    rw [star_eq_iff_star_eq.mp hd]
    exact h.map_mem c _ (h.map_divLattice_mem d z.out)
  set s : V → ℂ := t ∘ F c ∘ (F d).inverse
  have pull : h.normShift (F c a) t ∘ F c ∘ (F d).inverse = h.normShift (F d a) s :=
    (h.normShift_comp_inverse_eq hd a t).symm
  have term_comm (z : h.MulKernel d) :
      h.normShift (F d z.out) (h.normShift (F d a) s) =
        h.normShift (F d a) (h.normShift (F d z.out) s) := by
    rw [h.normShift_comm (F d a), phase_one z, one_smul]
  calc h.averagedPullback c d (h.normShift a t)
    _ = h.averagedPullback c d (h.normShift (F c a) t) := by rw [shift_eq _ (hc_dual a ha) ht]
    _ = h.normShift (F d a) (h.averagedPullback c d t) := by
      rw [averagedPullback_apply, averagedPullback_apply, LinearMap.sum_apply, LinearMap.sum_apply,
        map_sum, pull]
      exact Finset.sum_congr rfl fun z _ ↦ term_comm z
    _ = h.normShift a (h.averagedPullback c d t) :=
      shift_eq _ (hd_dual a ha) (h.averagedPullback_mem_thetaSpace hd ht)

/-- Let `d = star c`, and let `c` and `d` act as the identity on the dual lattice modulo `L`. The
averaged pull-back acts on the theta functions with the canonical multiplier as a scalar. -/
private lemma exists_averagedPullback_eq_smul (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L) :
    ∃ μ : ℂ, ∀ t ∈ B.thetaSpace h.multiplier, h.averagedPullback c d t = μ • t := by
  -- Schur's lemma: on theta functions the operator commutes with the twisted translations by the
  -- dual lattice, because `h.normShift a` is a non-zero multiple of the twisted translation by `a`.
  let Q : Module.End ℂ (B.thetaSpace h.multiplier) :=
    (h.averagedPullback c d).restrict fun _ ht ↦ h.averagedPullback_mem_thetaSpace hd ht
  have Q_commute : ∀ a : B.dualLattice, Commute (h.isAppellHumbert.thetaShiftEnd a) Q := by
    rintro ⟨a, ha⟩
    refine LinearMap.ext fun t ↦ Subtype.ext ?_
    show B.thetaShift a (h.averagedPullback c d t) = h.averagedPullback c d (B.thetaShift a t)
    have shift_eq_smul (s : V → ℂ) : h.normShift a s = (h.multiplier a)⁻¹ • B.thetaShift a s := rfl
    have multiplier_ne : (h.multiplier a)⁻¹ ≠ 0 := by simp [canonicalMultiplier]
    have scaled : (h.multiplier a)⁻¹ • h.averagedPullback c d (B.thetaShift a t) =
        (h.multiplier a)⁻¹ • B.thetaShift a (h.averagedPullback c d t) := by
      have commutes : h.averagedPullback c d (h.normShift a t) =
          h.normShift a (h.averagedPullback c d t) :=
        h.averagedPullback_normShift_of_mem_dualLattice hd hc_dual hd_dual ha t.prop
      rwa [shift_eq_smul, shift_eq_smul, map_smul] at commutes
    exact (smul_right_injective (V → ℂ) multiplier_ne scaled).symm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, Q = μ • 1 :=
    h.isAppellHumbert.schur_lemma (hp := h.isAmpleType.isPosRiemann) Q_commute
  refine ⟨μ, fun t ht ↦ ?_⟩
  have Q_apply : Q ⟨t, ht⟩ = μ • ⟨t, ht⟩ := by
    rw [hμ, LinearMap.smul_apply, Module.End.one_apply]
  simpa [Q] using congrArg Subtype.val Q_apply

/-- Let `d = star c` with `c` and `d` non-zero, and let `c` and `d` act as the identity on the dual
lattice modulo `L`. There is a number `μ` such that (a) `μ` is the order of `d⁻¹ L / L` times the
mean over `V / L` of `x ↦ K(d x, c x)`, with `K` the Poincaré kernel (a sum over `L`, a theta
function with the canonical multiplier in its second variable, of mean `1` on the diagonal); (b) for
every theta function `t` with the canonical multiplier, the sum over `z ∈ d⁻¹ L / L` (with chosen
representatives `z.out`) of the normalised translates of `t ∘ F c ∘ (F d)⁻¹` by `d z` is `μ • t`. -/
lemma exists_sum_normShift_eq_smul (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L) :
    ∃ μ : ℂ,
      (Nat.card (h.MulKernel d) : ℂ) *
          quotMean L.toAddSubgroup (fun x : V ↦ h.isAppellHumbert.poincareSeries (F d x) (F c x)) =
          μ ∧
      ∀ t ∈ B.thetaSpace h.multiplier,
        (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  -- The averaged pull-back is a scalar `μ` on theta functions. Testing it on the Poincaré series
  -- and taking the mean over `V / L` computes `μ`.
  obtain ⟨μ, pullback_eq⟩ := h.exists_averagedPullback_eq_smul hd hc_dual hd_dual
  have identity (t : V → ℂ) (ht : t ∈ B.thetaSpace h.multiplier) :
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t :=
    pullback_eq t ht
  refine ⟨μ, ?_, identity⟩
  subst hd
  -- the kernel is a theta function of its second variable, with mean `(h.multiplier 0)⁻¹` on the
  -- diagonal
  obtain ⟨-, -, kern_mem, kern_mean, -⟩ :=
    h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean h.pos
  set K : V → V → ℂ := h.isAppellHumbert.poincareSeries
  let G : V → ℂ := fun x ↦ K (F (star c) x) (F c x)
  -- for `t = K (d x)`, at the point `d x`, the term `z` of the sum is `G (x + z)`
  have sum_G (x : V) :
      ∑ z : h.MulKernel (star c), G (x + z.out) = μ * K (F (star c) x) (F (star c) x) := by
    have term (z : h.MulKernel (star c)) :
        h.normShift (F (star c) z.out) (K (F (star c) x) ∘ F c ∘ (F (star c)).inverse)
          (F (star c) x) = G (x + z.out) := by
      simp [G, K, normalizedShift, h.poincareSeries_add, h.adjoint, mul_assoc, thetaShift_apply]
    simpa [term] using congrFun (identity _ (kern_mem (F (star c) x))) (F (star c) x)
  -- the mean of the diagonal does not change under pull-back along `d`
  have diag_pullback : quotMean L.toAddSubgroup (fun x ↦ K (F (star c) x) (F (star c) x)) =
      quotMean L.toAddSubgroup (fun x ↦ K x x) := by
    simpa using quotMean_comp L.toAddSubgroup (F (star c)) (h.isContPeriodic_poincareSeries 1 0)
      (h.map_mem _) (action_isInvertible _).surjective
  -- and `h.multiplier 0 = 1`
  have diag_mean : quotMean L.toAddSubgroup (fun x ↦ K x x) = 1 := by
    simpa [canonicalMultiplier] using kern_mean
  have G_periodic : IsContPeriodic L.toAddSubgroup G := by
    simpa [G, K] using h.isContPeriodic_poincareSeries c 0
  calc (Nat.card (h.MulKernel (star c)) : ℂ) * quotMean L.toAddSubgroup G
    _ = ∑ _ : h.MulKernel (star c), quotMean L.toAddSubgroup G := by simp
    _ = ∑ z : h.MulKernel (star c), quotMean L.toAddSubgroup fun x ↦ G (x + z.out) :=
      sum_congr rfl fun z _ ↦ (quotMean_translate G_periodic _).symm
    _ = quotMean L.toAddSubgroup fun x ↦ ∑ z : h.MulKernel (star c), G (x + z.out) :=
      (integral_finsetSum _ fun z _ ↦ (h.isContPeriodic_poincareSeries c z.out).integrable_out).symm
    _ = μ := by simp [sum_G, diag_pullback, diag_mean]

/-- Let `h` be a hermitian action of `R` on `V/L` (`B` positive definite hermitian with Riemann form
E integral on `L`, `F` preserving `L` with `star` giving adjoints, `star β = 1 - β`). Let `c` and
`d = star c` be coprime and non-zero, with `F d a - a ∈ L` for every `a` in the dual lattice of `B`.
Let `t` be a theta function of type (`B`, χ), where χ is the canonical multiplier x ↦ exp(πi E(βx,
x)), and let `z ≠ 0` lie in the kernel of `d` on `V/L`. Write `normShift x` for the twisted
translation by `x` divided by exp(πi E(βx, x)). Then the sum of
`normShift (F c k.out) (normShift (F c z.out) t)` over `k` in the kernel of `c` on `V/L` vanishes at
every point `x`. -/
lemma sum_normShift_eq_zero (hd : star c = d) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc : IsCoprime c d) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) {z : h.MulKernel d}
    (hz : z ≠ 0) (x : V) :
    ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) x = 0 := by
  -- If the sum is not zero, then `c z` lies in the dual lattice, hence in `L`; as `d z ∈ L` and
  -- `c`, `d` are coprime, `z` lies in `L`, that is `z = 0`.
  subst hd
  by_contra hne
  have killed : F (star c) (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have t_periodic : ∀ l ∈ L, h.normShift l t = t := (mem_thetaSpace_iff_normalizedShift.mp ht).2
  have fixed (l : V) (hl : l ∈ L) :
      h.normShift (F c l) (h.normShift (F c z.out) t) = h.normShift (F c z.out) t := by
    rw [h.normShift_comm, h.riemannPhase_eq_one (h.riemannForm_integral l hl) killed, one_smul,
      t_periodic _ (h.map_mem _ _ hl)]
  -- Translation by `l ∈ L` fixes the sum (`normShift_sum_eq_char_smul`) and multiplies it by the
  -- commutator of `l` and `c z`. As the sum is not zero, the commutator is `1`: `c z` lies in the
  -- dual lattice.
  have dual_mem : F c z.out ∈ B.dualLattice := by
    intro l hl
    have sum_fixed : h.normShift l (∑ k : h.MulKernel c,
        h.normShift (F c k.out) (h.normShift (F c z.out) t)) =
          ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) := by
      simpa using h.normShift_sum_eq_char_smul c fixed 1
        ⟨(F c).inverse l, by simpa [divLattice]⟩ rfl
    -- every term of the sum is the phase `B.riemannPhase (c k) (c z)` times
    -- `u = normShift (c z) t`, so the sum is a multiple of `u`, and translation by `l` multiplies
    -- `u` by `B.riemannPhase l (c z)`
    have sum_fixed' : ∀ y : V,
        B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t y = h.normShift (F c z.out) t y ∨
          ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) = 0 := by
      simpa [← sum_mul, funext_iff, h.normShift_comm _ (F c z.out),
        mem_thetaSpace_iff_normalizedShift.mp ht, hl] using sum_fixed
    obtain ⟨h_sum_ne, h_val_ne⟩ :
        ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) ≠ 0 ∧
          h.normShift (F c z.out) t x ≠ 0 := by
      simpa [← sum_mul, mem_thetaSpace_iff_normalizedShift.mp ht, h.normShift_comm _ (F c z.out)]
        using hne
    have phase_mul : B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t x =
        h.normShift (F c z.out) t x := (sum_fixed' x).resolve_right h_sum_ne
    have phase_eq_one : B.riemannPhase l (F c z.out) = 1 := (mul_eq_right₀ h_val_ne).mp phase_mul
    simpa [riemannForm_swap l, exp_neg, ← fourierChar_eq_one_iff, Circle.ext_iff] using phase_eq_one
  have h_dual_star : F (star c) (F c z.out) - F c z.out ∈ L := hd_dual _ dual_mem
  have cz_mem : F c z.out ∈ L := (L.sub_mem_iff_right killed).mp h_dual_star
  -- `z = a (c z) + b (star c z)` lies in `L`
  obtain ⟨a, b, hab⟩ : ∃ a b : R, a * c + b * star c = 1 := hc
  have comb : F (a * c + b * star c) z.out ∈ L := by
    simpa using add_mem (h.map_mem a _ cz_mem) (h.map_mem b _ (h.map_divLattice_mem _ z.out))
  have z_mem : (z.out : V) ∈ L := by simpa [hab] using comb
  exact hz ((h.out_mem_iff_eq_zero _ z).mp z_mem)

omit [IsDomain R] [IsFullRankLattice L] [Module.Finite ℤ R] in
/-- The Poincaré kernel `K` of the canonical multiplier (`poincareSeries`, a sum of `poincareTerm`
over the lattice) at `(c x, star c x)` is the complex conjugate of its value at
`(star c x, c x)`. -/
lemma poincareSeries_eq_conj_poincareSeries_star (c : R) (x : V) :
    h.isAppellHumbert.poincareSeries (F c x) (F (star c) x) =
      starRingEnd ℂ (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) := by
  -- Conjugate term by term and substitute `l ↦ -l` in the sum over the lattice.
  simp only [IsAppellHumbert.poincareSeries, conj_tsum]
  rw [← tsum_comp_neg]
  refine tsum_congr fun l ↦ ?_
  rw [IsAppellHumbert.poincareTerm, IsAppellHumbert.poincareTerm, h.multiplier_eq_exp,
    h.multiplier_eq_exp]
  simp [← exp_sub, ← exp_conj]
  -- the exponents differ by `B x y - B y x` for lattice vectors, by adjointness and symmetry
  grind [h.exp_eq_of_mem_lattice l.prop (h.map_mem β _ l.prop), action_comm, adjoint, conj_symm]

/-- The theta identity. Let `d = star c` with `c` and `d` non-zero and `c ≠ d`, let `c` and `d` be
coprime, and let both act as the identity on the dual lattice modulo `L`. Then there is `μ` with
`μ ^ 8 = det (F d) ^ 8`, that is, `μ` is the determinant of `d` up to an eighth root of unity, such
that for every theta function `t` with the canonical multiplier the sum over `z ∈ d⁻¹ L / L` of the
normalised translates of `t ∘ F c ∘ (F d)⁻¹` by `d z` is `μ • t`. -/
lemma exists_theta_identity (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) (hc : IsCoprime c d) :
    ∃ μ : ℂ,
      μ ^ 8 = (F d).det ^ 8 ∧
      ∀ t ∈ B.thetaSpace h.multiplier,
        (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  -- The averaged pull-backs for `(c, star c)` and `(star c, c)` are the scalars `μ` and `ν`. The
  -- means give `ν = #(c⁻¹ L / L) * conj m` and `μ = δ * conj δ * m`, with `δ = det (star c)`;
  -- composing the two identities gives `conj m * μ = 1`, and `m * conj δ` has a real fourth power.
  have h_sub_ne : NeZero (c - d) := ⟨sub_ne_zero.mpr hc_ne_d⟩
  subst hd
  obtain ⟨μ, hμ, identity⟩ := h.exists_sum_normShift_eq_smul rfl hc_dual hd_dual
  obtain ⟨ν, hν, identity_star⟩ := h.exists_sum_normShift_eq_smul (star_star c) hd_dual hc_dual
  set K : V → V → ℂ := h.isAppellHumbert.poincareSeries with hK
  set m : ℂ := quotMean L.toAddSubgroup fun x ↦ K (F (star c) x) (F c x) with hm
  set δ : ℂ := (F (star c)).det
  refine ⟨μ, ?_, identity⟩
  have ν_eq : ν = Fintype.card (h.MulKernel c) * starRingEnd ℂ m := by
    simp [← hν, hm, hK, h.poincareSeries_eq_conj_poincareSeries_star c, quotMean, integral_conj,
      Nat.card_eq_fintype_card]
  have μ_eq : μ = δ * starRingEnd ℂ δ * m := by rw [← hμ, h.card_mulKernel]
  -- Compose the two identities. In the double sum only the terms with `z = 0` survive.
  have conj_m_mul_μ : starRingEnd ℂ m * μ = 1 := by
    obtain ⟨t, ht, x, hx⟩ : ∃ t ∈ B.thetaSpace h.multiplier, ∃ x : V, t x ≠ 0 := by
      simpa [funext_iff] using
        h.isAppellHumbert.exists_mem_thetaSpace_ne_zero (hp := h.isAmpleType.isPosRiemann)
    have double_sum_eq :
        ∑ k : h.MulKernel c, ∑ z : h.MulKernel (star c),
            h.normShift (F c k.out) (h.normShift (F c z.out) t) x =
          ν * (μ * t x) := by
      have at_x : (∑ z : h.MulKernel c, h.normShift (F c z.out))
          ((μ • t) ∘ F (star c) ∘ (F c).inverse) x = ν * (μ * t x) :=
        congrFun (identity_star _ (Submodule.smul_mem _ μ ht)) x
      simpa [smul_smul, ← identity _ ht, h.normShift_comp_inverse_eq, mul_assoc] using at_x
    rw [sum_comm, Fintype.sum_eq_single 0 fun z hz ↦
      h.sum_normShift_eq_zero rfl hd_dual hc ht hz _] at double_sum_eq
    simpa [mem_thetaSpace_iff_normalizedShift.mp ht, h.map_mem, ν_eq, hx, field,
      out_mem_iff_eq_zero] using double_sum_eq.symm
  -- `μ = δ * a` with `a = m * conj δ`; `a * conj a = 1` and `a ^ 4` is real, so `a ^ 8 = 1`
  have conj_pow_four_eq : starRingEnd ℂ m ^ 4 * δ ^ 4 = (m * starRingEnd ℂ δ) ^ 4 := by
    simpa [IsSelfAdjoint, mul_pow] using h.isSelfAdjoint_quotMean_pow c rfl
  have a_mul_conj : m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ) = 1 := by
    rw [← conj_m_mul_μ, μ_eq, map_mul, Complex.conj_conj]
    ring
  calc μ ^ 8
    _ = δ ^ 8 * ((m * starRingEnd ℂ δ) ^ 4 * (starRingEnd ℂ m ^ 4 * δ ^ 4)) := by
      rw [conj_pow_four_eq, μ_eq]
      ring
    _ = δ ^ 8 * (m * starRingEnd ℂ δ * starRingEnd ℂ (m * starRingEnd ℂ δ)) ^ 4 := by
      rw [map_mul, Complex.conj_conj]
      ring
    _ = δ ^ 8 := by rw [a_mul_conj, one_pow, mul_one]

omit h in
/-- Let `v` be a valuation on `ℂ` with values in `ℝ≥0`, let `p` be a prime and `ζ` a `p ^ n`-th root
of unity. Then `v (ζ - 1) ^ p ^ n ≤ v p`. -/
theorem _root_.Valuation.map_sub_one_pow_le_of_pow_eq_one {v : Valuation ℂ ℝ≥0} {p n : ℕ}
    (hp : p.Prime) {ζ : ℂ} (hζ : ζ ^ p ^ n = 1) : v (ζ - 1) ^ p ^ n ≤ v p := by
  -- In the valuation ring, the binomial theorem gives `ζ ^ p ^ n = 1 + (ζ - 1) ^ p ^ n + p * r`,
  -- so `p` divides `(ζ - 1) ^ p ^ n`.
  let ζ₀ : v.integer := ⟨ζ, (valuation_eq_one_of_pow_eq_one (pow_ne_zero n hp.ne_zero) hζ).le⟩
  have h_pow : ζ₀ ^ p ^ n = 1 := Subtype.ext (by simpa [ζ₀] using hζ)
  obtain ⟨r, hr⟩ : ∃ r : v.integer,
      (1 + (ζ₀ - 1)) ^ p ^ n = 1 ^ p ^ n + (ζ₀ - 1) ^ p ^ n + p * r :=
    ⟨_, add_pow_prime_pow_eq' hp 1 (ζ₀ - 1) n⟩
  have dvd : (p : v.integer) ∣ (ζ₀ - 1) ^ p ^ n := by
    rw [add_sub_cancel, h_pow, one_pow] at hr
    exact ⟨-r, by linear_combination -hr⟩
  simpa [ζ₀, Algebra.algebraMap_ofSubring] using (Valuation.integer.integers v).le_of_dvd dvd

omit h in
/-- If `S ≤ max (√T) (ρ * S)` in `ℝ≥0` with `ρ < 1`, then `S ^ 2 ≤ T`. -/
theorem _root_.NNReal.sq_le_of_le_max_sqrt_mul {S T ρ : ℝ≥0} (hρ : ρ < 1)
    (h_le : S ≤ max (NNReal.sqrt T) (ρ * S)) : S ^ 2 ≤ T := by
  rw [← NNReal.le_sqrt_iff_sq_le, ← not_lt]
  intro h_lt
  exact (max_lt h_lt (mul_lt_of_lt_one_left (pos_of_gt h_lt) hρ)).not_ge h_le

/-- Let `d = star c`, let `μ` be the scalar of the theta identity `identity`, let `f` be a theta
function with the canonical multiplier and let `c g ∈ L`. Write `T(x, y)` for the value at `0` of
the normalised translate of `f` by `x` and then by `y`. Then `μ` times the value at `0` of the
normalised translate of `f` by `d q` equals `μ * T(d g, d q)` minus the sum over `z ∈ d⁻¹ L / L`
(with chosen representatives `z.out`) of `(B.riemannPhase (c g) (c z) - 1) * T(c z, c q)`. -/
lemma mul_normShift_eq_mul_normShift_sub_sum (hd : star c = d) {μ : ℂ}
    (identity : ∀ t ∈ B.thetaSpace h.multiplier,
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t)
    {f : V → ℂ} (hf : f ∈ B.thetaSpace h.multiplier) {g : V} (hg : F c g ∈ L) (q : V) :
    μ * h.normShift (F d q) f 0 =
      μ * h.normShift (F d q) (h.normShift (F d g) f) 0 -
        ∑ z : h.MulKernel d, (B.riemannPhase (F c g) (F c z.out) - 1) *
          h.normShift (F c q) (h.normShift (F c z.out) f) 0 := by
  have plain : ∑ z : h.MulKernel d, h.normShift (F c q) (h.normShift (F c z.out) f) 0 =
      μ * h.normShift (F d q) f 0 := by
    simpa [h.normShift_comp_inverse_eq hd, mem_thetaSpace_iff_normalizedShift.mp hf]
      using congrArg (fun s : V → ℂ ↦ h.normShift (F d q) s 0) (identity f hf)
  have moved : ∑ z : h.MulKernel d, B.riemannPhase (F c g) (F c z.out) *
      h.normShift (F c q) (h.normShift (F c z.out) f) 0 =
        μ * h.normShift (F d q) (h.normShift (F d g) f) 0 := by
    simpa [h.normShift_comp_inverse_eq hd, h.normShift_comm (F c g),
      mem_thetaSpace_iff_normalizedShift.mp hf, hg]
      using congrArg (fun s : V → ℂ ↦ h.normShift (F d q) (h.normShift (F d g) s) 0) (identity f hf)
  simp [← plain, ← moved, sub_mul]

/-- The constant `1` on the kernel of `c`. Let `c ≠ 0` and `d = star c` be distinct and coprime and
act as the identity on the dual lattice of `B` modulo `L`; let `p` be a prime with `v p < 1`, let
`det d` have valuation `1`, and let `B - A` have a positive Riemann form. Then every torsion point
`w` with `c w ∈ L` and `p ^ n w ∈ L` has the constant `1` in degree `A`, meaning
`(sup φ) ^ 2 ≤ ⨆ x, φ x * φ (x + w)` (`x` over torsion points) for the size function `φ`, taken with
`v`, of every twisted theta function of degree `A`. -/
lemma hasShiftBound_one_of_ker {A : LatticeForm L} {w : torsionPoints L} (hd : star c = d)
    (hc_dual : ∀ a ∈ B.dualLattice, F c a - a ∈ L) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc_ne_d : c ≠ d) {p n : ℕ} (hp : p.Prime) (hv : v p < 1) (h_det : v (F d).det = 1)
    (h_pos : IsPosRiemann (B + -A)) (hw : F c w ∈ L) (hc : IsCoprime c d)
    (hpw : p ^ n • (w : V) ∈ L) :
    A.HasShiftBound v w 1 := by
  -- By `LatticeForm.HasShiftBound.of_isPosRiemann_sub` it is enough to treat the size `φ` of a
  -- theta function `f` of degree `B`. Write `w ≡ d g` with `c g ∈ L`. Translating the theta
  -- identity by `d g` multiplies each term by a `p ^ n`-th root of unity, so the ultrametric
  -- inequality gives `φ y ≤ max (φ (y + w)) (ρ * iSup φ)` with `ρ < 1`, and the first term decides.
  refine .of_isPosRiemann_sub h.isAmpleType h_pos fun f hf y ↦ ?_
  obtain ⟨μ, hμ, identity⟩ := h.exists_theta_identity hd hc_dual hd_dual hc_ne_d hc
  have v_μ : v μ = 1 := by simpa [h_det] using congrArg v hμ
  have hφ : B.sizeAt v f ∈ B.sizes v := .of_mem_thetaSpace h.isAmpleType hf
  set φ : torsionPoints L → ℝ≥0 := B.sizeAt v f with φ_def
  have hP : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  -- `ρ` is the `p ^ n`-th root of `v p`
  let ρ : ℝ≥0 := (powOrderIso _ hP).symm (v p)
  have hρ : ρ < 1 := (powOrderIso _ hP).symm_apply_lt.mpr ((one_pow _).trans_gt hv)
  have v_sub_one {ζ : ℂ} (hζ : ζ ^ p ^ n = 1) : v (ζ - 1) ≤ ρ :=
    (OrderIso.le_symm_apply _).mpr (v.map_sub_one_pow_le_of_pow_eq_one hp hζ)
  obtain ⟨α, γ, hαγ⟩ : ∃ α γ : R, α * c + γ * d = 1 := hc
  let T : torsionPoints L → torsionPoints L := h.torsionAction d
  let g : torsionPoints L := h.torsionAction γ w
  -- `γ d = 1 - α c`, so `w - d g = α (c w)`, which lies in `L` as `c w` does
  have g_eq : (w : V) - T g ∈ L := by
    have h_apply : F d (F γ w) = (w : V) - F α (F c w) := by
      calc F d (F γ w)
        _ = F (γ * d) w := by
          rw [action_comm d γ]
          simp
        _ = F (1 - α * c) w := by rw [eq_sub_of_add_eq' hαγ]
        _ = (w : V) - F α (F c w) := by simp
    show (w : V) - F d (F γ w) ∈ L
    simpa only [T, g, torsionAction, h_apply, sub_sub_cancel] using h.map_mem α _ hw
  have g_mem : F c g ∈ L := by simpa [g, action_comm c] using h.map_mem _ _ hw
  have killed (z : h.MulKernel d) : F d (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have step (q : torsionPoints L) : φ (T q) ≤ max (φ (T q + w)) (ρ * iSup φ) := by
    let ζ (z : h.MulKernel d) : ℂ := B.riemannPhase (F c g) (F c z.out)
    have root (z : h.MulKernel d) : ζ z ^ p ^ n = 1 := by
      subst hd
      simpa [ζ, g, action_comm c, ← exp_nsmul, mul_left_comm] using
        h.riemannPhase_eq_one (h.riemannForm_integral _ (h.map_mem γ _ hpw)) (killed z)
    -- compare the identity translated by `d q` with the one translated by `d g` and then `d q`
    let E : ℂ := ∑ z, (ζ z - 1) * h.normShift (F c q) (h.normShift (F c z.out) f) 0
    have diff :
        μ * h.normShift (F d q) f 0 = μ * h.normShift (F d q) (h.normShift (F d g) f) 0 - E :=
      h.mul_normShift_eq_mul_normShift_sub_sum hd identity hf g_mem q
    have error : v E ≤ ρ * iSup φ := by
      refine v.map_sum_le fun z _ ↦ (v.map_mul _ _).trans_le (mul_le_mul' (v_sub_one (root z)) ?_)
      -- the term is the size of `f` at the torsion point `c q + c z`
      let cz : torsionPoints L := ⟨F c z.out, h.mem_torsionPoints (c := d) ⟨F c z.out, killed z⟩⟩
      calc v (h.normShift (F c q) (h.normShift (F c z.out) f) 0)
        _ = φ (h.torsionAction c q + cz) := (h.sizeAt_add (h.torsionAction c q) cz).symm
        _ ≤ iSup φ := le_iSup_of_mem_sizes hφ _
    have h_sub : ((T q + w : torsionPoints L) : V) - (T q + T g : torsionPoints L) ∈ L := by
      simpa using g_eq
    calc φ (T q)
      _ = v (μ * h.normShift (F d q) f 0) := by simp [φ_def, h.sizeAt_eq_normShift, v_μ, T]
      _ ≤ max (v (μ * h.normShift (F d q) (h.normShift (F d g) f) 0)) (ρ * iSup φ) := by
        grw [diff, v.map_sub, error]
      _ = max (φ (T q + w)) (ρ * iSup φ) := by
        rw [factorsThrough_mkQ_of_mem_sizes hφ (a := T q + w) (b := T q + T g)
            (SModEq.sub_mem.mpr h_sub), φ_def, h.sizeAt_add]
        simp [v_μ, T]
  -- Every torsion point is of the form `d q`, so `step` bounds the supremum; in the case
  -- `φ (T q) ≤ φ (T q + w)` use `φ (T q) ^ 2 ≤ φ (T q) * φ (T q + w)`.
  have sup_le : iSup φ ≤ max (NNReal.sqrt (⨆ x, φ x * φ (x + w))) (ρ * iSup φ) := by
    refine ciSup_le ((h.torsionAction_surjective d).forall.mpr fun q ↦ ?_)
    rcases le_max_iff.mp (step q) with hle | hle
    · grw [← le_max_left, le_sqrt_iff_sq_le,
      ← le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hφ w) (T q),
        ← hle, sq]
    · exact le_max_of_le_right hle
  calc φ y ^ 2
    _ ≤ iSup φ ^ 2 := by grw [le_iSup_of_mem_sizes hφ y]
    _ ≤ ⨆ x, φ x * φ (x + w) := NNReal.sq_le_of_le_max_sqrt_mul hρ sup_le
    _ = 1 * ⨆ x, φ x * φ (x + w) := (one_mul _).symm

end Existence.ThetaTori.IsHermitianAction
