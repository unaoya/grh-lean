module

public import NumberTheory.NumberFields.ClassField.Places.SUnitsAndClassNumber
public import GaloisRepresentations.Existence.Shimura.GoodReduction.GaussSums
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.ThetaCoordinateValuations
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.GoodReduction.ThetaKernelShiftBound

/-!
# Contraction and the multiplicative theta norm

Extend the kernel bound to all torsion by contraction and prove multiplicativity of the norm.

## Relation to the literature

Source: variant of known. K.-W. Lan, *Elevators for degenerations of PEL structures* (2011); R. Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §5. The good-reduction argument here is in analytic form.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

namespace Existence.ThetaTori.IsHermitianAction
open NumberFields.ThetaTori ThetaFunction.ThetaTori

open MeasureTheory Complex NNReal Function Finset LinearMap Ideal Filter FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

include h

variable [Module.Finite ℤ R]

variable {w : torsionPoints L}

/-! ### The contraction argument -/

omit [IsFullRankLattice L] in
/-- The pull-back `c^* B` of `B` along the action of `c ≠ 0` (the form `B.pullForm (F c)`) is again
a hermitian form for the action of `R`, with the same `β`. -/
private lemma isHermitianAction_pullForm : IsHermitianAction L (B.pullForm (F c)) F β := by
  grind [IsHermitianAction, pullForm_apply_apply, action_comm, riemannForm_def,
    (action_injective c).ne]

/-- Descent along `c ≠ 0`. Say that a torsion point `x` has the constant `C` in degree `A` (a form
on `V`) when `A.HasShiftBound v x C` holds: for the size function `φ` (taken with `v`) of every
twisted theta function of degree `A`, `(sup φ)² ≤ C · sup_y φ(y) φ(y + x)`, with `y` running over
the torsion points. Suppose the torsion points `y` with `c y ∈ L` have the constant `1` in every
degree, and `c^* B - A` has a positive Riemann form, where `c^* B` is the pull-back
`B.pullForm (F c)`; then for a torsion point `w`, if `c w` (that is `h.torsionAction c w`) has the
constant `D` in degree `B`, `w` has the constant `D / v (#(c⁻¹ L / L)) ^ 2` in degree `A`. -/
lemma hasShiftBound_of_torsionAction
    (h_ker : ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1)
    (h_pos : IsPosRiemann (B.pullForm (F c) + -A)) {D : ℝ≥0}
    (h_cw : B.HasShiftBound v (h.torsionAction c w) D) :
    A.HasShiftBound v w (D * (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2) := by
  classical
  -- As `c^* B - A` is positive, it is enough to bound the size `φ` of a theta function `t` of
  -- degree `c^* B`. Split `t ∘ c⁻¹` into eigensums `s ξ` for the characters `ξ` of the kernel of
  -- `c`. These are theta functions of degree `B`, so `h_cw` bounds each of them, and `h_ker`
  -- compares their sizes with `φ`.
  have h_pull : IsHermitianAction L (B.pullForm (F c)) F β := isHermitianAction_pullForm h
  refine .of_isPosRiemann_sub h_pull.isAmpleType h_pos fun t ht x ↦ ?_
  have t_diff : Differentiable ℂ t := (mem_thetaSpace_iff_normalizedShift.mp ht).left
  set φ : torsionPoints L → ℝ≥0 := LatticeForm.sizeAt v (B.pullForm (F c)) t with φ_def
  have hφ : φ ∈ LatticeForm.sizes v (B.pullForm (F c)) :=
    .of_mem_thetaSpace h_pull.isAmpleType ht
  have h_transl (a : V) (t : V → ℂ) :
      h.normShift (F c a) (t ∘ (F c).inverse) = h_pull.normShift a t ∘ (F c).inverse := by
    ext
    simp [normalizedShift, riemannForm, action_comm, canonicalMultiplier, thetaShift_apply]
  have h_fixed : ∀ l ∈ L, h.normShift (F c l) (t ∘ (F c).inverse) = t ∘ (F c).inverse := by
    grind [mem_thetaSpace_iff_normalizedShift.mp ht]
  -- The eigensum `s ξ` for a character `ξ` of the kernel of `c` has degree `B` and the multiplier
  -- `χ l = h.multiplier l * ξ (c⁻¹ l)`, of finite order.
  let s (ξ : AddChar (h.MulKernel c) ℂ) : V → ℂ :=
    ∑ k : h.MulKernel c, ξ (-k) • h.normShift (F c k.out) (t ∘ (F c).inverse)
  have hs_mem (ξ : AddChar (h.MulKernel c) ℂ) : B.sizeAt v (s ξ) ∈ B.sizes v := by
    let χ (l : V) : ℂ :=
      h.multiplier l * if hl : l ∈ L then ξ ⟦⟨(F c).inverse l, by simpa [divLattice]⟩⟧ else 1
    have h_ah : IsAppellHumbert B χ := by
      refine ⟨h.isAppellHumbert.re_symm, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
      · simp [χ, hl, h.isAppellHumbert.norm_eq_one l hl]
      · simp [χ, h.isAppellHumbert.semicharacter, field, hl, hm, ← ξ.map_add_eq_mul, mul_assoc,
          add_mem]
        -- the class of a sum is the sum of the classes, by definition of the quotient
        exact Or.inl (Or.inl rfl)
    have h_order : ∀ l ∈ L, χ l ^ (2 * Nat.card (h.MulKernel c)) = 1 := by
      simp +contextual [χ, mul_pow, pow_mul, h.multiplier_sq, ← ξ.map_nsmul_eq_pow]
    have h_ample : IsAmpleType B χ :=
      ⟨h_ah, h.isAmpleType.isPosRiemann, 2 * Nat.card (h.MulKernel c), by simp, h_order⟩
    refine .of_mem_thetaSpace h_ample ⟨?_, fun l hl z ↦ ?_⟩
    · simp [s, normalizedShift, canonicalMultiplier]
      fun_prop
    -- translation by `l ∈ L` multiplies `s ξ` by `ξ (c⁻¹ l)`
    let y : h.divLattice c := ⟨(F c).inverse l, by simpa [divLattice]⟩
    have h_eigen_z : h.normShift (F c y) (s ξ) z = ξ y * s ξ z :=
      congrFun (h.normShift_sum_eq_char_smul c h_fixed ξ y rfl) z
    simpa [y, χ, normalizedShift, ← neg_add_rev, exp_neg, field, mul_right_comm _ (ξ _), hl,
      canonicalMultiplier, thetaShift_apply] using h_eigen_z
  -- The size of `s ξ` at `c y` is at most a maximum of the `φ (y + k)`, `k` in the kernel of `c`;
  -- these translations do not raise the norm of `φ · φ (· + w)`.
  set T : torsionPoints L → torsionPoints L := h.torsionAction c
  have hs_le (ξ : AddChar (h.MulKernel c) ℂ) (y : torsionPoints L) :
      B.sizeAt v (s ξ) (T y) * B.sizeAt v (s ξ) (T y + T w) ≤ ⨆ z, φ z * φ (z + w) := by
    simp only [h.sizeAt_eq_normShift, ← map_mul, s, map_sum, univ.sum_apply, sum_mul_sum]
    refine v.map_sum_le fun i _ ↦ v.map_sum_le fun j _ ↦ ?_
    let a : torsionPoints L := ⟨i.out, h.mem_torsionPoints i.out⟩
    let b : torsionPoints L := ⟨j.out, h.mem_torsionPoints j.out⟩
    have h_one : LatticeForm.HasShiftBound v (B.pullForm (F c) + B.pullForm (F c))
        (y + w + b - (y + a) - w) 1 :=
      h_ker _ _ (by simp [a, b, sub_sub, add_right_comm, sub_mem])
    refine (mul_le_iSup_of_hasShiftBound hφ hφ h_one).trans_eq' ?_
    simp [a, b, ← map_add, T, φ_def, h_transl, h_pull.sizeAt_add,
      valuation_eq_one_of_pow_eq_one (orderOf_pos ξ).ne', ← ξ.pow_apply]
  have h_card_pos : 0 < v (Nat.card (h.MulKernel c)) := by simp [v.pos_iff]
  -- Take square roots and move the order of the kernel to the left.
  suffices h_main : φ x * v (Nat.card (h.MulKernel c)) ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) by
    rwa [← le_sqrt_iff_sq_le, mul_right_comm, sqrt_mul, sqrt_sq, le_mul_inv_iff₀ h_card_pos]
  -- The eigensums add up to the order of the kernel times `t ∘ c⁻¹`.
  calc φ x * v (Nat.card (h.MulKernel c))
    _ = v (∑ ξ, h.normShift (T x) (s ξ) 0) := by
      simp [s, T, φ_def, sum_comm, ← sum_mul, h_transl, mem_thetaSpace_iff_normalizedShift.mp ht,
        AddChar.sum_apply_eq_ite, field, h_pull.sizeAt_eq_normShift, out_mem_iff_eq_zero]
    _ ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) := by
      refine v.map_sum_le fun ξ _ ↦ ?_
      -- Each term is bounded by the hypothesis at `c w`; `c` is onto the torsion points.
      grw [← h.sizeAt_eq_normShift, le_sqrt_iff_sq_le, h_cw _ (hs_mem ξ),
        ← (h.torsionAction_surjective c).iSup_comp, ciSup_le' (hs_le ξ)]

/-- Let `h` be a hermitian action of `R` on `V/L`: `B` is positive definite hermitian with Riemann
form integral on the full lattice `L`, each `F a` preserves `L` with `F (star a)` adjoint to `F a`,
and `star β = 1 - β`. Here `A.HasShiftBound v y C` means that for the size function φ of every
twisted theta function of degree `A`, (sup φ)² ≤ `C` · sup_x φ(x) φ(x + `y`), with x over the
torsion points. Suppose that arbitrarily close to `0` there are continuous linear maps `e` with
`F c (e x) = x` for some `c ≠ 0` in `R`, such that `A.HasShiftBound v y 1` holds for every form `A`
and every torsion point `y` with `F c y ∈ L`; then for every torsion point `w`,
`B.HasShiftBound v w C` holds for all sufficiently large `C`. -/
lemma eventually_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    ∀ᶠ C : ℝ≥0 in atTop, B.HasShiftBound v w C := by
  -- The evaluation forms `ev y` on the finite-dimensional space `Θ` of theta functions of type
  -- `(2 B, multiplier²)`, taken at the points `y` such that `2 y - w` has the constant `1` in
  -- degree `2 B`, have no common zero that is not a zero of `ev 0`. So `ev 0` is a finite
  -- combination of them, and the sizes of the coefficients give the constant.
  let Θ : Submodule ℂ (V → ℂ) := (2 • B).thetaSpace (h.multiplier ^ 2)
  have h_findim : FiniteDimensional ℂ Θ :=
    (h.isAppellHumbert.nsmul 2).finite_thetaSpace
      (hp := h.isAmpleType.isPosRiemann.nsmul two_ne_zero)
  let ev (x : V) : Θ →ₗ[ℂ] ℂ := proj 0 ∘ₗ ((2 • B).thetaShift x).domRestrict Θ
  let Y : Type := {y : torsionPoints L // (B + B).HasShiftBound v (y + y - w) 1}
  have h_ker : ⨅ y : Y, LinearMap.ker (ev y) ≤ LinearMap.ker (ev 0) := by
    intro f hf
    have hf_zero (y : Y) : (f : V → ℂ) y = 0 := by
      simpa [ev, thetaShift_apply] using (Submodule.mem_iInf _).mp hf y
    have hf_diff : Differentiable ℂ (f : V → ℂ) := f.property.1
    -- The midpoints of `w` and the points of the lattices `c⁻¹ L` lie in `Y`, and these lattices
    -- have arbitrarily small mesh.
    have hf_mid : (f : V → ℂ) ∘ midpoint ℝ (w : V) = 0 := by
      refine eq_zero_of_small_mesh (L := L) (hf_diff.continuous.comp (by fun_prop [midpoint]))
        (h_frequently.mono fun e ⟨c, hc_ne, h_inv, h_one⟩ ↦ ⟨F c, h_inv, fun z hz ↦ ?_⟩)
      have hc_inst : NeZero c := ⟨hc_ne⟩
      have h_sum : (w : V) + z ∈ torsionPoints L := add_mem w.property (h.mem_torsionPoints ⟨z, hz⟩)
      have mid_tors : midpoint ℝ (w : V) z ∈ torsionPoints L := by
        refine h_sum.imp' (fun n ↦ n * 2) fun n hn ↦ ?_
        simpa [two_smul, mul_smul] using hn
      let m : torsionPoints L := ⟨midpoint ℝ (w : V) z, mid_tors⟩
      exact hf_zero ⟨m, h_one _ _ (by simpa [m] using hz)⟩
    simpa [ev] using congrFun hf_mid (-w)
  obtain ⟨g, hg⟩ : ∃ g : Y →₀ ℂ, (g.sum fun y a ↦ a • ev y) = ev 0 :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_of_iInf_ker_le_ker h_ker)
  filter_upwards [mem_atTop (g.support.sup (v ∘ g))] with C hC φ hφ x
  obtain @⟨χ, f, h_ample, hf⟩ := hφ
  have hφ : B.sizeAt v f ∈ B.sizes v := .of_mem_thetaSpace h_ample hf
  obtain ⟨hf_diff, hf_per⟩ : Differentiable ℂ f ∧
      ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * Complex.exp (B l z + B l l / 2) * f z := hf
  -- `y ↦ f (x - y) f (x + y)` lies in `Θ` whatever the multiplier of `f`, and once normalised its
  -- size at `y` is `φ (x - y) φ (x + y)`, where `φ` is the size of `f`.
  have hP_mem : (fun y : V ↦ (-B x x).exp * f (x - y) * f (x + y)) ∈ Θ := by
    refine ⟨by fun_prop, fun l hl z ↦ ?_⟩
    have hf_back :
        f (x - z) = χ l * Complex.exp (B l (x - z - l) + B l l / 2) * f (x - z - l) := by
      rw [← hf_per l hl (x - z - l), sub_add_cancel]
    simp [← add_assoc, ← sub_sub, hf_back, hf_per, hl, exp_add, exp_sub, two_mul, field,
      h.multiplier_sq l hl]
  let P : Θ := ⟨fun y ↦ (-B x x).exp * f (x - y) * f (x + y), hP_mem⟩
  have hP (y : torsionPoints L) : v (ev y P) = B.sizeAt v f (x - y) * B.sizeAt v f (x + y) := by
    simp [LatticeForm.sizeAt, ev, P, ← map_mul, mul_mul_mul_comm _ (f _), ← exp_add, ← mul_assoc,
      thetaShift_apply]
    ring_nf
  calc B.sizeAt v f x ^ 2 = v (ev 0 P) := by simpa [sq] using (hP 0).symm
    _ = v (∑ y ∈ g.support, g y * ev y P) := by simp [← hg, Finsupp.sum]
    _ ≤ C * ⨆ z, B.sizeAt v f z * B.sizeAt v f (z + w) := by
      refine v.map_sum_le fun y hy ↦ ?_
      rw [map_mul, hP]
      exact mul_le_mul' ((le_sup hy).trans hC)
        (mul_le_iSup_of_hasShiftBound hφ hφ (by simpa using y.property))

/-- The contraction. Suppose that arbitrarily close to `0` there are linear maps `e` with (a) `e`
right inverse to the action `F c` of some `c ≠ 0` in `R`, and (b) every torsion point `y` with
`c y ∈ L` has the constant `1` in every degree (`A.HasShiftBound v y 1` for every form `A`: for the
size function `φ` of each twisted theta function of degree `A`, `(sup φ)² ≤ sup_x φ(x) φ(x + y)`
over torsion points `x`). Then `HasMultiplicativeNorm v L` holds: for any two forms and twisted
theta functions `f`, `g` of those degrees, the sup norm (with respect to `v`) of `f g` is the
product of the sup norms of `f` and `g`. -/
lemma hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
      ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) :
    HasMultiplicativeNorm v L := by
  -- Fix `c` so large that `c^* B - 2 B` is positive. It is enough to show that no torsion point
  -- distorts sizes: `A.HasShiftBound v w 1` for all `A` and `w`.
  have h_tendsto : Tendsto (fun e : V →L[ℂ] V ↦ pullForm e (B + B)) (nhds 0) (nhds 0) := by
    refine Continuous.tendsto' ?_ 0 0 (by aesop)
    simp [continuous_clm_apply]
    fun_prop
  obtain ⟨e, ⟨c, hc_ne, hce, h_ker⟩, h_pos⟩ : ∃ e : V →L[ℂ] V,
      (∃ c : R, c ≠ 0 ∧ (∀ x : V, F c (e x) = x) ∧
        ∀ (A : LatticeForm L) (y : torsionPoints L), F c y ∈ L → A.HasShiftBound v y 1) ∧
      IsPosRiemann (B + -pullForm e (B + B)) :=
    (h_frequently.and_eventually
      (h_tendsto.eventually h.isAmpleType.isPosRiemann.eventually_add_neg)).exists
  have hc_inst : NeZero c := ⟨hc_ne⟩
  let C : ℝ≥0 := (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2
  have h_const (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w C := by
    obtain ⟨n, hn, hw⟩ : ∃ n : ℕ, n ≠ 0 ∧ n • (w : V) ∈ L := w.property
    -- It is enough to treat a degree `a • B` that exceeds `A`.
    obtain ⟨a, ha, h_exceeds⟩ := (h.isAmpleType.eventually_isPosRiemann_smul_sub A).exists
    have h_mul : IsHermitianAction L (a • B) F β := h.nsmul ha
    suffices h_aB : (a • B).HasShiftBound v w C from
      .of_isPosRiemann_sub h_mul.isAmpleType h_exceeds fun f hf ↦
        h_aB _ (.of_mem_thetaSpace h_mul.isAmpleType hf)
    -- Apply `LatticeForm.HasShiftBound.of_doubling` to the group `W` of `y` with `n • y ∈ L`: if
    -- some constant works on `W` and a constant `D` gives `D * C` in twice the degree, then `C`
    -- works on `W`.
    let W : Submodule ℤ (torsionPoints L) := L.comap (n • (torsionPoints L).subtype)
    refine LatticeForm.HasShiftBound.of_doubling (const W (a • B)) Subtype.val ?_ (fun D hD y ↦ ?_)
      ⟨w, hw⟩
    · -- Some constant works on `W`: each point has one by `eventually_hasShiftBound`, and `W` is
      -- finite modulo `L`.
      let consts (y : torsionPoints L) : Set ℝ≥0 := {D | (a • B).HasShiftBound v y D}
      have h_factors : (fun y : torsionPoints L ↦ consts y).FactorsThrough
          fun x : torsionPoints L ↦ L.mkQ x := by
        intro y y' h_eq
        have shift_eq (φ : torsionPoints L → ℝ≥0) (hφ : φ ∈ (a • B).sizes v)
            (z : torsionPoints L) : φ (z + y) = φ (z + y') :=
          factorsThrough_mkQ_of_mem_sizes hφ (by simpa using h_eq)
        exact Set.ext fun _ ↦ forall₂_congr fun φ hφ ↦ by simp only [shift_eq φ hφ]
      have h_fin : (Set.range fun y : W ↦ consts y).Finite :=
        finite_range_nsmul_torsion hn h_factors
      have h_mem : ⋂ y : W, consts y ∈ atTop :=
        (sInter_mem h_fin).mpr
          (Set.forall_mem_range.mpr fun y ↦ h_mul.eventually_hasShiftBound h_frequently)
      exact Set.nonempty_iInter.mp (nonempty_of_mem h_mem)
    · -- `c` keeps `W`, so a constant on `W` descends along `c` to twice the degree.
      have h_pos' : IsPosRiemann ((a • B).pullForm (F c) + -(a • B + a • B)) := by
        refine ⟨fun z ↦ ?_⟩
        simpa [riemannForm, action_injective c (hce _), map_eq_zero_iff, action_injective] using
          (h_pos.nsmul ha).riemannForm_pos (F c z)
      exact h_mul.hasShiftBound_of_torsionAction h_ker h_pos'
        (hD ⟨h.torsionAction c y, by simpa [W] using h.map_mem c _ y.property⟩)
  -- A constant valid in all degrees improves to `1`, by `LatticeForm.HasShiftBound.of_doubling` for
  -- the family of all degrees.
  have h_one (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w 1 := by
    exact .of_doubling (fun A ↦ A) (fun _ ↦ w) ⟨C, h_const w⟩
      (fun D hD A ↦ by simpa using hD (A + A)) A
  -- One inequality is general; the other is `mul_le_iSup_of_hasShiftBound` with `w = 0`.
  intro A A' φ ψ hφ hψ
  refine (ciSup_mul_le_ciSup_mul_ciSup (bddAbove_of_mem_sizes hφ)
    (bddAbove_of_mem_sizes hψ)).antisymm (iSup_mul_iSup_le fun x y ↦ ?_)
  simpa using mul_le_iSup_of_hasShiftBound hφ hψ (h_one (y - x - 0) (A + A'))

open NumberFields.ThetaTori ThetaFunction.ThetaTori in
/-- The multiplicative norm from expanding multiplications. Let `R`, a domain of characteristic zero
and finite over ℤ, act on `V / L` with the hermitian data `h`. Let `p` be a prime with `v p < 1`,
and let `n`, prime to `p`, map the dual lattice of `B` into `L`. Suppose every neighbourhood of `0`
holds a right inverse of `F c` for some `c ∈ R` that is not a unit, is prime to `star c`, divides a
power of `p` and has `v (det (F (star c))) = 1`. Then `V / L` has good reduction at `v` in analytic
form. For any degrees and any sizes φ, ψ of twisted theta functions f, g of those degrees, the sup
norm (on torsion points) of φψ, the size of fg, is the product of the sup norms. -/
lemma _root_.Existence.ThetaTori.hasMultiplicativeNorm_of_expanding [CharZero R] {n p : ℕ} (hn : ¬p ∣ n)
    (h_dual : ∀ a ∈ B.dualLattice, n • a ∈ L) (hp : p.Prime) (hv : v p < 1)
    (h_expand : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ (c : R) (k : ℕ),
      (∀ x : V, F c (e x) = x) ∧
      ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
      v (F (star c)).det = 1) :
    HasMultiplicativeNorm v L := by
  -- By `IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound` it is enough to show
  -- `HasShiftBound` with constant `1`, in any degree `A`, for the points `y` killed by `c`. Take
  -- `i ≡ n mod p` with `i • B - A` positive and apply `hasShiftBound_one_of_ker` to `i • B` and a
  -- power of `c`.
  refine h.hasMultiplicativeNorm_of_frequently_hasShiftBound
    (h_expand.mono fun e ⟨c, k, h_inv, h_nonunit, h_cop, h_dvd, h_det⟩ ↦ ?_)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [IsCoprime, hc0] at h_cop
  have hc_inst : NeZero c := ⟨hc_ne⟩
  refine ⟨c, hc_ne, h_inv, fun A y hy ↦ ?_⟩
  obtain ⟨i, hi, hi0, h_pos⟩ : ∃ i : ℕ, i ≡ n [MOD p] ∧ i ≠ 0 ∧ IsPosRiemann (i • B + -A) :=
    ((Nat.frequently_modEq hp.ne_zero n).and_eventually
      (h.isAmpleType.eventually_isPosRiemann_smul_sub A)).exists
  -- `n i` is prime to `p`, hence to `c`; so `c` is a unit of the finite ring `R / n i`, and
  -- `c ^ (j + 1) ≡ 1 mod n i` for some `j`.
  have hpi : ¬p ∣ n * i := hp.not_dvd_mul hn (mt (hi.dvd_iff dvd_rfl).mp hn)
  have h_cop_pow_p : IsCoprime ((p : R) ^ k) ((n * i : ℕ) : R) :=
    (hp.coprime_iff_not_dvd.mpr hpi).cast.pow_left
  have h_cop_ni : IsCoprime c (n * i) := by
    exact_mod_cast h_cop_pow_p.mono h_dvd dvd_rfl
  have h_finite : Finite (R ⧸ span {(n * i : R)}) := finiteQuotientOfFreeOfNeBot _ (by aesop)
  have h_unit : IsUnit (Ideal.Quotient.mk (span {(n * i : R)}) c) :=
    (h_cop_ni.map _).isUnit_of_dvd (by simp)
  obtain ⟨m, hm_pos, h_pow⟩ := h_unit.isOfFinOrder.exists_pow_eq_one
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm_pos
  obtain ⟨t, ht⟩ : (n * i : R) ∣ c ^ (j + 1) - 1 := mk_span_eq_iff_dvd_sub.mp h_pow
  have h_cop_pow : IsCoprime (c ^ (j + 1)) (star (c ^ (j + 1))) := by simpa using h_cop.pow
  -- A non-unit prime to its conjugate differs from it.
  have h_ne_star : c ^ (j + 1) ≠ star (c ^ (j + 1)) := by
    intro h_eq
    exact h_nonunit (by simpa using h_cop_pow.isUnit_of_dvd h_eq.dvd)
  -- `c ^ (j + 1) - 1` and its conjugate are multiples of `n i`, which maps the dual lattice of
  -- `i • B` into `L`.
  have h_tor (a : V) (ha : a ∈ (i • B).dualLattice) : n • i • a ∈ L :=
    h_dual _ (mem_dualLattice_nsmul.mp ha)
  have h_dual_pow : ∀ a ∈ (i • B).dualLattice, F (c ^ (j + 1)) a - a ∈ L := fun a ha ↦ by
    simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (h_tor a ha)
  have h_dual_pow_star : ∀ a ∈ (i • B).dualLattice, F (star (c ^ (j + 1))) a - a ∈ L :=
    fun a ha ↦ by simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (h_tor a ha)
  -- `p ^ k` is a multiple of `c`
  have hy_p : p ^ k • (y : V) ∈ L := by
    obtain ⟨r, hr⟩ := h_dvd
    have h_mem : F ((p ^ k : ℕ) : R) y ∈ L := by grind [action_comm, map_mem]
    simpa only [map_natCast, ContinuousLinearMap.natCast_apply] using h_mem
  have h_det_pow : v (LinearMap.det (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V)) = 1 := by simp [h_det]
  exact (h.nsmul hi0).hasShiftBound_one_of_ker rfl h_dual_pow h_dual_pow_star h_ne_star hp hv
    h_det_pow h_pos (by grind [map_mem]) h_cop_pow hy_p

end Existence.ThetaTori.IsHermitianAction
