module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.SemilocalProducts
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.UnipotentRadical
public import AutomorphicTheory.Weil.Construction.AdelicRepresentation
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.CuspFrames
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RadicalCovering
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Bounds for cuspidal functions by oscillation

The vanishing of a constant term bounds the value of a cuspidal function by its oscillation over
small translates. A short first minimum supplies the cusp frame used for the bound.

## Relation to the literature

Source: variant of known. A. Borel, *Automorphic forms on reductive groups* (2007), §§7.6–7.9.
Here cuspidality gives an oscillation bound with an explicit depth.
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


namespace AutomorphicForm
open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G
open AutomorphicForm.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

open UnitaryGroups.Space in
/-- Let `A ≠ 0` be the rational isotropic subspace spanned by the columns of `X`, let `J` be a
compact open subgroup of `Gf E n` inside the standard level, called a level, and let
`N_A g ⊆ (Γ ∩ N_A) g Z_δ J` (`UnitaryGroups.Space.RadicalCovered`), with `Z_δ` the real ball of radius `δ`
about `1`. A bounded continuous function `F` that is fixed by a cusp kernel `e` and by `J`, and left
invariant under the rational points of the radical `N_A`, is bounded at `g y`, for `y` real, by its
oscillation `D` on `g Z_δ y`. -/
theorem _root_.UnitaryGroups.Space.norm_le_of_oscillation [Nonempty n] (he : IsCuspKernel B e) {X : Matrix n n E}
    (hX_ne : X ≠ 0) (hX : Xᴴ * (V.J * X) = 0) {J : Subgroup (Gf E n)} [hJ : IsLevel J] {δ : ℝ}
    {g : G E s} (h_cover : (V.move g).RadicalCovered X δ J) (h_cont : Continuous F) {T : ℝ}
    (hT : ∀ x : G E s, ‖F x‖ ≤ T) (h_fix : realConv e F = F) (h_level : HasLevel F J)
    (h_inv : ∀ ν : U V.J, (ν, 1) ∈ dilationGroup (m := n) X →
      ∀ x : G E s, F (V.ratEmbed ν * x) = F x) (y : GInf E s) {D : ℝ}
    (hD : ∀ z : GInf E s, dist z 1 ≤ δ → ‖F (g * (z * y, 1)) - F (g * (y, 1))‖ ≤ D) :
    ‖F (g * (y, 1))‖ ≤ D := by
  have hK : IsCompact (Metric.closedBall (1 : GInf E s) δ ×ˢ (J : Set (Gf E n))) :=
    (isCompact_closedBall 1 δ).prod hJ.isCompact
  refine (V.move g).norm_le_of_dist_le he (Space.adelicCoords_gram_eq_zero (W := V.move g) hX)
    (Space.adelicCoords_evalInf_ne_zero hX_ne) hK h_cover h_cont hT h_fix ?_ y ?_
  · rintro _ ⟨⟨ν, rfl⟩, hν⟩ x
    have h_move : g * ((V.move g).ratEmbed ν * x) = V.ratEmbed ν * (g * x) := by
      rw [V.ratEmbed_move g ν, mul_assoc, mul_assoc, mul_inv_cancel_left]
    change F (g * ((V.move g).ratEmbed ν * x)) = F (g * x)
    rw [h_move]
    exact h_inv ν (Space.mem_dilationGroup_of_ratEmbed_mem_radical (W := V.move g) hν) _
  · rintro ⟨z, k⟩ ⟨hz, hk⟩
    have h_split : g * ((z, k) * (y, 1)) = g * (z * y, 1) * (1, k) := by simp [mul_assoc]
    rw [h_split, h_level k hk, dist_eq_norm]
    exact hD z hz

open UnitaryGroups.Space in
/-- A continuous function `F` on `Γ \ G`, with `Γ = V.Γ` the group of rational points, is cuspidal
if its constant terms vanish: the integral of `F (u g)` over `u ∈ (Γ ∩ N_A) \ N_A` is zero for every
point `g` and every rational isotropic subspace `A ≠ 0`, with unipotent radical `N_A`. -/
structure _root_.UnitaryGroups.Space.IsCuspidal (V : Space E n s) (F : G E s → ℂ) : Prop where
  /-- `F` is continuous. -/
  continuous : Continuous F
  /-- `F` is left invariant under the rational points. -/
  rat_mul : V.Γ.FixesLeft F
  /-- The integral is written in the frame at `g`, over `v = g⁻¹ u g`, and `A` is spanned by the
  columns of `X`. It is taken against the quotient measure, which is finite because the quotient is
  compact (`UnitaryGroups.Space.isCocompact_radical`). -/
  integral_eq_zero (g : G E s) (X : Matrix n n E) (hX_ne : X ≠ 0) (hX : Xᴴ * (V.J * X) = 0) :
    ∫ v : (V.move g).radical X, F (g * v)
      ∂((V.move g).Γ.subgroupOf ((V.move g).radical X)).quotMeasure .haar = 0

open UnitaryGroups.Space in
/-- A function that is left invariant under the rational points of `V`, read in the frame at `g`, is
left invariant under the rational points of `V.move g`. -/
private lemma _root_.UnitaryGroups.Space.fixesLeft_move (hF : V.Γ.FixesLeft F) (g : G E s) :
    (V.move g).Γ.FixesLeft fun x : G E s ↦ F (g * x) := by
  rintro _ ⟨ν, rfl⟩ x
  simpa only [V.ratEmbed_move g ν, mul_assoc, mul_inv_cancel_left] using hF _ ⟨ν, rfl⟩ (g * x)

open UnitaryGroups.Space UnitaryGroups.Space.IsForm in
/-- Let `e` be a cusp kernel of order `B` on `G_∞`: a minimal idempotent with ‖x‖^(B+1) e(x)
integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous compactly supported α. Let `F` be
a form of type `e` for `V`, that is, a bounded automorphic function fixed by right convolution with
`e`. Then `F` is cuspidal: its constant terms along the unipotent radicals of nonzero rational
isotropic subspaces vanish. -/
private theorem _root_.UnitaryGroups.Space.IsForm.isCuspidal (hF : V.IsForm e F) (he : IsCuspKernel B e) : V.IsCuspidal F := by
  refine ⟨hF.continuous, hF.rat_mul, fun g X hX_ne hX ↦ ?_⟩
  have : Nonempty n := (Function.ne_iff.1 hX_ne).nonempty
  let T := formSupNorm F
  have hT : ∀ g, ‖F g‖ ≤ T := hF.norm_le_formSupNorm
  have h_inv : ((V.move g).Γ ⊓ (V.move g).radical X).FixesLeft fun x : G E s ↦ F (g * x) :=
    fun γ hγ ↦ Space.fixesLeft_move hF.rat_mul g γ hγ.1
  have h_fin : IsFiniteMeasure
      (((V.move g).Γ.subgroupOf ((V.move g).radical X)).quotMeasure .haar) :=
    isFiniteMeasure_quotMeasure_of_cocompact .haar ((V.move g).isCocompact_radical hX)
  -- The constant term is the mean along the radical at the real point `1`.
  simpa only [Prod.mk_one_one, mul_one] using (V.move g).integral_unipotentRadical_eq_zero he
    (Space.adelicCoords_gram_eq_zero (W := V.move g) hX) (Space.adelicCoords_evalInf_ne_zero hX_ne)
    h_fin hF.continuous hT (hF.realConv_eq he.integrable) h_inv 1

open UnitaryGroups.Space UnitaryGroups.Space.IsCuspidal in
/-- High in a cusp, a cuspidal function is bounded by its oscillation. Let `F` be a cuspidal
function of level `UnitaryGroups.principalLevel n M` with `M ≠ 0`. Let `N ≠ 0` be a natural number in the
different of `E`, and let `0 < δ ≤ 1`. Suppose the first minimum of the lattice at `g` is less than
`(δ / (M κ²))ⁿ`, where `κ = AutomorphicForm.cuspConst E n N`. If `‖F (g x) - F g‖ ≤ C` for every real `x` with
`dist x 1 ≤ δ`, then `‖F g‖ ≤ C`. -/
theorem _root_.UnitaryGroups.Space.IsCuspidal.norm_le_of_firstMinimum_lt (hF : V.IsCuspidal F) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C := by
  -- `F g` is the mean of `F g - F (u g)` over the compact quotient of the radical of the cusp.
  obtain ⟨A, h_cover⟩ := (V.move g).exists_cuspFrame hN_diff hM hδ_pos hδ_le h_short
  have hJ : IsLevel (principalLevel n (M : 𝓞 E)) :=
    ⟨principalLevel_le_stdLevel, isOpen_principalLevel (Nat.cast_ne_zero.2 hM)⟩
  refine (V.move g).norm_le_of_integral_eq_zero ((isCompact_closedBall 1 δ).prod hJ.isCompact)
    h_cover (f := fun x ↦ F (g * x)) (hF.continuous.comp (continuous_const_mul g))
    (fun γ hγ ↦ fixesLeft_move hF.rat_mul g γ hγ.1)
    (hF.integral_eq_zero g A.isotropicCols A.ne_zero A.isotropic) ?_
  rintro ⟨z, k⟩ ⟨hz, hk⟩
  have h_split : g * (z, k) = g * (z, 1) * (1, k) := by simp [mul_assoc]
  rw [h_split, h_level k hk, dist_eq_norm]
  exact hC z hz

open UnitaryGroups.Space UnitaryGroups.Space.IsForm in
/-- High in a cusp, a form is bounded by its oscillation. Let `F` be a form of type `e`, with `e` a
cusp kernel, and of principal level `M ≠ 0`. Let `N ≠ 0` lie in the different of `E`, and let
`0 < δ ≤ 1`. If the first minimum of the lattice at `g` is less than `(δ / (M κ²))ⁿ`, where
`κ = AutomorphicForm.cuspConst E n N`, then `‖F g‖` is at most the oscillation `C` of `F` at `g` under real
right translations of size `δ`. -/
theorem _root_.UnitaryGroups.Space.IsForm.norm_le_of_firstMinimum_lt (hF : V.IsForm e F) (he : IsCuspKernel B e) {N : ℕ}
    [NeZero N] (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C :=
  (hF.isCuspidal he).norm_le_of_firstMinimum_lt hN_diff hM h_level hδ_pos hδ_le h_short hC

end AutomorphicForm
