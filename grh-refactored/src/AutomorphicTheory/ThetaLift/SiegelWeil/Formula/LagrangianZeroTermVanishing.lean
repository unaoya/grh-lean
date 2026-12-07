module

public import AutomorphicTheory.Weil.DualPairIntegrals.MixedModel
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import AutomorphicTheory.ThetaLift.SiegelWeil.Formula.LagrangianZeroTerms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Vanishing under bounds by Lagrangian zero terms

The Hecke maximum principle gives vanishing of continuous invariant functionals dominated by
the zero terms of the translated vacuum in Weil's range.
In `ThetaLift.SiegelWeil.eq_zero_of_le_tsum_zeroTerm`, the rank of `S` is even, positive, and
less than that of `T`. The zero terms are summable, and the domination may include an additive
constant.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.Splitting
end UnitaryGroups.Space.Splitting
namespace ThetaLift.SiegelWeil.CompleteSplitting
end ThetaLift.SiegelWeil.CompleteSplitting
namespace ThetaLift.SiegelWeil.Lagrangian
end ThetaLift.SiegelWeil.Lagrangian

@[expose] public section

open Weil


open Exchange

noncomputable section

/-!
## Vanishing of functionals dominated by vacuum zero terms

At a split place `w` and for `φ` fixed by the projection on the vacua at `w`, the Hecke transfer
`ThetaLift.SiegelWeil.hecke_transfer_of_equivariant` writes `g ↦ λ * ℓ (splitWeil S T (g, 1) φ)`, for a
scalar `λ`, in norm as a weighted sum of translates. The total weight is less than `‖λ‖`, the sum of
the norms of the zero terms of the vacuum is a supersolution, and the maximum principle
`ThetaLift.SiegelWeil.maximum_principle` applies.
-/

section CuspidalVanishing

open Finset Matrix Real Fintype ComplexOrder WeilData Space Splitting AutChar HeckeChar
  SiegelWeil.Lagrangian G Complex

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- For a real `x > 1` and positive `p`, `k`, write `q = x * x`. The product of
`∏ j < k, (1 + q ^ j * x ^ (2 * p))` and `∏ j < 2 * p, (1 + q ^ j * x ^ k)` is less than
`∏ j < 2 * p + k, (1 + q ^ j)`. The first product consists of the middle `k` factors of the last. -/
private lemma ThetaLift.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow {x : ℝ} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by
  -- The outer factors are compared in pairs, whose exponents have the same sums; the difference of
  -- the two sides of `pair` is `x ^ (2j) (x ^ k - 1) (x ^ (2p + k) - 1)`.
  have pair (j : ℕ) : (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) <
      (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) := by
    linear_combination x ^ (2 * j) *
      mul_add_mul_lt_mul_add_mul (one_lt_pow₀ hx hk.ne') (one_lt_pow₀ hx (by omega : 2 * p + k ≠ 0))
  have middle (j : ℕ) : (x * x) ^ j * x ^ (2 * p) = (x * x) ^ (p + j) := by ring
  -- Group the outer factors in pairs and set the middle `k` factors aside.
  calc _ = (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) := by
        simp only [middle]
        rw [two_mul, prod_range_add, prod_mul_distrib]
    _ < (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) :=
        mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty₀ (fun j _ ↦ by positivity)
          (fun j _ ↦ pair j) (nonempty_range_iff.2 hp.ne')) (by positivity)
    _ = _ := by rw [show 2 * p + k = p + k + p by ring, prod_range_add, prod_range_add,
          prod_mul_distrib, mul_left_comm, mul_assoc]

section SplitPlace

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {w : FinPlace E}

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- The weight of the subspace `U` of `𝔽_w ^ n` in the Hecke operator at `w` that the Hecke transfer
at `-1` gives on the side of `S`, for `S` of rank `2 * p` and `T` of rank `N = 2 * p + k`. Here
`𝔽_w = ResField w` is the residue field, `w.q` is the norm of `w` and `υ.atUniformizer w` the value
of the splitting character at a uniformiser. For `x ≥ 0`, `qPochhammer q k (-x)` has norm
`∏ j < k, (1 + q ^ j * x)`, and `heckePolyCoeff y U = (-y) ^ dim U * q ^ (dim U choose 2)`. -/
def ThetaLift.SiegelWeil.transferWeight (p k N : ℕ) (U : Submodule (ResField w) (n → ResField w)) : ℂ :=
  qPochhammer w.q k (-√w.q ^ (2 * p)) *
    heckePolyCoeff (-(w.q ^ k * √w.q ^ (2 * p) / ((υ.atUniformizer w ^ N)⁻¹ * √w.q ^ N))) U

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- The point of the unitary group `G E s`, supported above the split place `w` (the inverse of the
representative `basicCosetRep U` of `U`, put at `w` by `ofSplitPlace`), by which the summand of the
subspace `U` of `𝔽_w ^ n` in the Hecke operator at `w` translates. -/
def ThetaLift.SiegelWeil.transferPoint (s : n → ℤˣ) (hw : w.IsSplit)
    (U : Submodule (ResField w) (n → ResField w)) : G E s :=
  (1, ofSplitPlace hw (basicCosetRep U)⁻¹)

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- The Hecke transfer at `-1`. Let `S` have rank `2 * p` and `T` rank `2 * p + k`, let `f` be
fixed by the projection on the vacua at the split place `w` of norm `q = w.q`, and let `Λ` be a
functional invariant under the group of `T`. Then, in norm, `Λ (splitWeil S T (g, 1) f)` times
`qPochhammer q (card m) (-1) = ∏ l < card m, (1 + q ^ l)` is the sum, over the subspaces `U` of
`𝔽_w ^ n`, of the values of `Λ` at the translates by the points `transferPoint s hw U`, with the
weights `transferWeight p k (card m) U`. -/
private lemma ThetaLift.SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum {p k : ℕ}
    (hn : Fintype.card n = 2 * p) (hk : Fintype.card m = 2 * p + k) (hw : w.IsSplit)
    {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn {w} f = f) {Λ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hΛ : ∀ (h : G E t) (f : 𝒮 (S.hom T)), Λ (splitWeil S T (1, h) f) = Λ f) (g : G E s) :
    ‖qPochhammer w.q (Fintype.card m) (-1)‖ * ‖Λ (splitWeil S T (g, 1) f)‖ =
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        Λ (splitWeil S T (g * transferPoint s hw U, 1) f)‖ := by
  -- Apply the transfer to the matrix coefficients `g ↦ Λ (ω(g, 1) f)`. The group of `S` acts on
  -- them by right translation, and that of `T` trivially.
  let coeff : 𝒮 (S.hom T) →ₗ[ℂ] G E s → ℂ := .pi fun g ↦ (Λ ∘L splitWeil S T (g, 1)).toLinearMap
  have equivariant (x : Gf E n) (h : Gf E m) :
      coeff (pairWeil S T (upsilonU1 ^ p) 1 ((1, x), 1, h) f) = finRightRep E s x (coeff f) := by
    funext g
    simpa [coeff, splitWeil, hn, rep_apply_apply] using hΛ (1, h) (splitWeil S T (g * (1, x), 1) f)
  obtain ⟨h_sph, -, h_hecke⟩ :=
    hecke_transfer_of_equivariant (hk.trans (by rw [hn]))
      ((hasWeight_upsilonU1_pow p).charUnramifiedAt rfl rfl)
      (HasWeight.one.charUnramifiedAt rfl rfl) hw hf coeff (finRightRep E s) 1 equivariant
  have h_source : (upsilonU1 ^ p).frobValue n w = (√w.q : ℂ) ^ (2 * p) := by
    simp [frobValue, AutChar.spaceChar, ← pow_mul, finPart, hn, -map_inv]
  have h_target : frobValue (1 : AutChar E) m w =
      (υ.atUniformizer w ^ Fintype.card m : ℂ)⁻¹ * (√w.q : ℂ) ^ Fintype.card m := by
    simp [frobValue, AutChar.spaceChar, finPart, -map_inv]
  -- On the left the Hecke polynomial is a scalar, on the right it is a sum over `U`.
  have h_norm := congrArg (‖· g‖) (h_hecke (-1))
  rw [(heckePolyOp_eq_sum hw h_sph _).2, h_source, h_target] at h_norm
  -- The remaining `simpa` evaluates the trivial action of the group of `T` and `coeff` at `g`.
  simpa [coeff, transferWeight, transferPoint, (hasHeckePolynomial_qPochhammer ..).2, mul_sum,
    ← mul_assoc] using h_norm

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- For `x ≥ 0`, the norm of `qPochhammer q k (-x)` is `∏ j < k, (1 + q ^ j * x)`. -/
private lemma ThetaLift.SiegelWeil.norm_qPochhammer_neg (q k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖qPochhammer q k (-x)‖ = ∏ j ∈ range k, (1 + (q : ℝ) ^ j * x) := by
  rw [← Real.norm_of_nonneg (prod_nonneg fun j _ ↦ by positivity), ← norm_real]
  simp

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
omit [Fintype n] [DecidableEq n] in
/-- The norm of the weight of `U` for `N = 2 * p + k`: with `x = √q`, `q = w.q` the norm of `w`, it
is `∏ j < k, (1 + q ^ j * x ^ (2 * p))` times `(x ^ k) ^ dim U * q ^ (dim U choose 2)`. -/
private lemma ThetaLift.SiegelWeil.norm_transferWeight (p k : ℕ) (U : Submodule (ResField w) (n → ResField w)) :
    ‖transferWeight p k (2 * p + k) U‖ =
      (∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p))) *
        ((√w.q ^ k) ^ Module.finrank (ResField w) U *
          (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2) := by
  have h_hecke : ‖qPochhammer w.q k (-√w.q ^ (2 * p))‖ =
      ∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p)) := by
    simpa using norm_qPochhammer_neg w.q k (x := √w.q ^ (2 * p)) (by positivity)
  have hq_pos : 0 < √(w.q : ℝ) := zero_lt_one.trans (by simp [lt_sqrt])
  have h_ratio : (w.q : ℝ) ^ k * √w.q ^ (2 * p) / √w.q ^ (2 * p + k) = √w.q ^ k := by
    nth_rw 1 [← Real.mul_self_sqrt w.q.cast_nonneg]
    field_simp
    ring
  rw [transferWeight, norm_mul, h_hecke, ← h_ratio]
  have h_norm : ‖υ.atUniformizer w‖ = 1 := Circle.norm_coe _
  simp only [HeckeChar.atUniformizer_apply] at h_norm
  simp [heckePolyCoeff, card_ResField, abs_of_pos hq_pos, h_norm]

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
omit [DecidableEq n] in
/-- If `card n = 2 * p`, `p` and `k` are positive and `N = 2 * p + k`, the total weight
`∑ U, ‖transferWeight p k N U‖` is less than `‖qPochhammer w.q N (-1)‖ = ∏ l < N, (1 + q ^ l)`,
where `q = w.q` is the norm of the place `w`. -/
private lemma ThetaLift.SiegelWeil.sum_norm_transferWeight_lt {p k N : ℕ} (hn : Fintype.card n = 2 * p)
    (hN : N = 2 * p + k) (hp : 0 < p) (hk : 0 < k) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k N U‖ <
      ‖qPochhammer w.q N (-1)‖ := by
  -- The total weight is a product, by the `q`-binomial theorem, and so is the right side.
  -- With `x = √q` this is `prod_mul_prod_lt_prod_one_add_pow`.
  have binomial : ∑ U : Submodule (ResField w) (n → ResField w),
      (√w.q ^ k) ^ Module.finrank (ResField w) U *
        (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2 =
      ∏ j ∈ range (2 * p), (1 + (w.q : ℝ) ^ j * √w.q ^ k) := by
    simpa [← Complex.ofReal_inj, heckePolyCoeff, hn, card_ResField] using
      q_binomial_submodule n (ResField w) ⊤ (-√w.q ^ k)
  have h_right : ‖qPochhammer w.q (2 * p + k) (-1)‖ =
      ∏ j ∈ range (2 * p + k), (1 + (w.q : ℝ) ^ j) := by
    simpa using norm_qPochhammer_neg w.q (2 * p + k) zero_le_one
  have hq : 1 < √(w.q : ℝ) := by simp [lt_sqrt]
  simp only [hN, norm_transferWeight, ← mul_sum, binomial, h_right]
  simpa only [Real.mul_self_sqrt w.q.cast_nonneg] using prod_mul_prod_lt_prod_one_add_pow hq hp hk

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- Let `D` split `V` over a space `V₀` of rank zero, let `A` be a set of finite places disjoint
from its conjugate, `g` in the group of `V` and `f` in `𝒮 V`. As `Ψ` runs over the nonnegative
Schwartz–Bruhat functions above `A`, the zero terms of `V.ω g (V.schrodingerOp A Ψ f)` are
nonnegative real multiples of one vector `v`. Here `V.ω` is the Weil representation, and
`V.schrodingerOp A Ψ` is the combination of Heisenberg operators on `𝒮 V` whose counterpart in the
Schrödinger model is `Ψ`. -/
private lemma ThetaLift.SiegelWeil.exists_zeroTerm_omega_schrodingerOp_eq_smul {n₀ q : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] [Fintype q] [DecidableEq q] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ q) {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (g : G E s) (f : 𝒮 V) :
    ∃ v : 𝒮 V₀, ∀ (Ψ : (n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ], 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ D.zeroTerm (V.ω g (V.schrodingerOp A Ψ f)) = (r : ℂ) • v := by
  -- Write `g = g₀ h` with `g₀` adapted to `D`. The element `h` moves `Ψ` and replaces `f` by a
  -- vector `u` independent of `Ψ`; the zero term after `g₀` integrates the moved function.
  obtain ⟨frameEquiv, h_signs⟩ := D.exists_adaptedIndexEquiv
  let g₀ := D.adaptedPoint 1 frameEquiv h_signs
  have hg₀ : D.IsAdapted g₀ 1 := (D.adaptedPoint_spec 1 frameEquiv h_signs).1
  obtain ⟨h, rfl⟩ : ∃ h : G E s, g₀ * h = g := ⟨_, mul_inv_cancel_left g₀ g⟩
  let u : 𝒮 V := V.ω h (V.schrodingerOp A (fun x : n → 𝔸f E ↦ boxIndicator n A (h.2 *ᵥ x)) f)
  refine ⟨V₀.schrodingerOp A 1 (D.zeroTerm (V.ω g₀ (V.projOn A u))), fun Ψ _ hΨ ↦ ?_⟩
  let Φ (x : n → 𝔸f E) : ℂ := Ψ (↑h.2⁻¹ *ᵥ x)
  have h_zero : D.zeroTerm (V.ω g₀ (V.schrodingerOp A Φ u)) =
      V₀.schrodingerOp A (D.sliceDatum A g₀ 1 Φ 0) (D.zeroTerm (V.ω g₀ (V.projOn A u))) := by
    simpa [slice_zero] using
      hg₀.omega_schrodingerOp_of_isMixedLaw isMixedLaw_slice 0 u hA (IsSchwartzBruhat.comp_mulVec _)
  -- The function `sliceDatum` lives on a point, and its value is the integral of `Φ ≥ 0`.
  let I : ℂ := D.sliceDatum A g₀ 1 Φ 0 0
  have hI : 0 ≤ I := MeasureTheory.integral_nonneg fun b ↦ by simpa using hΨ _
  have h_slice : D.sliceDatum A g₀ 1 Φ 0 = (‖I‖ : ℂ) • (1 : (n₀ → 𝔸f E) → ℂ) := by
    funext y
    simp [Subsingleton.elim y 0, ← eq_coe_norm_of_nonneg hI, I]
  refine ⟨‖I‖, norm_nonneg I, ?_⟩
  rw [← rep_apply_apply, (V.omega_schrodingerOp hA h f).2, h_zero, h_slice, map_smul,
    _root_.smul_apply]

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- Let `w` be a split place (one that differs from its conjugate), `L` a Lagrangian of `S`, and `g`
in the group of `S`, which acts by the Weil representation `splitWeil S T (·, 1)`. For a subspace
`U` of `𝔽_w ^ n`, `transferPoint s hw U` is the element of the group of `S`, supported above `w`, by
which the summand of `U` in the Hecke operator at `w` translates. The zero terms along `L` of the
vacuum translated by `g * transferPoint s hw U`, multiplied by
`(υ.atUniformizer w ^ card m) ^ dim U`, are nonnegative real multiples of one complex number `v`.
Here the zero term is the mean of `θ (ϱ z f)` over maps `z : S → T` vanishing on `L`, adelic modulo
rational, and `υ.atUniformizer w` is the value of the splitting character at a uniformiser of
`w`. -/
private lemma ThetaLift.SiegelWeil.exists_zeroTerm_transferPoint_eq (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∃ (v : ℂ) (r : Submodule (ResField w) (n → ResField w) → ℝ),
      ∀ U : Submodule (ResField w) (n → ResField w), 0 ≤ r U ∧
        (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
          L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
        r U * v := by
  -- The vacuum is fixed by `schrodingerOp {w} boxIndicator`. The point of `U` moves that function
  -- and gives a character, whose unitary part cancels the power of `υ.atUniformizer w`; then
  -- `exists_zeroTerm_omega_schrodingerOp_eq_smul` applies.
  have h_disj : Set.IsConjDisjoint {w} := by simp [hw]
  obtain ⟨⟨d, P⟩, rfl : P.lagrangian = L⟩ := L.completeSplitting
  obtain ⟨v, hv⟩ : ∃ v : 𝒮 ((stdSpace E Empty).hom T),
      ∀ (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat {w} Ψ], 0 ≤ Ψ → ∃ r : ℝ, 0 ≤ r ∧
        (P.homSource T).zeroTerm ((S.hom T).ω (G.onHom (g, 1))
          ((S.hom T).schrodingerOp {w} Ψ (vacElem (S.hom T)))) = (r : ℂ) • v :=
    exists_zeroTerm_omega_schrodingerOp_eq_smul (P.homSource T) h_disj _ _
  suffices h_term : ∀ U : Submodule (ResField w) (n → ResField w), ∃ r : ℝ, 0 ≤ r ∧
      (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
        P.lagrangian.zeroTerm T
          (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) = r * θ _ v from
    ⟨θ _ v, Classical.skolem.1 h_term⟩
  intro U
  -- The image of the point of `U` in the group of `Hom(S, T)` is a finite element `κ` above `w`.
  let κ : Gf E (m × n) := (G.onHom (transferPoint s hw U, (1 : G E t))).2
  let δ : (𝔸 E)ˣ := detOn {w} κ.val
  have hκ : G.onHom (transferPoint s hw U, (1 : G E t)) = (1, κ) := onHom_fin _ 1
  have hκ_supp : κ ∈ Gf.supportedOn (m × n) {w} := by simp [κ, transferPoint]
  let Ψ (x : m × n → 𝔸f E) : ℂ := boxIndicator (m × n) {w} (↑κ⁻¹ *ᵥ x)
  have h_vac : (S.hom T).ω (1, κ) (vacElem (S.hom T)) =
      starRingEnd ℂ (chiAdelic δ) • (S.hom T).schrodingerOp {w} Ψ (vacElem (S.hom T)) := by
    rw [← (S.hom T).omega_schrodingerOp_of_mem_supportedOn h_disj hκ_supp,
      schrodingerOp_boxIndicator h_disj, projOn_vacElem]
  obtain ⟨ρ, hρ, h_term⟩ := hv Ψ fun x ↦ by simp [Ψ, boxIndicator, ite_nonneg]
  have h_char : pairChar (1 * upsilonU1 ^ (Fintype.card n / 2)) 1
      (g * transferPoint s hw U, (1 : G E t)) = 1 := by simp [pairChar]
  have cancel : (υ.val δ : ℂ) =
      (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U := by
    -- `υ` is unramified at `w`, and the determinant of `basicCosetRep U` has order `dim U`.
    obtain ⟨⟨-, h_order⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq U
    simp [δ, κ, transferPoint, ← coe_singleton, detOn_eq_prod, det_kronecker, h_order,
      (charUnramifiedAt_upsilon _).apply_locFullIdele, finPart, _root_.zpow_mul]
  have h_chi : (υ.val δ : ℂ) * starRingEnd ℂ (chiAdelic δ) = (√(ideleAbs δ))⁻¹ := by
    simp [chiAdelic, ← Circle.coe_inv_eq_conj]
  refine ⟨(√(ideleAbs δ))⁻¹ * ρ, by positivity, ?_⟩
  have h_translate : splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)) =
      (S.hom T).ω (G.onHom (g, 1)) ((S.hom T).ω (1, κ) (vacElem (S.hom T))) := by
    rw [pairWeil_apply, h_char, one_smul, ← Prod.mk_one_mul_mk_one, map_mul, ← rep_apply_apply, hκ]
  calc _ = (υ.val δ : ℂ) * (starRingEnd ℂ (chiAdelic δ) * (ρ * θ _ v)) := by
        simp only [cancel, zeroTerm_lagrangian_eq_theta, h_translate, h_vac, map_smul, h_term,
          smul_eq_mul]
    _ = _ := by rw [← mul_assoc, h_chi, ofReal_mul, ofReal_inv, mul_assoc]

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- For the zero term along a Lagrangian `L` of `S` and the vacuum vector `vacElem` translated by
`g`, all summands of the Hecke operator at a split place `w` (weights `transferWeight`, points
`transferPoint`, indexed by the subspaces `U` of `𝔽_w ^ n`) have the same phase: the sum of their
norms is at most the norm of their sum. -/
private lemma ThetaLift.SiegelWeil.sum_norm_mul_norm_zeroTerm_le (p k : ℕ) (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k (Fintype.card m) U‖ *
        ‖L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ ≤
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ := by
  -- For every `U` the zero term, times a power of the phase `υ.atUniformizer w`, is `r U * v` with
  -- `r U ≥ 0`.
  obtain ⟨v, r, hr⟩ := exists_zeroTerm_transferPoint_eq (T := T) hw L g
  -- The weight of `U` is a constant `c`, times a real number `a U ≥ 0`, times the phase in `hr`.
  let c : ℂ := qPochhammer w.q k (-√w.q ^ (2 * p))
  let a (U : Submodule (ResField w) (n → ResField w)) : ℝ :=
    (w.q ^ k * √w.q ^ (2 * p) / √w.q ^ Fintype.card m) ^ Module.finrank (ResField w) U *
      Nat.card (ResField w) ^ (Module.finrank (ResField w) U).choose 2
  have weight (U : Submodule (ResField w) (n → ResField w)) :
      transferWeight p k (Fintype.card m) U =
        c * a U * (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U := by
    simp only [transferWeight, heckePolyCoeff, a, c, neg_neg, div_eq_mul_inv, mul_inv, inv_inv]
    push_cast
    ring
  -- So each summand is a nonnegative real multiple of `c * v`.
  have nonneg (U : Submodule (ResField w) (n → ResField w)) : 0 ≤ a U * r U :=
    mul_nonneg (by positivity) (hr U).1
  have summand (U : Submodule (ResField w) (n → ResField w)) :
      transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
      (a U * r U : ℝ) * (c * v) := by
    linear_combination (norm := (push_cast [weight]; ring)) c * a U * (hr U).2
  simp only [← norm_mul, summand, ← sum_mul, ← ofReal_sum]
  simp only [norm_mul, norm_real, Real.norm_of_nonneg (nonneg _), ← sum_mul]
  exact mul_le_mul_of_nonneg_right (le_norm_self _) (by positivity)

end SplitPlace

open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil in
/-- Let `S` have rank `2 * p > 0` and `T` rank greater than `2 * p`, and let `ℓ` be a continuous
functional on the function space of `Hom(S, T)` that is invariant under the group of `T` acting by
`ω(1, h)`, where `ω = splitWeil S T`. Suppose that for every `f` the zero terms along the
Lagrangians `L` of `S` are summable over `L`; the zero term sends `f` to the mean of `θ (ϱ z f)`
over the maps `z : S → T` vanishing on `L`, adelic modulo rational. Suppose also that for every `f`
the function `g ↦ ‖ℓ (ω(g, 1) f)‖ - ∑ L, ‖zero term along L of ω(g, 1) vacElem‖` on the group of `S`
is bounded above, with `vacElem` the vacuum vector; then `ℓ f = 0` for every `f`. -/
lemma ThetaLift.SiegelWeil.eq_zero_of_le_tsum_zeroTerm {E n m : Type} {p : ℕ} [Field E] [CMType E]
    {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {S : Space E n s} {T : Space E m t} [Nonempty n]
    (hn : Fintype.card n = 2 * p) (hm : 2 * p < Fintype.card m) {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hℓ : ∀ (h : G E t) (f : 𝒮 (S.hom T)), ℓ (splitWeil S T (1, h) f) = ℓ f)
    (h_summable : ∀ f : 𝒮 (S.hom T), Summable fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
    (h_bound : ∀ f : 𝒮 (S.hom T), BddAbove (Set.range fun g : G E s ↦
      ‖ℓ (splitWeil S T (g, 1) f)‖ -
        ∑' L : Lagrangian S, ‖Lagrangian.zeroTerm T L (splitWeil S T (g, 1) (vacElem (S.hom T)))‖))
    {f : 𝒮 (S.hom T)} : ℓ f = 0 := by
  -- It is enough to kill the vectors `φ` of `map_eq_zero_of_map_integrated_eq_zero`, given by a
  -- polynomial `P` and a finite adelic vector `z`. Take a split place `w` with `z` integral at `w`
  -- and at `star w`, and apply the maximum principle to the Hecke operator at `w`.
  refine map_eq_zero_of_map_integrated_eq_zero _ (projOn_empty ..) fun P (z : m × n → 𝔸f E) _ ↦ ?_
  set φ : 𝒮 (S.hom T) :=
    (S.hom T).integrated (Fock.polyVector _ P) ((S.hom T).finHeisenbergOp z (vacElem _))
  by_contra h_ne : ℓ φ ≠ 0
  obtain ⟨k, hk_pos, hk⟩ : ∃ k > 0, card m = 2 * p + k := lt_iff_exists_add.1 hm
  have hp : 0 < p := by simpa using card_pos.trans_eq hn
  -- Infinitely many places have prime norm, hence are split; `z` is integral at almost all places.
  obtain ⟨w, hw, hz⟩ : ∃ w : FinPlace E, w.IsSplit ∧ ∀ i : m × n,
      z i w ∈ w.adicCompletionIntegers E ∧ z i (star w) ∈ (star w).adicCompletionIntegers E := by
    have split : ∃ᶠ w : FinPlace E in Filter.cofinite, w.IsSplit :=
      frequently_prime_q.mono fun _ ↦ isSplit_of_q_prime
    have integral (i : m × n) :
        ∀ᶠ w : FinPlace E in Filter.cofinite, z i w ∈ w.adicCompletionIntegers E := (z i).2
    exact (split.and_eventually (Filter.eventually_all.2 fun i ↦ (integral i).and
      (star_injective.tendsto_cofinite.eventually (integral i)))).exists
  have hφ : (S.hom T).projOn {w} φ = φ := by
    rw [projOn_integrated, projOn_finHeisenbergOp_vacElem, ite_eq_left]
    simpa [mem_integralBox, idem_mul_mem_Ô, star_eq_iff_star_eq,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hz
  let γ : Submodule (ResField w) (n → ResField w) → G E s := transferPoint s hw
  let c : Submodule (ResField w) (n → ResField w) → ℂ := transferWeight p k (card m)
  -- The sum `σ` of the norms of the zero terms of the vacuum is a supersolution, term by term.
  let σ (g : G E s) : ℝ :=
    ∑' L : Lagrangian S, ‖L.zeroTerm T (splitWeil S T (g, 1) (vacElem (S.hom T)))‖
  have super (g : G E s) :
      ∑ U, ‖c U‖ * σ (g * γ U) ≤ ‖qPochhammer w.q (card m) (-1)‖ * σ g := by
    refine hasSum_le (fun L ↦ ?_) (hasSum_sum fun U _ ↦ (h_summable _).norm.hasSum.mul_left _)
      ((h_summable _).norm.hasSum.mul_left _)
    have invariant (h : G E t) (f : 𝒮 (S.hom T)) :
        L.zeroTerm T (splitWeil S T (1, h) f) = L.zeroTerm T f := by
      simp [Lagrangian.zeroTerm, mixedValue_splitWeil]
    exact (sum_norm_mul_norm_zeroTerm_le p k hw L g).trans_eq
      (norm_qPochhammer_mul_norm_eq_norm_sum hn hk hw (projOn_vacElem _) invariant g).symm
  -- The maximum principle bounds `ℓ` by `σ` on the translates of each `f` that is vacuum at `w`.
  have h_le {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn {w} f = f) (g : G E s) :
      ‖ℓ (splitWeil S T (g, 1) f)‖ - σ g ≤ 0 := by
    refine maximum_principle (h_bound f) c (fun g U ↦ g * γ U)
      (sum_norm_transferWeight_lt hn hk hp hk_pos) (fun g ↦ ?_) g
    have sub := (norm_qPochhammer_mul_norm_eq_norm_sum hn hk hw hf hℓ g).trans_le
      (norm_sum_le_of_le _ fun U _ ↦ norm_mul_le (c U) (ℓ (splitWeil S T (g * γ U, 1) f)))
    simpa only [mul_sub, sum_sub_distrib] using sub_le_sub sub (super g)
  -- If `ℓ φ ≠ 0`, a large multiple of `φ` violates this bound at `g = 1`.
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ (σ 1)
  have h_large : ‖ℓ (splitWeil S T (1, 1) ((a / ℓ φ) • φ))‖ - σ 1 ≤ 0 := h_le (by simp [hφ]) 1
  rw [hℓ 1, map_smul, smul_eq_mul, div_mul_cancel₀ _ h_ne] at h_large
  linarith

end CuspidalVanishing

end
