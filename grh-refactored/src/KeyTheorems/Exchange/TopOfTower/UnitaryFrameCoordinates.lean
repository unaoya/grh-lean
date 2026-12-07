module

public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import KeyTheorems.Exchange.SiegelWeil.SingularForms.CentreCoefficients
public import KeyTheorems.Exchange.TopOfTower.ArchimedeanFrameSections
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Coordinates of unitary frames

The first and complementary blocks recover the frame and the unitary composite.
These coordinates also give the Gram matrix of the standard frame.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil ClassField

@[expose] public section

namespace Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

omit [CMType E] [WeilData E] in
/-- The top-left block of `k⁻¹ * h⁻¹`. The former name `frameFirstMatrix` referred to the
coefficient relating the two frames. -/
def inverseUnitaryCompositeTopLeftBlock {t' : b → ℤˣ}
    (h k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)) : Matrix b b ℂ :=
  ((k⁻¹ * h⁻¹).val.val * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)).toRows₁

omit [CMType E] [WeilData E] in
private lemma inverseUnitaryCompositeTopLeftBlock_eq {t' : b → ℤˣ}
    (h k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)) {c : Matrix b b ℂ}
    (hc : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
      (↑h⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    inverseUnitaryCompositeTopLeftBlock h k = c := by
  have h_left := congrArg (fun x : Matrix (b ⊕ n) b ℂ =>
    (↑k⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x) hc
  have h_block := congrArg Matrix.toRows₁ h_left
  simpa [inverseUnitaryCompositeTopLeftBlock, ← Matrix.mul_assoc] using h_block.symm

omit [CMType E] [WeilData E] in
/-- The first unitary block is obtained from the inverse composite. -/
noncomputable def unitaryFrameFirst {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') : InfinitePlace E → U (signMatrix t' : Matrix b b ℂ) :=
  fun v ↦ U.of isUnit (inverseUnitaryCompositeTopLeftBlock (h v) (k v)) (by
    obtain ⟨c, hc, hgram⟩ := hframe v
    rwa [inverseUnitaryCompositeTopLeftBlock_eq (h v) (k v) hc])

omit [CMType E] [WeilData E] in
/-- The first block sends the given frame to the target frame. -/
lemma unitaryFrameFirst_spec {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') (v : InfinitePlace E) :
    (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (unitaryFrameFirst h k hframe v : Matrix b b ℂ) =
      (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) := by
  obtain ⟨c, hc, _⟩ := hframe v
  simpa only [unitaryFrameFirst, U.val_of_coe, inverseUnitaryCompositeTopLeftBlock_eq (h v) (k v) hc] using hc

omit [CMType E] [WeilData E] in
/-- The second block is read after moving the first block back to the standard frame. -/
noncomputable def unitaryFrameComplement {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    InfinitePlace E → U (signMatrix s : Matrix n n ℂ) :=
  fun v ↦ U.of isUnit (unitaryCompositeBottomRightBlock (h v) (k v) (unitaryFrameFirst h k hframe v))
    (unitaryCompositeBottomRightBlock_spec (unitaryFrameFirst_spec h k hframe v)).1

omit [CMType E] [WeilData E] in
/-- The upper unitary block `u` recovers the moved first frame by `k * [I; 0] * u = h⁻¹ * [I; 0]`.
The lower block `q` then gives `diag(u, q⁻¹) * h * k = 1` at each infinite place. -/
lemma unitaryFrameBlocks_recover_frame_and_composite {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    let u := unitaryFrameFirst h k hframe
    let q := unitaryFrameComplement h k hframe
    ∀ v : InfinitePlace E,
        (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
            (u v : Matrix b b ℂ) =
          (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
        U.sum (signMatrix_sum t' s) (u v, (q v)⁻¹) * h v * k v = 1 := by
  let u := unitaryFrameFirst h k hframe
  let q := unitaryFrameComplement h k hframe
  have hu := unitaryFrameFirst_spec h k hframe
  have hq (v : InfinitePlace E) :
      U.sum (signMatrix_sum t' s) (1, q v) = h v * k v * U.sum (signMatrix_sum t' s) (u v, 1) :=
    Subtype.ext (Units.ext (unitaryCompositeBottomRightBlock_spec (hu v)).2)
  refine fun v ↦ ⟨hu v, ?_⟩
  change U.sum (signMatrix_sum t' s) (u v, (q v)⁻¹) * h v * k v = 1
  have hhk : h v * k v = U.sum (signMatrix_sum t' s) ((1, q v) * (u v, 1)⁻¹) := by
    rw [map_mul, map_inv, hq, mul_inv_cancel_right]
  simp [mul_assoc, hhk, ← map_mul, Prod.mk_one_one]

omit [WeilData E] in
/-- Let `𝔠` be a tame character (`SplitTameChar`) of strictly positive weight `μ` with automorphic character
`ν = 𝔠.character` of the norm-one ideles, so that `ν` has weight `μ w` at each infinite place `w`,
and let `z` be the idele with infinite part `ζ` and finite part 1. Then the product of the
`conj (ζ w) ^ (2 μ w)` is `‖∏ ζ w ^ (halfRank + μ w)‖ ^ 2 / (ν(z / z̄) |z| ^ halfRank)`. -/
lemma prod_conj_pow_eq_norm_div {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) (halfRank : ℕ) (ζ : (InfinitePlace E → ℂ)ˣ) :
    ∏ w : InfinitePlace E, star (ζ.val w) ^ (μ w * 2) =
      (‖∏ w : InfinitePlace E, ζ.val w ^ (halfRank + μ w)‖ ^ 2 : ℝ) /
        ((𝔠.character.baseChange.val (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))) : ℂ) *
          √(ideleAbs (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E)))) ^ (2 * halfRank)) := by
  set z := ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))
  set P : ℂ := ∏ w, ζ.val w with hP
  set Q : ℂ := ∏ w, ζ.val w ^ μ w with hQ
  have hP₀ : (‖P‖ : ℂ) ≠ 0 := by simp [hP, prod_eq_zero_iff, (ζ.isUnit.apply _).ne_zero]
  have hQ₀ : Q ≠ 0 := by simp [hQ, prod_eq_zero_iff, (ζ.isUnit.apply _).ne_zero]
  have h_char : (𝔠.character.baseChange.val z : ℂ) = Q ^ 2 / ‖Q‖ ^ 2 := by
    simp [z, hQ, 𝔠.hasWeight.baseChange_apply_inf, _root_.zpow_mul, div_pow, ← prod_pow,
      pow_right_comm _ 2]
  have h_abs : √(ideleAbs z) = ‖P‖ := by
    simp [z, hP, ideleAbs_eq_prod_of_v_eq_one, prod_pow, prod_nonneg]
  have h_lhs : ∏ w, star (ζ.val w) ^ (μ w * 2) = star Q ^ 2 := by simp [hQ, pow_mul, prod_pow]
  have h_num : ∏ w, ζ.val w ^ (halfRank + μ w) = P ^ halfRank * Q := by
    simp [hP, hQ, pow_add, prod_mul_distrib, prod_pow]
  have h_conj : star Q = ‖Q‖ ^ 2 / Q := by rw [eq_div_iff hQ₀, star_def, conj_mul']
  push_cast [h_lhs, h_char, h_abs, h_num, h_conj, norm_mul, norm_pow]
  field

omit [WeilData E] in
/-- For families `y`, `x` of frames, one for each infinite place `w`, and vectors `v`, `v₁` in the
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v
v₁ y x` is `(bump y * bump x' * sliceScale * ∏ w, conj (det (x' w)₁) ^ (2 * naturalWeight w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`inverseUnitaryTranslateFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (halfRank - naturalWeight w)` on the unitary group of `t' ⊕ᵥ
s`, and `⊠` is the external product `realBoxProd` (its first argument is the proof that the signs
split accordingly). Suppose that `g * (k ∘ y) = 1` and `x' = (B, 0)` whenever `bump y ≠ 0`. Then `ω (1,
g)` carries this value to `bump y * bump (B, 0) * sliceScale * ∏ w, conj (det (B w)) ^ (2 * naturalWeight w)` times `v ⊠ v₁`.
-/
lemma realPairWeil_exchangeSection {t' : b → ℤˣ} {bump : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (halfRank : ℕ) (naturalWeight : InfinitePlace E → ℕ) (sliceScale : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    {y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ} {g : GInf E (t' ⊕ᵥ s)}
    {B : InfinitePlace E → Matrix b b ℂ} (hg : bump y ≠ 0 → g * (k ∘ y) = 1)
    (hx : bump y ≠ 0 → inverseUnitaryTranslateFrame k y x = fun w : InfinitePlace E ↦ fromRows (B w) 0) :
    realPairWeil (fun w : InfinitePlace E ↦ (halfRank : ℤ) - naturalWeight w) 0 (1, g)
        (detWeightedMovedBoxProd bump k halfRank naturalWeight sliceScale v v₁ y x) =
      ((bump y * bump fun w : InfinitePlace E ↦ fromRows (B w) 0) •
          ((∏ w : InfinitePlace E, star (B w).det ^ (naturalWeight w * 2)) * sliceScale)) •
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁ := by
  by_cases hσ : bump y = 0
  · simp [detWeightedMovedBoxProd, hσ]
  rw [detWeightedMovedBoxProd, map_smul, ← mul_apply_eq_comp, ← map_mul, hx hσ]
  simp [hg hσ, Prod.mk_one_one]

omit [WeilData E] in
/-- Let `h` be a point of `GInf E (t' ⊕ᵥ s)`, the unitary group for the signs `t' ⊕ᵥ s` at the
infinite places. Let `u`, `q` be points of `GInf E t'` and `GInf E s`. All three are completed by
`1` at the finite places to adelic points, and `G.sum` is the block sum of `u` and `q`. At each
infinite place `w`, the adelic matrix `(diag(u, q) * h)⁻¹ * fromRows B 0` has component
`h⁻¹ * fromRows 1 0 * u⁻¹ * B`. -/
lemma atRealPlace_inv_sum_mul_fromRows {t' : b → ℤˣ} (u : GInf E t') (q : GInf E s)
    (h : GInf E (t' ⊕ᵥ s)) (B : Matrix b b (𝔸 E)) (w : InfinitePlace E) :
    atRealPlace (G.adeleMatrix ((G.sum ((u, 1), q, 1)).1 * h, 1)⁻¹ * fromRows (m₂ := n) B 0) w =
      (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        ((↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B w) := by
  rw [← Matrix.mul_assoc]
  ext
  -- `↓`: expand the products into sums of entries before the factors are rewritten.
  simp [G.sum, ↓mul_apply, Prod.fst_sum, U.sum, blockGL, Matrix.one_apply]

/-- The Gram matrix of the frame `fromRows 1 0` of the first summand, for the form with signs
`t' ⊕ᵥ s`, is the form with signs `t'`. -/
lemma gram_signMatrix_fromRows_one_zero (t' : b → ℤˣ) (s : n → ℤˣ) :
    (fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ))ᴴ * signMatrix (t' ⊕ᵥ s) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) = signMatrix t' := by
  simp [← signMatrix_sum, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

end Exchange
