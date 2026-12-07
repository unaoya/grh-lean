module

public import Foundations.Analysis.Adelic.QuotientMeasure.UnfoldingInStages
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.Weil.DualPairIntegrals.ThetaIntegrals
public import AutomorphicTheory.Weil.MixedModel.AdelicInvolutions
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Periods attached to a moving frame

The first block of a splitting determines a frame. The period over the second block, as a function
of the moved frame, supplies the functions used to test vanishing.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace MatrixAlgebra.U
end MatrixAlgebra.U
namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace ThetaLift.SiegelWeil
end ThetaLift.SiegelWeil

@[expose] public section


open Exchange

/-!
## Vanishing of periods over a block subgroup

`stdSpace E n` is the definite space with Gram matrix `1`, and `(stdSpace E n).Γ` is its group of
rational points. `(stdSpace ..).quotMeasure` is the measure on the quotient by it. `UnitaryGroups.G.blockEmb`
is the block-diagonal embedding of `U(n₁) × U(n₂)` in `U(n)`. The three groups are those of `V″`,
`V°` and `V = V″ ⊕ V°`.

The Fourier coefficient at the unit matrix is unfolded and integrated over `[U(n₂)]`
(`DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero`). Then the datum is varied, and the
Stone–Weierstrass theorem replaces the characters `ψ_u` by a continuous function `χ` of them that
equals the complex conjugate of the period wherever `frameWeight` is nonzero, so
`frameWeight · |I|²` has integral zero.
-/

namespace ThetaLift.SiegelWeil
open UnitaryGroups.SiegelWeil Weil.SiegelWeil

open Matrix MeasureTheory Measure WeilData Space Gf Exchange G Splitting Subgroup
  ContinuousMap AddChar

/-- A continuous function `f` on a compact space that depends only on the image under a continuous
map `p` to a normal Hausdorff space is a continuous function of `p`. -/
lemma exists_continuousMap_comp_eq {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T4Space X] (p : C(K, X)) (f : C(K, ℂ))
    (h_fibre : ∀ a b : K, p a = p b → f a = f b) :
    ∃ χ : C(X, ℂ), ∀ a : K, χ (p a) = f a := by
  -- `f` descends to the compact image of `p`, and Tietze's theorem extends it to `X`.
  let q : C(K, Set.range p) := ⟨Set.rangeFactorization p, p.continuous.subtype_mk _⟩
  have hq : Topology.IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous Set.rangeFactorization_surjective
  have h_factors : Function.FactorsThrough f q :=
    fun a b hab ↦ h_fibre a b (congrArg Subtype.val hab)
  obtain ⟨χ, hχ⟩ := (hq.lift f h_factors).exists_restrict_eq (isCompact_range p.continuous).isClosed
  refine ⟨χ, fun a ↦ ?_⟩
  calc χ (p a) = χ.restrict (Set.range p) (q a) := rfl
    _ = f a := by rw [hχ, ← ContinuousMap.comp_apply, hq.lift_comp]

variable {E n n₁ n₂ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (o : n₁ ⊕ n₂ ≃ n)
  (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))

variable (E) in
/-- The matrix whose columns are the basis vectors of the first block of the splitting
`n₁ ⊕ n₂ ≃ n`. In the comments below this frame is written `o₁`. -/
noncomputable def firstFrame : Matrix n n₁ (𝔸 E) := (inclMatrix E (o ∘ .inl)).map toAdele

/-- The frame `h⁻¹ o₁`, where `o₁` stands for `firstFrame E o`. -/
noncomputable def movedFrame (h : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) :=
  h⁻¹.adeleMatrix * firstFrame E o

/-- The embedding `h₂ ↦ diag(1, h₂)` of the unitary group of the second block of the splitting
`n₁ ⊕ n₂ ≃ n` in that of the whole space. -/
noncomputable def secondBlock : G E (1 : n₂ → ℤˣ) →* G E (1 : n → ℤˣ) :=
  (blockEmb hs).comp (.inr (G E (1 : n₁ → ℤˣ)) (G E (1 : n₂ → ℤˣ)))

/-- The period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over the adelic quotient `[U(n₂)]`, for a fixed
`h₁`. -/
noncomputable def blockPeriod (Y : G E (1 : n → ℤˣ) → ℂ) (h₁ : G E (1 : n₁ → ℤˣ))
    (h : G E (1 : n → ℤˣ)) : ℂ :=
  ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂) * h) ∂(stdSpace E n₂).quotMeasure

/-- The value `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})` at a frame `x`, with `ψ` the standard additive
character, `δ = invDifferentIdele E` an idele whose finite part generates the inverse different, and
the components of the sum at the places of `T` and their conjugates replaced by zero. -/
noncomputable def frameChar [WeilData E]
    (T : Set (FinPlace E)) (x : Matrix n n₁ (𝔸 E)) (u : n × n₁ → 𝔸 E) :
    Circle :=
  stdAddChar E (invDifferentIdele E * ((1 - idemAdele T.conjClosure) * u ⬝ᵥ matrixToVec x : 𝔸 E))

/-- The weight `vac[α₀ x] = |e(α₀ x)|²` of a frame `x`, with `e = vacuumFn` the vacuum function on
adelic vectors and `α₀ = scaleIdele E`. It is called the slice of the vacuum below: up to a nonzero
constant, it is what the vacuum datum contributes to the term of a frame in the theta kernel. -/
noncomputable def frameWeight [WeilData E] (x : Matrix n n₁ (𝔸 E)) : ℝ :=
  ‖vacuumFn ((scaleIdele E : 𝔸 E) • matrixToVec x)‖ ^ 2

/-- The block-diagonal element `diag(g₁, g₂)` acts on the frame `o₁` of the first block through
`g₁`. -/
private lemma blockEmb_mul_firstFrame (g : G E (1 : n₁ → ℤˣ) × G E (1 : n₂ → ℤˣ)) :
    (blockEmb hs g).adeleMatrix * firstFrame E o = firstFrame E o * g.1.adeleMatrix := by
  simp [reindex_equiv o, blockEmb, firstFrame, Matrix.mul_apply, ← ext_iff,
    Matrix.one_apply]

/-- The stabiliser of the frame `o₁` is the second block: `g` fixes the first `n₁` basis vectors if
and only if it is `diag(1, v)` for some `v` in `U(n₂)(𝔸)`. -/
private lemma mem_range_secondBlock {g : G E (1 : n → ℤˣ)} :
    g ∈ (secondBlock o hs).range ↔ g.adeleMatrix * firstFrame E o = firstFrame E o := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [secondBlock, blockEmb_mul_firstFrame]
  · intro hg
    -- In the basis indexed by `n₁ ⊕ n₂` the first block of columns of `g` is that of `1`.
    let g' : G E ((1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ)) := reindex o.symm hs g
    have h_entry (i : n) (j : n₁) :
        g.adeleMatrix i (o (.inl j)) = (1 : Matrix n n (𝔸 E)) i (o (.inl j)) := by
      simpa [firstFrame, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hg i j
    have h_cols : g'.adeleMatrix.toCols₁ = fromRows 1 0 := by
      ext i j : 1
      change g.adeleMatrix (o i) (o (.inl j)) = _
      cases i <;> simp [h_entry, Matrix.one_apply]
    obtain ⟨a, ha⟩ : ∃ a : U (stdForm E (1 : n₂ → ℤˣ)),
        U.sum stdForm_sum (1, a) = g'.toUnitary :=
      ((U.exists_sum_eq_iff_toCols_eq stdForm_sum).right (by simp)).mpr h_cols
    have ha_mat : g'.adeleMatrix = fromBlocks 1 0 0 (a : Matrix n₂ n₂ (𝔸 E)) :=
      (congrArg (fun k : U (stdForm E _) ↦ k.val.val) ha).symm
    have h_sum : G.sum (1, toUnitary.symm a) = g' := by
      apply ext_adeleMatrix
      rw [adeleMatrix_sum, ha_mat]
      simp [adeleMatrix]
    refine ⟨toUnitary.symm a, ?_⟩
    change (reindex o.symm hs).symm (G.sum (1, toUnitary.symm a)) = g
    rw [h_sum, MulEquiv.symm_apply_apply]

/-- The frame `h⁻¹ o₁` does not change when `h` is multiplied on the left by the second block. -/
lemma movedFrame_secondBlock_mul (v : G E (1 : n₂ → ℤˣ)) (h : G E (1 : n → ℤˣ)) :
    movedFrame o (secondBlock o hs v * h) = movedFrame o h := by
  have h_fix : (secondBlock o hs v⁻¹).adeleMatrix * firstFrame E o = firstFrame E o :=
    (mem_range_secondBlock o hs).1 ⟨v⁻¹, rfl⟩
  rw [movedFrame, _root_.mul_inv_rev, adeleMatrix_mul, Matrix.mul_assoc, ← map_inv, h_fix,
    movedFrame]

/-- An element of `U(n₂)(𝔸)` is rational if and only if its image in `U(n)(𝔸)` is rational. -/
lemma comap_Gamma_secondBlock : (stdSpace E n).Γ.comap (secondBlock o hs) = (stdSpace E n₂).Γ :=
  ext (by simp [secondBlock])

/-- `diag(h₁, h₂) = diag(1, h₂) diag(h₁, 1)`. -/
lemma blockEmb_eq_secondBlock_mul (h₁ : G E (1 : n₁ → ℤˣ)) (h₂ : G E (1 : n₂ → ℤˣ)) :
    blockEmb hs (h₁, h₂) = secondBlock o hs h₂ * blockEmb hs (h₁, 1) := by
  simp [secondBlock, ← map_mul]

/-- The second block commutes with `diag(h₁, 1)⁻¹`. -/
lemma inv_blockEmb_mul_secondBlock_mul (h₁ : G E (1 : n₁ → ℤˣ)) (v : G E (1 : n₂ → ℤˣ))
    (g : G E (1 : n → ℤˣ)) :
    (blockEmb hs (h₁, 1))⁻¹ * (secondBlock o hs v * g) =
      secondBlock o hs v * ((blockEmb hs (h₁, 1))⁻¹ * g) := by
  simp [secondBlock, ← mul_assoc, ← map_inv, ← map_mul]

omit [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in
@[fun_prop] lemma continuous_movedFrame : Continuous (movedFrame (E := E) o) := by
  unfold movedFrame
  fun_prop

omit [DecidableEq n] [DecidableEq n₁] in
@[fun_prop] lemma continuous_frameChar [WeilData E] (T : Set (FinPlace E)) :
    Continuous (frameChar (n := n) (n₁ := n₁) T) := by
  unfold frameChar
  fun_prop [matrixToVec]

omit [DecidableEq n] [DecidableEq n₁] in
@[fun_prop] lemma continuous_frameWeight [WeilData E] :
    Continuous (frameWeight (E := E) (n := n) (n₁ := n₁)) := by
  classical
  exact (isVacuum_vacuumFn (s := 1).cont.comp (by fun_prop [matrixToVec])).norm.pow 2

omit [DecidableEq n] [DecidableEq n₁] in
/-- The slice `frameWeight x = vac[α₀ x]` of the vacuum is not zero exactly when all entries of `x`
have integral finite part. -/
lemma frameWeight_ne_zero_iff [WeilData E] {x : Matrix n n₁ (𝔸 E)} :
    frameWeight x ≠ 0 ↔ ∀ (a : n) (b : n₁), (x a b).2 ∈ Ô E := by
  classical
  simp [frameWeight, vacuumFn, val_scaleIdele_snd]

omit [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] in
/-- If the slice `frameWeight` of the vacuum is not zero at the frame `h⁻¹ o₁`, then this frame is
`γ⁻¹ o₁` for some `γ` whose finite part lies in `stdLevel E n`, the group of integral points. -/
lemma exists_movedFrame_eq [WeilData E] {h : G E (1 : n → ℤˣ)}
    (h_weight : frameWeight (movedFrame o h) ≠ 0) :
    ∃ γ : G E (1 : n → ℤˣ), γ.2 ∈ stdLevel E n ∧ movedFrame o γ = movedFrame o h := by
  classical
  -- The finite parts `X` of `o₁` and `X'` of `h⁻¹ o₁` are integral orthonormal frames, so Witt's
  -- theorem over `Ô` gives an integral `d` with `d X = X'`.
  let X : Matrix n n₁ (𝔸f E) := inclMatrix (𝔸f E) (o ∘ .inl)
  let X' : Matrix n n₁ (𝔸f E) := h⁻¹.2.val.val * X
  have hX_gram : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 1 := by
    simp [X, inclMatrix, Matrix.mul_apply, ← ext_iff, Matrix.one_apply]
  have hX'_gram : X'ᴴ * (1 : Matrix n n (𝔸f E)) * X' = 1 :=
    (U.gram_invariant h⁻¹.2 X X).trans hX_gram
  have hX_int : IsIntMatrix (Ô E) X := by
    simp [X, IsIntMatrix, inclMatrix, ite_mem, Matrix.one_apply]
  have hX'_int : IsIntMatrix (Ô E) X' := by
    simpa [movedFrame, firstFrame, X, X', IsIntMatrix, inclMatrix, Matrix.mul_apply,
      Matrix.one_apply] using frameWeight_ne_zero_iff.1 h_weight
  obtain ⟨d, hd_mem, hdX⟩ := witt_Ô_of_orthonormal hX_gram hX'_gram hX_int hX'_int
  -- Take `γ⁻¹` with the infinite part of `h⁻¹` and the finite part `d`.
  let γInv : G E (1 : n → ℤˣ) := (h⁻¹.1, d)
  have h_frame : γInv.adeleMatrix * firstFrame E o = h⁻¹.adeleMatrix * firstFrame E o := by
    ext i j : 1
    suffices γInv.adeleMatrix i (o (.inl j)) = h⁻¹.adeleMatrix i (o (.inl j)) by
      simpa [firstFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    refine Prod.ext rfl ?_
    simpa [γInv, X, X', inclMatrix, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hdX i j
  exact ⟨γInv⁻¹, inv_mem hd_mem, by rw [movedFrame, inv_inv, h_frame, movedFrame]⟩

omit [DecidableEq n] [DecidableEq n₁] in
/-- The characters `ψ_u` separate frames away from `T` and its conjugates: two frames with the same
values `frameChar T` agree once their components at these places are removed, that is, after
multiplying by `1 - idemAdele T.conjClosure`, where `idemAdele T.conjClosure` is `1` at these places
and `0` elsewhere. -/
lemma smul_eq_of_frameChar_eq [WeilData E] {T : Set (FinPlace E)} {x x' : Matrix n n₁ (𝔸 E)}
    (h_char_eq : frameChar T x = frameChar T x') :
    (1 - idemAdele T.conjClosure) • x = (1 - idemAdele T.conjClosure) • x' := by
  classical
  ext p q : 1
  set e : 𝔸 E := 1 - idemAdele T.conjClosure with he
  -- Test with the `u` supported at the entry `(p, q)`, and use that `ψ` is non-degenerate.
  have h_char (r : 𝔸 E) : stdAddChar E
      (r * (invDifferentIdele E * (e • x) p q - invDifferentIdele E * (e • x') p q)) = 1 := by
    rw [← div_eq_one.2 (congrFun h_char_eq (Pi.single (p, q) r)), frameChar, frameChar,
      ← map_sub_eq_div]
    congr 1
    simp only [single_dotProduct, matrixToVec, Matrix.smul_apply, smul_eq_mul, ← he]
    ring
  exact (invDifferentIdele E).mul_right_inj.1
    (sub_eq_zero.1 (eq_zero_of_forall_stdAddChar_eq_one h_char))

/-- The invariant measure on `U(n₂)(𝔸) \ U(n)(𝔸)`, carried by `U(n)(𝔸)`. -/
noncomputable abbrev blockQuotMeasure : Measure (G E (1 : n → ℤˣ)) :=
  cosetMeasure volume volume (secondBlock (E := E) o hs)

/-- The embedding of the second block is a closed embedding of `U(n₂)(𝔸)` in `U(n)(𝔸)`. -/
lemma isClosedEmbedding_secondBlock : Topology.IsClosedEmbedding (secondBlock (E := E) o hs) :=
  (isClosedEmbedding_blockEmb hs).comp
    ⟨isEmbedding_prodMkRight 1, (isClosedMap_prodMk_left 1).isClosed_range⟩

/-- The period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` of a continuous function `Y` on `[U(n)]` is
continuous in `h`. -/
lemma continuous_blockPeriod {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ)) :
    Continuous (blockPeriod o hs Y h₁) := by
  let C := formSupNorm Y
  have hC :=
    (isRapid_of_isCocompact hY_cont hY_inv (stdSpace E n).isCocompact_Gamma).norm_le_formSupNorm
  exact continuous_of_dominated (by fun_prop) (fun h ↦ .of_forall fun h₂ ↦ hC _)
    (integrable_const C) (.of_forall (by fun_prop))

/-- For a continuous function `Y` on `[U(n)]`, the period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` is left
invariant under the second block, so it depends only on the frame `h⁻¹ o₁`. -/
lemma blockPeriod_eq_of_movedFrame_eq {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ)) {a b : G E (1 : n → ℤˣ)}
    (hab : movedFrame o a = movedFrame o b) :
    blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b := by
  have h_fix : (a * b⁻¹).adeleMatrix * firstFrame E o = firstFrame E o := by
    calc (a * b⁻¹).adeleMatrix * firstFrame E o = a.adeleMatrix * movedFrame o b := by
          rw [adeleMatrix_mul, Matrix.mul_assoc, movedFrame]
      _ = (a * a⁻¹).adeleMatrix * firstFrame E o := by
          rw [← hab, adeleMatrix_mul, Matrix.mul_assoc, movedFrame]
      _ = firstFrame E o := by simp
  obtain ⟨v, hv⟩ : ∃ v : G E (1 : n₂ → ℤˣ), secondBlock o hs v = a * b⁻¹ :=
    (mem_range_secondBlock o hs).2 h_fix
  have h_inv : (stdSpace E n₂).Γ.FixesLeft fun h₂ ↦ Y (blockEmb hs (h₁, h₂) * b) := by
    intro γ hγ h₂
    simp only [blockEmb_eq_secondBlock_mul o hs h₁ (γ * h₂), blockEmb_eq_secondBlock_mul o hs h₁ h₂,
      map_mul, mul_assoc]
    exact hY_inv _ ((comap_Gamma_secondBlock o hs).ge hγ) _
  have h_shift (h₂ : G E (1 : n₂ → ℤˣ)) :
      blockEmb hs (h₁, h₂) * a = blockEmb hs (h₁, h₂ * v) * b := by
    rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← hv]
    simp [secondBlock, ← map_mul]
  -- The measure on `[U(n₂)]` is invariant under right translation by `v`.
  have h_translate : ∫ h₂, Y (blockEmb hs (h₁, h₂ * v) * b) ∂(stdSpace E n₂).quotMeasure =
      ∫ h₂, Y (blockEmb hs (h₁, h₂) * b) ∂(stdSpace E n₂).quotMeasure :=
    ((stdSpace E n₂).integral_comp_mul_right v h_inv (by fun_prop)).1
  simpa only [blockPeriod, h_shift] using h_translate

/-- The rational points of the second block are the rational points of `U(n)` that fix the
frame `o₁`. -/
lemma mem_map_Gamma_secondBlock (k : G E (1 : n → ℤˣ)) :
    k ∈ (stdSpace E n₂).Γ.map (secondBlock o hs) ↔
      ∃ γ : U (stdSpace E n).J,
        (γ : Matrix n n E) * inclMatrix E (o ∘ .inl) = inclMatrix E (o ∘ .inl) ∧
          (stdSpace E n).ratEmbed γ = k := by
  have h_fix (γ : U (stdSpace E n).J) : (stdSpace E n).ratEmbed γ ∈ (secondBlock o hs).range ↔
      (γ : Matrix n n E) * inclMatrix E (o ∘ .inl) = inclMatrix E (o ∘ .inl) := by
    rw [mem_range_secondBlock]
    simp [adeleMatrix_ratEmbed, firstFrame, Matrix.mul_apply, ← ext_iff,
      ← (toAdele (E := E)).injective.eq_iff]
  rw [← comap_Gamma_secondBlock o hs, map_comap_eq, mem_inf]
  constructor
  · rintro ⟨hk, γ, rfl⟩
    exact ⟨γ, (h_fix γ).1 hk, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨(h_fix γ).2 hγ, γ, rfl⟩

/-- The frame attached to `diag(h₁, 1)⁻¹ g` is `g⁻¹ o₁ h₁`. -/
lemma movedFrame_inv_blockEmb_mul (h₁ : G E (1 : n₁ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
    movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g) = g⁻¹.adeleMatrix *
      (firstFrame E o * h₁.adeleMatrix) := by
  rw [movedFrame, _root_.mul_inv_rev, inv_inv, adeleMatrix_mul, Matrix.mul_assoc,
    blockEmb_mul_firstFrame]

variable [WeilData E]

/-- The theta integral of a datum `f` for the split space `hyperbolicSpace E n₁` against a rapidly
decreasing function `Y` on `U(n)(𝔸)` converges absolutely term by term (`HasIntegrableTerms`),
because the sum of the norms of the terms grows at most like a power of the height. -/
lemma hasIntegrableTerms_hyperbolicSplitting_of_isRapid {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY : (stdSpace E n).IsRapid Y) (a : AutChar E)
    (f : 𝒮 ((hyperbolicSpace E n₁).hom (stdSpace E n))) (g : G E (hyperbolicSigns n₁)) :
    (hyperbolicSplitting E n₁).HasIntegrableTerms (stdSpace E n) a 1 f g Y := by
  obtain ⟨C, N, h_growth⟩ :=
    (hyperbolicSplitting E n₁).exists_tsum_thetaTerm_le (stdSpace E n) a 1 g
  obtain ⟨C', h_decay⟩ := hY N
  refine IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _
    ⟨(|C| * ‖f‖ * C').toNNReal, fun h ↦ ?_⟩
  calc ∑' x : Matrix n n₁ E,
        ‖(hyperbolicSplitting E n₁).thetaTerm (stdSpace E n) a 1 f g x h * Y h‖ₑ
      = (∑' x : Matrix n n₁ E,
          ‖(hyperbolicSplitting E n₁).thetaTerm (stdSpace E n) a 1 f g x h‖ₑ) * ‖Y h‖ₑ := by
        simp_rw [enorm_mul, ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal (|C| * ‖f‖ * (stdSpace E n).height h ^ N) * ‖Y h‖ₑ := by grw [h_growth f h]
    _ = ENNReal.ofReal (|C| * ‖f‖ * (‖Y h‖ * (stdSpace E n).height h ^ N)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _), mul_right_comm, mul_assoc]
    _ ≤ ENNReal.ofReal (|C| * ‖f‖ * C') := by grw [h_decay]

end ThetaLift.SiegelWeil
