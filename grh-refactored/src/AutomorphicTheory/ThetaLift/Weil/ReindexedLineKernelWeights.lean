module

public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.DualPair.Flip
public import AutomorphicTheory.Weil.DualPair.KernelDecay
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Reindexed theta kernel weights and the line flip

For `W = V.reindex e he`, the inverse reindexing from `W` to `V` preserves height.
Fixing a point of `L` in a residue theta kernel and pulling back along this map gives a
moderate weight. If one space is a reindexed orthogonal sum, its kernel factors according to
the corresponding row or column blocks of the residue matrix.

Flipping the signed line changes a column point mass `v` into a Fourier sum over row point
masses `v'` with character `lineFlipChar ε M (v' * v).trace`. The same identity holds for the
pulled-back moderate weights.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField FormalSeries MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

open ThetaLift.Exchange

@[expose] public section

noncomputable section

namespace UnitaryGroups.Space

open MeasureTheory Finset

/-- When `u i` shares the comparison map of `w`, the identity
`w.weightFn g = c * ∑ i, a i * (u i).weightFn g` gives the same weighted sum
identity for the period of `w`. -/
private lemma periodPairing_eq_mul_sum {E n m I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype I]
    {s : n → ℤˣ} {t : m → ℤˣ} {V : Space E n s} {W : Space E m t}
    {k : Bool → GInf E s → ℂ} {d : Bool} {κ : GInf E t → ℂ}
    (hk : IsConjKernelPair k) (w : V.ModerateWeight W) (u : I → V.ModerateWeight W)
    (h_compare : ∀ i, (u i).comparisonMap = w.comparisonMap)
    (a : I → ℂ) {c : ℂ} (h_weight : ∀ g, w.weightFn g = c * ∑ i, a i * (u i).weightFn g)
    (z : GInf E t) (f : V.Form (k d)) (y : W.Form κ) :
    periodPairing hk w z f y = c * ∑ i, a i * periodPairing hk (u i) z f y := by
  let F (i : I) (g : G E s) :=
    (u i).weightFn g * (f g * y (w.comparisonMap g * (z, 1)))
  have h_int (i : I) : Integrable (F i) V.quotMeasure := by
    simpa only [F, h_compare i, mul_assoc] using integrable_moderate_mul_forms hk (u i) f y
  have h_swap : ∫ g, ∑ i, a i * F i g ∂V.quotMeasure =
      ∑ i, a i * ∫ g, F i g ∂V.quotMeasure := by
    simp [integral_finsetSum _ fun i _ ↦ (h_int i).const_mul _, integral_const_mul]
  simp only [periodPairing, LinearMap.mk₂_apply, h_weight, h_compare, sum_mul, mul_assoc,
    integral_const_mul]
  exact congrArg (c * ·) h_swap

end UnitaryGroups.Space

namespace UnitaryGroups

open Function Space

variable {E I J : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {s : I → ℤˣ} {t : J → ℤˣ}

/-- The inverse of relabelling the coordinates of an adelic unitary group, as a continuous map. -/
def G.continuousReindexInv (e : I ≃ J) (h : s ∘ e.symm = t) :
    C(G E t, G E s) where
  toFun := (G.reindex e h).symm
  continuous_toFun := by
    apply G.continuous_iff.2
    have h_matrix (g : G E t) :
        ((G.reindex e h).symm g).adeleMatrix = g.adeleMatrix.submatrix e e := by
      let f : G E s ≃* G E t := G.reindex e h
      have h_relabelled : g.adeleMatrix = (f.symm g).adeleMatrix.submatrix e.symm e.symm :=
        (congrArg (fun k : G E t ↦ k.adeleMatrix) (f.apply_symm_apply g)).symm.trans
          (G.adeleMatrix_reindex (E := E) e h (f.symm g))
      funext i j
      simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
        (congr_fun (congr_fun h_relabelled (e i)) (e j)).symm
    simp only [h_matrix]
    fun_prop

/-- Relabelling is inverse to the reverse relabelling on the adelic group. -/
private lemma G.reindex_continuousReindexInv (e : I ≃ J) (h : s ∘ e.symm = t) (g : G E t) :
    G.reindex e h (G.continuousReindexInv e h g) = g :=
  (G.reindex e h).apply_symm_apply g

/-- Relabelling a space and its adelic point preserves height. -/
private lemma Space.height_continuousReindexInv (V : Space E I s) (W : Space E J t)
    (e : I ≃ J) (h : s ∘ e.symm = t) (hW : W = V.reindex e h) (g : G E t) :
    V.height (G.continuousReindexInv e h g) = W.height g := by
  rw [hW, ← Space.height_reindex (S := V) e h, G.reindex_continuousReindexInv]

/-- Pull back a moderate function by a continuous map that preserves height. -/
def Space.ModerateWeight.ofHeightPreservingMap (V : Space E I s) (W : Space E J t)
    (f : C(G E t, G E s)) (h_height : ∀ g, V.height (f g) = W.height g)
    (θ : C(G E s, ℂ)) (hθ : V.IsModerate θ) : ModerateWeight W V where
  weightFn := θ.comp f
  comparisonMap := f
  isModerate := by
    obtain ⟨C, N, h_bound⟩ := hθ
    exact ⟨C, N, fun g ↦ by simpa [h_height] using h_bound (f g)⟩
  height_le := ⟨1, by simp [h_height]⟩

end UnitaryGroups

namespace Weil

open Function Matrix Space

section

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {s : I → ℤˣ} {t : J → ℤˣ} {u : K → ℤˣ}

/-- Fix `k` on `L` in the kernel for `L` and `V` with point mass `Pi.single X 1`.
Pull back the varying argument along the inverse reindexing from `W` to `V`. -/
def modKernelWeightAtLeft (V : Space E I s) (W : Space E J t) (L : Space E K u)
    (e : I ≃ J) (he : s ∘ e.symm = t) (hW : W = V.reindex e he)
    (a b : AutChar E) (𝔪 : Modulus E) (k : UnitaryGroups.G E u)
    (X : Matrix I K 𝔪.ResidueRing) (p : MvPolynomial (NumberField.InfinitePlace E × I × K) ℂ) :
    ModerateWeight W V :=
  Space.ModerateWeight.ofHeightPreservingMap V W (G.continuousReindexInv e he)
    (by exact Space.height_continuousReindexInv V W e he hW)
    ⟨modKernel L V a b 𝔪 (Pi.single X 1) p k, by fun_prop [modKernel]⟩
    ((pairThetaKer L V a b).swap.isModerate ..)

/-- Fix `k` on `L` in the kernel for `V` and `L` with point mass `Pi.single X 1`.
Pull back the varying argument along the inverse reindexing from `W` to `V`. -/
def modKernelWeightAtRight (V : Space E I s) (W : Space E J t) (L : Space E K u)
    (e : I ≃ J) (he : s ∘ e.symm = t) (hW : W = V.reindex e he)
    (a b : AutChar E) (𝔪 : Modulus E) (k : UnitaryGroups.G E u)
    (X : Matrix K I 𝔪.ResidueRing) (p : MvPolynomial (NumberField.InfinitePlace E × K × I) ℂ) :
    ModerateWeight W V :=
  Space.ModerateWeight.ofHeightPreservingMap V W (G.continuousReindexInv e he)
    (by exact Space.height_continuousReindexInv V W e he hW)
    ⟨fun g ↦ modKernel V L a b 𝔪 (Pi.single X 1) p g k, by fun_prop [modKernel]⟩
    ((pairThetaKer V L a b).isModerate ..)

end

/-- The point mass factors through two coordinates whose joint value determines the index. -/
private lemma single_apply_eq_mul_of_eq_iff {X Y Z : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] {x x' : X} {y y' : Y} {z z' : Z}
    (h : x = x' ↔ y = y' ∧ z = z') :
    (Pi.single x' (1 : ℂ) : X → ℂ) x =
      (Pi.single y' (1 : ℂ) : Y → ℂ) y * (Pi.single z' (1 : ℂ) : Z → ℂ) z := by
  simp only [Pi.single_apply, ite_zero_mul_ite_zero, one_mul, h]

section

variable {E I I' J J' K : Type} [Field E] [CMType E] [WeilData E]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J'] [Fintype K] [DecidableEq K]
  {s : I → ℤˣ} {s' : I' → ℤˣ} {t : J → ℤˣ} {t' : J' → ℤˣ} {u : K → ℤˣ}

/-- For `S' = (S.sum L).reindex e he` and `T' = T.reindex f hf`, the point mass
`X` and the product of `A` and `B` give a product of the kernel for `S, T`
and the moderate weight from `L, T`. Their residue data are the two column
blocks of `X.submatrix f e`. -/
private lemma modKernelWeightAtLeft_mul_of_sum (S : Space E I s) (S' : Space E I' s')
    (T : Space E J t) (T' : Space E J' t') (L : Space E K u)
    (e : I ⊕ K ≃ I') (he : Sum.elim s u ∘ e.symm = s') (hS' : S' = (S.sum L).reindex e he)
    (f : J ≃ J') (hf : t ∘ f.symm = t') (hT' : T' = T.reindex f hf)
    (a a' b : AutChar E) (𝔪 : Modulus E) (X : Matrix J' I' 𝔪.ResidueRing)
    (A : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ)
    (B : MvPolynomial (NumberField.InfinitePlace E × J × K) ℂ)
    (h : G E s) (k : G E u) (g : G E t') :
    modKernel S' T' (a * a') b 𝔪 (Pi.single X 1)
        (renameRowsCols f (e ∘ .inl) A * renameRowsCols f (e ∘ .inr) B)
        (G.reindex e he (G.sum (h, k))) g =
      (modKernelWeightAtLeft T T' L f hf hT' a' b 𝔪 k (X.submatrix f e).toCols₂ B).weightFn g *
        modKernel S T a b 𝔪 (Pi.single (X.submatrix f e).toCols₁ 1) A h (G.continuousReindexInv f hf g) := by
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix f e).toCols₁ 1 : _ → ℂ) (Y.submatrix f e).toCols₁ *
        (Pi.single (X.submatrix f e).toCols₂ 1 : _ → ℂ) (Y.submatrix f e).toCols₂ := by
    ext Y
    have h_inj : (Y.submatrix f e = X.submatrix f e) ↔ Y = X :=
      (Matrix.reindex f.symm e.symm).injective.eq_iff
    apply single_apply_eq_mul_of_eq_iff
    simp only [← fromCols_ext_iff, fromCols_toCols, h_inj]
  have h_poly : renameRowsCols f (e ∘ .inl) A * renameRowsCols f (e ∘ .inr) B =
      renameRowsCols f e (renameRowsCols id .inl A * renameRowsCols id .inr B) := by
    simp [Prod.map_comp_map]
  simp only [modKernelWeightAtLeft, Space.ModerateWeight.ofHeightPreservingMap, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rw [eq_comm, mul_comm, ← modKernel_sum_left, ← modKernel_reindex e he f hf,
    G.reindex_continuousReindexInv (E := E) f hf g, h_datum, h_poly, hS', hT']

/-- For `S' = S.reindex e he` and `T' = (T.sum L).reindex f hf`, the point mass
`X` and the product of `A` and `B` give a product of the kernel for `S, T`
and the moderate weight from `S, L`. Their residue data are the two row
blocks of `X.submatrix f e`. -/
private lemma modKernelWeightAtRight_mul_of_sum (S : Space E I s) (S' : Space E I' s')
    (T : Space E J t) (T' : Space E J' t') (L : Space E K u)
    (e : I ≃ I') (he : s ∘ e.symm = s') (hS' : S' = S.reindex e he)
    (f : J ⊕ K ≃ J') (hf : Sum.elim t u ∘ f.symm = t') (hT' : T' = (T.sum L).reindex f hf)
    (a b b' : AutChar E) (𝔪 : Modulus E) (X : Matrix J' I' 𝔪.ResidueRing)
    (A : MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ)
    (B : MvPolynomial (NumberField.InfinitePlace E × K × I) ℂ)
    (g : G E s') (h : G E t) (k : G E u) :
    (modKernelWeightAtRight S S' L e he hS' a b' 𝔪 k (X.submatrix f e).toRows₂ B).weightFn g *
        modKernel S T a b 𝔪 (Pi.single (X.submatrix f e).toRows₁ 1) A (G.continuousReindexInv e he g) h =
      modKernel S' T' a (b * b') 𝔪 (Pi.single X 1)
        (renameRowsCols f e (renameRowsCols .inl id A * renameRowsCols .inr id B)) g
        (G.reindex f hf (G.sum (h, k))) := by
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix f e).toRows₁ 1 : _ → ℂ) (Y.submatrix f e).toRows₁ *
        (Pi.single (X.submatrix f e).toRows₂ 1 : _ → ℂ) (Y.submatrix f e).toRows₂ := by
    ext Y
    have h_inj : (Y.submatrix f e = X.submatrix f e) ↔ Y = X :=
      (Matrix.reindex f.symm e.symm).injective.eq_iff
    apply single_apply_eq_mul_of_eq_iff
    simp only [← fromRows_ext_iff, fromRows_toRows, h_inj]
  simp only [modKernelWeightAtRight, Space.ModerateWeight.ofHeightPreservingMap, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rw [mul_comm, ← modKernel_sum_right, ← modKernel_reindex e he f hf,
    G.reindex_continuousReindexInv (E := E) e he g, h_datum, hS', hT']

end

end Weil

open Function Matrix Submodule in
/-- Products of polynomials in the two column blocks span the polynomials
on the relabelled matrix space. -/
private lemma MatrixAlgebra.top_le_of_column_products
    {I I' J J' K Φ : Type} (e : I ⊕ K ≃ I') (f : J ≃ J')
    (W : Submodule ℂ (MvPolynomial (Φ × J' × I') ℂ))
    (h_products : ∀ (A : MvPolynomial (Φ × J × I) ℂ) (C : MvPolynomial (Φ × J × K) ℂ),
      renameRowsCols f (e ∘ Sum.inl) A *
        renameRowsCols f (e ∘ Sum.inr) C ∈ W) :
    ⊤ ≤ W := by
  have h_cover : ∀ i : Φ × J' × I',
      i ∈ Set.range (Prod.map id (Prod.map f (e ∘ Sum.inl))) ∪
        Set.range (Prod.map id (Prod.map f (e ∘ Sum.inr))) := by
    rintro ⟨τ, b, c⟩
    obtain ⟨b, rfl⟩ := f.surjective b
    obtain ⟨c, rfl⟩ := e.surjective c
    rcases c with c | c
    · exact Or.inl ⟨(τ, b, c), rfl⟩
    · exact Or.inr ⟨(τ, b, c), rfl⟩
  intro p _
  refine mul_le.2 ?_ (mem_rename_range_mul _ _ h_cover p)
  rintro _ ⟨A, rfl⟩ _ ⟨C, rfl⟩
  exact h_products A C

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The theta kernel is linear in the function `Ψ` on matrices modulo `𝔪`: it is the sum of the
kernels of the point masses, weighted by `Ψ`. -/
private lemma _root_.Exchange.modKernel_eq_sum_single {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
    (a b : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (p : MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ) (g : UnitaryGroups.G E s) (h : UnitaryGroups.G E s') :
    modKernel S T a b 𝔪 Ψ p g h =
      ∑ v : Matrix n' n 𝔪.ResidueRing, Ψ v * modKernel S T a b 𝔪 (Pi.single v 1) p g h := by
  simp [modKernel, pairTheta, modDatum_eq_sum _ _ Ψ]

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- For `X : Matrix b a R` and `Y : Matrix a b R`, the transform of `Pi.single X 1`
at `Y` is `ψ (Y * X).trace`. -/
private lemma _root_.Exchange.matrixFourier_single_apply {R a b : Type} [CommRing R]
    [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : AddChar R ℂ) (X : Matrix b a R) (Y : Matrix a b R) :
    matrixFourier ψ (Pi.single X 1) Y = ψ (Y * X).trace := by
  simp [matrixFourier, Pi.single_apply]

/-- The norm satisfies `‖lineFlipFactor S ε 𝔪 b a' k‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1`.
Flipping the signed line sends a point mass at `v` to a sum of point masses at `v'`
with coefficient `lineFlipChar ε 𝔪 (v' * v).trace` times the flip factor. -/
private lemma _root_.Weil.lineFlipFactor_single_spec {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} (S : Space E n s)
    (ε : ℤˣ) (𝔪 : Modulus E) (b a' : AutChar E) (k : Gf E Unit) :
    ‖lineFlipFactor S ε 𝔪 b a' k‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1 ∧
      ∀ (p : MvPolynomial (NumberField.InfinitePlace E × n × Unit) ℂ)
        (v : Matrix n Unit 𝔪.ResidueRing) (h : UnitaryGroups.G E s),
        modKernel (signedSpace E fun _ : Unit ↦ -ε) S 1 b 𝔪 (Pi.single v 1) p (1, k) h =
          lineFlipFactor S ε 𝔪 b a' k * ∑ v' : Matrix Unit n 𝔪.ResidueRing,
            lineFlipChar ε 𝔪 (v' * v).trace *
              modKernel S (signedSpace E fun _ : Unit ↦ ε) a' WeilData.upsilonU1 𝔪
                (Pi.single v' 1) (flipPoly (fun _ : Unit ↦ ε) s p) h (1, k * 𝔪.flipScalar Unit) := by
  obtain ⟨h_norm, h_flip⟩ := lineFlipFactor_spec S ε 𝔪 b a' k
  refine ⟨h_norm, fun p v h ↦ ?_⟩
  rw [h_flip, modKernel_eq_sum_single]
  simp only [matrixFourier_single_apply]

/-- The line-flip coefficient is a unit by the norm formula for the flip. -/
noncomputable def _root_.Weil.lineFlipFactorUnit
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (S : Space E n s) (ε : ℤˣ) (M : Modulus E)
    (b a' : AutChar E) (k : Gf E Unit) : ℂˣ :=
  Units.mk0 (lineFlipFactor S ε M b a' k) fun h ↦ by
    simpa [h] using (lineFlipFactor_spec S ε M b a' k).1

/-- After inverse reindexing from `T` to `S`, the left-line weight at `v` is the
right-line Fourier sum over `v'`. Each coefficient is
`lineFlipChar ε M (v' * v).trace`, with common factor `lineFlipFactorUnit S ε M b a' k`. -/
lemma _root_.Weil.modKernelWeightAtLeft_eq_sum_lineFlip
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} (S : Space E n s) (T : Space E n' t)
    (e : n ≃ n') (he : s ∘ e.symm = t) (hT : T = S.reindex e he)
    (ε : ℤˣ) (M : Modulus E) (b a' : AutChar E) (k : Gf E Unit)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × Unit) ℂ)
    (v : Matrix n Unit M.ResidueRing) (g : G E t) :
    (Weil.modKernelWeightAtLeft S T (signedSpace E fun _ : Unit ↦ -ε) e he hT 1 b M (1, k) v P).weightFn g =
      (lineFlipFactorUnit S ε M b a' k : ℂ) * ∑ v' : Matrix Unit n M.ResidueRing,
        lineFlipChar ε M (v' * v).trace *
          (Weil.modKernelWeightAtRight S T (signedSpace E fun _ : Unit ↦ ε) e he hT a' WeilData.upsilonU1
            M (1, k * M.flipScalar Unit) v' (flipPoly (fun _ : Unit ↦ ε) s P)).weightFn g := by
  simp only [modKernelWeightAtLeft, modKernelWeightAtRight,
    Space.ModerateWeight.ofHeightPreservingMap,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact (lineFlipFactor_single_spec S ε M b a' k).2 P v _

end
