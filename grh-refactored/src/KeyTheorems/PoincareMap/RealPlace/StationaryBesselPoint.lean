module

public import KeyTheorems.PoincareMap.RealPlace.BesselSystemType
public import Representations.DiscreteSeries.StationaryPeriod
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# The stationary point of a Bessel period

The Bessel group acts on the frame and on the definite block. Witt transport
maps the stationary position to this frame and gives a point where the
period is large.

## Relation to the literature

Source: new. A point where the Bessel period is large, shown for this proof.
-/

open Analysis DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

namespace DiscreteSeries
end DiscreteSeries
namespace DiscreteSeries.IsPosition
end DiscreteSeries.IsPosition
namespace DiscreteSeries.IsSteep
end DiscreteSeries.IsSteep

@[expose] public section

open PoincareMap

noncomputable section

/-!
## The stationary point

The point `x` carries the stationary position of `H` in `G₁` to the standard frame, by Witt's
theorem.
-/

namespace PoincareMap

open Matrix Complex Norms.L2Operator ComplexConjugate Finset Fin RealPlace Filling BesselSeriesData
  IsHermitianInvolution MeasureTheory Subgroup

namespace DiscreteSeries
open Analysis.DiscreteSeries DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- For `s` in `besselGraph` (the group `R`), its first component `s.val.fst` lowers the flag of the
frame `e₁, …, e_ϱ, z`: `(s.val.fst - 1) * frameCols = isotropicCols * N` for some strictly
triangular `N`. Here `frameCols` has columns `e₁, …, e_ϱ, z` and `isotropicCols` has columns
`e₁, …, e_ϱ`. The sum of the entries `N a a.succ` is `simpleRootSum s.val.fst`. -/
noncomputable def frameLoweringMatrix (s : 𝔰.besselGraph) : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ :=
  (frameMatrix (𝔰.besselGraphChart.symm s).1.val - 1).submatrix castSucc id

/-- Triangularity, frame action and root sum from `exists_sub_one_mul_frameCols_eq`. -/
lemma frameLoweringMatrix_spec (s : 𝔰.besselGraph) :
    let N := frameLoweringMatrix s
    (∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0) ∧
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
        𝔰.isotropicCols * N ∧
      ∑ a : Fin 𝔰.ϱ, N a a.succ = simpleRootSum s.val.fst := by
  -- Write `s = h u` with `u` in `𝖴`; the factor `h` fixes the frame, and `u` is unitriangular
  -- on it.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  simp only [frameLoweringMatrix, Homeomorph.symm_apply_apply]
  refine ⟨fun a b hab ↦ sub_eq_zero.2 (frameMatrix_unitriangular hu _ _ hab), ?_, ?_⟩
  · simp [← Matrix.ext_iff, mul_apply, apply_inr_of_mem_besselU hu, frameMatrix,
      val_toBesselH_apply_coe, forall_fin_succ', Matrix.one_apply]
  · simp [mul_apply, simpleRootSum, frameMatrix, val_toBesselH_apply_coe, Matrix.one_apply,
      ne_of_lt]

/-- An element `s` of `besselGraph` (the group `R`) acts on `X₀`, the span of the columns of
`definiteCols`, by its image `s.val.snd` in `H`, modulo the span of `e₁, …, e_ϱ` (the columns of
`isotropicCols`). -/
noncomputable def definiteColumnBlock (s : 𝔰.besselGraph) : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ :=
  ((𝔰.besselGraphChart.symm s).1.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ).submatrix
    Sum.inl 𝔰.indexX₀

/-- The block identity from `exists_sub_one_mul_definiteCols_eq`. -/
lemma definiteColumnBlock_spec (s : 𝔰.besselGraph) :
    let C := definiteColumnBlock s
    ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.definiteCols =
        𝔰.definiteCols * ((s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1) + 𝔰.isotropicCols * C := by
  -- Write `s = h u`; the matrix `C` is the block of `u` from `X₀` to `e₁, …, e_ϱ`.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  dsimp only [definiteColumnBlock, Homeomorph.symm_apply_apply]
  simp [← Matrix.ext_iff, mul_apply, apply_inr_of_mem_besselU hu,
    val_toBesselH_apply_coe, Matrix.one_apply]

/-- Lowering the frame by a strictly triangular matrix gives membership in the Bessel subgroup. -/
private lemma mem_besselS_of_frameLowering {g : 𝔰.G₁}
    {N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ}
    (hN_tri : ∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0)
    (hN : ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols = 𝔰.isotropicCols * N) :
    g ∈ besselS := by
  refine mem_besselS_iff_frameImage.2 fun i b hb ↦ sub_eq_zero.1 ?_
  have h_entry : (𝔰.isotropicCols * N) i b = 0 := by
    rcases i with a | i
    · simpa [mul_apply, Matrix.one_apply] using hN_tri a b hb
    · simp [mul_apply]
  rwa [← hN, mul_inclMatrix] at h_entry

/-- Pair a Bessel element with its unitary factor. -/
def besselGraphPair {g : 𝔰.G₁} (hg : g ∈ besselS) :
    𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) :=
  (g, besselSUnitaryFactor hg isUnit_one)

/-- The unitary factor makes the pair belong to the Bessel graph. -/
lemma besselGraphPair_mem {g : 𝔰.G₁} (hg : g ∈ besselS) : besselGraphPair hg ∈ 𝔰.besselGraph := by
  obtain ⟨hu, h_split⟩ := besselSUnitaryFactor_spec hg isUnit_one
  rw [Shape.mem_besselGraph_iff_mul_inv_mem]
  change g * (embedH (besselSUnitaryFactor hg isUnit_one))⁻¹ ∈ besselU
  rw [(mul_inv_eq_iff_eq_mul).2 h_split]
  exact hu

variable [p : UnitarySignFrame 𝔰 ε]

/-- The map `s ↦ (x⁻¹ s x, h)`, where `h` is the image of `s` in `H` and `x⁻¹ s x` is written in the
frame of signs `ε`. -/
def besselPairHom (x : 𝔰.G₁) : 𝔰.besselGraph →* USign ε × USign (1 : 𝔰.κ → ℤˣ) :=
  .domRestrict (.prodMap (.comp (frameEquiv (ε := ε)) (MulAut.conj x⁻¹).toMonoidHom)
    (inclusion (by simp [USign]))) 𝔰.besselGraph

/-- The first component `s ↦ x⁻¹ s x` of `besselPairHom x` is proper: `R` is closed in `G₁ × H` and
`H` is compact. -/
lemma isProperMap_besselPairHom_fst (x : 𝔰.G₁) :
    IsProperMap fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst := by
  exact ((Homeomorph.smul (x⁻¹ : ConjAct 𝔰.G₁)).trans frameEquiv.toHomeomorph).isProperMap.comp
    (isProperMap_fst_of_compactSpace.restrict inferInstance)

/-- The first entry of `subOnePair (besselPairHom x) s`, the first component minus one, is the
conjugate of `s - 1` by `x p`, where `p` is the frame of signs `ε`. -/
lemma subOnePair_besselPairHom_fst (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    (subOnePair (besselPairHom x) s).fst =
      (x.val * p.matrix)⁻¹.val * ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix).val := by
  simp [besselPairHom, frameEquiv, U.conj, mul_sub, sub_mul, mul_assoc]

/-- The second component of `besselPairHom x s` has the matrix of the image of `s` in `H`. -/
lemma besselPairHom_snd_val (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    ((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ) = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) := by
  simp [besselPairHom]

/-- The second entry of `subOnePair (besselPairHom x) s` is the image of `s` in `H`, minus one. -/
lemma subOnePair_besselPairHom_snd (s : 𝔰.besselGraph) (x : 𝔰.G₁) :
    (subOnePair (besselPairHom (ε := ε) x) s).snd = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1 := by
  simp [besselPairHom_snd_val]

variable {v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ} {i₀ : Matrix 𝔰.BesselIndex 𝔰.κ ℂ}

/-- The unitary frame `p` takes a vector with entries of modulus at most `M` to one of length at
most `√r M`, where `r` is the dimension. -/
lemma norm_frame_mulVec_le {M : ℝ} (hM : 0 ≤ M) {w : 𝔰.BesselIndex → ℂ}
    (hw : ∀ i : 𝔰.BesselIndex, ‖w i‖ ≤ M) :
    ‖WithLp.toLp 2 (p.matrix.val *ᵥ w)‖ ≤ √𝔰.r * M := by
  have h_sum : ∑ i : 𝔰.BesselIndex, ‖w i‖ ^ 2 ≤ 𝔰.r * M ^ 2 := by
    simpa using sum_le_card_nsmul univ _ _ fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
  refine (l2_opNorm_mulVec p.matrix.val (WithLp.toLp 2 w)).trans ?_
  grw [CStarRing.norm_of_mem_unitary p.mem_unitary, one_mul, EuclideanSpace.norm_eq, h_sum,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]

open Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries DiscreteSeries DiscreteSeries.IsPosition in
lemma _root_.DiscreteSeries.IsPosition.gram_eq_frameCols (hP : IsPosition ε 1 𝔰.ϱ v i₀)
    (h_norm : (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1) :
    (p.matrix.val * fromCols i₀ v)ᴴ * 𝔰.J₁ * (p.matrix.val * fromCols i₀ v) =
      (fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ * 𝔰.J₁ * fromCols 𝔰.definiteCols 𝔰.frameCols := by
  -- The columns of `i₀` and `v₁, …, v_n` have the Gram matrix of the basis of `X₀` and the frame.
  have h_entry (a b : Fin (𝔰.ϱ + 1)) :
      (vᴴ * signMatrix ε * v) a b = if a = last 𝔰.ϱ ∧ b = last 𝔰.ϱ then -1 else 0 := by
    split_ifs with hab
    · rw [hab.1, hab.2, h_norm]
    · exact hP.gram_eq_zero a b (not_and_or.1 hab)
  have h_frame : vᴴ * signMatrix ε * v = 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols := by
    simp_rw [← Matrix.ext_iff, h_entry]
    simp [mul_apply, splitGram, middleGram, forall_fin_succ', Matrix.one_apply]
  rw [gram_mul, p.gram_eq]
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols]
  rw [hP.isometry, hP.orthogonal, hP.vec_orthogonal, h_frame]
  simp [← Matrix.ext_iff, mul_apply, splitGram, middleGram, forall_fin_succ',
    Matrix.one_apply]

open Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries DiscreteSeries DiscreteSeries.IsPosition in
/-- The ordered Witt transport carrying a normalized position to the specified frame. -/
noncomputable def _root_.DiscreteSeries.IsPosition.framePoint (hP : IsPosition ε 1 𝔰.ϱ v i₀)
    (h_norm : (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1) : 𝔰.G₁ :=
  wittTransportOrdered isHermitian.eq IsHermitianInvolution.isUnit Complex.I (by simp)
    (IsPosition.positionCoordinates ε 1 v i₀ * p.matrix⁻¹.val)
    (fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ
    (List.ofFn (Fintype.equivFin (𝔰.κ ⊕ Fin (𝔰.ϱ + 1))).symm)
    (hP.gram_eq_frameCols h_norm)

open Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries DiscreteSeries DiscreteSeries.IsPosition in
/-- Take a position (`IsPosition`) of `H = U(X₀)` in `U(ε)`: independent vectors `v₁, …, v_n` (the
columns of `v`) whose products for the form `signMatrix ε` vanish except that of `v_n` with itself,
and an isometry `i₀` of `X₀` into their orthogonal complement. Let `v_n` have norm `-1`. Let
`w 0 = v₁, …, w (n - 1) = v_n` continue to a sequence such that `w 0, …, w (2 n - 2)` have entries
of modulus at most `M ≥ 1`, and the product of `w a` and `w b` is `0` for `a + b < 2 n - 2` and `-1`
for `a + b = 2 n - 2`. With `x = hP.framePoint h_norm` and `p` the frame of signs `ε`,
`x p` takes `i₀` to the inclusion of `X₀` and `v₁, …, v_n` to `e₁, …, e_ϱ, z`.
The length `besselLength x`, the infimum of `‖s x‖ + 1` in the Bessel group, is at most `8 n √r M`. -/
lemma _root_.DiscreteSeries.IsPosition.framePoint_spec (hP : IsPosition ε 1 𝔰.ϱ v i₀)
    (h_norm : (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1) {M : ℝ} (hM : 1 ≤ M)
    {w : ℕ → 𝔰.BesselIndex → ℂ} (hw : ∀ a : Fin (𝔰.ϱ + 1), w a = v.col a)
    (hw_le : ∀ a ≤ 2 * 𝔰.ϱ, ∀ i : 𝔰.BesselIndex, ‖w a i‖ ≤ M)
    (hw_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      star (w a) ⬝ᵥ signMatrix ε *ᵥ w b = if a + b = 2 * 𝔰.ϱ then -1 else 0) :
    let x := hP.framePoint h_norm
    (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧
      (x.val * p.matrix).val * v = 𝔰.frameCols ∧
      besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M) := by
  -- Extend the matching of the two frames in the order of their finite column indices.
  let X := p.matrix.val * fromCols i₀ v
  let Y := fromCols 𝔰.definiteCols 𝔰.frameCols
  let L := IsPosition.positionCoordinates ε 1 v i₀ * p.matrix⁻¹.val
  have h_indep : L * X = 1 := by
    change (IsPosition.positionCoordinates ε 1 v i₀ * p.matrix⁻¹.val) * (_ * _) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ p.matrix.val, Units.inv_mul, Matrix.one_mul,
      hP.positionCoordinates_mul]
  have h_indep' : Yᴴ * Y = 1 := by
    simp [Y, ← Matrix.ext_iff, mul_apply, Matrix.one_apply, forall_fin_succ', eq_comm]
  let e := Fintype.equivFin (𝔰.κ ⊕ Fin (𝔰.ϱ + 1))
  let order := List.ofFn e.symm
  have hI : IsUnit (Complex.I - star Complex.I) := by simp
  let x := hP.framePoint h_norm
  have h_gram := hP.gram_eq_frameCols (p := p) h_norm
  have hx : x.val.val * (p.matrix.val * fromCols i₀ v) = fromCols 𝔰.definiteCols 𝔰.frameCols :=
    wittTransportOrdered_mul isHermitian.eq IsHermitianInvolution.isUnit Complex.I hI h_indep h_indep'
      order (List.nodup_ofFn.2 e.symm.injective) (fun i ↦ List.mem_ofFn.2 ⟨e i, e.symm_apply_apply i⟩)
      h_gram
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_fromCols, fromCols_ext_iff] at hx
  obtain ⟨hx_isometry, hx_frame⟩ := hx
  refine ⟨hx_isometry, hx_frame, ?_⟩
  -- For `a ≤ 2 n - 2` the vectors `p (w a)` have length at most `√r M`, and their products for
  -- `J₁` are those of the `w a` for `signMatrix ε`.
  have h_vec (a : Fin (𝔰.ϱ + 1)) : frameVector x a = WithLp.toLp 2 (p.matrix.val *ᵥ w a) := by
    have h_inv : x⁻¹.val.val * 𝔰.frameCols = p.matrix.val * v := by
      simp [← hx_frame, ← Matrix.mul_assoc]
    ext i
    rw [hw]
    exact (congrFun₂ (mul_inclMatrix x⁻¹.val.val 𝔰.besselFrame) i a).symm.trans
      (congrFun₂ h_inv i a)
  have h_form (a b : ℕ) (hab : a + b ≤ 2 * 𝔰.ϱ) :
      star (p.matrix.val *ᵥ w a) ⬝ᵥ 𝔰.J₁ *ᵥ (p.matrix.val *ᵥ w b) =
        if a + b = 2 * 𝔰.ϱ then -1 else 0 := by
    rw [← hw_dual a b hab, ← p.gram_eq, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (star (w a)), ← star_mulVec]
  have h_rank : 1 ≤ √(𝔰.r : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  exact_mod_cast besselLength_le_of_dual x (one_le_mul_of_one_le_of_one_le h_rank hM)
    (fun a : ℕ ↦ WithLp.toLp 2 (p.matrix.val *ᵥ w a)) h_vec
    (fun a ha ↦ norm_frame_mulVec_le (zero_le_one.trans hM) (hw_le a ha))
    fun a b hab ↦ (dotProduct_comm _ _).trans (h_form a b hab)

section Point

variable {x : 𝔰.G₁}

/-- If `x p` takes the columns of `v` to the frame, then its first ϱ columns `initCols v` are the
images of `e₁, …, e_ϱ`, the columns of `isotropicCols`, under the inverse of `x p`. -/
lemma initCols_eq_of_frame (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    initCols v = (x.val * p.matrix)⁻¹.val * 𝔰.isotropicCols := by
  have h_isotropic : (x.val * p.matrix).val * initCols v = 𝔰.isotropicCols := by
    ext i a
    calc ((x.val * p.matrix).val * initCols v) i a
      _ = ((x.val * p.matrix).val * v) i a.castSucc := rfl
      _ = 𝔰.frameCols i a.castSucc := congrFun₂ h_frame i a.castSucc
      _ = 𝔰.isotropicCols i a := by simp [Matrix.one_apply]
  rw [← h_isotropic, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- At a point `x` such that `x p` sends the columns `v₁, …, v_{ϱ+1}` of `v` to the frame
`frameCols`, `x⁻¹ s x - 1` lowers the flag of the `v_j` (`LowersFlag`: it maps the span of the first
`j` into that of the first `j - 1`). The sum of the coefficients of `v_j` in the image of `v_{j+1}`
is `simpleRootSum` of the `G₁` component of `s`. -/
lemma lowersFlag_besselPairHom (s : 𝔰.besselGraph)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    LowersFlag 𝔰.ϱ v (subOnePair (besselPairHom x) s).fst (simpleRootSum s.val.fst) := by
  let N := frameLoweringMatrix s
  obtain ⟨hN, h_eq, h_sum⟩ := frameLoweringMatrix_spec s
  refine ⟨N, hN, ?_, h_sum⟩
  rw [subOnePair_besselPairHom_fst, Matrix.mul_assoc, h_frame, Matrix.mul_assoc, h_eq,
    initCols_eq_of_frame h_frame, Matrix.mul_assoc]

/-- Take a point `x` such that `x p` takes `i₀` to `definiteCols` and takes the columns of `v` to
`frameCols`. Then every `s` in `besselGraph` (the group `R`) satisfies `InducesOn` for the two
components of `subOnePair (besselPairHom x) s`. That is, `x⁻¹ s x` acts by the image of `s` in `H`
on the image of `i₀`, modulo the span of `v₁, …, v_ϱ`. -/
lemma inducesOn_besselPairHom (s : 𝔰.besselGraph)
    (h_isometry : (x.val * p.matrix).val * i₀ = 𝔰.definiteCols)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    InducesOn 𝔰.ϱ v i₀ (subOnePair (besselPairHom x) s).fst
      (subOnePair (besselPairHom (ε := ε) x) s).snd := by
  have h_inv : (x.val * p.matrix)⁻¹.val * 𝔰.definiteCols = i₀ := by
    rw [← h_isometry, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hC := definiteColumnBlock_spec s
  refine ⟨definiteColumnBlock s, ?_⟩
  rw [subOnePair_besselPairHom_fst, subOnePair_besselPairHom_snd, Matrix.mul_assoc, h_isometry,
    Matrix.mul_assoc, hC, initCols_eq_of_frame h_frame, Matrix.mul_add, ← Matrix.mul_assoc, h_inv,
    Matrix.mul_assoc]

/-- Conjugating a position-group element back to the given frame makes it a Bessel element. -/
lemma positionGroup_conj_mem_besselS (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols)
    {g : USign ε} (hg : g ∈ positionGroup ε v) :
    x * frameEquiv.symm g * x⁻¹ ∈ besselS := by
  let g₁ := x * frameEquiv.symm g * x⁻¹
  have hg₁ : frameEquiv (x⁻¹ * g₁ * x) = g := by simp [g₁, mul_assoc]
  have h_conj : (g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1 =
      (x.val * p.matrix).val * ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix)⁻¹.val := by
    simp [← hg₁, frameEquiv, U.conj, mul_sub, sub_mul, mul_assoc]
  obtain ⟨σ, N, hN_tri, hN, -⟩ := hg
  have h_lowers : ((g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
      𝔰.isotropicCols * N := by
    rw [h_conj, ← h_frame, ← Matrix.mul_assoc, Units.inv_mul_cancel_right, Matrix.mul_assoc, hN,
      initCols_eq_of_frame h_frame, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  exact mem_besselS_of_frameLowering hN_tri h_lowers

/-- The position-group element in frame coordinates and the unitary factor of its conjugate. -/
def positionBesselGraphPair (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols)
    {g : USign ε} (hg : g ∈ positionGroup ε v) : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) :=
  besselGraphPair (positionGroup_conj_mem_besselS h_frame hg)

lemma positionBesselGraphPair_mem (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols)
    {g : USign ε} (hg : g ∈ positionGroup ε v) : positionBesselGraphPair h_frame hg ∈ 𝔰.besselGraph :=
  besselGraphPair_mem (positionGroup_conj_mem_besselS h_frame hg)

/-- In the sign frame the first component of the constructed pair is the original element. -/
lemma besselPairHom_positionBesselGraphPair_fst
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) {g : USign ε} (hg : g ∈ positionGroup ε v) :
    (besselPairHom x ⟨positionBesselGraphPair h_frame hg, positionBesselGraphPair_mem h_frame hg⟩).fst =
      g := by
  simp [besselPairHom, positionBesselGraphPair, besselGraphPair, mul_assoc]

end Point

/-- The bound `8 n √r M` of `IsPosition.framePoint_spec` at
`M = (3 B + a) ^ (2 n)` is at most `b ^ (5 n)` when `1 ≤ B`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`. -/
lemma mul_sqrt_mul_pow_le_pow {B b : ℝ} {a : ℕ} (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) :
    8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) ≤ b ^ (5 * 𝔰.n) := by
  have hr : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 Fintype.card_pos
  have hb_one : 1 ≤ b := by nlinarith [Nat.one_le_cast (α := ℝ).2 (Nat.le_add_left 1 𝔰.ϱ)]
  calc _ ≤ 8 * 𝔰.n * (𝔰.r * (b ^ 2) ^ (2 * 𝔰.ϱ + 2)) := by
        gcongr
        exact Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ hr two_ne_zero⟩
    _ = 8 * 𝔰.n * 𝔰.r * b ^ (4 * (𝔰.ϱ + 1)) := by ring
    _ ≤ b * b ^ (4 * (𝔰.ϱ + 1)) := by gcongr
    _ ≤ b ^ (5 * 𝔰.n) := (pow_succ' b _).ge.trans (pow_le_pow_right₀ hb_one (by lia))

open Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries DiscreteSeries DiscreteSeries.IsSteep in
open scoped Classical in
omit p in
lemma _root_.DiscreteSeries.IsSteep.stationaryBesselMatrices_spec {X : Type} {l : HCParam ε}
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B : ℝ}
    {a : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) :
    let e' := ((Equiv.refl X).sumCongr finOneEquiv).trans τ
    let v := stationaryVectors l u e e' 𝔰.ϱ
    let i₀ := stationaryIsometry l u e e'
    IsStationary l u e e' 𝔰.ϱ v i₀ ∧
      (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1 ∧
      ∀ c : ℕ, c ≤ 2 * 𝔰.ϱ → ∀ i : 𝔰.BesselIndex,
        ‖(intDiagonal l.lowestKType ^ c *ᵥ v.col 0) i‖ ≤
          (3 * B + a) ^ (2 * 𝔰.ϱ + 2) := by
  classical
  -- The stationary position with `n` vectors, where the weight of `u` lies in `[0, a]`; there are
  -- `2 n` coordinates of `G₁` and one coordinate of `H` outside `X`.
  let e' : X ⊕ Fin 1 ≃ 𝔰.κ := ((Equiv.refl X).sumCongr finOneEquiv).trans τ
  have hX_sign (y : X) : (1 : 𝔰.κ → ℤˣ) (e' (Sum.inl y)) = 1 := Pi.one_apply _
  have hX_zero (y : X) : u.lowestKType (e' (Sum.inl y)) = 0 := by simp [e', ha]
  let v := stationaryVectors l u e e' 𝔰.ϱ
  let i₀ := stationaryIsometry l u e e'
  obtain ⟨hP, h_norm, -, -, h_pow_le⟩ :=
    h_steep.stationaryMatrices_spec (k := u) (e' := e') (d := 𝔰.ϱ) (B' := a) hB (by omega) hX_sign
      hX_zero (by simp) (Subsingleton.strictMono _) a.cast_nonneg (by simp [e', ha])
  exact ⟨hP, by simpa using h_norm, h_pow_le⟩

open Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries DiscreteSeries DiscreteSeries.IsSteep in
open scoped Classical in
/-- The Bessel point at the stationary position determined by the two parameters. -/
noncomputable def _root_.DiscreteSeries.IsSteep.stationaryBesselPoint {X : Type} {l : HCParam ε}
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B : ℝ}
    {a : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) : 𝔰.G₁ :=
  (h_steep.stationaryBesselMatrices_spec τ ha hB).1.toIsPosition.framePoint
    (h_steep.stationaryBesselMatrices_spec τ ha hB).2.1

open Analysis.DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries DiscreteSeries DiscreteSeries.IsSteep in
/-- Split the coordinates of `G₁` into `X` and `2 n` more (by `e`), and those of `H` into `X` and
one more (by `τ`). Let the parameter `l` of `U(ε)` be steep with bound `B ≥ 1` (its lowest `K`-type
has weight `0` on `X` and decreasing weight in `[-3 B, -B]` on the others, where the signs
alternate), and let the lowest `K`-type of the parameter `u` of `H` have weight `a` at the last
coordinate and `0` on `X`. Let both parameters have entries of modulus at most `L` and large gap
(`HasLargeGap`: for `2λ` with `N` coordinates, entries of `λ` at coordinates of opposite sign differ
by at least `500 N³ + excess`), where `10 ^ 30 ((r + k)² log β)³ ≤ excess`. If `10 ^ 12 ≤ β`,
`r + k + L ≤ β`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`, the stationary Bessel point `x` has length
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in `R`, at most `b ^ (5 n)`, and
the volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R` is at most `β ^ (20 (r + k)²)` times the modulus of the
period. The period is the integral over `s` in `R`, with image `t` in `H`, of `c_l(x⁻¹ s x)` times
the conjugate of `c_u(t)` times `exp (conj σ - σ)`. Here `c_l = l.dsCoeff` and `c_u = u.dsCoeff` are
the discrete series coefficients, and `σ = simpleRootSum s` is the sum of the entries of `s` just
above the diagonal on the frame `e₁, …, e_ϱ, z`. -/
theorem _root_.DiscreteSeries.IsSteep.stationaryBesselPoint_spec {X : Type} {l : HCParam ε}
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b β : ℝ}
    {a L excess : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2) (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b)
    (hl : l.HasLargeGap excess) (hu : u.HasLargeGap excess)
    (hL : ∀ i : 𝔰.BesselIndex, |l i| ≤ L) (hK : ∀ i : 𝔰.κ, |u i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : 𝔰.r + 𝔰.k + L ≤ β)
    (h_excess : 10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess) :
    let x := h_steep.stationaryBesselPoint τ ha hB
    besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      𝔰.besselGraphMeasure.real
          {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
        β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
          ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
            (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
            ∂𝔰.besselGraphMeasure‖ := by
  classical
  have : 𝔰.besselGraphMeasure.IsMulRightInvariant := 𝔰.besselGraphMeasure_isMulRightInvariant
  have : IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure :=
    𝔰.besselGraphMeasure_finiteOnCompacts
  have : Nonempty 𝔰.κ := ⟨τ (Sum.inr ())⟩
  let e' : X ⊕ Fin 1 ≃ 𝔰.κ := ((Equiv.refl X).sumCongr finOneEquiv).trans τ
  have hX_sign (y : X) : (1 : 𝔰.κ → ℤˣ) (e' (Sum.inl y)) = 1 := Pi.one_apply _
  have hX_zero (y : X) : u.lowestKType (e' (Sum.inl y)) = 0 := by simp [e', ha]
  obtain ⟨hP, h_norm, h_pow_le⟩ := h_steep.stationaryBesselMatrices_spec τ ha hB
  let x := h_steep.stationaryBesselPoint τ ha hB
  have h_one_le : 1 ≤ 3 * B + a := by linarith [a.cast_nonneg (α := ℝ)]
  obtain ⟨h_isometry, h_frame, h_len⟩ :=
    hP.toIsPosition.framePoint_spec h_norm (one_le_pow₀ h_one_le)
      hP.pow_mulVec_col_zero h_pow_le fun c c' hc ↦ by rw [hP.gram_pow_mulVec hc, h_norm]
  refine ⟨h_len.trans (mul_sqrt_mul_pow_le_pow hB hb hb_rank), ?_⟩
  -- The group of the position is `x⁻¹ R x`. The period over it bounds the volume of the set where
  -- both components have norm at most `β + 1`.
  let Large : Set 𝔰.besselGraph := {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ β + 1 ∧
      ‖((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ)‖ ≤ β + 1}
  have h_period : 𝔰.besselGraphMeasure Large ≤ ENNReal.ofReal (β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
      ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :=
    hP.period_lower_bound_of_surjective h_steep hB hX_sign hX_zero (by simp [ha, ite_nonneg])
      (by simp) hl hu hL hK hβ h_rank h_excess 𝔰.besselGraphMeasure
      (isProperMap_besselPairHom_fst x)
      (fun _ hg ↦ ⟨⟨positionBesselGraphPair h_frame hg, positionBesselGraphPair_mem h_frame hg⟩,
        besselPairHom_positionBesselGraphPair_fst h_frame hg⟩)
      (lowersFlag_besselPairHom · h_frame) (inducesOn_besselPairHom · h_isometry h_frame)
  -- This set contains the unit ball, as `H` is compact.
  have h_ball : {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ⊆
      Large := by
    have hβ_one : 1 ≤ β := le_trans (by norm_num) hβ
    refine fun s hs ↦ ⟨(norm_le_insert' _ 1).trans (add_le_add (norm_one.trans_le hβ_one) hs), ?_⟩
    rw [besselPairHom_snd_val, CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.val.snd)]
    linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono h_ball).trans h_period)

end DiscreteSeries

end PoincareMap

end
