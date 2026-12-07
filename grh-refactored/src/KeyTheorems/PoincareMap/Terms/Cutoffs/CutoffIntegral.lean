module

public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeKernelBounds
public import KeyTheorems.PoincareMap.Terms.Cutoffs.ClassUnipotentCoordinates

/-!
# The integral of a class cutoff

A box of free entries and imaginary entries meets every class unipotent
orbit once. Its volume is the product of the covolumes of explicit
lattices and gives the integral of the cutoff. The general lemmas on right translation and
averaging apply to any cutoff whose translates under a countable group sum to one.

## Relation to the literature

Source: new. The integral of a class cutoff in the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap

open MeasureTheory ENNReal

/-- On a unimodular group `G`, let a countable group `Γ` act on the left through `i`, let `p` be a
cutoff, that is, a function whose translates under `Γ` sum to one, and let `F` be invariant under
`Γ`. The integral of `F` against `p` does not change when `F` is translated on the right. -/
lemma lintegral_cutoff_mul_eq_mul_right {G Γ : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Group Γ] [Countable Γ] (ν : Measure G) [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal} (p_meas : Measurable p)
    (F_meas : Measurable F) (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (t : G) :
    ∫⁻ u : G, p u * F u ∂ν = ∫⁻ u : G, F (u * t) * p u ∂ν := by
  -- Translate by `t`, insert the sum of the translates of `p` at `u`, substitute `u ↦ i k * u` in
  -- the `k`-th term and sum the first factor `p` over `k`.
  have p_sum_inv (u : G) : ∑' k : Γ, p ((i k)⁻¹ * u) = 1 := by
    simpa [p_sum] using (Equiv.inv Γ).tsum_eq fun k ↦ p (i k * u)
  calc
    _ = ∫⁻ u, p (u * t) * F (u * t) ∂ν := (lintegral_mul_right_eq_self _ t).symm
    _ = ∑' k : Γ, ∫⁻ u, p (u * t) * F (u * t) * p ((i k)⁻¹ * u) ∂ν := by
      simp (disch := fun_prop) [← lintegral_tsum, ENNReal.tsum_mul_left, p_sum_inv]
    _ = ∑' k : Γ, ∫⁻ u, p (i k * (u * t)) * (F (u * t) * p u) ∂ν := by
      refine tsum_congr fun k ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (i k)]
      simp only [mul_assoc, F_inv, inv_mul_cancel_left]
    _ = _ := by simp (disch := fun_prop) [← lintegral_tsum, ENNReal.tsum_mul_right, p_sum]

/-- On a unimodular group `G`, let `p` be a cutoff for a countable group `Γ` acting on the left
through `i` and let `F` be invariant under `Γ`. If the mean of `F (u * t x)` over `x ∈ B` is at most
`C` for all `u`, then the integral of `F` against `p` is at most `C` times that of `p`. -/
lemma lintegral_cutoff_mul_le_of_average {G Γ Y : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [Group Γ] [Countable Γ] [MeasurableSpace Y] (ν : Measure G) [SFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal}
    (p_meas : Measurable p) (F_meas : Measurable F) (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (m : Measure Y) [SFinite m]
    {t : Y → G} (t_meas : Measurable t) {B : Set Y} (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤)
    {C : ENNReal} (h_bound : ∀ u : G, ∫⁻ x in B, F (u * t x) ∂m ≤ m B * C) :
    ∫⁻ u, p u * F u ∂ν ≤ ∫⁻ u, C * p u ∂ν := by
  rw [← ENNReal.mul_le_mul_iff_right h_pos h_finite]
  calc
    _ = ∫⁻ _ in B, ∫⁻ u, p u * F u ∂ν ∂m := by rw [setLIntegral_const, mul_comm]
    _ = ∫⁻ x in B, ∫⁻ u, F (u * t x) * p u ∂ν ∂m := by
      simp only [← lintegral_cutoff_mul_eq_mul_right ν i p_meas F_meas p_sum F_inv]
    _ = ∫⁻ u, (∫⁻ x in B, F (u * t x) ∂m) * p u ∂ν := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      simp (disch := fun_prop) only [lintegral_mul_const]
    _ ≤ ∫⁻ u, m B * C * p u ∂ν := lintegral_mono fun u ↦ mul_le_mul_left (h_bound u) (p u)
    _ = _ := by simp only [mul_assoc, lintegral_const_mul' _ _ h_finite]

end PoincareMap

section UnipotentCovolume

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField MeasureTheory Matrix Complex Finset RealPlace Sum ENNReal Function Fintype

attribute [local simp] BesselIndex.level frameScaleSq

attribute [local grind] IsFreeEntry

section Coordinates

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

section Lattices

/-! In this section `c` is a class and e_a is a row; `S` is admissible unless this is omitted. -/

open scoped Classical

variable [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]

/-- The transpose of the square block of the lattice basis `classBasis c` on the free columns
(`IsFreeEntry`) of the row e_a, as an invertible matrix. -/
noncomputable def freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    GL {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} (𝔸f E) :=
  .mk'' ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ <| by
    let M := middleClassBlock c
    obtain ⟨h_basis, -⟩ := middleClassBlock_spec c
    simp [det_toSquareBlockProp_isFreeEntry h_basis]

omit [S.HasLevelAndSizeBounds] in
lemma freeBlock_mulVec (c : S.Classes) (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → 𝔸f E)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((freeBlock c a).val *ᵥ l ∘ Subtype.val) j = (l ᵥ* (classBasis c).val) j := by
  let M := middleClassBlock c
  obtain ⟨h_basis, -⟩ := middleClassBlock_spec c
  exact transpose_toSquareBlockProp_mulVec h_basis a l j

omit [S.HasLevelAndSizeBounds] in
lemma genIndex_det_freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    genIndex (freeBlock c a).val.det = 1 / S.N ^ numInfPlaces E := by
  let M := middleClassBlock c
  obtain ⟨h_basis, h_index⟩ := middleClassBlock_spec c
  rw [← h_index, freeBlock, GeneralLinearGroup.val_mk'', det_transpose,
    det_toSquareBlockProp_isFreeEntry h_basis, h_basis]
  simp

omit [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] in
variable (S) in
/-- For each `a`, the scales `S.M / S.basisScale v (inl a) * S.basisScale v j` are nonzero for all
infinite places `v` and all `j` with `IsFreeEntry (a, j)`. Here `inl a` indexes the basis vector
e_a. So this family of scales is a unit. -/
lemma isUnit_basisScale_ratio (a : Fin 𝔰.ϱ) :
    IsUnit fun (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) ↦
      (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j := by
  simp [Nat.Prime.ne_zero, Pi.isUnit_iff]

/-- The lattice of free entries of the row e_a for the class `c`: the vectors with entries
`S.M / S.basisScale v e_a * S.basisScale v j * Φ v (x j)`, for the rational vectors `x` on the free
columns `j` such that `freeBlock c a *ᵥ x` is integral. Here `S.basisScale v j` is the scale of the
basis vector `j` at the infinite place `v`, and `Φ v` is the chosen complex embedding at `v`. -/
noncomputable def freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    AddSubmonoid ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) :=
  (Variety.classLattice (freeBlock c a)⁻¹ ⊥
    (ContinuousLinearEquiv.smulLeft (isUnit_basisScale_ratio S a).unit)).toAddSubmonoid

/-- The basis parallelotope of the free coordinates of row `a`. -/
noncomputable def freeLatticeDomain (c : S.Classes) (a : Fin 𝔰.ϱ) :
    Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) :=
  let L := Variety.classLattice (freeBlock c a)⁻¹ ⊥
    (ContinuousLinearEquiv.smulLeft (isUnit_basisScale_ratio S a).unit)
  classLatticeDomain ((Module.finBasis ℤ L).ofZLatticeBasis ℝ)

omit [S.HasLevelAndSizeBounds] in
/-- The free row domain has the specified volume and has one translate per lattice class. -/
lemma freeLatticeDomain_spec (c : S.Classes) (a : Fin 𝔰.ϱ) :
    let F := freeLatticeDomain c a
    MeasurableSet F ∧
      volume.real F = ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) ∧
      ∀ x : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ,
        ∃! l : freeLattice c a, l.val + x ∈ F := by
  let h_scale := isUnit_basisScale_ratio S a
  let L := Variety.classLattice (freeBlock c a)⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft h_scale.unit)
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ
  obtain ⟨h_meas, h_vol, h_fund⟩ :=
    classLatticeDomain_spec _ h_scale (freeBlock c a) b (Module.Basis.ofZLatticeBasis_span ..)
  refine ⟨h_meas, ?_, h_fund⟩
  change volume.real (classLatticeDomain b) = _
  rw [h_vol, genIndex_det_freeBlock, prod_norm_basisScale_sq_div_eq]

omit [S.HasLevelAndSizeBounds] in
/-- Let `E` contain a primitive 5040th root of unity. The free entries
(`IsFreeEntry`) of the row e_a of the real image of any `γ ∈ S.classUnipotent c` lie in
`freeLattice c a`, the lattice of rescaled rational vectors `x` on the free columns with
`freeBlock c a *ᵥ x` integral. -/
lemma rowCoords_fst_mem_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c) :
    freeRowCoords (classUnipotentToInf c γ) a ∈ freeLattice c a := by
  let row : 𝔰.BesselIndex → 𝔸f E :=
    finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a)
  have h_int (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
      ((freeBlock c a).val *ᵥ row ∘ Subtype.val) j ∈ Ô E := by
    simpa only [freeBlock_mulVec] using classUnipotent_sub_one_div_M_row_integral γ a j
  refine ⟨_, torsionClass_eq_zero.2 h_int, ?_⟩
  have hM : (S.M : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
  simp [funext_iff, mul_assoc, freeRowCoords, coe_classUnipotentToInf_apply,
    inl_ne_coe_isFreeEntry, field, -Nat.cast_mul]

omit [S.HasLevelAndSizeBounds] in
/-- Let `E` contain a primitive 5040th root of unity. Fix a class `c` and a row e_a; its free columns (`IsFreeEntry`) are e_b and e*_b with b > a and the middle block. Let
`l` lie in `freeLattice c a`: its entries are the rescaled complex embeddings of a rational vector
`x` on the free columns with `freeBlock c a *ᵥ x` integral, `freeBlock c a` being the transposed
block of the lattice basis of `c` on these columns. Then `l` is the vector of free entries in the
row e_a of the real image of some `γ ∈ S.classUnipotent c`, for which all coordinates `rowCoords`
vanish in the rows e_d with d > a. -/
lemma exists_rowCoords_fst_eq (c : S.Classes) (a : Fin 𝔰.ϱ)
    {l : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ}
    (hl : l ∈ freeLattice c a) :
    ∃ γ : S.classUnipotent c,
      freeRowCoords (classUnipotentToInf c γ) a = l ∧
      (∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords (classUnipotentToInf c γ) d = 0) ∧
      ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨x, hx, hxl⟩ := hl
  let M := middleClassBlock c
  obtain ⟨h_basis, -⟩ := middleClassBlock_spec c
  rw [← extend_comp Subtype.val_injective x 0] at hx hxl
  -- `x`, extended by zero off the free positions, has integral coordinates in the lattice basis.
  have hx_int : algebraMap E (𝔸f E) ∘ extend Subtype.val x 0 ᵥ* (classBasis c).val ∈
      intVectors (Ô E) 𝔰.BesselIndex := by
    intro j
    by_cases hj : IsFreeEntry (a, j)
    · rw [← freeBlock_mulVec c a _ ⟨j, hj⟩]
      exact torsionClass_eq_zero.1 hx _
    · revert j
      simp +contextual [vecMul_fromBlocks, h_basis]
  -- In the rows e_d, γ differs from 1 only in the row e_a and the column e*_a.
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let row : 𝔰.BesselIndex → E := extend Subtype.val x 0
  have h_free (j : 𝔰.BesselIndex) (hj : ¬IsFreeEntry (a, j)) : row j = 0 :=
    extend_val_apply' (g := x) hj
  obtain ⟨h_mem, hγ⟩ :=
    classEichlerRows_spec c a h_free hx_int 0 hζ.toInteger hζ.toInteger_isPrimitiveRoot
  let γ : S.classUnipotent c :=
    ⟨S.classEichlerRows a row 0 hζ.toInteger hζ.toInteger_isPrimitiveRoot h_free, h_mem⟩
  refine ⟨γ, ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · simp [γ, row, funext_iff, mul_assoc, ← hxl, freeRowCoords, coe_classUnipotentToInf_apply, basisScale,
      field, inl_ne_coe_isFreeEntry, coe_isFreeEntry_ne_eStar, hγ]
  · have h_col (j : {j : 𝔰.BesselIndex // IsFreeEntry (d, j)}) : j.val ≠ eStar a := by grind
    simp [γ, row, funext_iff, freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ,
      h_col, hd.ne']
  · simp [γ, row, funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd.ne']

omit [S.HasLevelAndSizeBounds] in
/-- Let `E` contain a primitive 5040th root of unity. Suppose that at the place `v`, right multiplication by the image `classUnipotentToInf c γ v` of `γ ∈ S.classUnipotent c`
adds its (e_a, e*_a) entry to that of every `x` in `besselU`. Then the imaginary parts of this entry
of `classUnipotentToInf c γ` at all places form a vector `(S.M / S.frameScaleSq w a * Im Φ_w(s))_w`
for an integer `s` of `E` with `star s = -s` (`imSkewLattice`). -/
lemma rowCoords_snd_mem_imSkewLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c)
    (v : InfinitePlace E)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    imRowCoords (classUnipotentToInf c γ) a ∈
      imSkewLattice fun w : InfinitePlace E ↦ S.M / S.frameScaleSq w a := by
  -- The entry of γ at (e_a, e*_a) is `S.M` times s, with s integral and skew.
  refine ⟨IsIntegralClosure.mk' (𝓞 E) _ (isIntegral_inv_mul_apply_eStar γ a), RingOfIntegers.ext ?_,
    ?_⟩
  · simpa using star_inv_mul_apply_eStar_eq_neg γ v a h_add
  · have hM : (S.M : ℝ) ≠ 0 := by simp [Nat.Prime.ne_zero]
    simp [pow_mul', funext_iff, imRowCoords, coe_classUnipotentToInf_apply, basisScale, field,
      -Nat.cast_mul, -ofReal_div]

omit [S.HasLevelAndSizeBounds] in
/-- Let `E` contain a primitive 5040th root of unity. Fix a class `c` and a row e_a. Let `l` be a
vector `(S.M / S.frameScaleSq v a * Im Φ_v(s))_v` for an integer `s` of `E` with `star s = -s`
(`imSkewLattice`). Then `l` is the vector of imaginary parts at (e_a, e*_a) of the real image of
some `γ ∈ S.classUnipotent c` whose other coordinates `rowCoords` vanish. -/
lemma exists_rowCoords_snd_eq (c : S.Classes) (a : Fin 𝔰.ϱ) {l : InfinitePlace E → ℝ}
    (hl : l ∈ imSkewLattice fun v : InfinitePlace E ↦ S.M / S.frameScaleSq v a) :
    ∃ γ : S.classUnipotent c,
      imRowCoords (classUnipotentToInf c γ) a = l ∧
      freeRowCoords (classUnipotentToInf c γ) = 0 ∧
      ∀ d : Fin 𝔰.ϱ, d ≠ a → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨s, hs, hsl⟩ := hl
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let skew : skewAdjoint (𝓞 E) := ⟨s, hs⟩
  obtain ⟨h_mem, hγ⟩ :=
    classEichlerRows_spec c a (l := 0) (by simp) (by simp) skew hζ.toInteger hζ.toInteger_isPrimitiveRoot
  let γ : S.classUnipotent c :=
    ⟨S.classEichlerRows a 0 skew hζ.toInteger hζ.toInteger_isPrimitiveRoot (by simp), h_mem⟩
  refine ⟨γ, ?_, ?_, fun d hd ↦ ?_⟩
  · simp [γ, skew, pow_mul', funext_iff, mul_assoc, ← hsl, imRowCoords, coe_classUnipotentToInf_apply,
      basisScale, field, hγ, -ofReal_div]
  · funext d j v
    by_cases hd : d = a
    · subst hd
      simp [γ, skew, freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry,
        coe_isFreeEntry_ne_eStar, hγ]
    · simp [γ, skew, freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ, hd]
  · simp [γ, skew, funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd]

end Lattices

lemma imRowScale_ne_zero (a : Fin 𝔰.ϱ) (v : InfinitePlace E) :
    S.M / S.frameScaleSq v a ≠ 0 := by simp [Nat.Prime.ne_zero]

/-- The box for the imaginary coordinates of row `a` from the supplied imaginary unit. -/
noncomputable def imRowDomain (ι : 𝓞 E) (hι_sq : ι * ι = -1) (a : Fin 𝔰.ϱ) :
    Set (InfinitePlace E → ℝ) :=
  imSkewDomain (fun v ↦ S.M / S.frameScaleSq v a) ι hι_sq (imRowScale_ne_zero a)

open scoped Classical in
/-- Let `c` be a class with finite adelic representative h_c. The group
`S.classUnipotent c` consists of the rational unipotent `γ` with h_c⁻¹ γ h_c in the principal
congruence subgroup of level `S.M`; let `Γ` be its image in the real unipotent group 𝖴_∞. In the
basis e₁, …, e_ϱ, middle block, e*₁, …, e*_ϱ, the map `rowCoords` sends a point of 𝖴_∞ to the free
entries of each row e_a and the imaginary parts of the entries at (e_a, e*_a), at all infinite
places. Each coset `u Γ` meets the box over the measurable free and imaginary row domains exactly
once. The product of their volumes is
`S.unipotentCovolume`, which does not depend on `c`. -/
lemma rowDomains_spec [HasPrimitiveRoot5040 E]
    (c : S.Classes) (ι : 𝓞 E) (hι_sq : ι * ι = -1) (hι_star : star ι = -ι) :
    let F := freeLatticeDomain c
    let F' := imRowDomain (S := S) ι hι_sq
    (∀ a : Fin 𝔰.ϱ, MeasurableSet (F a)) ∧
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F' a)) ∧
      (∏ a : Fin 𝔰.ϱ, volume.real (F a)) * ∏ a : Fin 𝔰.ϱ, volume.real (F' a) =
        S.unipotentCovolume ∧
      ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        ∃! γ : (classUnipotentToInf c).range,
          rowCoords (u * γ.val) ∈ Set.univ.pi F ×ˢ Set.univ.pi F' := by
  intro F F'
  have hF_meas (a : Fin 𝔰.ϱ) := (freeLatticeDomain_spec c a).1
  have hF_vol (a : Fin 𝔰.ϱ) := (freeLatticeDomain_spec c a).2.1
  have hF_fund (a : Fin 𝔰.ϱ) := (freeLatticeDomain_spec c a).2.2
  have h_im (a : Fin 𝔰.ϱ) :=
    imSkewDomain_spec (fun v ↦ S.M / S.frameScaleSq v a) ι hι_sq hι_star (imRowScale_ne_zero a)
  have hF'_vol (a : Fin 𝔰.ϱ) := (h_im a).2.1
  have hF'_fund (a : Fin 𝔰.ϱ) := (h_im a).2.2
  refine ⟨hF_meas, fun a ↦ (h_im a).1, ?_, fun u ↦ ?_⟩
  · simp only [F, F', imRowDomain, hF_vol, hF'_vol, unipotentCovolume_eq_prod]
  -- The coordinates as one family: `inl a` for the free entries of the row e_a, `inr a` for the
  -- imaginary parts. The type names the additive group in which each coordinate lies.
  let coord (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) : ∀ i : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (Sum.elim (fun a ↦ .of ({j // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
        (fun _ ↦ .of (InfinitePlace E → ℝ)) i : AddGrpCat) :=
    Sum.rec (freeRowCoords u) (imRowCoords u)
  have h_coord_inj : coord.Injective := fun _ _ h ↦
    rowCoords_injective (Prod.ext (funext (congrFun h <| inl ·)) (funext (congrFun h <| inr ·)))
  have h_coord_one_inl (d : Fin 𝔰.ϱ) : coord 1 (inl d) = 0 :=
    congrFun (congrArg Prod.fst rowCoords_one) d
  have h_coord_one_inr (d : Fin 𝔰.ϱ) : coord 1 (inr d) = 0 :=
    congrFun (congrArg Prod.snd rowCoords_one) d
  -- The last rows come first; in one row the free entries come before the imaginary part.
  let deg : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → ℕ := Sum.elim (fun a ↦ 2 * a.rev) fun a ↦ 2 * a.rev + 1
  -- What the vanishing of the coordinates of lower degree means, row by row.
  have h_low_inl {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inl a) → coord x i = coord 1 i) :
      (∀ d, a < d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  have h_low_inr {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inr a) → coord x i = coord 1 i) :
      (∀ d, a ≤ d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  refine (existsUnique_congr fun _ ↦ Sum.forall).1
    (existsUnique_mul_mem_box deg coord h_coord_inj (classUnipotentToInf c).range
      (Sum.rec (freeLattice c)
        fun a ↦ (imSkewLattice fun v ↦ S.M / S.frameScaleSq v a).toAddSubmonoid)
      (Sum.rec F F') (Sum.rec hF_fund hF'_fund) ?attained ?in_lattice ?translates u)
  case translates =>
    rintro γ (a | a) h_low x
    · obtain ⟨h_free, h_im⟩ := h_low_inl h_low
      exact rowCoords_mul_fst x h_free h_im
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact funext fun v ↦ congrArg im (mul_apply_eStar_of_rowCoords h_free h_im v (x v))
  case in_lattice =>
    rintro ⟨_, γ, rfl⟩ (a | a) h_low
    · exact rowCoords_fst_mem_freeLattice c a γ
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact rowCoords_snd_mem_imSkewLattice c a γ Classical.ofNonempty
        (mul_apply_eStar_of_rowCoords h_free h_im _)
  case attained =>
    rintro (a | a) l hl
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_fst_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne h_deg
      · exact (h_free d (by grind)).trans (h_coord_one_inl d).symm
      · exact (h_im d (by grind)).trans (h_coord_one_inr d).symm
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_snd_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne -
      · exact (congrFun h_free d).trans (h_coord_one_inl d).symm
      · exact (h_im d fun hd ↦ h_ne (congrArg inr hd)).trans (h_coord_one_inr d).symm

end Coordinates

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. For every class `c`
and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real
unipotent group 𝖴_∞, for the product of the Haar measures `MatrixAlgebra.Shape.besselHaar`, is the number
`S.unipotentCovolume`, which depends neither on `c` nor on `y`.

A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in
place of Tate's self-dual measures. -/
lemma lintegral_classCutoff_eq_unipotentCovolume {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰) (c : S.Classes) [S.HasLevelAndSizeBounds]
    (y : InfinitePlace E → 𝔰.G₁) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      .ofReal S.unipotentCovolume := by
  classical
  -- The integral is the measure of a box that meets each coset of `S.classUnipotent c` once.
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let ι := HasPrimitiveRoot5040.fourthRoot hζ.toInteger
  obtain ⟨hι_sq, hι_star⟩ : ι * ι = -1 ∧ star ι = -ι :=
    HasPrimitiveRoot5040.fourthRoot_spec hζ.toInteger_isPrimitiveRoot
  let F := freeLatticeDomain c
  let F' := imRowDomain (S := S) ι hι_sq
  obtain ⟨hF_meas, hF'_meas, h_vol, h_unique⟩ := rowDomains_spec c ι hι_sq hι_star
  have h_box : MeasurableSet (Set.univ.pi F ×ˢ Set.univ.pi F') :=
    (MeasurableSet.univ_pi hF_meas).prod (.univ_pi hF'_meas)
  have h_real : ((∏ a, volume (F a)) * ∏ a, volume (F' a)).toReal = S.unipotentCovolume := by
    simp [F, F', ← h_vol, measureReal_def]
  rw [lintegral_classCutoff_eq_measure c y (measurePreserving_rowCoords.measurable h_box) h_unique,
    measurePreserving_rowCoords.measure_preimage h_box.nullMeasurableSet, Measure.prod_prod,
    volume_pi_pi, volume_pi_pi, ← h_real, ofReal_toReal]
  -- An infinite measure would have real value 0, but `S.unipotentCovolume` is positive.
  exact fun h_top ↦ S.unipotentCovolume_pos.ne (by simpa [h_top] using h_real)

end PoincareMap.BesselSeriesData

end UnipotentCovolume
