module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.UnipotentHaarMeasure
public import KeyTheorems.PoincareMap.Terms.Cutoffs.Packing

/-!
# Row coordinates of a class unipotent group

Use the free entries and the imaginary part of the last entry of each row.
The coordinate map preserves product Haar measure. Right translation is
additive in each coordinate when the preceding coordinates vanish.

## Relation to the literature

Source: new. Row coordinates of the class unipotent groups of the Poincaré map estimate, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

section UnipotentCovolume

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField MeasureTheory Matrix Complex Finset RealPlace Sum ENNReal Function Fintype

-- Keeps definitional checks from unfolding the finite sums.
/-- Additivity of an entry in the row of e_a, for x and u in the Bessel unipotent group of G₁. Let
the column j be e*_a or free for the row (`IsFreeEntry`: e_b or e*_b with b > a, or a column of the
middle block). If the free entries of u vanish in the rows e_b with b > a and in the row e_b with
j = e*_b, and the entries of u at (e_b, e*_b), b > a, are real, then the (e_a, j) entry of x·u is
the sum of those of u and x. -/
lemma besselU_mul_apply_eq_add {𝔰 : Shape} (x u : (𝔰.middleGram (1 : ℂ)).besselU) {a : Fin 𝔰.ϱ}
    {j : 𝔰.BesselIndex} (hj : j = eStar a ∨ IsFreeEntry (a, j))
    (h_im : ∀ b : Fin 𝔰.ϱ, a < b →
      ((u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) (eStar b)).im = 0)
    (h_zero : ∀ (b : Fin 𝔰.ϱ) (k : 𝔰.BesselIndex), a < b ∨ j = eStar b → IsFreeEntry (b, k) →
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) k = 0) :
    (↑(x * u) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j =
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j := by
  set X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑x with hX
  set U' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑u with hU'
  -- It suffices that ((X − 1)(U' − 1))(e_a, j) = 0, and this holds term by term.
  suffices h_prod : ((X - 1) * (U' - 1)) (inl a) j = 0 by
    have h_ne : inl a ≠ j := by grind [IsFreeEntry]
    simpa [hX, hU', Matrix.one_apply, h_ne, sub_eq_iff_eq_add', mul_sub, sub_mul] using h_prod
  -- Outside the columns e*_d, the rows of U' that matter below are those of 1.
  have h_row (k l : 𝔰.BesselIndex) (hk : ∀ b, k = inl b → a < b ∨ j = eStar b)
      (hl : ∀ d, l ≠ eStar d) : U' k l = if k = l then 1 else 0 := by
    have h_low (hkl : BesselIndex.level l ≤ BesselIndex.level k) :
        U' k l = if k = l then 1 else 0 := mem_besselU.1 u.2 k l hkl
    rcases k with b | i | b <;> rcases l with b' | i' | b' <;>
      simp only [BesselIndex.level, elim_inl, elim_inr] at h_low <;>
      grind [IsFreeEntry]
  refine sum_eq_zero fun k _ ↦ mul_eq_zero.2 ?_
  by_cases hk : BesselIndex.level k ≤ BesselIndex.level (inl a : 𝔰.BesselIndex)
  · exact .inl (sub_eq_zero.2 (mem_besselU.1 x.2 _ k hk))
  -- Here k has higher level than e_a, and we show that U'(k, j) is the entry of 1.
  refine .inr (sub_eq_zero.2 ?_)
  have hk_row (b : Fin 𝔰.ϱ) (hb : k = inl b) : a < b ∨ j = eStar b :=
    .inl (by simpa [hb, BesselIndex.level] using hk)
  by_cases! hj_star : ∀ d, j ≠ eStar d
  · exact h_row k j hk_row hj_star
  obtain ⟨c, rfl⟩ := hj_star
  -- In the column e*_c use U' · (J U'ᴴ J) = 1.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  have h_inv : U' * (J * U'ᴴ * J) = 1 := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self u.1]
    exact u.1.1.mul_inv
  have h_unitary : ∑ d, U' k (inl d) * starRingEnd ℂ (U' (inl c) (eStar d)) + U' k (eStar c) =
      if k = eStar c then 1 else 0 := by
    simpa [Matrix.one_apply, J, Shape.Form.splitGram, h_row (inl c), Matrix.mul_apply] using
      congrFun₂ h_inv k (eStar c)
  have h_col (d : Fin 𝔰.ϱ) : U' k (inl d) = if k = inl d then 1 else 0 :=
    h_row k _ hk_row (by simp)
  rcases k with d | i | d
  · -- For c ≠ d one of the two entries is free, hence zero; for c = d the entry is real.
    have h_skew : starRingEnd ℂ (U' (inl c) (eStar d)) + U' (inl d) (eStar c) = 0 := by
      simpa [h_col] using h_unitary
    have had : a < d := by simpa [BesselIndex.level] using hk
    suffices U' (inl d) (eStar c) = 0 by simpa
    grind [conj_eq_iff_im, IsFreeEntry]
  · simpa [h_col] using h_unitary
  · simpa [h_col, Matrix.one_apply] using h_unitary

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The basis matrix
`classBasis c` of the lattice of the class `c` differs from the identity only in its middle block
`M`, and the generalised index (`genIndex`, the inverse Haar modulus) of `det M` is `N ^ (-f)`.
Here `N = S.N` is the prime `π π̄` of `S` and `f` is the number of infinite places of `E`. -/
noncomputable def middleClassBlock {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} (c : S.Classes) :
    Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex (𝔸f E) := (classBasis c).val.toBlocks₂₂.toBlocks₁₁

/-- Block decomposition and index from `exists_classBasis_eq_fromBlocks` for the displayed middle block. -/
lemma middleClassBlock_spec {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} (c : S.Classes) [S.HasLevelAndSizeBounds] :
    (classBasis c).val = fromBlocks 1 0 0 (fromBlocks (middleClassBlock c) 0 0 1) ∧
      genIndex (middleClassBlock c).det = 1 / S.N ^ numInfPlaces E := by
  let M := (classBasis c).val.toBlocks₂₂.toBlocks₁₁
  change _ = fromBlocks 1 0 0 (fromBlocks M 0 0 1) ∧ genIndex M.det = _
  constructor
  · simp [M, Matrix.fromBlocks_multiply, classBasis, toBesselH, besselLatticeBasis]
  -- det M is the determinant of the unitary representative of c over the conjugate of `S.piN`.
  -- Apply `genIndex` to the unitarity relation and to `piN_mul_star`, and take positive square
  -- roots.
  have h_unitary : genIndex c.out.val.val.det = 1 := by
    have h_sq : genIndex c.out.val.val.det ^ 2 = 1 := by
      simpa [← sq] using congrArg (fun A ↦ genIndex (det A)) c.out.2
    exact (pow_eq_one_iff_of_nonneg (genIndex_pos c.out.val.det).le two_ne_zero).1 h_sq
  have h_norm : genIndex (S.piN : 𝔸f E) = S.N ^ numInfPlaces E := by
    have h_sq : genIndex (S.piN * star S.piN.val : 𝔸f E) = genIndex (S.N : 𝔸f E) :=
      congrArg genIndex S.piN_mul_star
    simpa [genIndex_natCast, ← sq, (genIndex_pos S.piN).le] using h_sq
  simp [M, Matrix.fromBlocks_multiply, classBasis, toBesselH, besselLatticeBasis, h_unitary, h_norm]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `γ` lie in
`S.classUnipotent c`, the rational unipotent elements that the representative of the class `c`
conjugates into the principal congruence subgroup of level `S.M`. Then the row of γ − 1 at e_a,
divided by `S.M`, has integral coordinates in the basis `classBasis c` of the lattice of `c`. -/
lemma classUnipotent_sub_one_div_M_row_integral {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {c : S.Classes} [S.HasLevelAndSizeBounds]
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
    (finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a) ᵥ*
      (classBasis c).val) j ∈ Ô E := by
  -- Conjugation by the basis turns γ into `S.translateByClassReps c c γ`, which lies in
  -- `S.principalLevel`.
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c γ
  have h_conj : finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) *
      (classBasis c).val = (classBasis c).val * S.ideleM⁻¹ • (k - 1) := by
    simp [k, coe_translateByClassReps, Matrix.map_sub, -Nat.cast_mul, sub_mul, mul_assoc, mul_sub]
    rfl
  have h_level : S.translateByClassReps c c γ ∈ S.principalLevel := γ.2.2
  have h_int : (S.ideleM⁻¹ • (k - 1)) (inl a) j ∈ Ô E :=
    (S.principalLevel_eq_unitaryLevel.le h_level).2 _ j
  let M := middleClassBlock c
  obtain ⟨h_basis, -⟩ := middleClassBlock_spec c
  rw [← mul_apply_eq_vecMul, h_conj]
  simpa [Matrix.one_apply, h_basis, Matrix.mul_apply] using h_int

attribute [local simp] BesselIndex.level frameScaleSq

attribute [local grind] IsFreeEntry

section FreeBlock

variable {R : Type*} [CommRing R] {𝔰 : Shape} {b : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R}
  {M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R}

open scoped Classical in
/-- If `b` differs from the identity only in its middle block, then its square block on the free
columns (`IsFreeEntry`) of the row e_a has the determinant of `b`. -/
lemma det_toSquareBlockProp_isFreeEntry (hb : b = fromBlocks 1 0 0 (fromBlocks M 0 0 1))
    (a : Fin 𝔰.ϱ) :
    (b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j)).det = b.det := by
  have h_rest : (b.toSquareBlockProp fun j ↦ ¬IsFreeEntry (a, j)) = 1 := by
    simp [Matrix.one_apply, toSquareBlockProp, ← ext_iff, hb]
  have h_triangular : ∀ i, ¬IsFreeEntry (a, i) → ∀ j, IsFreeEntry (a, j) → b i j = 0 := by
    simp [Matrix.one_apply, hb]
    omega
  simp [b.twoBlockTriangular_det (fun j ↦ IsFreeEntry (a, j)) h_triangular, h_rest]

open scoped Classical in
/-- If `b` differs from the identity only in its middle block, then the entries of `l ᵥ* b` in the
free columns (`IsFreeEntry`) of the row e_a depend only on the entries of `l` in these columns. -/
lemma transpose_toSquareBlockProp_mulVec (hb : b = fromBlocks 1 0 0 (fromBlocks M 0 0 1))
    (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → R) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j))ᵀ *ᵥ l ∘ Subtype.val) j =
      (l ᵥ* b) j := by
  refine sum_of_injective _ Subtype.val_injective _ _ ?_ fun k ↦ mul_comm _ (l k)
  revert j
  simp [Matrix.one_apply, hb]
  lia

end FreeBlock

section Coordinates

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- The embedding of `S.classUnipotent c` into the real unipotent group 𝖴_∞, the product over the
infinite places of the Bessel unipotent group of G₁. -/
noncomputable def classUnipotentToInf (c : S.Classes) :
    S.classUnipotent c →* InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU :=
  .mk' (fun γ v ↦ ⟨S.ratToInf γ v, γ.2.1.ratToInf_mem_agreeWithOneOn v⟩) (by aesop)

lemma coe_classUnipotentToInf_apply {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E) :
    (classUnipotentToInf c γ v : 𝔰.G₁) = S.ratToInf γ v := rfl

lemma classUnipotentToInf_injective (c : S.Classes) : Injective (classUnipotentToInf c) := by
  intro _
  simp [funext_iff, coe_classUnipotentToInf_apply, ← SetLike.coe_eq_coe, GeneralLinearGroup.ext_iff,
    (RingHom.injective _).eq_iff]

/-- The free entries (`IsFreeEntry`) of the row e_a of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def freeRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) : ℂ :=
  (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j

/-- The imaginary parts of the entry at (e_a, e*_a) of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def imRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (v : InfinitePlace E) : ℝ :=
  ((u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)).im

/-- The coordinates of a point `u` of the real unipotent group 𝖴_∞, grouped by rows: for each row
e_a, its free entries (`freeRowCoords`) and the imaginary parts of its entry at e*_a
(`imRowCoords`), at all infinite places. -/
def rowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
    (∀ a : Fin 𝔰.ϱ, {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) ×
      (Fin 𝔰.ϱ → InfinitePlace E → ℝ) :=
  (freeRowCoords u, imRowCoords u)

open scoped Classical in
/-- The map `rowCoords` sends a point of the real unipotent group 𝖴_∞ to the free entries of its
rows e_a and the imaginary parts (real numbers) of its entries at (e_a, e*_a), at all infinite
places of `E`. It carries the product over the infinite places of the Haar measure `besselHaar` to
Lebesgue measure on these coordinates. -/
lemma measurePreserving_rowCoords :
    MeasurePreserving (rowCoords (E := E) (𝔰 := 𝔰)) (.pi fun _ ↦ 𝔰.besselHaar)
      (volume.prod volume) := by
  -- Use `measurePreserving_freeEntries_besselHaar` at each place, then regroup the coordinates by
  -- rows instead of places.
  exact ((((measurePreserving_sigma
    (.symm (.subtypeProdEquivSigmaSubtype fun a j ↦ IsFreeEntry (𝔰 := 𝔰) (a, j)))).comp
      measurePreserving_flip).prod measurePreserving_flip).comp
        (measurePreserving_arrowProdEquivProdArrow ..)).comp
    (measurePreserving_pi _ _ fun _ : InfinitePlace E ↦ measurePreserving_freeEntries_besselHaar)

/-- Unfolding. Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The
cutoff `S.classCutoff c` is a measurable function G_∞ → [0, ∞], on tuples `y` of points of `G₁` at
the infinite places, whose left translates under the congruence group `S.classUnipotent c` of
rational unipotent elements add up to `1`. Let `B` be a measurable subset of the real unipotent
group 𝖴_∞ that meets each coset `u Γ` of the image `Γ` of `S.classUnipotent c` under
`classUnipotentToInf c` in exactly one point. Then the integral over 𝖴_∞ of
`u ↦ S.classCutoff c (u y)` is the measure of `B`, both for the product of the Haar measures
`𝔰.besselHaar`. -/
lemma lintegral_classCutoff_eq_measure [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] (c : S.Classes)
    (y : InfinitePlace E → 𝔰.G₁)
    {B : Set (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)} (hB_meas : MeasurableSet B)
    (hB_unique : ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
      ∃! γ : (classUnipotentToInf c).range, u * γ ∈ B) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      Measure.pi (fun _ ↦ 𝔰.besselHaar) B := by
  let Γ : Subgroup (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    (classUnipotentToInf c).range
  -- The inverse of `B` is a fundamental domain for the left translations by `Γ`.
  have h_fund : IsFundamentalDomain Γ B⁻¹ (.pi fun _ ↦ 𝔰.besselHaar) :=
    .mk' hB_meas.inv.nullMeasurableSet fun u ↦
      ((Equiv.inv Γ).existsUnique_congr fun γ ↦ by simp [Subgroup.smul_def]).1 (hB_unique u⁻¹)
  have h_sum (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
      ∑' γ : Γ, S.classCutoff c (fun v ↦ (γ • u) v * y v) = 1 := by
    rw [← ((classUnipotentToInf c).ofInjective (classUnipotentToInf_injective c)).tsum_eq,
      ← tsum_classCutoff_eq_one c fun v ↦ u v * y v]
    exact tsum_congr fun γ ↦ congrArg (S.classCutoff c) (funext fun v ↦ mul_assoc ..)
  have : Countable Γ := (classUnipotentToInf c).rangeRestrict_surjective.countable
  have : MeasurableConstSMul Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    ⟨fun γ ↦ measurable_const_mul γ.val⟩
  have : SMulInvariantMeasure Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
      (.pi fun _ ↦ 𝔰.besselHaar) :=
    ⟨fun γ s _ ↦ measure_preimage_mul _ γ.val s⟩
  -- The translates of the cutoff add up to 1, and the measure is inversion invariant.
  rw [h_fund.lintegral_eq_tsum'', ← lintegral_tsum (by fun_prop), lintegral_congr h_sum]
  simp

/-- Let `γ ∈ S.classUnipotent c`. If, at an infinite place `v`, right multiplication by `γ` adds the
(e_a, e*_a) entry of `γ` to that of every unipotent `x`, then the (e_a, e*_a) entry of `γ` divided
by the level `S.M` is skew: the complex conjugation `star` of the CM field `E` changes its sign. -/
lemma star_inv_mul_apply_eStar_eq_neg {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E)
    (a : Fin 𝔰.ϱ)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    star ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) =
      -((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) := by
  -- Take x = γ⁻¹ = J γᴴ J.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := classUnipotentToInf c γ v
  have h_inv : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      Y (inl a) (eStar a) + (J * Yᴴ * J) (inl a) (eStar a) := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self]
    simpa using h_add (classUnipotentToInf c γ v)⁻¹
  apply (Φ v).injective
  simpa [Matrix.mul_apply, J, Y, coe_classUnipotentToInf_apply, basisScale, Complex.ext_iff,
    self_eq_neg, ← two_mul, Nat.Prime.ne_zero, -ofReal_div] using h_inv

/-- For admissible `S` and `γ ∈ S.classUnipotent c`, the (e_a, e*_a) entry of `γ` is the level
`S.M` times an algebraic integer. -/
lemma isIntegral_inv_mul_apply_eStar [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {c : S.Classes}
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) :
    IsIntegral ℤ
      ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) := by
  let M := middleClassBlock c
  obtain ⟨h_basis, -⟩ := middleClassBlock_spec c
  -- `using!` identifies the entry of `finAdeleMatrix` with the image under `algebraMap`.
  exact algebraMap_mem_Ô.1
    (by simpa [vecMul_fromBlocks, h_basis] using! classUnipotent_sub_one_div_M_row_integral γ a
          (eStar a))

open scoped Classical in
/-- The volume of the fundamental domain for the free entries (`IsFreeEntry`) of the row e_a, of
which there are 2(ϱ − 1 − a) + k + 1, is `(∏ v, S.M ^ 2 / S.frameScaleSq v a) / volÔ E` to that
power. Here `S.basisScale v j` is the scale of the basis vector `j` at the place `v`,
`S.frameScaleSq v a` is the square of the scale of e_a, `S.M` is the level, and `volÔ E` is
2^r₂/√|disc E|, with r₂ the number of complex places. -/
lemma prod_norm_basisScale_sq_div_eq (S : BesselSeriesData E 𝔰) (a : Fin 𝔰.ϱ) :
    (∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
        (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
        (1 / (S.N : ℝ) ^ numInfPlaces E) /
        volÔ E ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
      ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
  -- `↓` splits the product and the count over the three blocks before they are simplified.
  simp [div_pow, prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Fintype.card_subtype, card_filter, basisScale, ↓prod_sum_type,
    ← prod_subtype _ mem_filter_univ, ↓sum_sum_type, prod_filter, filter_lt_eq_Ioi, mul_pow,
    pow_right_comm _ _ 2, prod_ite]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

/-- The number `S.unipotentCovolume` is the product, over the rows e_a, of the covolumes of the
lattice of free entries and of the lattice of imaginary parts at e*_a. -/
lemma unipotentCovolume_eq_prod (S : BesselSeriesData E 𝔰) :
    S.unipotentCovolume =
      (∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ)) *
        ∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) *
          √√|NumberField.discr E|) := by
  have h_exponent (k : ℕ) (a : Fin 𝔰.ϱ) :
      k + 2 * (𝔰.ϱ - a) = a.rev + (k + 1) + a.rev + 1 := by grind
  rw [unipotentCovolume, ← sum_range_reflect, sum_range, frameScaleProd, prod_comm,
    Fin.prod_univ_castSucc]
  simp [div_pow, pow_mul', prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Finset.sum_add_distrib, mul_pow, abs_div, pow_right_comm _ _ 2,
    pow_succ _ (_ + _), prod_pow_eq_pow_sum, h_exponent]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

lemma inl_ne_coe_isFreeEntry (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    inl a ≠ j.val := by grind

lemma coe_isFreeEntry_ne_eStar (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    j.val ≠ eStar a := by grind

omit [CMType E] in
lemma rowCoords_one : rowCoords (1 : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) = 0 := by
  simp [rowCoords, freeRowCoords, imRowCoords, Prod.ext_iff, funext_iff, inl_ne_coe_isFreeEntry]

omit [CMType E] in
lemma rowCoords_injective : Injective (rowCoords (E := E) (𝔰 := 𝔰)) := by
  intro u u' h_eq
  obtain ⟨h_free, h_im⟩ := Prod.ext_iff.1 h_eq
  exact funext fun v ↦ injective_freeEntries_besselU (Prod.ext
    (funext fun ⟨(a, j), hj⟩ ↦ congrFun₂ (congrFun h_free a) ⟨j, hj⟩ v)
    (funext fun a ↦ congrFun₂ h_im a v))

omit [CMType E] in
/-- If the free entries (`freeRowCoords`) and the imaginary parts of the (e_d, e*_d) entry
(`imRowCoords`) of `u` vanish in every row e_d with d > a, then the free entries of `x * u` in the
row e_a are the sum of those of `u` and of `x`. -/
lemma rowCoords_mul_fst (x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
    {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
    (h_free : ∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) :
    freeRowCoords (x * u) a = freeRowCoords u a + freeRowCoords x a := by
  funext j v
  refine besselU_mul_apply_eq_add (x v) (u v) (.inr j.2) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  -- If the free column `j` is e*_d, then d > a.
  grind

omit [CMType E] in
/-- If the free entries of `u` vanish in the rows e_d with d ≥ a and the imaginary parts at
(e_d, e*_d) vanish for d > a, then at each place right multiplication by `u` adds the (e_a, e*_a)
entry of `u` to that of `x`. -/
lemma mul_apply_eStar_of_rowCoords {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU}
    {a : Fin 𝔰.ϱ} (h_free : ∀ d : Fin 𝔰.ϱ, a ≤ d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) (v : InfinitePlace E)
    (x : (𝔰.middleGram (1 : ℂ)).besselU) :
    (↑(x * u v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) := by
  refine besselU_mul_apply_eq_add x (u v) (.inl rfl) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  simpa [le_iff_lt_or_eq] using hd

end Coordinates

end PoincareMap.BesselSeriesData

end UnipotentCovolume
