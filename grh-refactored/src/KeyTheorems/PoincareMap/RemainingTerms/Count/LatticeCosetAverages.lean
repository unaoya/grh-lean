module

public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import KeyTheorems.PoincareMap.RemainingTerms.Count.FramesOverLattice
public import KeyTheorems.PoincareMap.Terms.Contributing.BesselCharacterAgreement

/-!
# Class averages and cosets for unimodular lattices

The lattice of each class can be transported to a sublattice of a
unimodular lattice, where it lies in the kernel of a row modulo
`piN`. The integral cosets distinguish the resulting rows.

## Relation to the literature

Source: new. Class averages and cosets for unimodular lattices, part of the count of the remaining
terms, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

/-! ## Means over the classes, and cosets told apart by one row -/

section ClassesAndCosets

open Matrix ENNReal Finset Fintype DoubleCoset Subgroup

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- Let `A` be finite and nonempty with elements mapped by `a` into the finite adelic unitary group
`Gf E κ`, and let `f` be a function on `S.Classes`, the double cosets of this group under the
rational points and the level. If for every `u` the sum of `f` over the classes of the translates
`u * a φ`, `φ ∈ A`, is at most `card A * b`, then the sum of `f` over all classes is at most
`card S.Classes * b` (for `b ≥ 0`). -/
lemma sum_classes_le_of_sum_translates_le {A : Type} [Fintype A] [Nonempty A] (a : A → Gf E 𝔰.κ)
    (f : S.Classes → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (h_translates : ∀ u : Gf E 𝔰.κ, ∑ φ : A, f ⟦u * a φ⟧ ≤ .ofReal (card A * b)) :
    ∑ c : S.Classes, f c ≤ .ofReal (card S.Classes * b) := by
  -- `f` is finite, since every class is a term of one of the sums.
  have f_ne_top : ∀ c : S.Classes, f c ≠ ∞ := Quotient.ind fun g ↦ by
    obtain ⟨φ⟩ : Nonempty A := inferInstance
    simpa using
      sum_ne_top.mp (ne_top_of_le_ne_top ofReal_ne_top (h_translates (g / a φ))) φ (mem_univ φ)
  lift f to S.Classes → NNReal using f_ne_top
  -- The defect `δ = b - f` is a function on the double cosets.
  let δ (g : Gf E 𝔰.κ) : ℝ := b - f ⟦g⟧
  have δ_inv : ∀ γ ∈ stdRatPoints, ∀ k ∈ S.sourceLevel, ∀ g : Gf E 𝔰.κ, δ (γ * g * k) = δ g := by
    intro γ hγ k hk g
    have same_class : (⟦g⟧ : S.Classes) = ⟦γ * g * k⟧ :=
      Quotient.sound (DoubleCoset.rel_iff.mpr ⟨γ, hγ, k, hk, rfl⟩)
    simp only [δ, same_class]
  have δ_fixed : S.sourceLevel ≤ rightStabilizer δ := fun k hk g ↦ by
    simpa using δ_inv 1 (one_mem _) k hk g
  have δ_smooth : δ ∈ smoothInvariants stdRatPoints :=
    ⟨fun γ hγ g ↦ by simpa using δ_inv γ hγ 1 (one_mem _) g,
      isOpen_mono δ_fixed S.isLevel_sourceLevel.isOpen⟩
  -- The sum of the translates of `δ` is nonnegative, and the integral is translation invariant.
  have translates_nonneg (g : Gf E 𝔰.κ) : 0 ≤ ∑ φ : A, δ (g * a φ) := by
    have h_real : ((∑ φ : A, f ⟦g * a φ⟧ : NNReal) : ℝ) ≤ card A * b :=
      (le_ofReal_iff_toReal_le coe_ne_top (by positivity)).mp
        ((ofNNReal_finsetSum _ _).trans_le (h_translates g))
    simpa [δ] using h_real
  have integral_nonneg : 0 ≤ ∑ _φ : A, classIntegral stdRatPoints S.sourceLevel δ :=
    calc 0 ≤ classIntegral stdRatPoints S.sourceLevel fun g ↦ ∑ φ : A, δ (g * a φ) := by
          -- The integral is a weighted sum of values with nonnegative weights.
          refine mul_nonneg (by simp) (finsum_nonneg fun q ↦ mul_nonneg (by simp) ?_)
          exact translates_nonneg q.out
      _ = ∑ _φ : A, classIntegral stdRatPoints S.sourceLevel δ :=
          classIntegral_sum univ (fun _ ↦ AddMonoidHom.id ℝ) a (fun _ ↦ δ_smooth) fun _ ↦ rfl
  -- As `S.sourceLevel` fixes `δ`, its integral is the sum of `b - f c` over the classes `c`.
  have integral_eq :
      classIntegral stdRatPoints S.sourceLevel δ = ∑ c : S.Classes, (b - f c : ℝ) := by
    rw [classIntegral_eq_classSum δ_fixed, classSum_sourceLevel_eq_sum]
    exact sum_congr rfl fun c _ ↦ congrArg (fun d : S.Classes ↦ b - (f d : ℝ)) c.out_eq
  have h_real : ((∑ c : S.Classes, f c : NNReal) : ℝ) ≤ card S.Classes * b := by
    simpa [integral_eq, Fintype.card_pos] using integral_nonneg
  rw [← ofNNReal_finsetSum]
  exact (le_ofReal_iff_toReal_le coe_ne_top (by positivity)).mpr h_real

variable (S) in
/-- The rows `𝔰.k₀` of the matrices of `y⁻¹` and `y'⁻¹` are congruent modulo `S.piN`: their
difference maps every integral vector into `Ô π̄`. -/
abbrev InverseRowsCongruent (y y' : stdLevel E 𝔰.κ) : Prop :=
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y⁻¹ : Gf E 𝔰.κ)
  let Y' : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y'⁻¹ : Gf E 𝔰.κ)
  colLattice (Ô E) (replicateRow Unit (Y 𝔰.k₀) - replicateRow Unit (Y' 𝔰.k₀)) ≤
    .comap (.proj ()) (Ô E ∙ S.piN.1)

/-- Let `y`, `y'` be integral unitary matrices whose inverses have congruent rows `𝔰.k₀` modulo the
idele `S.piN` of the filling `S` (`InverseRowsCongruent`). Then `y` and `y'` lie in the same coset
of the subgroup of elements that the inclusion `S.inclHFin` of `Gf E κ` in the unitary group of the
large space maps into the subgroup `S.latticeStabilizer` of integral matrices in the lattice
basis. -/
lemma inv_mul_mem_of_inverseRowsCongruent {y y' : stdLevel E 𝔰.κ}
    (h_congr : S.InverseRowsCongruent y y') :
    y⁻¹ * y' ∈ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ) := by
  -- It is enough that row `k₀` of `y⁻¹ y'` is congruent to that of `1`.
  refine S.inclHFin_mem_latticeStabilizer_iff.2 ⟨(y⁻¹ * y').2, fun _ j ↦ ?_⟩
  -- Apply the difference of the rows to the integral column `j` of `y'`.
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let Y' : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y'⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let M : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y' : Gf E 𝔰.κ)
  let row : Matrix Unit 𝔰.κ (𝔸f E) := replicateRow Unit (Y 𝔰.k₀) - replicateRow Unit (Y' 𝔰.k₀)
  have h_image : row *ᵥ Mᵀ j ∈ colLattice (Ô E) row :=
    ⟨Mᵀ j, y'.2.isIntMatrix.transpose j, rfl⟩
  have h_entry : ((Y - Y') * M) 𝔰.k₀ j ∈ Ô E ∙ S.piN.1 := h_congr h_image
  simpa [M, Y, Y', Matrix.sub_mul] using h_entry

end ClassesAndCosets

/-!
## Lattices of given corank

The lattice of a class is the kernel of a row modulo `piN` on a unimodular lattice. One averages
over the rows and counts the rows that vanish modulo `piN` on a given lattice. One then sums over
the sublattices of finite index of a primitive lattice, and finally over the primitive lattices.
-/

section CrudeLattices

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : BesselSeriesData E 𝔰}

variable (S) in
/-- The lattices of rank `r` in `L₀` with discriminant at most `S.discriminantBound`. -/
abbrev BoundedDiscSublattice (r : ℕ) (L₀ : Submodule (Ô E) (𝔰.κ → 𝔸f E)) : Type :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) //
    IsLatticeOfRank r L ∧ L ≤ L₀ ∧ discriminant r L ≤ S.discriminantBound}

/-- The unimodular lattice `u Ô ^ κ`: the vectors `v` with `u⁻¹ v` integral. -/
abbrev unimodularLattice (u : Gf E 𝔰.κ) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  preimageLattice (Ô E) u.1.inv

variable (S) in
/-- The linear form "row `k₀` of `y⁻¹ u⁻¹`" on `u Ô ^ κ`, called the form of `y`, vanishes on `L`
modulo `piN`. -/
def RowVanishesModPiN (u : Gf E 𝔰.κ) (y : stdLevel E 𝔰.κ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    Prop :=
  ∀ v ∈ L,
    (((y⁻¹ : Gf E 𝔰.κ) : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) *ᵥ u.1.inv *ᵥ v) 𝔰.k₀ ∈ Ô E ∙ S.piN.1

variable (S) in
/-- The term `(disc L) ^ (-k)`, for the discriminant in rank `r`, if the form of `y` on `u Ô ^ κ`
vanishes on `L` modulo `piN`, and `0` otherwise. -/
def discWeightIfRowVanishes (u : Gf E 𝔰.κ) (y : stdLevel E 𝔰.κ) (r : ℕ) :
    Submodule (Ô E) (𝔰.κ → 𝔸f E) → ℝ≥0∞ :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) | S.RowVanishesModPiN u y L}.indicator
    fun L ↦ ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹

variable (S) in
/-- The cosets in `stdLevel E κ` of the subgroup of elements that `inclHFin` maps into
`latticeStabilizer`: those whose row `k₀` is congruent to that of `1` modulo `piN`. They
parametrise the positions of the form modulo `piN`. -/
abbrev LatticeStabilizerCoset : Type :=
  stdLevel E 𝔰.κ ⧸ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ)

/-! ### Unimodular lattices -/

omit [HasPrimitiveRoot5040 E] in
/-- Let the chosen representative of the class `c` be `η u y` with `η` rational and `y` integral,
and let `L` lie in the lattice `Λ ∩ X₀` of `c`, which consists of the vectors `v` for which
`(η u y)⁻¹ v` is integral with entry `k₀` divisible by `π̄ = S.piN`. Then `η⁻¹ L` lies in `u Ô ^ κ`,
and the form of `y` vanishes on it modulo `π̄`. -/
lemma map_le_and_rowVanishesModPiN_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J}
    {u : Gf E 𝔰.κ} {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (h_le : L ≤ S.classLatticeX₀ c) :
    L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E)) ≤
      unimodularLattice u ∧
    S.RowVanishesModPiN u y
      (L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E))) := by
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let H : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val
  have hH : H = ((stdSpace E 𝔰.κ).embFin η⁻¹ : Gf E 𝔰.κ) := by simp [H, -map_inv]
  have h_coord : S.classCoordX₀ c = middleInclusionMatrix 𝔰 S.piN * (Y * (u.1.inv * H)) := by
    rw [classCoordX₀, hc, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, hH]
    -- The coercion to matrices respects products, and turns `u⁻¹` into `u.1.inv`.
    rfl
  -- For `v ∈ L` the vector `y⁻¹ u⁻¹ η⁻¹ v` is integral, with entry `k₀` divisible by `piN`.
  have h_vector (v : 𝔰.κ → 𝔸f E) (hv : v ∈ L) :
      Y *ᵥ u.1.inv *ᵥ H *ᵥ v ∈ intVectors (Ô E) 𝔰.κ ∧
      (Y *ᵥ u.1.inv *ᵥ H *ᵥ v) 𝔰.k₀ ∈ Ô E ∙ S.piN.1 := by
    have h_int : IsIntMatrix (Ô E)
        (middleInclusionMatrix 𝔰 S.piN * replicateCol Unit (Y *ᵥ u.1.inv *ᵥ H *ᵥ v)) := fun i j ↦ by
      -- `classLatticeX₀` consists of the vectors that `classCoordX₀` makes integral.
      have h_entry : (S.classCoordX₀ c *ᵥ v) i ∈ Ô E := h_le hv i
      rwa [h_coord, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h_entry
    obtain ⟨h_all, h_row⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.1 h_int
    exact ⟨fun i ↦ h_all i (), h_row ()⟩
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact (mulVec_mem_intVectors_iff (inv_mem y.2)).1 (h_vector v hv).left
  · rintro _ ⟨v, hv, rfl⟩
    exact (h_vector v hv).right

/-- Let `E` contain a primitive 5040th root of unity, let `S` be filling data over `E`, and let the
chosen representative of the class `c` be `η u y` with `η` rational and `y` integral. The sum of
`(disc L) ^ (-k)`, `k = #κ`, over the lattices `L` of rank `r` and discriminant at most
`S.discriminantBound` in `Λ ∩ X₀` is at most the same sum over those in `u Ô ^ κ` on which the form
"row `𝔰.k₀` of `y⁻¹ u⁻¹`" vanishes modulo `S.piN`. -/
lemma tsum_discriminant_inv_le_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J} {u : Gf E 𝔰.κ}
    {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y) (r : ℕ) :
    ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u y r L.val := by
  -- The rational isometry `η⁻¹` moves the lattices injectively and preserves the discriminant.
  let H : Matrix 𝔰.κ 𝔰.κ E := (η⁻¹ : GL 𝔰.κ E).val
  let P : (𝔰.κ → 𝔸f E) →ₗ[Ô E] 𝔰.κ → 𝔸f E := (finAdeleMatrix H).mulVecLin.restrictScalars (Ô E)
  have hH : Hᴴ * H = 1 := by simpa [H] using mem_U.1 η⁻¹.2
  have h_inv : finAdeleMatrix Hᴴ * finAdeleMatrix H = 1 := by
    simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using congrArg finAdeleMatrix hH
  have hP : Function.Injective P := injective_restrictScalars_mulVecLin h_inv
  have h_map (L : S.BoundedDiscSublattice r (S.classLatticeX₀ c)) :
      (IsLatticeOfRank r (L.1.map P) ∧ L.1.map P ≤ unimodularLattice u ∧
        discriminant r (L.1.map P) ≤ S.discriminantBound) ∧
      S.RowVanishesModPiN u y (L.1.map P) ∧ discriminant r (L.1.map P) = discriminant r L.1 := by
    obtain ⟨L, hL, h_le, h_small⟩ := L
    obtain ⟨h_rank, h_disc⟩ := hL.map_of_unitary hH
    obtain ⟨h_map_le, h_kills⟩ := map_le_and_rowVanishesModPiN_of_out_eq hc h_le
    exact ⟨⟨h_rank, h_map_le, h_disc.trans_le h_small⟩, h_kills, h_disc⟩
  let move (L : S.BoundedDiscSublattice r (S.classLatticeX₀ c)) :
    S.BoundedDiscSublattice r (unimodularLattice u) :=
    ⟨L.1.map P, (h_map L).1⟩
  have h_move : Function.Injective move := fun L L' h ↦
    Subtype.ext (Submodule.map_injective_of_injective hP (congrArg Subtype.val h))
  calc _ = ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
         S.discWeightIfRowVanishes u y r (move L).1 := by
        refine tsum_congr fun L ↦ ?_
        obtain ⟨-, h_kills, h_disc⟩ := h_map L
        rw [discWeightIfRowVanishes, Set.indicator_of_mem h_kills, h_disc]
    _ ≤ _ := tsum_comp_le_tsum_of_injective h_move fun L ↦ S.discWeightIfRowVanishes u y r L.1

omit [HasPrimitiveRoot5040 E] in
/-- Let `u` be in `Gf E 𝔰.κ`, and let `φ` be a coset in `stdLevel E 𝔰.κ` of the preimage under
`inclHFin` of `latticeStabilizer`, with chosen element `φ.out`. Then the chosen representative of
the class of `u * φ.out` in the double cosets `S.Classes` equals `embFin η * u * y`. Here `η` is
some rational point of the unitary group `U` of the standard form on `𝔰.κ`, and `y` is some element
of `stdLevel E 𝔰.κ` lying in the coset `φ`. Of the standing hypotheses `S.HasLevelAndSizeBounds`, only one is
used: the level `sourceLevel` of `S`, which defines the double cosets `S.Classes`, is the preimage
of K(M). -/
lemma exists_mk_out_eq_embFin_mul [S.HasLevelAndSizeBounds] (u : Gf E 𝔰.κ) (φ : S.LatticeStabilizerCoset) :
    ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
      (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y := by
  obtain ⟨_, ⟨η, rfl⟩, g, hg, h_out⟩ : ∃ γ ∈ stdRatPoints (E := E), ∃ g ∈ S.sourceLevel,
      (⟦u * φ.out⟧ : S.Classes).out = γ * (u * φ.out : Gf E 𝔰.κ) * g :=
    (DoubleCoset.eq ..).1 (DoubleCoset.out_eq' ..).symm
  have hg_level : S.inclHFin g ∈ S.principalLevel := HasLevelAndSizeBounds.sourceLevel_eq.le hg
  have hg_stab : S.inclHFin g ∈ S.latticeStabilizer :=
    (S.principalLevel_eq_unitaryLevel.le hg_level).1
  refine ⟨η, φ.out * ⟨g, S.isLevel_sourceLevel.le hg⟩, ?_, h_out.trans (by simp [mul_assoc])⟩
  exact (QuotientGroup.mk_mul_of_mem φ.out hg_stab).trans φ.out_eq

end Forms

end CrudeLattices

end PoincareMap.BesselSeriesData

end
