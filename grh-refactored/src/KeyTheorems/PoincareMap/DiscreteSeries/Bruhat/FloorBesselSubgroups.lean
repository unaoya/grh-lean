module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# The Bessel subgroup and its unipotent part

The floor subgroups give the Bessel subgroup, its unipotent part and the simple root sum.
The principal congruence subgroup controls the factorisation by those groups.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

open MatrixAlgebra UnitaryGroups

@[expose] public section

noncomputable section

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`MatrixAlgebra.frameMatrix` is the square block of a matrix on the frame.
-/

namespace PoincareMap

open Finset Matrix Subgroup Fin Floors FloorGroups

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R}

open MatrixAlgebra.Shape MatrixAlgebra.Shape.Form in
/-- The group H: the floor group H_{ϱ+1}, the fixer of all basis vectors outside `κ`. -/
abbrev _root_.MatrixAlgebra.Shape.Form.besselH : Subgroup T.G := T.floorGroup 𝔰.n

open MatrixAlgebra.Shape MatrixAlgebra.Shape.Form in
/-- The Bessel subgroup S: the group `Q_{ϱ+1}` of the isometries whose columns at the frame vectors
agree with those of the identity matrix on and below the diagonal blocks. It contains the
unipotent group `MatrixAlgebra.Shape.Form.besselU` and H = `MatrixAlgebra.Shape.Form.besselH`. -/
abbrev _root_.MatrixAlgebra.Shape.Form.besselS : Subgroup T.G := T.partialUnitriangularGroup 𝔰.n

export MatrixAlgebra.Shape.Form (besselH besselS)

variable {Q : Subring R} {g : Rˣ} {h u s : T.G}

/-- If the middle block `T` is hermitian and invertible, so is the whole Gram matrix. -/
instance [h : IsHermitianUnit T] : IsHermitianUnit T.splitGram where
  conjTranspose_eq := by
    simp [splitGram, h.conjTranspose_eq, fromBlocks_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose]
  isUnit := .of_mul_eq_one _ (splitGram_mul_splitGram_eq_one h.isUnit.mul_val_inv)

/-! ### Elements of `H` and the frame -/

omit [StarRing R] in
/-- A right factor that fixes the basis vectors outside `κ` does not change the image of the
frame. -/
lemma frameImage_mul_of_mem_agreeWithOneOn {g : GL 𝔰.BesselIndex R}
    (hg : g ∈ agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ floorOf j < 𝔰.n) R
      fun _ _ _ hj ↦ Or.inr hj)
    (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
    frameImage (x * g.val) = frameImage x := by
  ext i b
  have h_col (k : 𝔰.BesselIndex) : g.val k (𝔰.besselFrame b) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) k (𝔰.besselFrame b) :=
    hg k _ (floorOf_besselFrame.trans_lt b.is_lt)
  simp [Matrix.mul_apply, h_col, Matrix.one_apply, -Fintype.sum_sum_type]

/-- A right factor in `H` does not change the block on the frame. -/
lemma frameMatrix_mul_besselH (s : T.G) (hh : h ∈ besselH) : frameMatrix (s * h) = frameMatrix s :=
  funext fun i ↦ congrFun (frameImage_mul_of_mem_agreeWithOneOn hh s) (𝔰.besselFrame i)

lemma mem_besselFixer_of_mem_besselU0 (hu : u ∈ besselU0) : u ∈ besselFixer :=
  (mem_inf.1 hu).right

/-- An element of `H` fixes the frame vectors, whose floors are at most `ϱ`. -/
lemma mem_besselFixer_of_mem_besselH (hh : h ∈ besselH) : h ∈ besselFixer := by
  rintro i _ ⟨b, rfl⟩
  exact mem_floorGroup.1 hh i _ (floorOf_besselFrame.trans_lt b.is_lt)

/-- An isometry that fixes every frame vector lies in the Bessel subgroup `S`. -/
lemma mem_besselS_of_mem_besselFixer (hs : s ∈ besselFixer) : s ∈ besselS := by
  refine mem_partialUnitriangularGroup.2 fun i j _ hj ↦ ?_
  -- The columns on which `S` puts a condition are those of the frame vectors.
  have h_frame : j = 𝔰.besselFrame ⟨floorOf j, by lia⟩ :=
    eq_besselFrame_of_floorOf_eq rfl (by grind)
  exact hs i j ⟨_, h_frame.symm⟩

/-- An isometry `s` lies in the Bessel subgroup `besselS` if and only if, for every vector `f_a` of
the frame `(e_0, …, e_{ϱ-1}, z)`, the difference `s f_a - f_a` lies in the span of the earlier frame
vectors. -/
lemma Filling.mem_besselS_iff_frameImage :
    s ∈ besselS ↔
      ∀ (i : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (a : Fin (𝔰.ϱ + 1)),
        a.val ≤ BesselIndex.level i → frameImage s.val.val i a = frameImage 1 i a := by
  rw [mem_partialUnitriangularGroup]
  constructor
  · intro h i a ha
    exact h i (𝔰.besselFrame a) (by rwa [level_besselFrame])
      (Or.inl (by simp [floorOf_besselFrame, level_besselFrame, a.isLt]))
  · intro h i j hji hj
    -- the condition on `j` says that it indexes a frame vector
    obtain ⟨a, rfl⟩ : ∃ a : Fin (𝔰.ϱ + 1), 𝔰.besselFrame a = j := by
      rcases j with a | (a | ⟨⟩) | a
      · exact ⟨a.castSucc, by simp⟩
      · simp [floorOf] at hj
      · exact ⟨Fin.last 𝔰.ϱ, by simp⟩
      · simp [BesselIndex.level] at hj
        lia
    exact h i a (by rwa [level_besselFrame] at hji)

/-! ### `S` normalises `𝖴` -/

/-- The Bessel subgroup `S`, whose elements are unitriangular in the columns of the frame vectors,
normalises the group `𝖴` of block unitriangular isometries. -/
lemma besselS_le_normalizer_besselU : T.besselS ≤ normalizer T.besselU := by
  refine le_normalizer_iff.2 fun s hs u hu ↦ ?_
  -- `s` is block upper triangular for the levels: `partialUnitriangularGroup_apply_eStar` gives the
  -- rows of the `eStar a`, the definition of `partialUnitriangularGroup` the columns of the frame.
  have h_tri : s.val.val.BlockTriangular BesselIndex.level := by
    intro i j hij
    rw [← one_apply_ne (α := R) (show i ≠ j by grind)]
    by_cases hj : floorOf j < 𝔰.n ∧ BesselIndex.level j < 𝔰.n
    · exact mem_partialUnitriangularGroup.1 hs i j hij.le (.inl hj)
    · -- Here `j` has level at least `ϱ`, so `i` is some `e*_a`.
      obtain ⟨a, rfl, -⟩ := (level_le_or_exists_eq_eStar i).resolve_left (by grind)
      refine partialUnitriangularGroup_apply_eStar hs (by lia) j fun b hb h_eq ↦ ?_
      simp only [h_eq, BesselIndex.level, Sum.elim_inr] at hij
      lia
  -- So is `s⁻¹`, and conjugation by such a matrix keeps the unitriangular group.
  exact conj_mem_unitriangular (d := s.val⁻¹) ((parabolic _).inv_mem h_tri) (mem_subgroupOf.1 hu)

/-! ### The additive character on `S` -/

/-- For s in the unitary group, the sum σ(s) of the entries just above the diagonal of the block
of s on the frame (e_0, …, e_{ϱ-1}, z). -/
def simpleRootSum (s : T.G) : R :=
  ∑ a : Fin 𝔰.ϱ, s.val (𝔰.besselFrame (castSucc a)) (𝔰.besselFrame a.succ)

/-- The sum σ of the entries just above the diagonal on the frame is additive on the Bessel
subgroup S. -/
lemma simpleRootSum_mul (hh : h ∈ besselS) (hu : u ∈ besselS) :
    simpleRootSum (h * u) = simpleRootSum h + simpleRootSum u := by
  rw [simpleRootSum, simpleRootSum, simpleRootSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  set x : 𝔰.BesselIndex := 𝔰.besselFrame i.castSucc
  set y : 𝔰.BesselIndex := 𝔰.besselFrame i.succ
  -- In the entry `(x, y)` of the product only the terms with summed index `y` or `x` survive: the
  -- column of `u` vanishes at the other indices of level `> i`, and the row of `h` at those of
  -- level `< i`.
  have h_entry : (h * u).val x y = h.val x y * u.val y y + h.val x x * u.val x y :=
    Fintype.sum_eq_add y x (by grind [level_besselFrame]) (by grind [one_apply_ne])
  have h_diag : h.val x x = 1 := by grind [one_apply_eq (n := 𝔰.BesselIndex) (α := R)]
  have hu_diag : u.val y y = 1 := by grind [one_apply_eq (n := 𝔰.BesselIndex) (α := R)]
  rw [h_entry, h_diag, hu_diag, mul_one, one_mul]

/-! ### Principal congruence subgroups and the factor `H` -/

/-- An isometry lies in the congruence subgroup of level `g` over `Q` exactly when it lies in
`GL(Q)` and `g⁻¹ (u - 1)` has entries in `Q`. -/
lemma mem_unitaryLevel_splitGram_iff :
    u ∈ unitaryLevel Q g T.splitGram ↔
      u.val ∈ intGL 𝔰.BesselIndex Q ∧ IsIntMatrix Q (g⁻¹ • (u.val.val - 1)) :=
  Iff.rfl

/-- If `u` is integral over `Q` and congruent to `1` modulo `g` (`MatrixAlgebra.unitaryLevel`), the sum of
its entries just above the diagonal on the frame is divisible by `g` in `Q`. -/
lemma inv_mul_simpleRootSum_mem (hu : u ∈ unitaryLevel Q g T.splitGram) :
    (g⁻¹ : Rˣ) * simpleRootSum u ∈ Q := by
  rw [simpleRootSum, mul_sum]
  refine sum_mem fun a _ ↦ ?_
  have h_entry :
      (g⁻¹ • (u.val.val - 1)) (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) ∈ Q :=
    (mem_unitaryLevel_splitGram_iff.1 hu).right _ _
  have h_ne : 𝔰.besselFrame a.castSucc ≠ 𝔰.besselFrame a.succ :=
    besselFrame_injective.ne castSucc_lt_succ.ne
  rwa [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne h_ne, sub_zero, Units.smul_def,
    smul_eq_mul] at h_entry

/-- The sum of the entries just above the diagonal on the frame vanishes on `H`, whose columns at
the frame vectors are those of `1`. -/
lemma simpleRootSum_eq_zero_of_mem_besselH (hh : h ∈ besselH) : simpleRootSum h = 0 :=
  sum_eq_zero (by grind [one_apply_ne])

/-- For `u` in `𝖴` and `h` in `H`, each entry of `h` is the entry at the same place of `u * h` or
of `1`. -/
lemma besselH_apply_eq_or (hu : u ∈ besselU) (hh : h ∈ besselH) (i j : 𝔰.BesselIndex) :
    h.val i j = (u * h).val i j ∨ h.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j := by
  revert i j
  simp [apply_eq_one_apply_of_mem_floorGroup hh, apply_inr_of_mem_besselU hu, Matrix.mul_apply]

/-- Let `u` be block unitriangular (`besselU`) and let `h` fix the basis vectors outside `κ`
(`besselH`). If `u * h` is integral over `Q` and congruent to `1` modulo `g` (`MatrixAlgebra.unitaryLevel`),
then so is `h`. -/
lemma mem_unitaryLevel_of_besselU_mul (hu : u ∈ besselU) (hh : h ∈ besselH)
    (h_level : u * h ∈ unitaryLevel Q g T.splitGram) :
    h ∈ unitaryLevel Q g T.splitGram := by
  -- Apply `besselH_apply_eq_or` to `h`, and to `h⁻¹`: the inverse `(u * h)⁻¹` is `h⁻¹` multiplied
  -- on the left by the unipotent `h⁻¹ * u⁻¹ * h`.
  have h_normalizer : h⁻¹ ∈ normalizer T.besselU :=
    besselS_le_normalizer_besselU (mem_partialUnitriangularGroup_of_mem_floorGroup (inv_mem hh))
  have h_conj : h⁻¹ * u⁻¹ * h ∈ besselU := by
    simpa using (mem_normalizer_iff.1 h_normalizer u⁻¹).1 (inv_mem hu)
  have h_inv : (u * h)⁻¹ = h⁻¹ * u⁻¹ * h * h⁻¹ := by group
  have h_inv_entry (i j : 𝔰.BesselIndex) : h⁻¹.val i j = (u * h)⁻¹.val i j ∨
      h⁻¹.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j := by
    rw [h_inv]
    exact besselH_apply_eq_or h_conj (inv_mem hh) i j
  have h_one (i j : 𝔰.BesselIndex) : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) i j ∈ Q := by
    simp [Matrix.one_apply, apply_ite (· ∈ Q)]
  obtain ⟨h_intGL, h_congr⟩ := mem_unitaryLevel_splitGram_iff.1 h_level
  obtain ⟨h_int, h_inv_int⟩ : (∀ i j : 𝔰.BesselIndex, (u * h).val i j ∈ Q) ∧
      ∀ i j : 𝔰.BesselIndex, (u * h)⁻¹.val i j ∈ Q := mem_intGL.1 h_intGL
  -- So integrality and the congruence modulo `g` pass from `u * h` to `h`, entry by entry.
  refine mem_unitaryLevel_splitGram_iff.2 ⟨mem_intGL.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
  · obtain h_eq | h_eq := besselH_apply_eq_or hu hh i j <;> rw [h_eq]
    exacts [h_int i j, h_one i j]
  · rw [← Subgroup.coe_inv]
    obtain h_eq | h_eq := h_inv_entry i j <;> rw [h_eq]
    exacts [h_inv_int i j, h_one i j]
  · rw [Matrix.smul_apply, Matrix.sub_apply]
    obtain h_eq | h_eq := besselH_apply_eq_or hu hh i j <;> rw [h_eq]
    · exact h_congr i j
    · simp

/-- Let `h` and `h'` lie in `H`. If `u * (h * y)` and `u' * (h' * y)` lie in the congruence subgroup
`K(g)` (`MatrixAlgebra.unitaryLevel`) for some `u` and `u'` in `𝖴`, then so does `h' / h`. So the `h` in `H`
with `h * y` in `𝖴 K(g)` lie in one right coset of `H ∩ K(g)`. -/
lemma div_mem_unitaryLevel_of_besselU_mul {h h' u u' y : T.G} (hh : h ∈ T.besselH)
    (hh' : h' ∈ T.besselH) (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU)
    (h_level : u * (h * y) ∈ unitaryLevel Q g T.splitGram)
    (h_level' : u' * (h' * y) ∈ unitaryLevel Q g T.splitGram) :
    h' / h ∈ unitaryLevel Q g T.splitGram := by
  -- `H` normalises `𝖴`, so the quotient of the two elements of `K(g)` lies in `𝖴 (h' / h)`.
  have h_div : h' / h ∈ T.besselH := div_mem hh' hh
  have h_conj : h' / h * u⁻¹ * (h' / h)⁻¹ ∈ T.besselU :=
    (besselS_le_normalizer_besselU (mem_partialUnitriangularGroup_of_mem_floorGroup h_div) u⁻¹).1
      (inv_mem hu)
  have h_eq : u' * (h' / h * u⁻¹ * (h' / h)⁻¹) * (h' / h) = u' * (h' * y) / (u * (h * y)) := by
    simp [div_eq_mul_inv, mul_assoc]
  exact mem_unitaryLevel_of_besselU_mul (mul_mem hu' h_conj) h_div
    (by simpa only [h_eq] using div_mem h_level' h_level)

end PoincareMap

end
