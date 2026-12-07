module

public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Floor groups and Weyl elements over a ring with involution

A floor consists of basis elements at or above a given index. The corresponding fixers and
unitriangular subgroups act on the split unitary group. The Weyl elements exchange the vectors
in the associated hyperbolic pairs.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

open MatrixAlgebra UnitaryGroups

@[expose] public section

noncomputable section

namespace PoincareMap
namespace Floors
namespace FloorGroups
open MatrixAlgebra.Floors

open Matrix BesselIndex Sum Subgroup Ring Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-- The floor of a basis index: `a` for both members `inl a` and `inr (inr a)` of the hyperbolic
pair number `a < ϱ`, `ϱ` for the last vector `z = inr (inl (inr ()))` of the middle block, and
`ϱ + 1` for the middle indices `inr (inl (inl k))`, `k : κ`. -/
def floorOf : 𝔰.BesselIndex → ℕ
  | inl a | eStar a => a
  | inr (inl (inl _)) => 𝔰.n
  | _ => 𝔰.ϱ

/-- The involution of the basis indices that exchanges `inl a` and `inr (inr a)`, the two members
of a hyperbolic pair, and fixes each index `inr (inl m)` of the middle block. -/
def oppositeIndex : 𝔰.BesselIndex → 𝔰.BesselIndex
  | inl a => eStar a
  | eStar a => inl a
  | i => i

attribute [simp] floorOf.eq_1 floorOf.eq_2 floorOf.eq_3 floorOf.eq_4 oppositeIndex.eq_1
  oppositeIndex.eq_2 oppositeIndex.eq_3

/-- For `b ≤ ϱ` and an isometry `g`, the vector `g⁻¹ f_b`, where `f = (e_0, …, e_{ϱ-1}, z)` is the
frame `𝔰.besselFrame`. -/
def orbitPoint (b : Fin (𝔰.ϱ + 1)) (g : T.G) : 𝔰.BesselIndex → A :=
  g⁻¹.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1

/-- Floor against level: an index is either in a hyperbolic pair (floor below `ϱ`, and level equal
to the floor or to `2ϱ` minus it) or in the middle block (level `ϱ`, floor `ϱ` or `ϱ + 1`). -/
@[grind .]
lemma floorOf_level_cases (i : 𝔰.BesselIndex) :
    (floorOf i = level i ∨ level i + floorOf i = 2 * 𝔰.ϱ) ∧ floorOf i < 𝔰.ϱ ∨
    level i = 𝔰.ϱ ∧ 𝔰.ϱ ≤ floorOf i ∧ floorOf i ≤ 𝔰.n := by
  obtain a | (k | u) | a := i <;> simp [level]; lia

lemma oppositeIndex_oppositeIndex (i : 𝔰.BesselIndex) : oppositeIndex (oppositeIndex i) = i := by
  obtain a | m | a := i <;> rfl

lemma floorOf_oppositeIndex (i : 𝔰.BesselIndex) : floorOf (oppositeIndex i) = floorOf i := by
  obtain a | m | a := i <;> simp

/-- `oppositeIndex` reflects the level in `ϱ`. -/
lemma level_oppositeIndex_add_level (i : 𝔰.BesselIndex) :
    level (oppositeIndex i) + level i = 2 * 𝔰.ϱ := by
  obtain a | m | a := i
  · change 2 * 𝔰.ϱ - a + a = 2 * 𝔰.ϱ
    lia
  · exact (two_mul 𝔰.ϱ).symm
  · change a + (2 * 𝔰.ϱ - a) = 2 * 𝔰.ϱ
    lia

/-- `oppositeIndex` is an involution of the basis indices that keeps the floor `floorOf` and
reflects the level in `ϱ`. -/
lemma oppositeIndex_involutive_and_floorOf_level (i : 𝔰.BesselIndex) :
    oppositeIndex (oppositeIndex i) = i ∧
    floorOf (oppositeIndex i) = floorOf i ∧
    level (oppositeIndex i) + level i = 2 * 𝔰.ϱ :=
  ⟨oppositeIndex_oppositeIndex i, floorOf_oppositeIndex i, level_oppositeIndex_add_level i⟩

omit [StarRing A] in
/-- In the rows and columns of the hyperbolic pairs the Gram matrix is the permutation matrix of
`oppositeIndex`. -/
@[simp]
lemma splitGram_eq_ite_oppositeIndex (i j : 𝔰.BesselIndex)
    (h_pair : floorOf i < 𝔰.ϱ ∨ floorOf j < 𝔰.ϱ) :
    T.splitGram i j = if oppositeIndex i = j then 1 else 0 := by
  revert i j
  simp [splitGram, Matrix.one_apply]

open scoped Classical in
/-- Write `e_a`, `e*_a` for the basis vectors `inl a`, `inr (inr a)`. On each floor `a < ϱ` where
`P a` holds and `c = p a` is a unit, this isometry sends `e_a` to `c e*_a` and `e*_a` to
`(star c)⁻¹ e_a`; it fixes all other basis vectors. -/
def weylOn (P : ℕ → Prop) (p : ℕ → A) : T.G :=
  let M (p : ℕ → A) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
    of fun i j ↦
      let swapped : Prop := P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p (floorOf j))
      if i = (if swapped then oppositeIndex j else j) then
        if swapped then (if level j < 𝔰.ϱ then p (floorOf j) else (star (p (floorOf j)))⁻¹ʳ) else 1
      else
        0
  { val :=
      { val := M p
        inv := M (star p)
        val_inv := by
          ext
          simp [M, mul_apply, Matrix.one_apply]
          grind [oppositeIndex_involutive_and_floorOf_level, inverse_mul_cancel]
        inv_val := by
          ext
          simp [M, mul_apply, Matrix.one_apply]
          grind [oppositeIndex_involutive_and_floorOf_level, inverse_mul_cancel] }
    property := by
      ext
      simp [M, mul_apply, apply_ite star, inverse_star]
      grind [splitGram_eq_ite_oppositeIndex, oppositeIndex_involutive_and_floorOf_level,
        inverse_mul_cancel] }

/-- The Weyl element `w_p` of the first `l` hyperbolic pairs: `e_a ↦ p_a e*_a` and
`e*_a ↦ e_a / p̄_a` on the pairs `a < l`, fixing the other basis vectors. -/
def weylElem (p : ℕ → Aˣ) : T.G := weylOn (· < l) (p ·)

/-- The Weyl element `w_l(c)` of floor `l`: `e_l ↦ c e*_l` and `e*_l ↦ e_l / c̄`, fixing the other
basis vectors; it is `1` if `l ≥ ϱ` or `c` is not a unit. -/
def floorWeyl (c : A) : T.G := weylOn (· = l) fun _ ↦ c

/-- The inverse, in the sense of `Ring.inverse`, of the conjugate of a unit `u` is the conjugate of
`u⁻¹`. -/
@[simp ↓]
lemma inverse_star_unit (u : Aˣ) : (star ↑u)⁻¹ʳ = star u⁻¹.val := by aesop

/-! ### The subgroups and their entries -/

open MatrixAlgebra.Shape MatrixAlgebra.Shape.Form in
/-- The group `H_l` of the isometries that fix every basis vector of floor below `l`. -/
def _root_.MatrixAlgebra.Shape.Form.floorGroup : Subgroup T.G :=
  (agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ floorOf j < l) A
    fun _ _ _ hj ↦ Or.inr hj).subgroupOf T.G

open MatrixAlgebra.Shape MatrixAlgebra.Shape.Form in
/-- The group `𝒩_{<l}` of the isometries that are unitriangular when the basis vectors of floor
below `l` keep their level and all others are given the middle level `𝔰.ϱ`. -/
def _root_.MatrixAlgebra.Shape.Form.unipotentBelow : Subgroup T.G :=
  (unitriangular (fun i : 𝔰.BesselIndex ↦ if floorOf i < l then level i else 𝔰.ϱ) A).subgroupOf T.G

/-- The group `𝒩_l = H_l ∩ 𝒩_{<l+1}`: the elements of `unipotentBelow (l + 1)` that fix every
basis vector of floor below `l`. -/
def floorUnipotent : Subgroup T.G := T.floorGroup l ⊓ T.unipotentBelow (l + 1)

open MatrixAlgebra.Shape MatrixAlgebra.Shape.Form in
/-- The group `Q_l`. Its elements agree with the identity matrix at every entry `(i, j)` with
`level j ≤ level i` whose column `j` has floor and level both below `l`; when `𝔰.n < l` they do
so at every entry with `level j ≤ level i`. -/
def _root_.MatrixAlgebra.Shape.Form.partialUnitriangularGroup : Subgroup T.G :=
  (partialUnitriangular level
    (fun j : 𝔰.BesselIndex ↦ floorOf j < l ∧ level j < l ∨ 𝔰.n < l)
    (by
      intro i j hij hj
      have hi_floor : floorOf i ≤ level i + 1 := by grind
      exact hj.imp_left fun h ↦ ⟨by omega, by omega⟩)
    A).subgroupOf T.G

export MatrixAlgebra.Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

/-- An isometry is in the fixer `floorGroup l = H_l` if and only if it agrees with `1` in every
column of floor below `l`. -/
lemma mem_floorGroup :
    g ∈ floorGroup l ↔
      ∀ i j : 𝔰.BesselIndex, floorOf j < l →
        g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
  Iff.rfl

/-- An element of `H_l = floorGroup l` agrees with `1` in the rows of floor below `l` that belong to
a hyperbolic pair. -/
lemma floorGroup_apply_row (hg : g ∈ floorGroup l) (i j : 𝔰.BesselIndex) (hi : floorOf i < l)
    (hi_pair : floorOf i < 𝔰.ϱ) :
    g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by
  -- Read the entry `(oppositeIndex i, j)` of `gᴴ J g = J`: the column `oppositeIndex i` of `g` is
  -- that of `1`, so the left side is `g i j`.
  have h_isometry : (g.val.valᴴ * T.splitGram * g.val.val) (oppositeIndex i) j =
      T.splitGram (oppositeIndex i) j := congrFun₂ g.property _ _
  simpa [mem_floorGroup.1 hg, oppositeIndex_oppositeIndex, floorOf_oppositeIndex, hi, hi_pair,
    apply_ite, Matrix.one_apply, Matrix.mul_apply] using h_isometry

/-- An element of `H_l = floorGroup l` agrees with `1` in the rows of floor below both `l` and
`𝔰.ϱ`, and in the columns of floor below `l`. -/
lemma apply_eq_one_apply_of_mem_floorGroup (hg : g ∈ floorGroup l) (i j : 𝔰.BesselIndex)
    (h_floor : floorOf i < l ∧ floorOf i < 𝔰.ϱ ∨ floorOf j < l) :
    g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
  h_floor.elim (fun ⟨hi, hi_pair⟩ ↦ floorGroup_apply_row hg i j hi hi_pair)
    (mem_floorGroup.1 hg i j)

/-- An isometry is in `unipotentBelow l = 𝒩_{<l}` if and only if it agrees with `1` at every entry
`(i, j)` where the level of `j` is at most that of `i`, the floors from `l` on having level `ϱ`. -/
lemma mem_unipotentBelow :
    g ∈ unipotentBelow l ↔
      ∀ i j : 𝔰.BesselIndex,
        (if floorOf j < l then level j else 𝔰.ϱ) ≤ (if floorOf i < l then level i else 𝔰.ϱ) →
          g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
  Iff.rfl

/-- An isometry is in `partialUnitriangularGroup l = Q_l` if and only if it agrees with `1` at every
entry `(i, j)` with `level j ≤ level i` whose column has floor and level below `l` (or with any
column, if `ϱ + 1 < l`). -/
lemma mem_partialUnitriangularGroup :
    g ∈ partialUnitriangularGroup l ↔
      ∀ i j : 𝔰.BesselIndex, level j ≤ level i → floorOf j < l ∧ level j < l ∨ 𝔰.n < l →
        g.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
  forall₂_congr fun _ _ ↦ and_imp

/-- The floor of the frame vector number `b` is `b`. -/
lemma floorOf_besselFrame : floorOf (𝔰.besselFrame b) = b := by
  induction b using Fin.lastCases <;> simp

attribute [grind .] mem_floorGroup mem_unipotentBelow mem_partialUnitriangularGroup
  floorOf_besselFrame
  level_besselFrame apply_eq_one_apply_of_mem_floorGroup

/-- The vector `g⁻¹ f_b` is `e` if and only if `g` sends `e` to the frame vector `f_b`. -/
lemma orbitPoint_eq_iff : orbitPoint b g = e ↔ g *ᵥ e = Pi.single (𝔰.besselFrame b) 1 :=
  -- Matrices act on vectors by `*ᵥ`, so this is `g⁻¹ • f_b = e ↔ g • e = f_b`.
  (inv_smul_eq_iff (g := g)).trans eq_comm

/-- The frame vector `b` is the only basis vector of floor `b` and level at most `b`. -/
lemma eq_besselFrame_of_floorOf_eq {i : 𝔰.BesselIndex} (h_floor : floorOf i = b)
    (h_level : level i ≤ b) : i = 𝔰.besselFrame b := by
  revert i
  -- In each case for `b`, compare floor and level of each kind of index with those of `f_b`.
  induction b using Fin.lastCases <;> simp [level] <;> lia

/-- An element `s` of `H_b = floorGroup b` lies in `Q_{b+1} = partialUnitriangularGroup (b + 1)`
exactly when it fixes the frame vector `f_b = 𝔰.besselFrame b`, that is, when
`orbitPoint b s = s⁻¹ f_b` equals `f_b`. -/
lemma mem_partialUnitriangularGroup_succ_iff (hs : s ∈ floorGroup b) :
    s ∈ partialUnitriangularGroup (b + 1) ↔ orbitPoint b s = Pi.single (𝔰.besselFrame b) 1 := by
  have h_column : orbitPoint b s = Pi.single (𝔰.besselFrame b) 1 ↔
      ∀ i : 𝔰.BesselIndex, s.val i (𝔰.besselFrame b) =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (𝔰.besselFrame b) := by
    rw [orbitPoint_eq_iff]
    simp [funext_iff, ← Matrix.one_apply, Pi.single_apply]
  rw [h_column, mem_partialUnitriangularGroup]
  refine ⟨fun h_unitri i ↦ ?_, fun h_frame i j _ hj ↦ ?_⟩
  · by_cases hi : level (𝔰.besselFrame b) ≤ level i
    · exact h_unitri i _ hi (.inl (by simp [floorOf_besselFrame, level_besselFrame]))
    · -- A row of level below `b` has floor below `b`, so there `s` agrees with `1`.
      obtain ⟨h_low, h_pair⟩ : floorOf i < b ∧ floorOf i < 𝔰.ϱ := by grind
      exact floorGroup_apply_row hs i _ h_low h_pair
  · by_cases h_floor : floorOf j < b
    · exact mem_floorGroup.1 hs i j h_floor
    · -- The only other column with a condition is that of the frame vector.
      obtain ⟨h_floor_eq, h_level⟩ : floorOf j = b ∧ level j ≤ b := by lia
      rw [eq_besselFrame_of_floorOf_eq h_floor_eq h_level]
      exact h_frame i

/-- Two elements `σ`, `τ` of `H_b = floorGroup b` that send the frame vector `f_b` to the same
vector (`orbitPoint b σ⁻¹` is `σ f_b`) differ on the right by an element of `Q_{b+1} ∩ H_b`. -/
lemma inv_mul_mem_of_orbitPoint_eq (hσ : σ ∈ floorGroup b) (hτ : τ ∈ floorGroup b)
    (h_orbit : orbitPoint b σ⁻¹ = orbitPoint b τ⁻¹) :
    σ⁻¹ * τ ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b := by
  have h_mem : σ⁻¹ * τ ∈ floorGroup b := mul_mem (inv_mem hσ) hτ
  have h_image : τ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 =
      σ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 := by
    simpa [orbitPoint] using h_orbit.symm
  refine mem_inf.2 ⟨(mem_partialUnitriangularGroup_succ_iff h_mem).2 (orbitPoint_eq_iff.2 ?_),
    h_mem⟩
  calc (σ⁻¹ * τ).val.val *ᵥ Pi.single (𝔰.besselFrame b) 1
      = σ⁻¹.val.val *ᵥ τ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 := (mulVec_mulVec _ _ _).symm
    _ = σ⁻¹.val.val *ᵥ σ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 := by rw [h_image]
    _ = Pi.single (𝔰.besselFrame b) 1 := by simp [mulVec_mulVec, -mulVec_single]

/-- The unitriangular group `𝖴 = besselU` lies in every `Q_l = partialUnitriangularGroup l`. -/
@[simp] lemma _root_.PoincareMap.mem_partialUnitriangularGroup_of_mem_besselU (hg : g ∈ besselU) :
    g ∈ partialUnitriangularGroup l :=
  mem_partialUnitriangularGroup.2 fun i j h_level _ ↦ mem_besselU.1 hg i j h_level

/-- For `l ≥ ϱ` the group `𝒩_{<l} = unipotentBelow l` is the whole unitriangular group `𝖴`. -/
lemma unipotentBelow_eq_besselU (hl : 𝔰.ϱ ≤ l) : unipotentBelow l = T.besselU := by
  ext
  grind [mem_besselU]

/-! ### Inclusions, monotonicity and extreme cases -/

/-- Every `𝒩_{<l} = unipotentBelow l` lies in the unitriangular group `𝖴`. -/
lemma unipotentBelow_le_besselU : unipotentBelow l ≤ T.besselU := by
  grind [mem_besselU, IsConcreteLE.le_iff]

/-- Every `𝒩_{<j} = unipotentBelow j` lies in every `Q_l = partialUnitriangularGroup l`. -/
lemma unipotentBelow_le_partialUnitriangularGroup :
    T.unipotentBelow j ≤ partialUnitriangularGroup l :=
  fun _ hg ↦ mem_partialUnitriangularGroup_of_mem_besselU (unipotentBelow_le_besselU hg)

/-- The groups `𝒩_{<j} = unipotentBelow j` increase with `j`. -/
lemma unipotentBelow_le_succ : T.unipotentBelow j ≤ unipotentBelow (j + 1) := by
  grind [IsConcreteLE.le_iff]

/-- The groups `Q_l = partialUnitriangularGroup l` decrease as `l` grows. -/
lemma partialUnitriangularGroup_anti : Antitone T.partialUnitriangularGroup := by
  grind [IsConcreteLE.le_iff, Antitone]

/-- The fixers `H_l = floorGroup l` decrease as `l` grows. -/
lemma floorGroup_anti : Antitone T.floorGroup := by
  grind [IsConcreteLE.le_iff, Antitone]

@[simp]
lemma floorGroup_zero : T.floorGroup 0 = ⊤ := by grind [IsConcreteLE.le_iff]

/-- The fixer `H_l` is trivial for `l ≥ ϱ + 2`, as every floor is at most `ϱ + 1`. -/
lemma floorGroup_eq_bot (hl : 𝔰.ϱ + 2 ≤ l) : T.floorGroup l = ⊥ := by
  refine bot_unique fun g hg ↦ ?_
  ext i j
  exact mem_floorGroup.1 hg i j (by grind [floorOf_level_cases j])

/-- The group `Q_{ϱ+2}` is the unitriangular group `𝖴`. -/
@[simp]
lemma partialUnitriangularGroup_add_two_eq_besselU :
    partialUnitriangularGroup (𝔰.ϱ + 2) = T.besselU := by
  ext
  grind [mem_besselU]

/-- In the fixer `H_ϱ` of all hyperbolic pairs, `Q_{ϱ+1}` cuts out the fixer `H_{ϱ+1}` of these
pairs and of `z`. -/
lemma partialUnitriangularGroup_inf_floorGroup_last :
    partialUnitriangularGroup (𝔰.top + 1) ⊓ floorGroup 𝔰.top = T.floorGroup 𝔰.n := by
  ext
  grind [mem_inf]

/-- The fixer `H_l = floorGroup l` lies in `Q_l = partialUnitriangularGroup l`. -/
@[simp] lemma _root_.PoincareMap.mem_partialUnitriangularGroup_of_mem_floorGroup (hg : g ∈ floorGroup l) :
    g ∈ partialUnitriangularGroup l :=
  mem_partialUnitriangularGroup.2 fun i j _ hj ↦
    mem_floorGroup.1 hg i j (by grind [floorOf_level_cases j])

/-- The fixer `H_l` of the floors below `l` meets the unitriangular group `𝒩_{<j}` of the floors
below `j` trivially when `j ≤ l` or `ϱ ≤ l`. -/
lemma eq_one_of_mem_floorGroup_inf (hg : g ∈ floorGroup l ⊓ unipotentBelow j)
    (hj : j ≤ l ∨ 𝔰.ϱ ≤ l) : g = 1 := by
  obtain ⟨hg_floor, hg_unipotent⟩ := mem_inf.1 hg
  ext row col
  by_cases h_fixed : floorOf row < l ∧ floorOf row < 𝔰.ϱ ∨ floorOf col < l
  · exact apply_eq_one_apply_of_mem_floorGroup hg_floor row col h_fixed
  · -- Otherwise both indices are given the middle level `ϱ`.
    exact mem_unipotentBelow.1 hg_unipotent row col (by grind)

/-- For `s` in the step `𝒩_l = floorUnipotent l` and `a ≠ l`, the entry of `s` just above the
diagonal at the frame vectors `(a, a + 1)` vanishes. -/
lemma floorUnipotent_superdiag_eq_zero (a : Fin 𝔰.ϱ) (hs : s ∈ floorUnipotent l) (hl : l ≠ a) :
    s.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) = 0 := by
  obtain ⟨h_floor, h_unipotent⟩ := mem_inf.1 hs
  rw [← one_apply_ne (α := A) (besselFrame_injective.ne a.castSucc_lt_succ.ne)]
  obtain h_lt | h_gt := hl.symm.lt_or_gt
  · -- The row `a` has floor below `l`.
    exact apply_eq_one_apply_of_mem_floorGroup h_floor _ _
      (.inl (by simp [h_lt]))
  · -- Both indices are given the middle level `ϱ`.
    exact mem_unipotentBelow.1 h_unipotent _ _ (by grind)

end FloorGroups
end Floors
end PoincareMap

end
