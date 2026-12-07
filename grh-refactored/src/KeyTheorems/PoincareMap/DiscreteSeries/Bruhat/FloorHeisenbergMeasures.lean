module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.General.Measure.QuadricDisintegration
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.EichlerIsometries

/-!
# Heisenberg groups and Haar volume of the floors

Eichler transformations parametrise each Heisenberg subgroup and describe the action of
the Bessel subgroup. Extension by zero pushes Haar volume to the chosen floor.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

open MatrixAlgebra UnitaryGroups

@[expose] public section

noncomputable section

namespace PoincareMap
namespace Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure Sum Function ENNReal Fintype FloorGroups Filter TraceOne Place U
  Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

namespace FloorGroups

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ)
  {g s : T.G} [H : IsHermitianUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

/-! ### The Heisenberg groups of the floors and the Bessel subgroup -/

/-- The isometry ν(v, β) of floor a: the Eichler transformation with
e*_a ↦ e*_a + v + (β − τh(v,v))e_a, for β skew. Here v is a vector of the floors at least a + 1,
extended by zero. -/
def _root_.PoincareMap.Floors.TraceOne.heisenbergElem : U T.splitGram :=
  let v := inclMatrix A (↑) *ᵥ p.1
  U.of H.2
      (eichlerMap T.splitGram (Pi.single (inl a) 1) (-v)
        (element * star v ⬝ᵥ T.splitGram *ᵥ v - p.2)) <| by
    -- The Eichler map is unitary: `e_a` is isotropic and orthogonal to `v`, and the parameter has
    -- trace `h(v, v)` because `τ + star τ = 1` and `p.2` is skew.
    have h_trace : element * star v ⬝ᵥ T.splitGram *ᵥ v - p.2 +
        star (element * star v ⬝ᵥ T.splitGram *ᵥ v - (p.2 : A)) =
          star (-v) ⬝ᵥ T.splitGram *ᵥ (-v) := by
      simp [IsHermitianUnit.conjTranspose_eq, ↓ star_dotProduct_mulVec_comm, mulVec_neg]
      grind
    obtain ⟨e, he⟩ :=
      exists_unitary_eq_eichlerMap (x := Pi.single (inl a) 1) H.conjTranspose_eq (by simp)
        (by simp [v, inclMatrix_val_mulVec]) h_trace
    rw [← he]
    exact e.2

/-- The Heisenberg element ν(v, β) sends w to w + w(e*_a)v + ((β − τh(v, v))w(e*_a) − h(v, w))e_a.
Here w(e*_a) is the e*_a coordinate of w, and v is the vector of floors at least a + 1, extended by
zero. -/
@[local simp ↓]
lemma heisenbergElem_mulVec (w : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex → A) :
    let v := inclMatrix A (↑) *ᵥ p.1
    heisenbergElem (T := T) a p *ᵥ w =
      w + w (eStar a) • v +
        ((p.2 - element * star v ⬝ᵥ T.splitGram *ᵥ v) * w (eStar a) - star v ⬝ᵥ T.splitGram *ᵥ w) •
          Pi.single (inl a) 1 := by
  have h_coe : (heisenbergElem (T := T) a p).val.val =
      eichlerMap T.splitGram (Pi.single (inl a) 1) (-(inclMatrix A (↑) *ᵥ p.1))
        (element * star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1 -
          p.2) := rfl
  have h_pair : star (Pi.single (inl a) (1 : A)) ⬝ᵥ T.splitGram *ᵥ w = w (eStar a) := by simp
  rw [h_coe, eichlerMap_mulVec, h_pair]
  simp only [star_neg, neg_dotProduct]
  module

/-- Let `A` have a trace-one element τ (τ + τ̄ = 1) and let `T.splitGram` be hermitian and
invertible. For a < ϱ, a vector v on the basis indices of floor at least a + 1 and a skew-adjoint β,
the Heisenberg element ν(v, β) of floor a lies in N_a = G_a ∩ N_(<a+1). Here ν(v, β) is the Eichler
transformation e*_a ↦ e*_a + v + (β − τh(v,v))e_a, and G_a is the group of isometries fixing every
basis vector of floor below a. -/
lemma heisenbergElem_mem_floorUnipotent : heisenbergElem (T := T) a p ∈ floorUnipotent a := by
  -- The matrix differs from `1` only in row `e_a` and in column `e*_a`, and the entries of `v`
  -- vanish on the floors at most `a`: compare the entries with those of `1`.
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · simp [mem_floorGroup, heisenbergElem, eichlerMap, vecMulVec, Pi.single_apply,
      inclMatrix_val_mulVec, sub_eq_zero, -mulVec_mulVec]
    grind [star_zero]
  · simp [mem_unipotentBelow, heisenbergElem, eichlerMap, vecMulVec, Pi.single_apply,
      inclMatrix_val_mulVec, BesselIndex.level, sub_eq_zero, -mulVec_mulVec]
    grind [star_zero]

variable {a p q}

/-- Let `s` lie in `G_{a+1}` (`floorGroup (a + 1)`), the group fixing the basis vectors of floor at
most a. Let ν(v, β) = `heisenbergElem a (v, β)` be the Heisenberg isometry of floor a, where v is a
vector on the floors at least a + 1 and β is skew-adjoint. Then s ν(v, β) = ν(sv, β) s, where sv is
the block of s on the floors at least a + 1 applied to v. -/
lemma mul_heisenbergElem (h : s ∈ floorGroup (a + 1)) :
    s * heisenbergElem a p =
      heisenbergElem a (s.val.val.toSquareBlockProp (a + 1 ≤ floorOf ·) *ᵥ p.1, p.2) * s := by
  -- `s` fixes `e_a`, keeps the form and acts on `V_(a+1)` by its block
  set v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ p.1 with hv
  have h_block :
      inclMatrix A (↑) *ᵥ s.val.val.toSquareBlockProp (a + 1 ≤ floorOf ·) *ᵥ p.1 = s.val.val *ᵥ v :=
    inclMatrix_mulVec_floor_block a.2 h p.1
  have h_fix : s.val.val *ᵥ Pi.single (inl a) (1 : A) = Pi.single (inl a) 1 := by
    have h_point : orbitPoint a.castSucc s = Pi.single (𝔰.besselFrame a.castSucc) 1 :=
      (mem_partialUnitriangularGroup_succ_iff (by grind)).1
        (mem_partialUnitriangularGroup_of_mem_floorGroup h)
    simpa using orbitPoint_eq_iff.1 h_point
  have h_coord (w : 𝔰.BesselIndex → A) : (s.val.val *ᵥ w) (eStar a) = w (eStar a) := by
    simpa [h_fix, -mulVec_mulVec] using form_mulVec_mulVec s (Pi.single (inl a) 1) w
  ext : 2
  refine ext_iff_mulVec.2 fun w ↦ ?_
  simp [h_block, ← hv, ← mulVec_mulVec, mulVec_add, mulVec_smul, h_fix, h_coord, form_mulVec_mulVec]

/-- The Heisenberg group law: ν(v, β)ν(v', β') = ν(v + v', β + β' + (x − x̄)), where x = τh(v', v).
Here v and v' are vectors of the floors at least a + 1, extended by zero, β and β' are skew, h is
the form of the Gram matrix, and τ is the given element with τ + τ̄ = 1.

A special case of the composition law of Eichler–Siegel transformations on the unipotent radical of
an isotropic line's stabiliser, in matrix coordinates for one floor. -/
lemma heisenbergElem_mul :
    (heisenbergElem a p * heisenbergElem a q : T.G) =
      heisenbergElem a
        (p.1 + q.1,
          p.2 + q.2 +
            skewPart
              (element * star (inclMatrix A (↑) *ᵥ q.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ
                p.1)) := by
  set v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ p.1 with hv
  set v' : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ q.1 with hv'
  -- apply both sides to a vector; the vectors `v`, `v'` and `e_a` have coordinate `0` at `e*_a`
  have hv_coord : v (eStar a) = 0 := by simp [v, inclMatrix_val_mulVec]
  have hv'_coord : v' (eStar a) = 0 := by simp [v', inclMatrix_val_mulVec]
  have h_orth : star v ⬝ᵥ T.splitGram *ᵥ Pi.single (inl a) 1 = 0 := by
    simp [v, inclMatrix_val_mulVec]
  have h_star : star (star v' ⬝ᵥ T.splitGram *ᵥ v) = star v ⬝ᵥ T.splitGram *ᵥ v' :=
    star_dotProduct_mulVec_comm IsHermitianUnit.conjTranspose_eq v' v
  ext : 2
  refine ext_iff_mulVec.2 fun w ↦ ?_
  simp [← hv, ← hv', ← mulVec_mulVec, mulVec_add, mulVec_smul, hv_coord, hv'_coord, h_star]
  rw [eq_sub_of_add_eq' (element_add_star (A := A))]
  module

/-- Read the Heisenberg parameters at floor `a` from a vector. -/
def heisenbergParamsOfVector (a : Fin 𝔰.ϱ) (w : 𝔰.BesselIndex → A) :
    ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A :=
  (fun i ↦ w i.val, skewPart (star element * w (inl a)))

/-- The parameters recover an isotropic vector supported at and above floor `a` with
coordinate one at `eStar a`. -/
lemma heisenbergParamsOfVector_spec {w : 𝔰.BesselIndex → A}
    (h_lower : ∀ j : 𝔰.BesselIndex, floorOf j < a → w j = 0) (h_top : w (eStar a) = 1)
    (h_isotropic : star w ⬝ᵥ T.splitGram *ᵥ w = 0) :
    w = (heisenbergElem (T := T) a (heisenbergParamsOfVector a w)).val.val *ᵥ Pi.single (eStar a) 1 := by
  let v : {j : 𝔰.BesselIndex // a + 1 ≤ floorOf j} → A := fun j ↦ w j.val
  let d := w (inl a)
  have hw : w = Pi.single (eStar a) 1 + inclMatrix A Subtype.val *ᵥ v + d • Pi.single (inl a) 1 := by
    simp [v, d, funext_iff, Pi.single_apply, inclMatrix_val_mulVec] at h_lower ⊢
    grind
  change w = (heisenbergElem (T := T) a (v, skewPart (star element * d))).val.val *ᵥ
    Pi.single (eStar a) 1
  rw [hw] at h_isotropic ⊢
  -- isotropy determines `d + star d`, and the skew parameter supplies the rest of `d`
  have h_trace : d + star d = -(star (inclMatrix A (↑) *ᵥ v) ⬝ᵥ T.splitGram *ᵥ
      inclMatrix A (↑) *ᵥ v) := by
    simp [mulVec_add, mulVec_smul, inclMatrix_val_mulVec, -mulVec_mulVec] at h_isotropic
    grind
  have h_coef : star element * d - element * star d - element * star (inclMatrix A (↑) *ᵥ v) ⬝ᵥ
    T.splitGram *ᵥ
      inclMatrix A (↑) *ᵥ v = d := by
    grind
  simp [inclMatrix_val_mulVec, h_coef, -mulVec_mulVec]

/-- Read the Heisenberg parameters from the scaled column `i` of `g`. -/
def heisenbergParamsOfColumn (a : Fin 𝔰.ϱ) (g : T.G) (i : 𝔰.BesselIndex) (c : A) :
    ({j : 𝔰.BesselIndex // a + 1 ≤ floorOf j} → A) × skewAdjoint A :=
  heisenbergParamsOfVector a (g.val.val *ᵥ Pi.single i c)

/-- The scaled column at floor `a` is recovered by the corresponding Heisenberg element when
its `eStar a` entry is one. -/
lemma heisenbergParamsOfColumn_spec (i : 𝔰.BesselIndex) (c : A) (h : g ∈ floorGroup a)
    (h_floor : floorOf i = a) (h_entry : g.val (eStar a) i * c = 1) :
    g *ᵥ Pi.single i c =
      (heisenbergElem (T := T) a (heisenbergParamsOfColumn a g i c)).val.val *ᵥ Pi.single (eStar a) 1 := by
  set w : 𝔰.BesselIndex → A := g.val.val *ᵥ Pi.single i c
  -- `w` vanishes on the floors below `a`, has the entry `1` at `e*_a`, and is isotropic
  have lower (j : 𝔰.BesselIndex) (hj : floorOf j < a) : w j = 0 := by
    simp [w, apply_eq_one_apply_of_mem_floorGroup h j i (by grind),
      one_apply_ne (show j ≠ i by grind)]
  have top : w (eStar a) = 1 := by simpa [w, mul_comm] using h_entry
  have isotropic : star w ⬝ᵥ T.splitGram *ᵥ w = 0 := by
    have h_zero : star (Pi.single i c) ⬝ᵥ T.splitGram *ᵥ Pi.single i c = 0 := by
      simp [h_floor]
      grind [oppositeIndex_involutive_and_floorOf_level]
    exact (form_mulVec_mulVec g _ _).trans h_zero
  exact heisenbergParamsOfVector_spec lower top isotropic

omit [TraceOne A] [IsHermitianUnit T.splitGram] in
/-- If g⁻¹s lies in Q_{a+1} ∩ G_a and ge*_a = se*_a, then g⁻¹s lies in G_{a+1}. -/
lemma inv_mul_mem_floorGroup_succ (h : g⁻¹ * s ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a)
    (h_eq : g.val.val *ᵥ Pi.single (eStar a) 1 = s.val.val *ᵥ Pi.single (eStar a) 1) :
    g⁻¹ * s ∈ floorGroup (a + 1) := by
  have h_fix : (g⁻¹ * s).val.val *ᵥ Pi.single (eStar a) 1 = Pi.single (eStar a) 1 := by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h_eq]
    simp [mulVec_mulVec, -mulVec_single]
  refine mem_floorGroup.2 fun i j hj ↦ ?_
  by_cases h_star : j = eStar a
  · rw [h_star]
    simpa [Pi.single_apply, one_apply] using congrFun h_fix i
  · -- the other columns of floor at most `a` are those of the identity matrix by `h`
    grind [level_le_or_exists_eq_eStar, mem_inf, Fin.ext_iff]

/-- The Heisenberg correction read from the distinguished column raises the floor. -/
lemma heisenbergParamsOfColumn_floorGroup
    (h : g ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a) :
    g⁻¹ * heisenbergElem a (heisenbergParamsOfColumn a g (eStar a) 1) ∈ floorGroup (a + 1) := by
  -- `g e*_a` has the entry `1` at `e*_a`, so it is the image of `e*_a` under some
  -- `heisenbergElem a p`
  have entry : g.val (eStar a) (eStar a) * 1 = 1 := by
    grind [partialUnitriangularGroup_apply_eStar h.1, one_apply_eq]
  let p := heisenbergParamsOfColumn a g (eStar a) 1
  have hp : g.val.val *ᵥ Pi.single (eStar a) 1 =
      (heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (eStar a) 1 :=
    heisenbergParamsOfColumn_spec (eStar a) 1 h.2 rfl entry
  obtain ⟨h_floor, h_unip⟩ := heisenbergElem_mem_floorUnipotent (T := T) a p
  have h_mem : g⁻¹ * heisenbergElem a p ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a :=
    mul_mem (inv_mem h) ⟨unipotentBelow_le_partialUnitriangularGroup h_unip, h_floor⟩
  exact inv_mul_mem_floorGroup_succ h_mem hp

/-- Split off the Heisenberg correction at floor `l`. -/
def splitFloorStep (l : ℕ) (s : T.G) : T.G × T.G :=
  if hl : l < 𝔰.ϱ then
    let a : Fin 𝔰.ϱ := ⟨l, hl⟩
    let ν : T.G := heisenbergElem a (heisenbergParamsOfColumn a s⁻¹ (eStar a) 1)
    (s * ν, ν⁻¹)
  else (s, 1)

/-- The first factor fixes the next floor and the second is the unipotent correction at `l`. -/
lemma splitFloorStep_spec (h : s ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
    (splitFloorStep l s).1 ∈ floorGroup (l + 1) ∧
      (splitFloorStep l s).2 ∈ floorUnipotent l ∧
      s = (splitFloorStep l s).1 * (splitFloorStep l s).2 := by
  by_cases hl : l < 𝔰.ϱ
  · let a : Fin 𝔰.ϱ := ⟨l, hl⟩
    let p := heisenbergParamsOfColumn a s⁻¹ (eStar a) 1
    have hp := heisenbergParamsOfColumn_floorGroup (a := a) (g := s⁻¹) (inv_mem h)
    rw [splitFloorStep, dite_eq_left hl]
    change s * heisenbergElem a p ∈ floorGroup (l + 1) ∧
      (heisenbergElem (T := T) a p)⁻¹ ∈ floorUnipotent l ∧
      s = s * heisenbergElem a p * (heisenbergElem a p)⁻¹
    exact ⟨by simpa only [inv_inv] using hp,
      inv_mem (heisenbergElem_mem_floorUnipotent a p), by simp⟩
  · rw [splitFloorStep, dite_eq_right hl]
    exact ⟨by grind [mem_inf], one_mem _, by simp⟩

/-- Apply the one-floor correction successively to the first `j` floors. -/
def floorFactors : ℕ → T.G → T.G × T.G
  | 0, s => (s, 1)
  | j + 1, s =>
    let p := floorFactors j s
    let q := splitFloorStep j p.1
    (q.1, q.2 * p.2)

/-- The factors lie in the floor stabilizer and the unipotent group below `j`, respectively. -/
lemma floorFactors_spec {j : ℕ} (hs : s ∈ partialUnitriangularGroup j) :
    (floorFactors j s).1 ∈ floorGroup j ∧ (floorFactors j s).2 ∈ unipotentBelow j ∧
      s = (floorFactors j s).1 * (floorFactors j s).2 := by
  induction j with
  | zero => simp [floorFactors]
  | succ j ih =>
    have hs_j : s ∈ partialUnitriangularGroup j := by grind
    obtain ⟨hγ, hν, h_eq⟩ := ih hs_j
    let γ := (floorFactors j s).1
    let ν := (floorFactors j s).2
    have h_prod : γ * ν ∈ partialUnitriangularGroup (j + 1) := h_eq ▸ hs
    have hγ_unitri : γ ∈ partialUnitriangularGroup (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 h_prod
    obtain ⟨hg, hn, hγ_eq⟩ := splitFloorStep_spec ⟨hγ_unitri, hγ⟩
    let q := splitFloorStep j γ
    change q.1 ∈ floorGroup (j + 1) ∧ q.2 * ν ∈ unipotentBelow (j + 1) ∧ s = q.1 * (q.2 * ν)
    refine ⟨hg, mul_mem hn.2 (unipotentBelow_le_succ hν), ?_⟩
    calc s = γ * ν := h_eq
      _ = (q.1 * q.2) * ν := congrArg (· * ν) hγ_eq
      _ = q.1 * (q.2 * ν) := mul_assoc ..

/-- An element of `Q_(l+1) ∩ G_l` is a product of an element of `G_(l+1)` and one of `N_l`. -/
lemma exists_floorGroup_mul_floorUnipotent
    (h : s ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
    ∃ g ∈ floorGroup (l + 1), ∃ ν ∈ floorUnipotent l, s = g * ν :=
  ⟨_, (splitFloorStep_spec h).1, _, (splitFloorStep_spec h).2.1, (splitFloorStep_spec h).2.2⟩

/-- An element of `Q_j` factors through the floor stabilizer and the unipotent group below `j`. -/
lemma exists_floorGroup_mul_unipotentBelow {j : ℕ} (hs : s ∈ partialUnitriangularGroup j) :
    ∃ γ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, s = γ * ν :=
  ⟨_, (floorFactors_spec hs).1, _, (floorFactors_spec hs).2.1, (floorFactors_spec hs).2.2⟩

/-- The Bessel subgroup factors in unipotent-then-stabilizer order. -/
def besselGroupFactors (s : T.G) : T.G × T.G :=
  let q := floorFactors 𝔰.n s
  (q.1 * q.2 * q.1⁻¹, q.1)

/-- The explicit Bessel factors belong to `besselU` and `besselH`, respectively. -/
lemma besselGroupFactors_spec (hs : s ∈ besselS) :
    (besselGroupFactors s).1 ∈ besselU ∧ (besselGroupFactors s).2 ∈ besselH ∧
      s = (besselGroupFactors s).1 * (besselGroupFactors s).2 := by
  obtain ⟨hh, hν, h_eq⟩ := floorFactors_spec hs
  refine ⟨unipotentBelow_le_besselU (conj_mem_unipotentBelow hh hν), hh, ?_⟩
  simpa [besselGroupFactors, mul_assoc] using h_eq

/-- Let `A` have a trace-one element and let the Gram matrix `T.splitGram` of the whole space be
hermitian and invertible. Then an isometry s lies in the Bessel subgroup `besselS`, the subgroup
generated by `besselU` and `besselH`, if and only if s = uh. Here u lies in `besselU`, the
isometries that are block upper unitriangular for the levels with identity middle block, and h lies
in `besselH`, the isometries fixing every basis vector of floor at most ϱ (the `e_a`, the `e*_a` and
`z`). -/
lemma _root_.PoincareMap.mem_besselS : s ∈ besselS ↔ ∃ u ∈ besselU, ∃ h ∈ besselH, s = u * h := by
  constructor
  · intro hs
    obtain ⟨hu, hh, h_eq⟩ := besselGroupFactors_spec hs
    exact ⟨_, hu, _, hh, h_eq⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact mul_mem (mem_partialUnitriangularGroup_of_mem_besselU hu)
      (mem_partialUnitriangularGroup_of_mem_floorGroup hh)

/-- If the Gram matrix of the whole space is hermitian and invertible, then the Bessel subgroup
`besselS` normalises `besselU0`, the group of the elements of `besselU` that fix the frame. -/
lemma besselS_le_normalizer_besselU0 : T.besselS ≤ Subgroup.normalizer T.besselU0 := by
  refine le_normalizer_iff.2 fun s hs u hu ↦ ?_
  obtain ⟨hu, h_frame⟩ := mem_besselU0_iff.1 hu
  refine mem_besselU0_iff.2 ⟨(besselS_le_normalizer_besselU hs u).1 hu, ?_⟩
  -- with `s⁻¹ = v * h`, the frame block ignores `h` and is multiplicative in `u` and `v`
  obtain ⟨v, hv, h, hh, hs_inv⟩ := mem_besselS.1 (inv_mem hs)
  calc
    frameMatrix (s * u * s⁻¹) = frameMatrix s * frameMatrix u * frameMatrix v := by
      rw [hs_inv, ← mul_assoc, frameMatrix_mul_besselH _ hh, frameMatrix_mul hv, frameMatrix_mul hu]
    _ = frameMatrix (s * s⁻¹) := by
      rw [h_frame, mul_one, hs_inv, ← mul_assoc, frameMatrix_mul_besselH _ hh, frameMatrix_mul hv]
    _ = 1 := by simpa using (mem_besselU0_iff.1 (one_mem T.besselU0)).2

/-- Induction along the groups N_(<j), for a hermitian invertible Gram matrix. Suppose C 0 1 holds,
and C j ν implies C (j+1) (γν) for all γ in N_j. Then C j s holds for every s in N_(<j). -/
lemma unipotentBelow_induction {C : ℕ → T.G → Prop} (h_one : C 0 1)
    (h_step : ∀ j : ℕ, ∀ γ ∈ floorUnipotent j, ∀ ν : T.G, C j ν → C (j + 1) (γ * ν)) (j : ℕ) :
    ∀ s ∈ unipotentBelow j, C j s := by
  induction j with
  | zero =>
    intro s hs
    have h_eq : s = 1 :=
      eq_one_of_mem_floorGroup_inf ⟨floorGroup_zero.ge (mem_top s), hs⟩ (Or.inl le_rfl)
    rwa [h_eq]
  | succ j ih =>
    intro s hs
    -- write `s = γ * ν` with `γ ∈ floorGroup j` and `ν ∈ unipotentBelow j`; then `γ = s * ν⁻¹` lies
    -- in `unipotentBelow (j + 1)`
    obtain ⟨γ, hγ, ν, hν, rfl⟩ :=
      exists_floorGroup_mul_unipotentBelow (j := j) (unipotentBelow_le_partialUnitriangularGroup hs)
    have γ_mem : γ ∈ unipotentBelow (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_succ hν)).1 hs
    exact h_step j γ ⟨hγ, γ_mem⟩ ν (ih ν hν)

/-- Let `A` have a trace-one element τ and let `T.splitGram` be hermitian and invertible. For a < ϱ,
every g in N_a = G_a ∩ N_(<a+1) equals a Heisenberg element ν(v, β) of floor a, for some vector v on
the indices of floor at least a + 1 and some skew-adjoint β. Here ν(v, β) is the Eichler
transformation e*_a ↦ e*_a + v + (β − τh(v,v))e_a.

A weaker form of the standard parametrization of the unipotent radical of an isotropic line's
stabiliser by Eichler–Siegel transformations. It gives existence only, for one floor, without
uniqueness of parameters. -/
lemma exists_eq_heisenbergElem_of_mem (h : g ∈ floorUnipotent a) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A, g = heisenbergElem a p := by
  let p := heisenbergParamsOfColumn a g (eStar a) 1
  have hp : g⁻¹ * heisenbergElem a p ∈ floorGroup (a + 1) :=
    heisenbergParamsOfColumn_floorGroup ⟨unipotentBelow_le_partialUnitriangularGroup h.2, h.1⟩
  -- `g⁻¹ * heisenbergElem a p` lies in both `floorGroup (a + 1)` and `unipotentBelow (a + 1)`, so
  -- it is `1`
  have h_nilp : g⁻¹ * heisenbergElem a p ∈ unipotentBelow (a + 1) :=
    (mul_mem (inv_mem h) (heisenbergElem_mem_floorUnipotent a p)).2
  exact ⟨p, inv_mul_eq_one.1 (eq_one_of_mem_floorGroup_inf ⟨hp, h_nilp⟩ (by simp))⟩

/-- Let `A` have a trace-one element τ (τ + τ̄ = 1) and let `T.splitGram` be hermitian and
invertible, with h(v, w) = v* · `T.splitGram` · w. For a < ϱ, a vector v on the indices of floor at
least a + 1 (extended by zero) and a skew-adjoint β, the inverse of the Heisenberg element ν(v, β)
of floor a is ν(−v, x − x̄ − β), where x = τh(v, v). -/
lemma heisenbergElem_inv :
    (heisenbergElem (T := T) a p)⁻¹ =
      heisenbergElem a
        (-p.1,
          skewPart
            (element *
              star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1) - p.2) := by
  refine inv_eq_of_mul_eq_one_right (heisenbergElem_mul.trans ?_)
  ext : 2
  -- the vectors cancel and so do the two corrections `x − x̄`
  simp [heisenbergElem, eichlerMap, mulVec_neg]

/-- The Heisenberg element ν(v, β) of floor a acts on the frame by a matrix that differs from `1`
only in row a, by the products −h(v, f_c) with the frame vectors. -/
lemma frameMatrix_heisenbergElem :
    frameMatrix (heisenbergElem (T := T) a p) =
      1 - vecMulVec (Pi.single a.castSucc 1) fun c : Fin (𝔰.ϱ + 1) ↦
        star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ Pi.single (𝔰.besselFrame c) 1 := by
  refine Matrix.ext fun b c ↦ ?_
  have h_dual : (Pi.single (𝔰.besselFrame c) 1 : 𝔰.BesselIndex → A) (eStar a) = 0 := by
    cases c using Fin.lastCases <;> simp
  have h_col : frameMatrix (heisenbergElem (T := T) a p) b c =
      ((heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (𝔰.besselFrame c) 1)
        (𝔰.besselFrame b) := by
    simp [frameMatrix, -heisenbergElem_mulVec]
  rw [h_col, heisenbergElem_mulVec, h_dual, ← besselFrame_castSucc]
  simp [vecMulVec_apply, Pi.single_apply, one_apply, besselFrame_injective.eq_iff, sub_eq_add_neg,
    -besselFrame_castSucc]

/-- Let s be in G_{a+1}, so that s fixes the basis vectors of floor below a + 1. Let v be a vector
of the floors at least a + 1, extended by zero, let β be skew, and let ν(v,
β) = `heisenbergElem a (v, β)` be the Eichler transformation e*_a ↦ e*_a + v + (β − τh(v,v))e_a.
Then the sum of the entries just above the diagonal of the block of sν(v, β)s⁻¹ on the frame (f_0,
…, f_ϱ) = (e_0, …, e_(ϱ-1), z) equals −h(v, s⁻¹f_{a+1}), where s⁻¹f_{a+1} is
`orbitPoint a.succ s`. -/
lemma simpleRootSum_conj_heisenbergElem (hs : s ∈ floorGroup (a + 1)) :
    simpleRootSum (s * heisenbergElem a p * s⁻¹) =
      -(star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ s) := by
  -- conjugation by `s` applies `s` to the vector of the Heisenberg element
  rw [mul_heisenbergElem hs, mul_inv_cancel_right, ← form_mulVec_mulVec s,
    ← inclMatrix_mulVec_floor_block a.2 hs, orbitPoint_eq_iff.1 rfl]
  -- the entries at the simple roots are read off the matrix on the frame
  change ∑ b : Fin 𝔰.ϱ, frameMatrix (heisenbergElem (T := T) a _) b.castSucc b.succ = _
  simp [frameMatrix_heisenbergElem, vecMulVec_apply, Pi.single_apply, one_apply,
    (Fin.castSucc_lt_succ ..).ne]

end FloorGroups

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-- Haar measure of `V_l`, as a measure on all vectors: the image of the volume on the coordinates
of floor at least `l` under extension by zero. -/
abbrev FloorGroups.floorVolume (l : ℕ) : Measure (𝔰.BesselIndex → A) :=
  Measure.map (fun v ↦ inclMatrix A (Subtype.val : {i // l ≤ floorOf i} → 𝔰.BesselIndex) *ᵥ v)
    volume

end Floors
end PoincareMap

end
