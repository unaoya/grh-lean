module

public import Foundations.LinearAlgebra.Base
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent

/-!
# Descent of line-bundle sections and frames

Use descent to compare frames, and prove compatibility of line-bundle isomorphisms with tensor products.

## Relation to the literature

Source: known. These are standard facts on line bundles and faithfully flat descent, in the language of ring-valued points.
-/

open MatrixAlgebra

namespace Existence.LandsIn
end Existence.LandsIn
namespace Existence.LineBundle
end Existence.LineBundle
namespace Existence.LineBundle.IsIsomorphic
end Existence.LineBundle.IsIsomorphic
namespace Existence.PointFn
end Existence.PointFn

@[expose] public section

noncomputable section

namespace Existence

/-!
## Descent of sections and frames, the Picard group and its pull-back

* `Existence.LineBundle.IsIsomorphic.exists_isFrame`, `Existence.LineBundle.IsIsomorphic.mul`: having a frame
  is invariant under isomorphism, and isomorphism is compatible with tensor products.
-/

section PicardGroup

open CategoryTheory AlgebraicGeometry PointFn Ring LandsIn LineBundle

variable {X Y Z : Scheme} {ι κ : Type}
  {A : CommRingCat} {L : LineBundle X ι} {M : LineBundle X κ} {u s : ι → PointFn X}
  (K : LineBundle X ι) (p : Y ⟶ X) (q : Z ⟶ Y)

namespace LineBundle

/-- At the points of `K.opens i ⊓ K.opens j` the transition functions `K.transition i j` and
`K.transition j i` of a line bundle are inverse to each other. -/
lemma transition_mul_transition {i j : ι} {t : Spec A ⟶ X} (hi : LandsIn t (K.opens i))
    (hj : LandsIn t (K.opens j)) : K.transition i j A t * K.transition j i A t = 1 := by
  rw [K.transition_trans i j i A t hi hj hi, K.transition_self i A t hi]

/-- A transition function `K.transition i j` of a line bundle is a unit at the points of
`K.opens i ⊓ K.opens j`. -/
lemma isUnit_transition {i j : ι} {t : Spec A ⟶ X} (hi : LandsIn t (K.opens i))
    (hj : LandsIn t (K.opens j)) : IsUnit (K.transition i j A t) :=
  IsUnit.of_mul_eq_one (K.transition j i A t) (transition_mul_transition K hi hj)

@[simp]
lemma pull_comp : K.pull (q ≫ p) = (K.pull p).pull q := rfl

@[simp]
lemma pull_id : K.pull (𝟙 X) = K := rfl

/-- Let `π : Y ⟶ X` be flat, surjective and quasi-compact, and let `u` be a section of the
pullback of `M ⊗ L⁻¹` along `π` whose value at a point of `Y` depends only on its image in `X`.
Then the product of `u` with a section `s` of `L` descends to a section `r` of `M`, with `r i`
zero at the points that do not land in `M.opens i`. -/
lemma exists_isSection_eq_mul (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull π).IsSection u) (hs : L.IsSection s)
    (h_fibre : ∀ (i : κ × ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t = u i B t') :
    ∃ r : κ → PointFn X,
      M.IsSection r ∧
      (∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (M.opens i) → r i A t = 0) ∧
      ∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          r i A (t ≫ π) = u (i, a) A t * s a A (t ≫ π) := by
  obtain ⟨u_regular, u_eq⟩ := hu
  obtain ⟨s_regular, s_eq⟩ := hs
  -- For fixed `i`, the products `u (i, a) * s a` agree at points with the same image, so they
  -- descend to one function `r i` over `M.opens i`.
  have h_descend (i : κ) : ∃ r : Γ(X, M.opens i),
      ∀ (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          ofSection r A (t ≫ π) = u (i, a) A t * s a A (t ≫ π) := by
    refine exists_ofSection_glue π (L.pull π).isOpenCover (fun a ↦ u (i, a) * (s a).pull π) ?_ ?_
    · exact fun a ↦ ((u_regular (i, a)).mul ((s_regular a).pull π)).mono
        (le_inf le_rfl inf_le_right)
    · intro a b B t t' h_image hi ha hb
      have ha' : LandsIn (t ≫ π) (L.opens a) := by simpa using ha
      have hb' : LandsIn (t ≫ π) (L.opens b) := by simpa [h_image] using hb
      have hu_eq : u (i, a) B t = L.transition b a B (t ≫ π) * u (i, b) B t := by
        simpa [M.transition_self i B _ hi] using
          u_eq (i, a) (i, b) B t (by simp [hi, ha']) (by simp [hi, hb'])
      have hs_eq : s a B (t ≫ π) = L.transition a b B (t ≫ π) * s b B (t ≫ π) :=
        s_eq a b B _ ha' hb'
      have h_transition : L.transition b a B (t ≫ π) * L.transition a b B (t ≫ π) = 1 :=
        transition_mul_transition L hb' ha'
      have h_same : u (i, b) B t = u (i, b) B t' :=
        h_fibre (i, b) B t t' h_image (by simp [hi, hb'])
      simp only [Pi.mul_apply, PointFn.pull, ← h_image, hu_eq, hs_eq, ← h_same]
      linear_combination (u (i, b) B t * s b B (t ≫ π)) * h_transition
  choose r hr using h_descend
  have r_sec : M.IsSection fun i : κ ↦ ofSection (r i) := by
    refine ⟨fun i ↦ isRegularOn_ofSection _, fun i j A t hi hj ↦ ?_⟩
    -- `r i = transition i j * r j` can be tested after composing with `π`, on the cover of
    -- `L.pull π`
    have h_right : (M.transition i j * ofSection (r j)).IsRegularOn (M.opens i ⊓ M.opens j) :=
      ((M.regular i j).mul (isRegularOn_ofSection (r j))).mono (by simp)
    refine ((isRegularOn_ofSection (r i)).mono inf_le_left).ext_of_dominant_of_isOpenCover π h_right
      (L.pull π).isOpenCover (fun a B x hx ha ↦ ?_) A t (landsIn_inf.2 ⟨hi, hj⟩)
    obtain ⟨hxi, hxj⟩ := landsIn_inf.1 hx
    have hxa : LandsIn (x ≫ π) (L.opens a) := by simpa using ha
    have hu_eq : u (i, a) B x = M.transition i j B (x ≫ π) * u (j, a) B x := by
      simpa [L.transition_self a B _ hxa] using
        u_eq (i, a) (j, a) B x (by simp [hxi, hxa]) (by simp [hxj, hxa])
    rw [Pi.mul_apply, Pi.mul_apply, hr i a B x hxi hxa, hr j a B x hxj hxa, hu_eq, mul_assoc]
  exact ⟨fun i ↦ ofSection (r i), r_sec, fun i A t ht ↦ ofSection_eq_zero ht (r i), hr⟩

/-- Let `p : Y ⟶ X` be surjective. A section `r` of `M` is a frame if its pullback along `p` is
the product of a frame `u` of the pullback of `M ⊗ L⁻¹` and the pullback of a frame `s` of `L`. -/
lemma IsSection.isFrame_of_eq_mul (p : Y ⟶ X) [Surjective p] {r : κ → PointFn X}
    (hr : M.IsSection r) {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull p).IsFrame u)
    (hs : L.IsFrame s)
    (h_eq : ∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
      LandsIn (t ≫ p) (M.opens i) → LandsIn (t ≫ p) (L.opens a) →
        r i A (t ≫ p) = u (i, a) A t * s a A (t ≫ p)) :
    M.IsFrame r := by
  obtain ⟨-, u_unit⟩ := hu
  obtain ⟨-, s_unit⟩ := hs
  refine ⟨hr, fun i A t ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := (hr.1 i).exists_ofSection
  -- Upstairs `c` is a product of two units, so the preimage of the open set where `c` is a
  -- unit contains the preimage of `M.opens i`; as `p` is surjective, the same holds in `X`.
  have h_preimage : p ⁻¹ᵁ M.opens i ≤ p ⁻¹ᵁ X.basicOpen c := by
    refine le_of_cover (L.pull p).isOpenCover fun a B x ha hx ↦ ?_
    have hxa : LandsIn (x ≫ p) (L.opens a) := by simpa using ha
    have hxi : LandsIn (x ≫ p) (M.opens i) := by simpa using hx
    rw [landsIn_preimage, landsIn_basicOpen hxi, hc B _ hxi, h_eq i a B x hxi hxa]
    exact (u_unit (i, a) B x (by simp [hxi, hxa])).mul (s_unit a B (x ≫ p) hxa)
  have h_le : M.opens i ≤ X.basicOpen c := p.surjective.forall.2 h_preimage
  rw [← hc A t ht]
  exact (landsIn_basicOpen ht c).1 (ht.mono h_le)

/-- Let `π : Y ⟶ X` be flat, surjective and quasi-compact, and let `u` be a section of the
pullback of `M ⊗ L⁻¹` along `π` whose value at a point of `Y` depends only on its image in `X`.
Then the product of `u` with a section `s` of `L` descends to a section `r` of `M`, with `r i`
zero off `M.opens i`, which is a frame if `u` and `s` are frames. -/
lemma exists_section_mul (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull π).IsSection u) (hs : L.IsSection s)
    (h_fibre : ∀ (i : κ × ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t = u i B t') :
    ∃ r : κ → PointFn X,
      (M.IsSection r ∧ ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ X),
        ¬LandsIn t (M.opens i) → r i A t = 0) ∧
      (∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          r i A (t ≫ π) = u (i, a) A t * s a A (t ≫ π)) ∧
      (((M.mul L.inv).pull π).IsFrame u → L.IsFrame s → M.IsFrame r) := by
  obtain ⟨r, r_sec, r_zero, r_eq⟩ := exists_isSection_eq_mul π hu hs h_fibre
  exact ⟨r, ⟨r_sec, r_zero⟩, r_eq,
    fun u_frame s_frame ↦ r_sec.isFrame_of_eq_mul π u_frame s_frame r_eq⟩

/-- fpqc descent: a line bundle L on X has a nowhere vanishing global section if its pull-back
along a flat, surjective, quasi-compact π: Y → X has one whose values at ring-valued points
depend only on their images under π. -/
lemma exists_isFrame_of_fpqc (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : ι → PointFn Y} (hu : (L.pull π).IsFrame u)
    (h_fibre : ∀ (i : ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) (L.opens i) → u i B t = u i B t') :
    ∃ s : ι → PointFn X, L.IsFrame s := by
  -- Read `u` as a frame of the pull-back of `L ⊗ one⁻¹` and multiply it by the frame `1` of
  -- `one`.
  have u_frame : ((L.mul one.inv).pull π).IsFrame fun a ↦ u a.1 := by
    aesop (add simp [IsFrame, IsSection, IsRegularOn])
  have one_frame : (one : LineBundle X Unit).IsFrame 1 := by simp [IsFrame, IsSection, IsRegularOn]
  obtain ⟨s, s_sec, -, s_eq⟩ := exists_isSection_eq_mul π u_frame.1 one_frame.1
    fun a B t t' h_image ha ↦ h_fibre a.1 B t t' h_image (landsIn_inf.1 ha).1
  exact ⟨s, s_sec.isFrame_of_eq_mul π u_frame one_frame s_eq⟩

/-- Every line bundle is isomorphic to itself. -/
lemma IsIsomorphic.refl : K.IsIsomorphic K := by
  -- the transition functions `transition i j` form a frame of `K ⊗ K⁻¹`
  refine ⟨K.transition.uncurry, ⟨fun i ↦ K.regular i.1 i.2, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ A t hi hj
    obtain ⟨ha, hb⟩ : LandsIn t (K.opens a) ∧ LandsIn t (K.opens b) := by simpa using hi
    obtain ⟨hc, hd⟩ : LandsIn t (K.opens c) ∧ LandsIn t (K.opens d) := by simpa using hj
    simp only [mul_transition, inv_transition, Function.uncurry, Pi.mul_apply]
    rw [← K.transition_trans a c b A t ha hc hb, ← K.transition_trans c d b A t hc hd hb]
    ring
  · rintro ⟨a, b⟩ A t hi
    obtain ⟨ha, hb⟩ : LandsIn t (K.opens a) ∧ LandsIn t (K.opens b) := by simpa using hi
    exact isUnit_transition K ha hb

/-- A line bundle `L` that is isomorphic to a line bundle `M` with a frame has a frame itself. -/
lemma IsIsomorphic.exists_isFrame (h_iso : L.IsIsomorphic M)
    (h_frame : ∃ s : κ → PointFn X, M.IsFrame s) : ∃ r : ι → PointFn X, L.IsFrame r := by
  obtain ⟨u, hu⟩ := h_iso
  obtain ⟨s, hs⟩ := h_frame
  obtain ⟨r, r_sec, -, r_eq⟩ := exists_isSection_eq_mul (𝟙 X) hu.1 hs.1 (h_fibre := by simp)
  exact ⟨r, r_sec.isFrame_of_eq_mul (𝟙 X) hu hs r_eq⟩

/-- Pulling back a section of a line bundle gives a section of the pulled-back bundle. -/
lemma IsSection.pull (hs : L.IsSection s) (p : Y ⟶ X) :
    (L.pull p).IsSection fun i : ι ↦ (s i).pull p := by
  aesop (add simp [IsSection, IsRegularOn])

/-- Pulling back a frame of a line bundle gives a frame of the pulled-back bundle. -/
lemma IsFrame.pull (hu : L.IsFrame u) (p : Y ⟶ X) :
    (L.pull p).IsFrame fun i : ι ↦ (u i).pull p := by
  aesop (add simp [IsFrame, IsSection, IsRegularOn])

/-- The pointwise inverse of a frame `u` of `L` is a frame of the dual bundle `L.inv`. -/
lemma IsFrame.inv (hu : L.IsFrame u) :
    L.inv.IsFrame fun (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) ↦ inverse (u i A t) := by
  obtain ⟨⟨u_regular, u_eq⟩, u_unit⟩ := hu
  refine ⟨⟨fun i A B φ t ht ↦ ?_, fun i j A t hi hj ↦ ?_⟩,
    fun i A t hi ↦ (u_unit i A t hi).ringInverse⟩
  · -- a ring map sends the inverse of a unit to the inverse of its image
    have h_map_unit : IsUnit (φ (u i A t)) := (u_unit i A t ht).map φ.hom
    simp only [u_regular i φ t ht]
    apply h_map_unit.mul_left_cancel
    rw [mul_inverse_cancel _ h_map_unit, ← map_mul, mul_inverse_cancel _ (u_unit i A t ht), map_one]
  · -- both sides are inverse to `u i`
    have hj_inv : u j A t * inverse (u j A t) = 1 := mul_inverse_cancel _ (u_unit j A t hj)
    apply (u_unit i A t hi).mul_left_cancel
    rw [mul_inverse_cancel _ (u_unit i A t hi), u_eq i j A t hi hj, inv_transition]
    linear_combination
      -(u j A t * inverse (u j A t)) * transition_mul_transition L hi hj - hj_inv

/-- The products of the values of a frame of `L` and a frame of `M` form a frame of `L.mul M`. -/
lemma IsFrame.mul (hu : L.IsFrame u) {v : κ → PointFn X} (hv : M.IsFrame v) :
    (L.mul M).IsFrame fun i : ι × κ ↦ u i.1 * v i.2 := by
  obtain ⟨⟨u_regular, u_eq⟩, u_unit⟩ := hu
  obtain ⟨⟨v_regular, v_eq⟩, v_unit⟩ := hv
  refine ⟨⟨fun i ↦ (u_regular i.1).mul (v_regular i.2), ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ A t hi hj
    obtain ⟨ha, hb⟩ : LandsIn t (L.opens a) ∧ LandsIn t (M.opens b) := by simpa using hi
    obtain ⟨hc, hd⟩ : LandsIn t (L.opens c) ∧ LandsIn t (M.opens d) := by simpa using hj
    simp [u_eq a c A t ha hc, v_eq b d A t hb hd, mul_mul_mul_comm]
  · rintro ⟨a, b⟩ A t hi
    obtain ⟨ha, hb⟩ : LandsIn t (L.opens a) ∧ LandsIn t (M.opens b) := by simpa using hi
    exact (u_unit a A t ha).mul (v_unit b A t hb)

/-- Let `e : κ → ι` send each open of `M` into an open of `L`, and let the transition function
`M.transition a b` agree with `L.transition (e a) (e b)` at the points of
`M.opens a ⊓ M.opens b`. Then a frame `u` of `L` restricts to the frame `u ∘ e` of `M`. -/
lemma IsFrame.comp_of_le (hu : L.IsFrame u) (e : κ → ι)
    (h_le : ∀ a : κ, M.opens a ≤ L.opens (e a))
    (h_transition : ∀ (a b : κ) (A : CommRingCat) (t : Spec A ⟶ X),
      LandsIn t (M.opens a) → LandsIn t (M.opens b) →
        M.transition a b A t = L.transition (e a) (e b) A t) :
    M.IsFrame (u ∘ e) := by
  obtain ⟨⟨u_regular, u_eq⟩, u_unit⟩ := hu
  refine ⟨⟨fun a ↦ (u_regular (e a)).mono (h_le a), fun a b A t ha hb ↦ ?_⟩,
    fun a A t ha ↦ u_unit (e a) A t (ha.mono (h_le a))⟩
  rw [h_transition a b A t ha hb]
  exact u_eq (e a) (e b) A t (ha.mono (h_le a)) (hb.mono (h_le b))

/-- Isomorphism of line bundles is compatible with tensor products: if `L ≅ M` and `N ≅ P`, then
`L.mul N` is isomorphic to `M.mul P`. -/
lemma IsIsomorphic.mul {μ ν : Type} {N : LineBundle X μ} {P : LineBundle X ν}
    (hLM : L.IsIsomorphic M) (hNP : N.IsIsomorphic P) : (L.mul N).IsIsomorphic (M.mul P) := by
  obtain ⟨u, hu⟩ : ∃ u : ι × κ → PointFn X, (L.mul M.inv).IsFrame u := hLM
  obtain ⟨v, hv⟩ : ∃ v : μ × ν → PointFn X, (N.mul P.inv).IsFrame v := hNP
  -- `(L ⊗ N) ⊗ (M ⊗ P)⁻¹` is `(L ⊗ M⁻¹) ⊗ (N ⊗ P⁻¹)` up to reindexing the cover
  refine ⟨_, (hu.mul hv).comp_of_le (Equiv.prodProdProdComm ι μ κ ν) ?_ ?_⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    simp [inf_inf_inf_comm (L.opens a)]
  · rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ A t - -
    simp [mul_mul_mul_comm]

/-- If `u` is a frame of `L`, every section `s` of `L` is `c * u` at the points of the cover, for a
global function `c` on `X`. -/
lemma IsFrame.exists_eq_mul (hu : L.IsFrame u) (hs : L.IsSection s) :
    ∃ c : Γ(X, ⊤), ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      s i A t = (ofSection c * u i) A t := by
  -- the quotients `s i / u i` agree on overlaps, so they glue to a global function `c`
  obtain ⟨⟨inv_regular, inv_eq⟩, -⟩ := hu.inv
  obtain ⟨s_regular, s_eq⟩ := hs
  have h_agree (a b : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ha : LandsIn t (L.opens a))
      (hb : LandsIn t (L.opens b)) :
      inverse (u a A t) * s a A t = inverse (u b A t) * s b A t := by
    have h_inv : inverse (u a A t) = L.transition b a A t * inverse (u b A t) :=
      inv_eq a b A t ha hb
    rw [h_inv, s_eq a b A t ha hb]
    linear_combination (inverse (u b A t) * s b A t) * transition_mul_transition L hb ha
  obtain ⟨c, hc⟩ : ∃ c : Γ(X, ⊤), ∀ (a : ι) (A : CommRingCat) (t : Spec A ⟶ X),
      LandsIn t (L.opens a) → ofSection c A t = inverse (u a A t) * s a A t := by
    simpa using exists_ofSection_glue (𝟙 X) (U := ⊤) L.isOpenCover
      (fun a A t ↦ inverse (u a A t) * s a A t)
      (fun a ↦ ((inv_regular a).mul (s_regular a)).mono (by simp)) (by simpa using h_agree)
  refine ⟨c, fun i A t hi ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hc i A t hi, mul_right_comm,
    inverse_mul_cancel _ (hu.2 i A t hi), one_mul]

end LineBundle

open Equiv IsIsomorphic Quotient

/-- Isomorphism of line bundles is symmetric: inverting a frame of `L ⊗ M⁻¹` gives `L⁻¹ ≅ M⁻¹`,
so `M ⊗ L⁻¹ ≅ M ⊗ M⁻¹`, and the latter has a frame. -/
protected lemma LineBundle.IsIsomorphic.symm (h_iso : L.IsIsomorphic M) : M.IsIsomorphic L := by
  obtain ⟨v, hv⟩ := h_iso
  have h_mul : (M.mul L.inv).IsIsomorphic (M.mul M.inv) := (IsIsomorphic.refl M).mul ⟨_, hv.inv⟩
  exact h_mul.exists_isFrame (IsIsomorphic.refl M)

/-- Isomorphism of line bundles is transitive: `L ≅ M` gives `L ⊗ N⁻¹ ≅ M ⊗ N⁻¹`, and the latter
has a frame if `M ≅ N`. -/
protected lemma LineBundle.IsIsomorphic.trans {μ : Type} {N : LineBundle X μ}
    (hLM : L.IsIsomorphic M) (hMN : M.IsIsomorphic N) : L.IsIsomorphic N :=
  (hLM.mul (IsIsomorphic.refl N.inv)).exists_isFrame hMN

end PicardGroup
end Existence
end
