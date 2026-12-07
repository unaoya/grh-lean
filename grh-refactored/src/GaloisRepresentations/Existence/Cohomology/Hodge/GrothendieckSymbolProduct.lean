module

public import GaloisRepresentations.Existence.Cohomology.Hodge.DepthVanishing
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import GaloisRepresentations.Existence.Cohomology.Hodge.ExtSigns
public import GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbol
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# The product formula for the Grothendieck symbol

Compare the symbol in adjacent dimensions by the product with the degree-one class.

## Relation to the literature

Source: variant of known. R. Hartshorne, *Residues and Duality* (1966), III.9. Grothendieck’s symbol and local classes are represented as Ext classes on the category of test rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

section GrothendieckSymbol

open CategoryTheory Function MonoidalCategory TensorProduct Finset Abelian Ext RingHom TrivSqZeroExt
  Matrix exteriorPower Set Ideal Fin ULift witnessed HodgeTest Comparison H TotalH freeAb

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
  {d : ℕ} {V : HodgeTest k ⥤ Type 1} (f : V ⟶ HodgeTest.sqZeroExt ⋙ affineSpace k d)

section

variable (k : Type) [Field k] (d : ℕ)

/-! ### Product formula -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- In degree 1 the symbol is a boundary: there is a form ω on the complement of the origin in 𝔸^1
with (a) ω(a + m) = w for some w with a w = m, that is ω = dT/T, and (b) `Existence.Variety.symbolClass`
of degree 1 is the image of ω under the connecting map of 0 → ℤ[𝔸^1 ∖ 0] → ℤ[𝔸^1] → ℤ[𝔸^1]/ℤ[𝔸^1 ∖
0] → 0. -/
lemma symbolClass_one :
    ∃ ω : HodgeTest.sqZeroExt ⋙ freeAb.obj (unimodular : Subfunctor (affineSpace k 1)).toFunctor ⟶
        hodgeCoeff,
    -- (a)
    (∀ (c : HodgeTest k) (v : unimodular.toFunctor.obj (HodgeTest.sqZeroExt.obj c)),
      ∃ w : c.Index → c.baseAlg, (v.val.down 0).fst • w = (v.val.down 0).snd ∧
        ω.app c (FreeAbelianGroup.of v) = ⟨ExteriorAlgebra.ι c.baseAlg w⟩) ∧
    -- (b)
    symbolClass (k := k) (d := 1) = (relFreeAb.shortExact
      (unimodular.whisker HodgeTest.sqZeroExt)).2.extClass.comp (Ext.mk₀ ω) rfl := by
  -- `symbolClass` is `fromRel` followed by the extension class of `shortExact_boundaryFromCoker`
  -- and the cocycle `detCocycle _ volumeForm`. `exists_map_extClass_comp` moves it to the sequence
  -- of `relFreeAb` (`h_class`) and produces `ω`: its value at `v` is that of the cocycle at any
  -- chain with boundary `v` (`hω`).
  obtain ⟨ω, hω, h_class⟩ := exists_map_extClass_comp (relFreeAb.shortExact _).2
    shortExact_boundaryFromCoker.2 (detCocycle (𝟙 (sqZeroExt ⋙ affineSpace k 1)) volumeForm)
    (.mk₀ (𝟙 _)) _ (fromRel exists_jouanolouRel_of_unimodular) rfl
  refine ⟨ω, fun c v ↦ ?_, by
    simp_all [symbolClass, cocycleClass_apply, universalClass_succ, universalClass_zero, push]⟩
  -- Write `v = a + m`. A witness `l` has `l * a = 1`, so `w = l • m` is "`m / a`".
  obtain ⟨l, hl⟩ := exists_jouanolouRel_of_unimodular _ _ v.2
  have hl_one : l.down 0 * (v.val.down 0).fst = 1 := (Fin.sum_univ_one _).symm.trans hl
  refine ⟨l.down 0 • (v.val.down 0).snd, ?_,
    .symm (hω c _ _ ⟨⟦.of ⟨(v.1, fun _ ↦ l), fun _ ↦ hl⟩⟧, ?_, ?_⟩)⟩
  · rw [smul_smul, mul_comm, hl_one, one_smul]
  · -- the boundary of `v` with the one witness `l` is `v` with no witness
    with_unfolding_all congrm .of ⟨⟨_, $(funext nofun)⟩, _⟩
  · -- the cocycle sends it to `det l • volumeForm v = l • ι m`
    refine congrArg up ?_
    simp [volumeForm]
    rfl

/-- The natural map 𝔸^d × 𝔸^1 → 𝔸^{d+1} appending a last coordinate. -/
@[simp]
def affineSpace.snoc : affineSpace k d ⊗ affineSpace k 1 ⟶ affineSpace k d.succ where
  app _ := ↾fun v ↦ ⟨Fin.snoc v.1.1 (v.2.1 0)⟩
  naturality := by aesop_cat (add simp [affineSpace, comp_snoc])

/-- The subfunctor of 𝔸^d × 𝔸^1 of the pairs (v, x) in which v or x is unimodular, that is, has
entries that generate the unit ideal. -/
abbrev unimodularSup : Subfunctor (affineSpace k d ⊗ affineSpace k 1) :=
  (unimodular (d := d)).preimage
      (CartesianMonoidalCategory.fst (affineSpace k d) (affineSpace k 1)) ⊔
    (unimodular (d := 1)).preimage
      (CartesianMonoidalCategory.snd (affineSpace k d) (affineSpace k 1))

/-- If v or x is unimodular, then so is the tuple (v, x) ∈ 𝔸^(d+1) obtained by appending x to v:
the entries of v, and the entry of x, are among its entries. -/
lemma unimodularSup_le_preimage_snoc :
    unimodularSup k d ≤ unimodular.preimage (affineSpace.snoc k d) := by
  rintro A ⟨v, x⟩ (hv | hx)
  · refine eq_top_mono (span_mono ?_) hv
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, snoc_castSucc (α := fun _ ↦ A) (x.down 0) v.down i⟩
  · refine eq_top_mono (span_mono ?_) hx
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨last d, snoc_last (α := fun _ ↦ A) (x.down 0) v.down⟩

/-- For a test (A, M) and a pair (v, x) ∈ 𝔸^d × 𝔸^1 with entries in A ⊕ M, the subfunctor of the
pairs ((v, x), l) in which l ∈ A^(d+1) has dot product 1 with the A-part of the tuple (v, x) and
the last entry of l is 0 unless x is unimodular. -/
abbrev snocRel :
    Subfunctor ((sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1 : CommAlg k ⥤ Type 1)) ⊗
      ((.mk (·.baseAlg) (·.fst) : HodgeTest k ⥤ CommAlg k) ⋙ affineSpace k d.succ)) :=
  jouanolouRel (sqZeroExt.whiskerLeft (affineSpace.snoc k d)) ⊓
    { obj c := {p | p.fst.snd ∈ (unimodular.whisker sqZeroExt).obj c ∨ p.snd.down (last d) = 0}
      map φ _ hx := hx.imp ((unimodular.whisker sqZeroExt).map φ ·) fun h_last ↦ by
        simpa using! congrArg φ.fst h_last }

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

/-- Every pair x = (v, x₁) over a test c = (A, M) in which v or x₁ is unimodular has a witness
l ∈ A^(d+1) for `snocRel`: a witness of v followed by 0 if v is unimodular, a witness of the tuple
(v, x₁) if x₁ is. -/
lemma exists_snocRel (c : HodgeTest k) :
    ∀ x : (sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1)).obj c,
      x ∈ ((unimodularSup k d).whisker sqZeroExt).obj c → ∃ l, (x, l) ∈ (snocRel k d).obj c := by
  rintro x (hv | hx)
  · -- a witness `l` of `v`, followed by `0`
    obtain ⟨l, hl⟩ := exists_jouanolouRel_of_unimodular _ _ hv
    refine ⟨⟨snoc l.down 0⟩, ?_, by simp⟩
    -- the dot product splits off the last entry, where the witness is `0`
    have h_dot : ∑ i, l.down i * TrivSqZeroExt.fst (x.fst.down i) = 1 := hl
    exact (sum_univ_castSucc _).trans (by simpa using h_dot)
  · -- a witness of the unimodular tuple `(v, x₁)`
    obtain ⟨l, hl⟩ :=
      exists_jouanolouRel_of_unimodular _ _ (unimodularSup_le_preimage_snoc k d _ (.inr hx))
    exact ⟨l, hl, .inl hx⟩

/-- Let V be a functor from tests to sets, G a subfunctor, x a point of V over the test c, and [x]
its class in ℤ[V]/ℤ[G]. For a and b in an abelian group B, a ⊗ [x] = b ⊗ [x] as soon as x ∉ G
implies a = b, since [x] = 0 when x ∈ G. -/
lemma relFreeAb.tmul_mk_congr {V : HodgeTest k ⥤ Type 1} {c : HodgeTest k} {G : Subfunctor V}
    {B : Ab.{1}} {x : V.obj c} {a b : B} (h_eq : x ∉ G.obj c → a = b) :
    a ⊗ₜ[ℤ] relFreeAb.mk G x = b ⊗ₜ[ℤ] relFreeAb.mk G x := by
  by_cases hx_mem : x ∈ G.obj c
  · simp [relFreeAb.mk_eq_zero hx_mem]
  · rw [h_eq hx_mem]

/-- The first d coordinates v of a point (v, x) ∈ 𝔸^d × 𝔸^1 with m witnesses for `snocRel`. -/
abbrev snocRel.firstPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k d).obj c :=
  t.val.fst.fst

/-- The last coordinate x of a point (v, x) ∈ 𝔸^d × 𝔸^1 with m witnesses for `snocRel`. -/
abbrev snocRel.lastPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k 1).obj c :=
  t.val.fst.snd

/-- Let t be a point (v, x) with m witnesses for `snocRel`. If x is not unimodular, the last entry
of each witness is 0, and dropping it gives m witnesses for v. -/
def snocRel.dropLast {m : ℕ} (t : (witnessed (snocRel k d) m).obj c)
    (hx : lastPoint t ∉ (unimodular.whisker sqZeroExt).obj c) :
    (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m).obj c :=
  ⟨(firstPoint t, fun i ↦ ⟨init (t.val.snd i).down⟩), fun i ↦ by
    have h_last : (t.val.snd i).down (last d) = 0 := (t.property i).right.resolve_left hx
    simpa [h_last] using! (sum_univ_castSucc _).symm.trans (t.property i).left⟩

end

section

variable (k : Type) [Field k] (d : ℕ)

open scoped Classical in
/-- The map of chains that sends a point (v, x) with m witnesses l for `snocRel` to
(v, init l) ⊗ [x], where init l drops the last entry of each witness and [x] is the class of x in
ℤ[𝔸^1]/ℤ[unimodular points]. It is 0 when x is unimodular. -/
def snocRel.split (m : ℕ) : freeAb.obj (witnessed (snocRel k d) m) ⟶
    (abTensor.flip.obj (relFreeAb ((unimodular (d := 1)).whisker sqZeroExt))).obj
      (freeAb.obj (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m)) :=
  desc
    (fun c t ↦
      (if hx : lastPoint t ∈ (unimodular.whisker sqZeroExt).obj c then 0 else .of (dropLast t hx))
        ⊗ₜ relFreeAb.mk (unimodular.whisker sqZeroExt) (lastPoint t))
    fun _ _ φ t ↦ relFreeAb.tmul_mk_congr fun hx ↦ by
      erw [dite_eq_right hx, dite_eq_right fun h ↦ hx ((unimodular.whisker sqZeroExt).map φ h)]
      rfl

/-- The maps `snocRel.split` commute with reindexing the witnesses along g : Fin m → Fin n. -/
lemma snocRel.reindexWitness_comp_split (m n : ℕ) (g : Fin m → Fin n) :
    freeAb.map (reindexWitness (snocRel k d) g) ≫ split k d m =
      split k d n ≫ (abTensor.flip.obj (relFreeAb (unimodular.whisker sqZeroExt))).map
        (freeAb.map (reindexWitness (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) g)) := by
  refine hom_ext fun c t ↦ relFreeAb.tmul_mk_congr fun hx ↦ ?_
  -- For `x` not unimodular, both sides are `dropLast` of the reindexed point.
  rw [dite_eq_right hx, dite_eq_right (show lastPoint t ∉ (unimodular.whisker sqZeroExt).obj c
    from hx)]
  rfl

/-- The cochain on points (v, x) with d witnesses l for `snocRel` that sends ((v, x), l) to
((-1)^d det(init l) · dT(v)) ⊗ [x]. Here init l drops the last entry of each witness, dT(v) is
`Existence.Variety.volumeForm` at v, and [x] is the generator of ℤ[𝔸^1] at x. -/
def snocRel.detTensor : freeAb.obj (witnessed (snocRel k d) d) ⟶
    (abTensor.obj hodgeCoeff).obj (freeAb.obj (sqZeroExt ⋙ affineSpace k 1)) :=
  desc
    (fun c ⟨⟨⟨v, x⟩, l⟩, _⟩ ↦ ((-1) ^ d • (detCochain (R := ⊤) volumeForm).app c
      (.of ⟨(v, fun i ↦ ⟨init (l i).down⟩), by simp⟩)) ⊗ₜ .of x)
    fun _ _ _ _ ↦ .symm congr($(((_ : ℤ) • detCochain _).naturality_apply ..) ⊗ₜ _).symm

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

/-- Work over tests `(A, M)` and let ω be a form on the unimodular points x = a + m of 𝔸^1 with
ω(x) = w for some w with a • w = m, that is, the form dT/T. Let t be a point (v, x) ∈ 𝔸^d × 𝔸^1
with d + 1 witnesses l for `snocRel`: each l ∈ A^(d+1) has dot product 1 with the A-part of (v, x),
and its last entry is 0 unless x is unimodular. Apply `detTensor`, the cochain
((v, x), l) ↦ ((-1)^d det(init l) · dT(v)) ⊗ [x], to the boundary of t, the alternating sum over
dropping one witness. The result is the image of a tensor s in ⋀_A M ⊗ ℤ[unimodular points of 𝔸^1],
and applying ω to the second factor of s and multiplying in ⋀_A M gives det l · dT(v, x), with dT
the `volumeForm` on 𝔸^(d+1). -/
lemma snocRel.exists_detTensor_boundary_eq
    {ω : freeAb.obj ((unimodular (d := 1)).whisker sqZeroExt).toFunctor ⟶ hodgeCoeff}
    (hω : ∀ (c : HodgeTest k) (x : ((unimodular (d := 1)).whisker sqZeroExt).toFunctor.obj c),
      ∃ w : c.Index → c.baseAlg, (x.val.down 0).fst • w = (x.val.down 0).snd ∧
        ω.app c (.of x) = ⟨.ι c.baseAlg w⟩)
    (t : (witnessed (snocRel k d) (d + 1)).obj c) :
    ∃ s, ((abTensor.obj hodgeCoeff).map (freeAb.map (unimodular.whisker sqZeroExt).ι)).app c s =
        (detTensor k d).app c ((boundary (snocRel k d) d).app c (.of t)) ∧
      ((abTensor.obj hodgeCoeff).map ω ≫ exteriorAlg.mulPairing).app c s =
        det (fun i ↦ (t.val.snd i).down) • volumeForm.app c
          (.of ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c t.val.fst)) := by
  obtain ⟨⟨⟨v, x⟩, l⟩, hl⟩ := t
  -- As all `l i` take the value `1` at `(v, x)`, the signed sum of the minors of `l` without the
  -- last column is `a * det l`, with `a` the ring part of `x`.
  let A : Matrix (Fin d.succ) (Fin d.succ) c.baseAlg := fun i ↦ (l i).down
  let a : c.baseAlg :=
    (fst ∘ ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c (v, x)).down) (last d)
  have h_laplace : ∑ j : Fin d.succ, (-1) ^ (j.val + (last d).val) •
      (A.submatrix j.succAbove (last d).succAbove).det = a * A.det :=
    sum_minor_eq_mul_det A _ (last d) fun i ↦ (hl i).left
  -- Expand the boundary as an alternating sum and apply `detTensor` term by term.
  have h_boundary :
      (detTensor k d).app c ((boundary (snocRel k d) d).app c (.of ⟨((v, x), l), hl⟩)) =
        ((a * A.det) • volumeForm.app c (.of v)) ⊗ₜ[ℤ] FreeAbelianGroup.of x := by
    have h_sum := congrArg (fun r ↦ (r • volumeForm.app c (.of v)) ⊗ₜ[ℤ] FreeAbelianGroup.of x)
      h_laplace
    conv in (boundary ..).app _ _ => erw [sum_app_apply]
    -- (`using!` sees through the match in `detTensor` on the reindexed points.)
    simpa [detTensor, A, sum_smul, sum_tmul, pow_add, mul_zsmul, -zsmul_eq_mul] using! h_sum
  rw [h_boundary]
  by_cases hx : x ∈ (unimodular.whisker sqZeroExt).obj c
  · -- Here `ω x = ι w` with `a • w` the module part of `x`; hence `volumeForm (v, x)` is
    -- `a • volumeForm v * ι w`.
    obtain ⟨w, hw, hωx⟩ := hω c ⟨x, hx⟩
    refine ⟨_ ⊗ₜ .of ⟨x, hx⟩, rfl, congrArg up ?_⟩
    simp [volumeForm, ExteriorAlgebra.ιMulti, ↓List.ofFn_succ', a, smul_smul, ← hw, mul_comm]
    -- `erw`, because `hωx` is stated on the subtype of unimodular points.
    erw [hωx]
  · -- Otherwise the last column of `l` vanishes, and so do both sides.
    have h_det : det (fun i ↦ (l i).down) = 0 :=
      det_eq_zero_of_column_eq_zero (last d) fun i ↦ (hl i).right.resolve_left hx
    refine ⟨0, ?_, ?_⟩
    · simp [A, h_det]
    · simp [h_det]

end

section

variable (k : Type) [Field k] [CharZero k] (d : ℕ)

/-- The symbol is multiplicative. On 𝔸^d × 𝔸^1, relative to the pairs (v, x) with v or x
unimodular, the product of [dT/T] in degrees d and 1 is the restriction of [dT/T] in degree
d + 1. -/
lemma symbolClass_succ :
    ∃ h_le : unimodularSup k d ≤ unimodular.preimage (affineSpace.snoc k d),
      HodgeH.map (relFreeAb.prod (unimodular (d := d)) (unimodular (d := 1)))
          (cup exteriorAlg.mulPairing (symbolClass (k := k) (d := d)) symbolClass
            (add_comm 1 d) :) =
        HodgeH.map (relFreeAb.map (affineSpace.snoc k d) h_le) symbolClass := by
  -- Write the class in degree `1` as a connecting class and move it past the class in degree `d`.
  -- With the witnesses `snocRel` the product becomes the class of a cocycle `z` on `d + 1`
  -- witnesses, and Laplace expansion shows that `z` is the pull-back of the determinant cocycle.
  obtain ⟨ω, hω, h_one⟩ := symbolClass_one k
  rw [h_one]
  refine ⟨unimodularSup_le_preimage_snoc k d, ?_⟩
  let G : Subfunctor (sqZeroExt ⋙ affineSpace k 1) := unimodular.whisker sqZeroExt
  -- The maps `split` are compatible with `fromRel` and with reindexing. So
  -- `(-1) ^ d • (symbolClass ⊗ relFreeAb G)` pulls back to the class of a cocycle `y`.
  have h_cocycle := map_cocycleClass (n := d) exists_jouanolouRel_of_unimodular exists_snocRel
    (abTensor.flip.obj (relFreeAb G)) ((-1) ^ d • 𝟙 _)
    (α := sqZeroExt.whiskerLeft (relFreeAb.prod unimodular unimodular)) (snocRel.split k d)
    (fun c x ↦ relFreeAb.tmul_mk_congr fun hx ↦
      .symm (congrArg
        ((abCoker.π (boundary (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) 0)).app c)
        ((dite_eq_right hx).trans
          (congrArg FreeAbelianGroup.of (Subtype.ext (Prod.ext rfl (funext nofun)))))))
    (snocRel.reindexWitness_comp_split k d)
    (detCocycle (𝟙 (sqZeroExt ⋙ affineSpace k d)) volumeForm)
  obtain ⟨y, hy, h_coc⟩ := h_cocycle
  -- The cochain `detTensor` lifts `y` to the sequence of `G` tensored with `hodgeCoeff`. So `y`
  -- followed by the connecting class and `β` is the class of a cocycle `z`.
  have hS := (relFreeAb.shortExact G).2.map_of_exact (abTensor.obj hodgeCoeff)
  let β : (abTensor.obj hodgeCoeff).obj (freeAb.obj G.toFunctor) ⟶ hodgeCoeff :=
    (abTensor.obj hodgeCoeff).map ω ≫ exteriorAlg.mulPairing
  have h_lift_y : abCoker.π (boundary (snocRel k d) d) ≫ y =
      snocRel.detTensor k d ≫ (abTensor.obj hodgeCoeff).map (relFreeAb.π G) :=
    hy.trans (hom_ext fun c t ↦ relFreeAb.tmul_mk_congr fun hx ↦
      congrArg _ (congrArg _ (dite_eq_right hx)))
  obtain ⟨z, hz, h_lift⟩ := exists_map_extClass_comp shortExact_boundaryFromCoker.2 hS β
    (universalClass exists_snocRel d) (snocRel.detTensor k d) y h_lift_y
  -- The cocycle `z` sends `((v, x), l)` to `det l • volumeForm (v, x)`.
  have hz_val (c : HodgeTest k) (t : (witnessed (snocRel k d) (d + 1)).obj c) :
      det (fun i ↦ (t.val.snd i).down) • volumeForm.app c
          (.of ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c t.val.fst)) =
        z.app c ((abCoker.π (boundary (snocRel k d) (d + 1))).app c (.of t)) :=
    hz c _ _ (snocRel.exists_detTensor_boundary_eq hω t)
  calc
    _ = (cocycleClass exists_snocRel y).comp (hS.extClass.comp (.mk₀ β) rfl) rfl := by
      -- In total Ext, moving the connecting class past `symbolClass` costs the sign `(-1) ^ d`.
      have h_sign := extClass_sign_comm (abTensor_shortExact (relFreeAb.shortExact G).2)
        (symbolClass (k := k) (d := d))
      have map_comp {N N' F F' : AbFunctor (HodgeTest k)} (α : N' ⟶ N) (x : H N F d)
          (ε : H F F' 1) :
          (H.map F α d x).comp ε rfl = H.map F' α (d + 1) (x.comp ε rfl) := by
            simp [H.map, Ext.comp_assoc (h₂₃ := rfl)]
      rw [← h_coc, map_comp]
      refine congrArg
        (HodgeH.map (q := d + 1) (relFreeAb.prod (unimodular (d := d)) (unimodular (d := 1))))
        (.symm ?_)
      apply DirectSum.of_injective (β := H _ hodgeCoeff)
      rw [← comp_of, ← of_comp_homClass]
      refine .trans ?_ (cup_of exteriorAlg.mulPairing (symbolClass (k := k) (d := d))
        ((relFreeAb.shortExact G).2.extClass.comp (Ext.mk₀ ω) rfl) (add_comm 1 d))
      rw [← comp_of _ (mk₀ ω), cup_comp_homClass_right, TotalH.cup]
      rcases neg_one_pow_eq_or ℤ d with h_parity | h_parity <;>
        simpa [h_parity, β, TotalH.comp_assoc, -Functor.flip_obj_obj, ← comp_of, TotalH.homClass,
          ← homClass_comp, mapExactFunctor_extClass] using!
          congrArg ((-1 : ℤ) ^ d • ·) (comp_assoc_of_eq h_sign _)
    _ = cocycleClass exists_snocRel z := h_lift
    _ = (Comparison.id _).pull (sqZeroExt.whiskerLeft (relFreeAb.map (affineSpace.snoc k d)
          (unimodularSup_le_preimage_snoc k d))) (d + 1) symbolClass :=
      (pull_cocycleClass exists_jouanolouRel_of_unimodular exists_snocRel _
        (sqZeroExt.whiskerLeft (affineSpace.snoc k d)) { app _ := ↾Prod.snd }
        (fun _ _ ↦ And.left)
        (by exact fun c t ↦ (FreeAbelianGroup.lift_apply_of _ _).trans (hz_val c t))
        (by exact fun _ _ ↦ rfl)).symm
    _ = _ := congr($(id_pull _) _ _)

end

end GrothendieckSymbol

end Existence.Variety
end
