module

public import GaloisRepresentations.Existence.Cohomology.Hodge.DepthVanishing
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import GaloisRepresentations.Existence.Cohomology.Hodge.ExtSigns
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# The Grothendieck symbol and its cocycle

Cut out point loci and construct the relative class represented by the cocycle of the symbol.

## Relation to the literature

Source: variant of known. R. Hartshorne, *Residues and Duality* (1966), III.9. Grothendieck’s symbol and local classes are represented as Ext classes on the category of test rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-!
## Functions cutting out a locus of points, and its complement

* `Existence.Variety.CutsOutLocus.preimage_fieldLocus_not`: the locus where `P` fails at every field point
  pulls back to the locus where `g` is a unimodular vector.
-/

section LocusEquations

open CategoryTheory RingHom Set Ideal

variable {k : Type} [Field k] {X : CommAlg k ⥤ Type 1} {d : ℕ} {R K : CommAlg k}

/-- Let `ζ : R ⟶ k` be a `k`-point of `Spec R` and `φ : R ⟶ K` a map of `k`-algebras. If the
kernel of `ζ` lies in the kernel of `φ`, then `φ` is `ζ` followed by the structure map `k ⟶ K`. -/
lemma eq_comp_structureMap_of_ker_le {ζ : R ⟶ CommAlgCat.of k k} {φ : R ⟶ K}
    (h_ker : ker ζ.hom ≤ ker φ.hom) :
    φ = ζ ≫ structureMap := by
  ext r
  -- `r - ζ r` lies in the kernel of `ζ`, hence in that of `φ`
  have h_zero : φ (r - algebraMap k R (ζ r)) = 0 := mem_ker.mp (h_ker (by simp))
  simpa [sub_eq_zero] using h_zero

/-- The elements `f i` of `R` cut out the locus where the point `x` of `X(R)` satisfies `P`: a map
`α : R ⟶ C` kills every `f i` exactly when the image of `x` in `X(C)` satisfies `P`. -/
def CutsOutLocus (X : CommAlg k ⥤ Type 1) (P : (K : CommAlg k) → X.obj K → Prop) (x : X.obj R)
    (f : Fin d → R) : Prop :=
  ∀ (C : CommAlg k) (α : R ⟶ C), span (Set.range f) ≤ ker α.hom ↔ P C (X.map α x)

section OffPoints

variable {x : X.obj K} {s : Set (X.obj (CommAlgCat.of k k))}

/-- Let `X` be separated, `K` a field and `s` a set of `k`-points of `X`. A point `x` of `X(K)`
lies in `offPoints s`, the points none of whose images in fields comes from `s`, exactly when `x`
itself is not the image of a point of `s`. -/
lemma mem_offPoints_iff [IsSeparatedFunctor X] (hK : IsField K) :
    x ∈ offPoints s K ↔ ¬ComesFromPoints (X := X) s K x := by
  constructor
  · -- take the identity map of the field `K`
    intro hx
    simpa [X.map_id_apply] using hx K (𝟙 K) hK
  · rintro hx C φ hC ⟨z, hz, h_eq⟩
    -- `x` and the image of `z` differ over the field `K`; as `X` is separated, they stay
    -- different in the field `C`
    have hx_ne : x ≠ X.map structureMap z := fun h_eq_z ↦ hx ⟨z, hz, h_eq_z⟩
    have h_ne : X.map φ x ≠ X.map φ (X.map structureMap z) :=
      mem_offDiagonal_of_ne hK hx_ne C φ hC
    exact h_ne (h_eq.trans (map_map_structureMap φ z).symm)

end OffPoints

section CutsOut

variable {g : Fin d → R} {x : X.obj R} {P : (K : CommAlg k) → X.obj K → Prop}

/-- If `g` cuts out the locus where `x` satisfies `P`, then the preimage in `Spec R` of the locus
where `P` fails at every field point is the locus where the `g i` generate the unit ideal. -/
lemma CutsOutLocus.preimage_fieldLocus_not (h : CutsOutLocus X P x g) :
    (fieldLocus fun (K : CommAlg k) (y : X.obj K) ↦ ¬P K y).preimage (pointMap x) =
      unimodular.preimage (pointMap ⟨g⟩) := by
  ext C ⟨φ⟩
  -- Both sides say that no map `ψ` from `C` to a field kills the image of the ideal of the `g i`.
  have h_left : ⟨φ⟩ ∈ ((fieldLocus fun (K : CommAlg k) (y : X.obj K) ↦ ¬P K y).preimage
        (pointMap x)).obj C ↔
      ∀ (K : CommAlg k) (ψ : C ⟶ K), IsField K → ¬span (range g) ≤ ker (φ ≫ ψ).hom := by
    refine forall₃_congr fun K ψ _ ↦ ?_
    rw [h K (φ ≫ ψ), X.map_comp_apply]
    rfl
  have h_right : ⟨φ⟩ ∈ (unimodular.preimage (pointMap ⟨g⟩)).obj C ↔
      (span (range g)).map φ.hom = ⊤ := by
    rw [map_span, ← range_comp]
    rfl
  rw [h_left, h_right, map_eq_top_iff_forall_isField]

end CutsOut

end LocusEquations

/-!
## Grothendieck's symbol [dT/T] and its product formula

A point v of (A ⊕ M)^d off the origin has a witness: a linear form l ∈ A^d with value 1 on the
A-part of v (`Existence.Variety.jouanolouRel`). Points with several witnesses turn cocycles into relative
classes. The cocycle condition and the product formula are Laplace expansions
(`Existence.Variety.sum_minor_eq_mul_det`).

* `Existence.Variety.symbolClass_one`: in degree 1 the class is the boundary of dT/T.
-/

section GrothendieckSymbol

open CategoryTheory Function MonoidalCategory TensorProduct Finset Abelian Ext RingHom TrivSqZeroExt
  Matrix exteriorPower Set Ideal Fin ULift witnessed HodgeTest Comparison H TotalH freeAb

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
  {d : ℕ} {V : HodgeTest k ⥤ Type 1} (f : V ⟶ HodgeTest.sqZeroExt ⋙ affineSpace k d)

/-! ### Witnesses and the cocycle of the symbol -/

/-- For f from V to d-tuples in A ⊕ M, the subfunctor of pairs (v, l), l ∈ A^d, with l · f̄(v) = 1,
where f̄ is the A-component of f. The second factor is the functor (A, M) ↦ A^d. -/
def jouanolouRel :
    Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d) where
  obj c := {(v, l) | l.down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1}
  map {c c' : HodgeTest k} (φ : c ⟶ c') x hx := by
    -- apply the ring map `φ.fst` to the equation at `c`, and use that `f` is natural
    change (φ.fst ∘ x.snd.down) ⬝ᵥ fst ∘ (f.app c' (V.map φ x.fst)).down = 1
    rw [f.naturality_apply]
    have h_image := congrArg φ.fst.hom.toRingHom
      (hx : x.snd.down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c x.fst).down = 1)
    rw [map_one, map_dotProduct] at h_image
    exact h_image

/-- A unimodular tuple v in A ⊕ M has a witness: some l ∈ A^d (a point of affine d-space over A)
has dot product 1 with the A-part of v. Here A ⊕ M is the square-zero extension of the test `c`. -/
lemma exists_jouanolouRel_of_unimodular (c : HodgeTest k)
    (v : (HodgeTest.sqZeroExt ⋙ affineSpace k d).obj c)
    (h : v ∈ ((unimodular : Subfunctor (affineSpace k d)).whisker HodgeTest.sqZeroExt).obj c) :
    ∃ l, (v, l) ∈ (jouanolouRel (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k d))).obj c := by
  -- The A-parts of the entries of `v` generate the unit ideal, so `1` is a combination of them.
  have h_top : span (Set.range (TrivSqZeroExt.fst ∘ v.down)) = ⊤ := unimodular.map c.baseProj h
  obtain ⟨l, hl⟩ : ∃ l : Fin d → c.baseAlg, ∑ i, l i • (TrivSqZeroExt.fst ∘ v.down) i = 1 :=
    mem_span_range_iff_exists_fun.mp (h_top.ge trivial)
  exact ⟨⟨l⟩, hl⟩

variable {R : Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d)}
  (ω : freeAb.obj V ⟶ hodgeCoeff) {c : HodgeTest k}

/-- The exterior algebra ⋀_A M of a test c = (A, M) as a module over A. -/
instance : Module c.baseAlg (hodgeCoeff.obj c) := module' (M := ExteriorAlgebra ..)

/-- The map (v, l_1, …, l_d) ↦ det(l_1, …, l_d)·ω(v) from the free abelian group on points v with d
witnesses l_i ∈ A^d, that is, (v, l_i) ∈ R for each i (the functor `witnessed R d`), to ⋀_A M. -/
@[simp]
def detCochain : freeAb.obj (witnessed R d) ⟶ hodgeCoeff :=
  desc (Y := witnessed R d)
    (fun c t ↦ det (fun i ↦ (t.val.snd i).down) • ω.app c (FreeAbelianGroup.of t.val.fst))
    fun c c' φ t ↦ by
      -- `φ` commutes with `det`, and `ω` is natural
      refine congrArg up (.symm ((exteriorMap_smul ..).trans (congrArg₂ _ (map_det ..) ?_)))
      exact (congrArg ULift.down (ω.naturality_apply φ (FreeAbelianGroup.of t.val.fst))).symm

/-- If every row of t has dot product 1 with f, then the signed sum over j of the minors of t
without row j and column i is f i · det t. -/
lemma sum_minor_eq_mul_det (t : Matrix (Fin (d + 1)) (Fin (d + 1)) c.baseAlg)
    (f : Fin (d + 1) → c.baseAlg) (i : Fin (d + 1)) (h : ∀ j : Fin (d + 1), t j ⬝ᵥ f = 1) :
    ∑ j : Fin d.succ, (-1) ^ (j.val + i.val) • (t.submatrix j.succAbove i.succAbove).det =
      f i * t.det := by
  -- Replacing column `i` of `t` by `t *ᵥ f`, the column of ones, multiplies the determinant by
  -- `f i`; the left side is the Laplace expansion of the new determinant along column `i`.
  have h_col : (fun j ↦ ∑ l, f l • t j l) = fun _ ↦ (1 : c.baseAlg) := by
    ext j
    simpa [dotProduct, mul_comm] using h j
  have h_scale : (t.updateCol i fun _ ↦ 1).det = f i * t.det := by
    rw [← h_col, t.det_updateCol_sum i f, smul_eq_mul]
  rw [← h_scale, Matrix.det_succ_column _ i]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [submatrix_updateCol_succAbove]

/-- The map (v, l_1, …, l_d) ↦ det(l_1, …, l_d)·ω(v), on points with d witnesses for
`Existence.Variety.jouanolouRel` f, kills boundaries. This is the induced map on the cokernel. -/
def detCocycle : abCoker (boundary (jouanolouRel f) d) ⟶ hodgeCoeff :=
  abCoker.desc (detCochain ω) <|
    freeAb.hom_ext fun c ⟨⟨v, l⟩, hl_one⟩ ↦ by
      -- The boundary of `(v, l)` goes to the alternating sum of the `d × d` minors of `l`. Border
      -- `l` with a zero column and apply `sum_minor_eq_mul_det` there: the right side is `0`.
      have h_rows (j : Fin (d + 1)) :
          vecCons 0 (l j).down ⬝ᵥ vecCons 0 (TrivSqZeroExt.fst ∘ (f.app c v).down) = 1 := by
        have h_row : (l j).down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1 := hl_one j
        simpa using h_row
      -- The minors of the bordered matrix without its new column are the minors of `l`.
      have h_minor (j : Fin (d + 1)) :
          (submatrix (fun j ↦ vecCons 0 (l j).down) j.succAbove succ).det =
            det fun i ↦ (l (j.succAbove i)).down :=
        rfl
      have h_sum :
          ∑ j : Fin (d + 1), (-1) ^ (j : ℕ) * (det fun i ↦ (l (j.succAbove i)).down) = 0 := by
        simpa [h_minor] using sum_minor_eq_mul_det (fun j ↦ vecCons 0 (l j).down) _ 0 h_rows
      -- `NatTrans.app_sum` is left out so that `sum_app_apply` evaluates the sum at the generator
      simpa [boundary, sum_app_apply, -NatTrans.app_sum, ← smul_assoc, sum_smul, reindexWitness]
        using congrArg (· • ω.app c (.of v)) h_sum

@[simp]
lemma pi_comp_detCocycle :
    abCoker.π (boundary (jouanolouRel f) d) ≫ detCocycle f ω = detCochain ω :=
  rfl

/-- The natural map from the free abelian group on (A⊕M)^d to ⋀_A M sending a tuple (a_i,m_i) to
m_1∧…∧m_d. -/
def volumeForm : freeAb.obj (HodgeTest.sqZeroExt ⋙ affineSpace k d) ⟶ hodgeCoeff :=
  desc (fun c v ↦ ⟨(ιMulti c.baseAlg d (TrivSqZeroExt.snd ∘ v.down)).val⟩) fun _ _ _ _ ↦
    congrArg up (exteriorMap_iotaMulti ..).symm

/-- The class [dT/T], in the Hodge cohomology of degree d of 𝔸^d relative to 𝔸^d ∖ 0, of the
cocycle det(l_1, …, l_d)·dT_1 ∧ … ∧ dT_d on tuples of linear forms with l_j(T) = 1. -/
def symbolClass : HodgeH (relFreeAb (unimodular : Subfunctor (affineSpace k d))) d :=
  cocycleClass exists_jouanolouRel_of_unimodular
    (detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k d)) volumeForm)

/-- For v ∈ A^d and a d-tuple f in A ⊕ A^ι, the map α of relative chains, defined relative to the
locus where some v i becomes a unit, sends each point σ of Hom(c, −) to the tuple σ f. -/
abbrev IsInducedByCoords (v : Fin d → c.baseAlg)
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (α : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)) :
    Prop :=
  ∀ (C : HodgeTest k) (σ : (reprBy c).obj C), α.app C (relFreeAb.mk (someUnitLocus v) σ) =
    relFreeAb.mk (unimodular.whisker sqZeroExt) ⟨sqZeroExt.map σ.down ∘ f⟩

/-- For a test c = (A, A^ι) and a d-tuple g in A ⊕ A^ι, the subfunctor of Hom(c, −) of the maps
that make g unimodular. -/
abbrev unimodularLocus (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) :
    Subfunctor (reprBy c) :=
  ((unimodular (d := d)).whisker sqZeroExt).preimage (pointMap ⟨g⟩)

/-- If v = M ḡ, a map that makes some v i a unit makes g unimodular. -/
lemma someUnitLocus_le_unimodularLocus {v : Fin d → c.baseAlg}
    {g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)}
    {M : Matrix (Fin d) (Fin d) c.baseAlg} (hM : v = M *ᵥ fst ∘ g) :
    someUnitLocus v ≤ unimodularLocus g := by
  rintro C σ ⟨i, hi⟩
  -- The image of `∑ l, M i l * g l` lies in the span and has the unit `σ (v i)` as ring part.
  let g' : Fin d → TrivSqZeroExt C.baseAlg (C.Index → C.baseAlg) := sqZeroExt.map σ.down ∘ g
  have h_mem : ∑ l, inl (σ.down.fst (M i l)) * g' l ∈ span (Set.range g') :=
    Ideal.sum_mem _ fun l _ ↦ mul_mem_left _ _ (subset_span ⟨l, rfl⟩)
  have h_fst : (∑ l, inl (σ.down.fst (M i l)) * g' l).fst = σ.down.fst (v i) := by
    simp [g', hM, mulVec, dotProduct, fst_sum, HodgeTest.sqZeroExt]
  refine eq_top_of_isUnit_mem (span (Set.range g')) h_mem ?_
  rw [isUnit_iff_isUnit_fst, h_fst]
  exact hi

section Symbol

variable {U : Subfunctor (reprBy c)} {f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)}

/-- The symbol [η/ḡ] of a d-tuple g = (ḡ, η) in A ⊕ A^ι: the pull-back of [dT/T] along g, in the
cohomology of Hom(c, −) relative to a subfunctor U (`H N F d` is Ext^d from N to F in functors on
tests) on which g is unimodular. -/
def grothendieckSymbol (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (hg : U ≤ unimodularLocus g) : H (relFreeAb U) hodgeCoeff d :=
  H.map hodgeCoeff (relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨g⟩) hg) d
    symbolClass

/-- On U, where f is unimodular, every point σ has a linear form l ∈ A^d with value 1 at σ f. -/
lemma exists_jouanolouRel_of_le_unimodularLocus (hf : U ≤ unimodularLocus f) (C : HodgeTest k) :
    ∀ σ ∈ U.obj C, ∃ l, (σ, l) ∈ (jouanolouRel (pointMap ⟨f⟩)).obj C :=
  fun _ hσ ↦ exists_jouanolouRel_of_unimodular C _ (hf C hσ)

/-- A d-form x on A^ι, as the map σ ↦ σ x from Hom(c, −) to forms. -/
def formOfExteriorPower (x : ⋀[c.baseAlg]^d (c.Index → c.baseAlg)) :
    freeAb.obj (reprBy c) ⟶ hodgeCoeff :=
  ((homReprEquiv c hodgeCoeff).trans .ulift).symm x.val

/-- The generalized fraction [x/f̄] of a d-form x: the class, relative to a subfunctor U on which
f is unimodular, of the cocycle (σ, l) ↦ det l • σ x, where the l j take the value 1 at σ f̄. -/
def fractionClass (hf : U ≤ unimodularLocus f) :
    ⋀[c.baseAlg]^d (c.Index → c.baseAlg) →+ H (relFreeAb U) hodgeCoeff d :=
  (cocycleClass (exists_jouanolouRel_of_le_unimodularLocus hf)).comp
    (.mk' (fun x ↦ detCocycle (pointMap ⟨f⟩) (formOfExteriorPower x)) fun x y ↦
      (cancel_epi (abCoker.π _)).1 (hom_ext (by simp [formOfExteriorPower])))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For a test c = (A, A^ι), let `f` and `g` be d-tuples in A ⊕ A^ι with first components
f̄ = `fst ∘ f` and ḡ, and write g = (ḡ, η). Let `U` be a subfunctor of Hom(c, −) on which both `f`
and `g` are unimodular, and suppose f̄ = M ḡ for a d × d matrix `M` over A. Then for every a ∈ k,
the scaled Grothendieck symbol a • [η/ḡ] equals the generalized fraction
[a det M · η₁ ∧ ⋯ ∧ η_d / f̄], both taken in the cohomology of Hom(c, −) relative to `U`. -/
lemma smul_grothendieckSymbol_eq_fractionClass (hf : U ≤ unimodularLocus f)
    (hg : U ≤ unimodularLocus g) {M : Matrix (Fin d) (Fin d) c.baseAlg}
    (hM : fst ∘ f = M *ᵥ fst ∘ g) (a : k) :
    a • grothendieckSymbol g hg =
      fractionClass hf ((algebraMap k c.baseAlg a * M.det) • ιMulti c.baseAlg d (snd ∘ g)) := by
  -- A witness `l` for `f` at `σ` gives the witness `l ᵥ* σ M` for `g`.
  let L : HodgeTest k ⥤ Type 1 := .mk (·.baseAlg) (·.fst) ⋙ affineSpace k d
  let w : reprBy c ⊗ L ⟶ L :=
    { app C := ↾fun ((σ, l) : ULift (c ⟶ C) × L.obj C) ↦ ⟨l.down ᵥ* M.map σ.down.fst⟩
      naturality _ _ _ := by
        ext
        exact congrArg _ (funext (map_vecMul _ _ _)).symm }
  have hw (C : HodgeTest k) (x : (reprBy c ⊗ L).obj C)
      (hx : x ∈ (jouanolouRel (pointMap ⟨f⟩)).obj C) :
      ((pointMap (Y := sqZeroExt ⋙ affineSpace k d) ⟨g⟩).app C x.fst, w.app C x) ∈
        (jouanolouRel (𝟙 _)).obj C := by
    obtain ⟨⟨σ⟩, ⟨l⟩⟩ := x
    have h_map : σ.fst ∘ fst ∘ f = M.map σ.fst *ᵥ σ.fst ∘ fst ∘ g := by
      rw [hM]
      exact funext (map_mulVec _ _ _)
    change (l ᵥ* M.map σ.fst) ⬝ᵥ σ.fst ∘ fst ∘ g = 1
    rwa [← dotProduct_mulVec, ← h_map]
  -- Read `a • H.map _ _ d` as a pull-back along the comparison given by the action of `a`.
  -- `pull_cocycleClass` reduces the claim to the witnesses, the cocycles and the points.
  unfold grothendieckSymbol
  -- (`erw`: the scalar action matches `smul_eq_push` only after unfolding instances)
  erw [smul_eq_push, ← pull_id_eq_push, ← map_pull_eq_pull_map rfl, H.map_id]
  refine pull_cocycleClass exists_jouanolouRel_of_unimodular
    (exists_jouanolouRel_of_le_unimodularLocus hf) _ (pointMap ⟨g⟩) w hw
    (fun C t ↦ ?_) fun _ _ ↦ rfl
  -- The cocycles agree since `det (l * σ M) = det l * σ (det M)`.
  simp [volumeForm, formOfExteriorPower, w]
  -- (`erw`: the rows `l i ᵥ* σ M` are the product matrix only up to unfolding `Matrix.mul`)
  erw [det_mul, ← map_det]
  refine congrArg up (.trans ?_
    (congrArg (_ • ·) ((add_zero _).trans (exteriorMap_smul ..))).symm)
  simp [exteriorMap_iotaMulti, mul_smul, ← smul_comm a]
  rfl

/-- The fraction [x/f̄] vanishes when the coefficient of x lies in the ideal spanned by f̄. -/
lemma fractionClass_smul_eq_zero (hf : U ≤ unimodularLocus f) {r : c.baseAlg}
    (hr : r ∈ span (Set.range (fst ∘ f))) (m : Fin d → c.Index → c.baseAlg) :
    fractionClass hf (r • ιMulti c.baseAlg d m) = 0 := by
  -- For `ḡ` the `i`-th basis vector, `f̄ = M ḡ` with `M = updateCol 1 i f̄` of determinant `f̄ i`.
  -- As `ḡ` is unimodular everywhere, its symbol is `0`. The factor `s` is put into `η i`.
  have h_gen (i : Fin d) (s : c.baseAlg) :
      fractionClass hf ((s * (f i).fst) • ιMulti c.baseAlg d m) = 0 := by
    let g (j : Fin d) : TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg) :=
      (if j = i then 1 else 0, update m i (s • m i) j)
    have hM : fst ∘ f = updateCol 1 i (fst ∘ f) *ᵥ fst ∘ g := by
      simp [g, funext_iff, mulVec, dotProduct]
    have h_top (C : HodgeTest k) (σ : (reprBy c).obj C) : σ ∈ (unimodularLocus g).obj C :=
      projSpace.span_eq_top_of_isUnit i (by
        change IsUnit (sqZeroExt.map σ.down (g i))
        simp [g, isUnit_iff_isUnit_fst, HodgeTest.sqZeroExt])
    have hg : U ≤ unimodularLocus g := fun C σ _ ↦ h_top C σ
    have h_map : relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨g⟩) hg = 0 :=
      relFreeAb.hom_ext fun C σ ↦ relFreeAb.mk_eq_zero (h_top C σ)
    have h_frac := smul_grothendieckSymbol_eq_fractionClass hf hg hM 1
    simp only [grothendieckSymbol, h_map, H.map] at h_frac
    simpa [g, ← cramer_apply, smul_smul, Function.comp_def, mul_comm, eq_comm] using h_frac
  obtain ⟨t, rfl⟩ := mem_span_range_iff_exists_fun.1 hr
  simp [sum_smul, h_gen]

/-- Transformation law for Grothendieck symbols. Let f = (f̄, ω) and g = (ḡ, η) be d-tuples in
A ⊕ A^ι, unimodular on U, and I the ideal spanned by f̄. If f̄ = M ḡ, ω ≡ N η modulo I
coordinatewise and det N ≡ a det M modulo I with a ∈ k, then [ω/f̄] = a [η/ḡ]. -/
lemma grothendieckSymbol_transformation (hf : U ≤ unimodularLocus f) (hg : U ≤ unimodularLocus g)
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k) (hM : fst ∘ f = M *ᵥ fst ∘ g)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (Set.range (fst ∘ f)))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ span (Set.range (fst ∘ f))) :
    grothendieckSymbol f hf = a • grothendieckSymbol g hg := by
  -- Both sides are fractions with denominator `f̄`, and their numerators agree modulo `I`.
  have h_left : grothendieckSymbol f hf = fractionClass hf (ιMulti c.baseAlg d (snd ∘ f)) := by
    simpa using smul_grothendieckSymbol_eq_fractionClass hf hf (one_mulVec _).symm 1
  -- The coordinates of `ω₁ ∧ ⋯ ∧ ω_d - (a * det M) • η₁ ∧ ⋯ ∧ η_d` are differences of minors.
  -- Modulo `I` the minor of `ω` is `det N` times the minor of `η`, and `det N ≡ a * det M`.
  have h_minor (s : Fin d → c.Index) :
      (Matrix.of fun i j ↦ (f i).snd (s j)).det -
        algebraMap k c.baseAlg a * M.det * (Matrix.of fun i j ↦ (g i).snd (s j)).det ∈
          span (Set.range (fst ∘ f)) := by
    rw [← Ideal.Quotient.eq]
    set toQuot : c.baseAlg →+* c.baseAlg ⧸ span (Set.range (fst ∘ f)) := Ideal.Quotient.mk _
    -- Modulo `I`, the matrix of the `ω i (s j)` is `N` times the matrix of the `η i (s j)`.
    have h_rows : (Matrix.of fun i j ↦ (f i).snd (s j)).map toQuot =
        (N * Matrix.of fun i j ↦ (g i).snd (s j)).map toQuot := by
      ext i j
      exact Ideal.Quotient.eq.mpr (hN i (s j))
    have ha_quot : toQuot N.det = toQuot (algebraMap k c.baseAlg a * M.det) :=
      Ideal.Quotient.eq.mpr ha
    have h_det : toQuot (Matrix.of fun i j ↦ (f i).snd (s j)).det =
        toQuot N.det * toQuot (Matrix.of fun i j ↦ (g i).snd (s j)).det := by
      rw [← map_mul, ← det_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, h_rows]
    rw [h_det, ha_quot, ← map_mul]
  rw [h_left, smul_grothendieckSymbol_eq_fractionClass hf hg hM, ← sub_eq_zero, ← map_sub]
  -- Expand the difference of the numerators in the basis of `d`-fold wedges; by `h_minor` each
  -- coefficient lies in `I`, so each summand has fraction `0`.
  rw [← ((Pi.basisFun c.baseAlg c.Index).exteriorPower d).sum_repr
    (ιMulti c.baseAlg d (snd ∘ f) -
      (algebraMap k c.baseAlg a * M.det) • ιMulti c.baseAlg d (snd ∘ g))]
  simpa [basis_repr_apply, ιMulti_family] using
    sum_eq_zero fun s _ ↦ fractionClass_smul_eq_zero hf (h_minor _) _

/-- A map of relative chains induced by the tuple f = (f̄, ω) pulls [dT/T] back to [ω/f̄]. -/
lemma IsInducedByCoords.map_symbolClass {v : Fin d → c.baseAlg}
    {α : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)}
    (hα : IsInducedByCoords v f α) (hf : someUnitLocus v ≤ unimodularLocus f) :
    H.map hodgeCoeff α d symbolClass = grothendieckSymbol f hf := by
  have h_map : α = relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨f⟩) hf :=
    relFreeAb.hom_ext hα
  rw [h_map, grothendieckSymbol]

/-! ### Transformation law -/

/-- Transformation law for Grothendieck symbols, for maps α and β of relative chains induced by
f = (f̄, ω) and g = (ḡ, η). Let v = f̄ and let I be the ideal spanned by v. If v = M ḡ, ω ≡ N η
modulo I coordinatewise and det N ≡ a det M modulo I with a ∈ k, then the pull-back of [dT/T]
along α is a times its pull-back along β. -/
lemma symbolClass_transformation {v : Fin d → c.baseAlg}
    {α β : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)}
    (hα : IsInducedByCoords v f α) (hβ : IsInducedByCoords v g β) (hf : fst ∘ f = v)
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k) (hM : v = M *ᵥ fst ∘ g)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (Set.range v))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ span (Set.range v)) :
    H.map hodgeCoeff α d symbolClass = a • H.map hodgeCoeff β d symbolClass := by
  subst hf
  have hf_le : someUnitLocus (fst ∘ f) ≤ unimodularLocus f :=
    someUnitLocus_le_unimodularLocus (one_mulVec _).symm
  have hg_le : someUnitLocus (fst ∘ f) ≤ unimodularLocus g := someUnitLocus_le_unimodularLocus hM
  rw [hα.map_symbolClass hf_le, hβ.map_symbolClass hg_le]
  exact grothendieckSymbol_transformation hf_le hg_le M N a hM hN ha

end Symbol

end GrothendieckSymbol
end Existence.Variety
end
