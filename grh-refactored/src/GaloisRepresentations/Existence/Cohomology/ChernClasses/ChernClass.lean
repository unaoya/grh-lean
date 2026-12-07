module

public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.KummerTateAction
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.SliceCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses

/-!
# The Chern class of O(1) on the projective line

The cocycle of O(1) gives the degree-two class η and controls its restriction away from the diagonal.

## Relation to the literature

Source: variant of known. SGA 4½, Cycle. The Kummer sequence and the first Chern class of O(1) are used here in the category of functors to abelian groups.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

namespace Existence.Variety.projLine
end Existence.Variety.projLine

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-!
## The projective line, the class η and the line formula

The projective line `Existence.Variety.projLine` sends a ring `B` to the points `(1 + u v : v)`. Along a
ring map the chosen rows change by units, and these units form a cocycle from `ℤ[ℙ¹]` to `𝔾_m`
(`Existence.Variety.projLine.cocycle`), the cocycle of `O(1)`. For a coefficient `M`, the product with `η`
at a point is `Existence.Variety.TorsionCoeff.etaAt`; the projective line formula
(`Existence.Variety.TorsionCoeff.HasLineFormula`) says that `1` and `η` are a basis over the cohomology of
every `S`.

Here `g : C ⥤ TestOver A` is a functor to tests over `A`, `Existence.Variety.ringOf g` gives the ring of
`g c`, `Existence.Variety.freeAb` is `Y ↦ ℤ[Y]`, and `Existence.Variety.H N F n` is `Extⁿ(N, F)` of functors
`C ⥤ Ab`.
-/

section LineChernClass

open CategoryTheory AddCommGrpCat Abelian TotalH FreeAbelianGroup Ideal

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

/-! ### The projective line and the cocycle of `O(1)` -/

/-- The relation on pairs `(u, v)` whose classes are the points of the projective line. The pair
`(u, v)` stands for the row `(1 + u v, v)`; two pairs are related if the determinant of their rows
is zero. This gives the points `(a : v)` with a representative such that `a ≡ 1 mod v`. -/
def projLineSetoid (B : Type) [CommRing.{0} B] : Setoid (B × B) where
  r (x y : B × B) := (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2)
  iseqv := by grind [Equivalence.mk]

/-- The projective line as a functor (`PointFunctor`) from commutative rings (`CommRingCat`) to
`Type 1`: B goes to the set of points (1 + uv : v) with u, v in B, that is, pairs (u, v) modulo
`Existence.Variety.projLineSetoid`. -/
def projLine : PointFunctor where
  obj B := ULift (Quotient (projLineSetoid B))
  map f :=
    ↾fun q ↦ ⟨q.1.map (Prod.map f.hom f.hom) fun x y
      (h : (1 + x.1 * x.2) * y.2 = x.2 * (1 + y.1 * y.2)) ↦
        show (1 + f.hom x.1 * f.hom x.2) * f.hom y.2 = f.hom x.2 * (1 + f.hom y.1 * f.hom y.2) by
          simpa using congrArg f.hom h⟩
  map_id _ := by
    ext ⟨⟨⟩⟩
    rfl
  map_comp _ _ := by
    ext ⟨⟨⟩⟩
    rfl

/-- The product of copies of the projective line indexed by `ι`. -/
def projLinePow (ι : Type) : PointFunctor where
  obj B := ι → projLine B
  map f := ↾fun q i ↦ projLine.map f (q i)

/-- For a functor of points X, the projection (c, x) ↦ c from pairs of a test c over A and
x ∈ X(c) to tests over A. -/
abbrev testOfPoint (A : Type) [CommRing A] (X : CommRingCat ⥤ Type 1) :
    (ringOf (𝟭 (TestOver A)) ⋙ X).Elements ⥤ TestOver A :=
  elementsProj (ringOf (𝟭 (TestOver A)) ⋙ X) ⋙ 𝟭 (TestOver A)

/-- The projective line over the tests of `g`. -/
abbrev projLineAlong : C ⥤ Type 1 := ringOf g ⋙ projLine

namespace projLine

variable {B B' : CommRingCat} (f : B ⟶ B') (q : projLine B)

/-- The homogeneous coordinates `(1 + u v, v)` of a point, for a chosen representative `(u, v)`. -/
def unimodularRow : B × B := (1 + q.down.out.1 * q.down.out.2, q.down.out.2)

/-- The row `(1 + u v, v)` of a pair `x = (u, v)` is a unit times the row of its point. -/
lemma exists_unit_smul_unimodularRow (x : B × B) :
    ∃ ε : Bˣ, (1 + x.fst * x.snd, x.snd) = ε.val • unimodularRow ⟨⟦x⟧⟩ := by
  -- The chosen representative `y` of the class of `x` has a row of determinant zero with that of
  -- `x`. Writing `x = (u, v)` and `y = (u', v')`, the unit is `1 + (u - u') v`, with inverse
  -- `1 + (u' - u) v'`.
  let y : B × B := (⟦x⟧ : Quotient (projLineSetoid B)).out
  have h_det : (1 + y.fst * y.snd) * x.snd = y.snd * (1 + x.fst * x.snd) :=
    Quotient.mk_out (s := projLineSetoid B) x
  have h_mul_inv : (1 + (x.fst - y.fst) * x.snd) * (1 + (y.fst - x.fst) * y.snd) = 1 := by
    linear_combination (x.fst - y.fst) * h_det
  have h_fst : 1 + x.fst * x.snd = (1 + (x.fst - y.fst) * x.snd) * (1 + y.fst * y.snd) := by
    linear_combination y.fst * h_det
  have h_snd : x.snd = (1 + (x.fst - y.fst) * x.snd) * y.snd := by
    linear_combination h_det
  have h_row : unimodularRow (⟨⟦x⟧⟩ : projLine B) = (1 + y.fst * y.snd, y.snd) := rfl
  refine ⟨Units.mkOfMulEqOne _ _ h_mul_inv, ?_⟩
  simp [h_row, ← h_fst, ← h_snd]

/-- Unit multiples of chosen rows determine both the unit and the point. -/
lemma eq_and_eq_of_smul_unimodularRow_eq {q q' : projLine.obj B} {a b : Bˣ}
    (h_smul : a.val • unimodularRow (B := B) q = b.val • unimodularRow q') :
    a = b ∧ q = q' := by
  -- Compare the coordinates of the rows of the chosen representatives of `q` and `q'`.
  obtain ⟨h_fst, h_snd⟩ :
      a.val * (1 + q.down.out.fst * q.down.out.snd) =
          b.val * (1 + q'.down.out.fst * q'.down.out.snd) ∧
        a.val * q.down.out.snd = b.val * q'.down.out.snd := by
    simpa only [unimodularRow, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] using h_smul
  -- Cross-multiplying the two coordinates gives `a` times the relation that defines the line.
  have h_rel : (1 + q.down.out.fst * q.down.out.snd) * q'.down.out.snd =
      q.down.out.snd * (1 + q'.down.out.fst * q'.down.out.snd) := by
    apply a.mul_right_inj.mp
    linear_combination q'.down.out.snd * h_fst - (1 + q'.down.out.fst * q'.down.out.snd) * h_snd
  obtain rfl : q = q' := ULift.down_injective (Quotient.out_equiv_out.mp h_rel)
  -- The coordinates `1 + u v` and `v` of the row of a representative `(u, v)` generate the unit
  -- ideal, so `a = b`.
  exact ⟨Units.ext (by linear_combination h_fst - q.down.out.fst * h_snd), rfl⟩

/-- The unit by which `f` rescales the row of a point (`unimodularRow_map`), extended additively
to the free abelian group on the points. -/
def rowUnit : FreeAbelianGroup (projLine B) →+ Gm B' :=
  lift fun q : projLine B ↦ ⟨(exists_unit_smul_unimodularRow (q.1.out.map f f)).choose⟩

/-- The image under `f` of a point `q` is the class of the image of its chosen representative. -/
lemma map_eq_mk_map_out (f : B ⟶ B') (q : projLine B) :
    projLine.map f q = ⟨⟦q.down.out.map f f⟧⟩ := by
  exact congrArg (projLine.map f) (congrArg ULift.up q.down.out_eq.symm : q = ⟨⟦q.down.out⟧⟩)

/-- The image under `f` of the chosen row of `q` is the unit `Existence.Variety.projLine.rowUnit` times
the chosen row of the image point of `q`. -/
lemma unimodularRow_map :
    (unimodularRow q).map f f =
      (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val • unimodularRow (projLine.map f q) := by
  -- `rowUnit f q` is the unit chosen for the image of the representative of `q`.
  have h_unit : (rowUnit f (FreeAbelianGroup.of q)).down.toMul =
      (exists_unit_smul_unimodularRow (q.down.out.map f f)).choose :=
    congrArg (fun u : Gm B' ↦ u.down.toMul) (lift_apply_of _ q)
  rw [h_unit, map_eq_mk_map_out, ← (exists_unit_smul_unimodularRow _).choose_spec]
  simp [unimodularRow]

/-- If `f` maps `a` times the row of `q` to `b` times a row, then `b` is the product of `f a` and
the unit `rowUnit f q`. -/
lemma add_rowUnit_eq {q' : projLine B'} {a : Bˣ} {b : B'ˣ}
    (h_row : (a.val • unimodularRow q).map f f = b.val • unimodularRow q') :
    Gm.map f ⟨a⟩ + rowUnit f (FreeAbelianGroup.of q) = ⟨b⟩ := by
  -- Write the image of `a • unimodularRow q` in two ways as a unit times a row; the unit is unique.
  have h_smul : (Gm.map f ⟨a⟩ + rowUnit f (FreeAbelianGroup.of q)).down.toMul.val •
      unimodularRow (projLine.map f q) = b.val • unimodularRow q' := by
    change (f a.val * (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val) •
      unimodularRow (projLine.map f q) = _
    rw [mul_smul, ← unimodularRow_map, ← h_row]
    ext <;> simp
  exact Gm.ext.mpr (congrArg Units.val (eq_and_eq_of_smul_unimodularRow_eq h_smul).left)

/-- The point (x : 1) of the projective line over B. -/
def affinePt (x : B) : projLine B := ⟨⟦(x - 1, 1)⟧⟩

lemma map_affinePt (x : B) : projLine.map f (affinePt x) = affinePt (f x) := by
  simp [affinePt, projLine]

/-- The first coordinate of the row of the point `(x : 1)` is a unit exactly when `x` is a unit. -/
lemma isUnit_unimodularRow_affinePt_iff {x : B} :
    IsUnit (unimodularRow (affinePt x)).fst ↔ IsUnit x := by
  obtain ⟨ε, h_ε⟩ := exists_unit_smul_unimodularRow (x - 1, 1)
  have h_fst : x = ε.val * (unimodularRow (affinePt x)).fst := by
    simpa [affinePt] using congrArg Prod.fst h_ε
  rw [← ε.isUnit_units_mul, ← h_fst]

lemma affinePt_injective : Function.Injective (affinePt (B := B)) := by
  intro x y
  simp [affinePt, projLine, projLineSetoid, Quotient.eq]

/-- If the image of the row of `q` is proportional to `(x, 1)`, then `q` maps to `(x : 1)`. -/
lemma affinePt_eq_map (x : B')
    (h_ratio : f (unimodularRow q).fst = f (unimodularRow q).snd * x) :
    affinePt x = projLine.map f q := by
  -- The pair `(x - 1, 1)` and the image of the representative of `q` have proportional rows.
  have h_rel : (projLineSetoid B').r (x - 1, 1) (q.down.out.map f f) := by
    simp only [unimodularRow, map_add, map_mul, map_one] at h_ratio
    change (1 + (x - 1) * 1) * f q.down.out.snd = 1 * (1 + f q.down.out.fst * f q.down.out.snd)
    linear_combination -h_ratio
  rw [map_eq_mk_map_out]
  exact congrArg ULift.up (Quotient.sound h_rel)

/-- If `f` sends the first coordinate of the row of `q` to a unit, then the row of the image point
also has a unit as first coordinate. -/
lemma isUnit_fst_unimodularRow_map (h_unit : IsUnit (f (unimodularRow q).fst)) :
    IsUnit (unimodularRow (projLine.map f q)).fst := by
  rw [show f (unimodularRow q).fst = (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val *
      (unimodularRow (projLine.map f q)).fst from congrArg Prod.fst (unimodularRow_map f q)]
    at h_unit
  exact (IsUnit.mul_iff.mp h_unit).right

/-- The complement of `(0 : 1)`: the points whose row has a unit as first coordinate. -/
def affineChart : Subfunctor projLine where
  obj _ := {q | IsUnit (unimodularRow q).1}
  map f q h_unit := isUnit_fst_unimodularRow_map f q (IsUnit.map f.hom h_unit)

/-- The section of the projective line along g whose value at every object c is the base point
(1 : 1) over the ring g(c). -/
def basePt : (projLineAlong g).sections :=
  ⟨fun _ : C ↦ affinePt 1, fun {c d : C} (_ : c ⟶ d) ↦ by simp [map_affinePt]⟩

/-- The 1-cocycle from ℤ[P¹] to G_m along g sending a morphism f and a point q to the transition
unit `Existence.Variety.projLine.rowUnit` of the chosen rows. -/
def cocycle : Cocycle (freeAb (projLineAlong g)) (ringOf g ⋙ Gm) where
  component f := ofHom (rowUnit ((ringOf g).map f))
  cocycle_comp _ _ := by
    -- Both sides are the unit by which `unimodularRow` changes along the composite map.
    ext : 2
    symm
    apply add_rowUnit_eq
    erw [← unimodularRow_map, ← unimodularRow_map]
    aesop

/-- The determinant `a v' - v a'` of the rows `(a, v)` and `(a', v')` of two points `p`, `p'` of the
projective line. -/
private def rowDet (p p' : projLine B) : B :=
  (unimodularRow p).fst * (unimodularRow p').snd - (unimodularRow p).snd * (unimodularRow p').fst

/-- A ring map `f` sends the determinant of the rows of `p` and `p'` to the value of `rowUnit f` at
`p + p'` times the determinant of the rows of the image points. -/
private lemma map_rowDet (p p' : projLine B) :
    f (rowDet p p') = (rowUnit f (.of p + .of p')).down.toMul.val *
      rowDet (projLine.map f p) (projLine.map f p') := by
  have h_fst (r : projLine B) : f (unimodularRow r).fst =
      (rowUnit f (.of r)).down.toMul.val * (unimodularRow (projLine.map f r)).fst :=
    congrArg Prod.fst (unimodularRow_map f r)
  have h_snd (r : projLine B) : f (unimodularRow r).snd =
      (rowUnit f (.of r)).down.toMul.val * (unimodularRow (projLine.map f r)).snd :=
    congrArg Prod.snd (unimodularRow_map f r)
  -- The sum in `Gm` is the product of the units.
  have h_add : (rowUnit f (.of p + .of p')).down.toMul.val =
      (rowUnit f (.of p)).down.toMul.val * (rowUnit f (.of p')).down.toMul.val := by
    rw [map_add]
    rfl
  simp only [rowDet, map_sub, map_mul, h_fst, h_snd, h_add]
  ring

/-- Two points of the projective line are equal exactly when their rows have determinant zero. -/
lemma eq_iff_unimodularRow_fst_mul_snd_eq {p p' : projLine B} :
    p = p' ↔ (unimodularRow p).fst * (unimodularRow p').snd =
      (unimodularRow p).snd * (unimodularRow p').fst := by
  refine ⟨?_, fun h_det ↦ ULift.down_injective (Quotient.out_equiv_out.mp h_det)⟩
  rintro rfl
  exact mul_comm _ _

end projLine

open projLine

/-! ### The class `η` -/

/-- The class `η` in `Ext²(ℤ[ℙ¹], T)`, with `T` the Tate module: the product of the extension class
of the cocycle of `O(1)` and the extension class of the Kummer sequence. -/
@[irreducible]
def etaClass : H (freeAb (projLineAlong g)) (tateModule g) 2 :=
  (cocycle g).shortExact_extension.extClass.comp (shortExact_kummerSeq g).extClass rfl

/-! ### The product with `η` on a coefficient, and the line formula -/

/-- A family of classes in `Ext²(S ⊗ ℤ[ℙ¹], S ⊗ T)`, with `T` the Tate module, one for each functor
`φ` to tests over `A` and each functor `S` from `D` to abelian groups, not only torsion
coefficients. It is chosen by `exists_isTensorClass` for the class `η` on the category of all tests
over `A`. -/
abbrev TorsionCoeff.etaTensor (D : Type 1) [Category.{0} D] (φ : D ⥤ TestOver A) (S : AbFunctor D) :
    H (abTensor.flip (φ ⋙ freeAb (projLineAlong (𝟭 (TestOver A)))) S)
      (abTensor.flip (φ ⋙ tateModule (𝟭 (TestOver A))) S) 2 :=
  (exists_isTensorClass (etaClass (𝟭 (TestOver A)))).choose D φ S

/-- The family `etaTensor` tensors the class `η` on the category of all tests over `A` with every
coefficient. -/
lemma TorsionCoeff.isTensorClass_etaTensor :
    IsTensorClass (etaClass (𝟭 (TestOver A))) TorsionCoeff.etaTensor :=
  (exists_isTensorClass (etaClass (𝟭 (TestOver A)))).choose_spec

/-- The class `S ⊗ η` in `Ext²(S ⊗ ℤ[ℙ¹], S ⊗ T)`, defined for every coefficient `S`, flat or not.
It is used through `etaTensorClass_naturality`, `etaTensorClass_of_hasFlatValues` and
`map_restrictAlong_etaTensorClass`. -/
def etaTensorClass (S : AbFunctor C) :
    H (abTensor.flip (freeAb (projLineAlong g)) S) (abTensor.flip (tateModule g) S) 2 :=
  TorsionCoeff.etaTensor C g S

end LineChernClass

section EtaProduct

open CategoryTheory AddCommGrpCat Abelian TotalH FreeAbelianGroup Ideal projLine

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} {S : AbFunctor C} {Y : C ⥤ Type 1} (φ : C' ⥤ C)

/-- The class `etaTensorClass g S` is natural in the coefficient `S`, for classes of every
degree. -/
lemma etaTensorClass_naturality {S' : AbFunctor C} (y : TotalH S S') :
    comp (map (abTensor.flip (freeAb (projLineAlong g))) y) (etaTensorClass g S').toTotalH =
      comp (etaTensorClass g S).toTotalH (map (abTensor.flip (tateModule g)) y) :=
  TorsionCoeff.isTensorClass_etaTensor.comm C g S S' y

/-- The class `etaTensorClass g S` is compatible with restriction along a functor `φ`. -/
lemma map_restrictAlong_etaTensorClass :
    map (restrictAlong φ) (etaTensorClass g S).toTotalH =
      (etaTensorClass (φ ⋙ g) (φ ⋙ S)).toTotalH :=
  TorsionCoeff.isTensorClass_etaTensor.restrict C g S C' φ

/-- A section `q` of `Y` as a map `ℤ[pt] ⟶ ℤ[Y]`. -/
abbrev freeAbSectionMap (q : Y.sections) : freeAb (onePointFunctor C) ⟶ freeAb Y :=
  freeAb.map (sectionMap q)

/-- The class `η` is compatible with restriction along a functor `φ`. -/
lemma map_restrictAlong_etaClass :
    map (restrictAlong φ) (etaClass g).toTotalH = (etaClass (φ ⋙ g)).toTotalH := by
  -- Restriction along `φ` is exact, so it maps the product of the extension classes of the cocycle
  -- and of the Kummer sequence to the product of the extension classes of the restricted sequences,
  -- which are the sequences along `φ ⋙ g`.
  rw [etaClass, etaClass, TotalH.map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.mapExactFunctor_extClass]
  rfl

/-- If `S` has flat values, then `etaTensorClass g S` is the image of `η` under the exact functor
`S ⊗ -`. -/
lemma etaTensorClass_of_hasFlatValues [HasFlatValues S] :
    (etaTensorClass g S).toTotalH = map (abTensor S) (etaClass g).toTotalH := by
  have h_restrict : (etaTensorClass g S).toTotalH =
      map (abTensor S) (map (restrictAlong g) (etaClass (𝟭 (TestOver A))).toTotalH) :=
    TorsionCoeff.isTensorClass_etaTensor.eq_of_flat C g S
  rw [h_restrict, map_restrictAlong_etaClass]
  -- `g ⋙ 𝟭 _` is `g` by definition
  rfl

/-- If the cocycle of `O(1)`, pulled back along `b`, is the coboundary of a family of units `u`,
then `η` pulls back to zero along `b`. -/
lemma map_etaClass_eq_zero_of_coboundary (b : freeAb Y ⟶ freeAb (projLineAlong g))
    (u : ∀ c : C, Y c → (ringOf g ⋙ Gm) c)
    (h_coboundary : ∀ (c d : C) (f : c ⟶ d) (x : Y c), (ringOf g ⋙ Gm).map f (u c x) =
      (cocycle g).component f (b c (FreeAbelianGroup.of x)) + u d (Y.map f x)) :
    H.map (tateModule g) b 2 (etaClass g) = 0 := by
  -- The units `u` trivialize the cocycle along `b`, so `b` lifts to the middle term of the
  -- extension `(cocycle g).extension`, and the extension class dies on the middle term.
  let s (c : C) (x : Y c) : (cocycle g).extension.X₂ c := (-u c x, b c (.of x))
  have h_nat (c d : C) (f : c ⟶ d) (x : Y c) :
      s d (Y.map f x) = (cocycle g).extension.X₂.map f (s c x) := by
    refine Prod.ext ?_ (b.naturality_apply f (.of x))
    simpa [s, Cocycle.extension, eq_neg_add_iff_add_eq, add_neg_eq_iff_eq_add] using
      h_coboundary c d f x
  let b' : freeAb Y ⟶ (cocycle g).extension.X₂ := freeAb.desc s h_nat
  -- the second coordinate of `b'` is `b`
  have h_lift : b = b' ≫ (cocycle g).extension.g := freeAb.hom_ext fun c x ↦ by aesop
  -- `etaClass` starts with the extension class of the cocycle, which dies on the middle term.
  have h_middle : H.map (tateModule g) (cocycle g).extension.g 2 (etaClass g) = 0 := by
    simp [etaClass, H.map, ShortComplex.ShortExact.comp_extClass_assoc]
  rw [h_lift, H.map_comp]
  exact (congrArg (H.map (tateModule g) b' 2) h_middle).trans (map_zero _)

/-- The class `η` pulls back to zero along a map `b` into the affine chart, where the first
coordinate of the row is a unit. -/
lemma pullbackAlong_etaClass_eq_zero_of_isUnit (b : Y ⟶ projLineAlong g)
    (h_unit : ∀ (c : C) (x : Y c), IsUnit (unimodularRow (b c x)).fst) :
    pullbackAlong (freeAb.map b) (etaClass g).toTotalH = 0 := by
  -- The first coordinate of the row trivializes the cocycle.
  have h_zero : H.map (tateModule g) (freeAb.map b) 2 (etaClass g) = 0 := by
    refine map_etaClass_eq_zero_of_coboundary _ (fun c x ↦ ⟨(h_unit c x).unit⟩)
      fun c d f x ↦ Gm.ext.mpr ?_
    show (ringOf g).map f (unimodularRow (b c x)).fst =
      (rowUnit ((ringOf g).map f) (.of (b c x))).down.toMul.val *
        (unimodularRow (b d (Y.map f x))).fst
    rw [b.naturality_apply f x]
    exact congrArg Prod.fst (unimodularRow_map ((ringOf g).map f) (b c x))
  rw [pullbackAlong_of, h_zero, map_zero]

/-- For sections `q`, `q'` of the projective line along `g`, the pullback of `η ∈ Ext²(ℤ[ℙ¹], T)`
(`T` the Tate module) along `q + q'` is supported where `q = q'`. That is, there is a family of
ideals `J` such that `q` and `q'` agree where `J` is zero, and the class comes from a class `ξ`
relative to the locus where `J` is the unit ideal. -/
lemma exists_etaClass_supported_diagonal (q q' : (projLineAlong g).sections) :
    ∃ J : IdealFamily (ringOf g), (∀ c : C, J.ideal c = ⊥ → q.val c = q'.val c) ∧
      ∃ ξ : H (relFreeAb J.topLocus) (tateModule g) 2,
        pullbackAlong (relFreeAb.π J.topLocus) ξ.toTotalH =
          pullbackAlong (freeAbSectionMap q + freeAbSectionMap q') (etaClass g).toTotalH := by
  -- Let `J c` be generated by the determinant of the rows of `q c` and `q' c`. Where it is a unit,
  -- it trivializes the cocycle along `q + q'`, so the class dies there and is a relative class.
  -- A ring map `f` sends the determinant at `c` to a unit times the determinant at `d`.
  have h_gen {c d : C} (f : c ⟶ d) : ((ringOf g).map f).hom (rowDet (q.val c) (q'.val c)) =
      (rowUnit ((ringOf g).map f) (.of (q.val c) + .of (q'.val c))).down.toMul.val *
        rowDet (q.val d) (q'.val d) := by
    rw [← q.property f, ← q'.property f]
    exact map_rowDet ((ringOf g).map f) (q.val c) (q'.val c)
  let J : IdealFamily (ringOf g) := ⟨fun c ↦ span {rowDet (q.val c) (q'.val c)}, fun f ↦ by
    rw [map_span, Set.image_singleton, h_gen f, span_singleton_mul_left_unit (Units.isUnit _)]⟩
  refine ⟨J, fun c h_bot ↦
    -- Where `J c` is zero the determinant is zero, so the points agree.
    eq_iff_unimodularRow_fst_mul_snd_eq.mpr (sub_eq_zero.mp (span_singleton_eq_bot.mp h_bot)), ?_⟩
  have h_dies : H.map (tateModule g)
      (freeAb.map J.topLocus.ι ≫ (freeAbSectionMap q + freeAbSectionMap q')) 2
      (etaClass g) = 0 :=
    -- The unit at `c` is the determinant, and `f` rescales it by the cocycle (`map_rowDet`).
    map_etaClass_eq_zero_of_coboundary _ (fun c x ↦ ⟨(span_singleton_eq_top.mp x.property).unit⟩)
      fun c d f x ↦ Gm.ext.mpr (h_gen f)
  rw [H.map_comp] at h_dies
  -- Exactness at `H² (ℤ[pt], T)` of the sequence of the pair `(pt, J.topLocus)`.
  obtain ⟨_, h_exact : ShortComplex.ShortExact _⟩ := relFreeAb.shortExact J.topLocus
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H (relFreeAb J.topLocus) (tateModule g) 2,
      H.map (tateModule g) (relFreeAb.π J.topLocus) 2 ξ =
        H.map (tateModule g) (freeAbSectionMap q + freeAbSectionMap q') 2 (etaClass g) :=
    Ext.contravariant_sequence_exact₂ h_exact _ _ h_dies
  exact ⟨ξ, by rw [pullbackAlong_of, pullbackAlong_of, hξ]⟩

end EtaProduct
end Existence.Variety
end
