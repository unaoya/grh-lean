module

public import GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ZeroLocusCohomology
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.KummerTateAction
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ProjectiveLineFormula
public import GaloisRepresentations.Existence.Cohomology.ProjectiveLine.TodaCancellation
public import GaloisRepresentations.Existence.Cohomology.ProjectiveLine.ProjectiveLineCriterion
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.SliceCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories

/-!
# The projective line formula after tilting

Lift compatible roots of unity to the tilt and use the criterion to obtain the projective line formula.

## Relation to the literature

Source: variant of known. SGA 4, XVII 5.4.3; J. S. Milne, *Étale Cohomology*, VI.8. The Leray–Hirsch argument here is on tests over the special fibre of an absolutely integrally closed local domain.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

section TiltedLineFormula

set_option backward.isDefEq.respectTransparency false

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory Limits Abelian TotalH PerfectLine projLine Finsupp
open ShortComplex (exact_cokernel ShortExact)
open Function hiding comp comp_id comp_assoc

variable {C : Type 1} [Category.{0} C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}
variable {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ : Theory g)
  {S : AbFunctor C} [HasFlatValues S]

open Period in
/-- The roots of unity `compatibleRootsOfUnity` of `A`, mapped to `ℂ_ℓ`, lift to a character `χ` of
`ℚ` with values in `O^♭`: the untilt of `χ s` is the image of the root of unity at `s`. -/
private lemma exists_tilt_lift_compatibleRootsOfUnity [Algebra A ℂ_[ℓ]] :
    ∃ χ : Multiplicative ℚ →* OFlat, ∀ s : Multiplicative ℚ,
      ((χ s).untilt : ℂ_[ℓ]) = algebraMap A ℂ_[ℓ]
        ((compatibleRootsOfUnity (A := A)).val s : A) := by
  have h_root : (compatibleRootsOfUnity (A := A)).val (.ofAdd 1) = 1 :=
    (compatibleRootsOfUnity (A := A)).property.left
  let a : Multiplicative ℚ →* ℂ_[ℓ] :=
    (algebraMap A ℂ_[ℓ]).toMonoidHom.comp ((Units.coeHom A).comp compatibleRootsOfUnity.val)
  exact exists_tilt_lift_of_character a (by simp [a, h_root])

open AddMonoidAlgebra Period freeAb in
/-- On the cover of the perfect projective line by two discs glued along the torus, let `χ` be a
character of `ℚ` with values in `O^♭`, whose operators `1 - Δ` (`oneSub`, with Δ the twist
`charTwist χ`: `discTwist χ` on the discs, `pointOrTorusTwist χ` on the source of the gluing)
commute with the gluing map (`oneSub_comp_gluing`). Let `f`, `α`, `κ` satisfy the three conditions
of `exists_isTodaCancellation` for this square (`h_torus`, `h_disc`, `h_kummer`), with `κ` at the
origin equal to `tateGen`. Then the class `η` is cancelled, with `ε` the generator `tateGen`. -/
private lemma exists_isTodaCancellation_etaClass_of_squares [Algebra A ℂ_[ℓ]]
    (χ : Multiplicative ℚ →* OFlat)
    (f : freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂)
    (α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂)
    (κ : freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁)
    (h_torus : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f)
    (h_disc : oneSub (discTwist χ) ≫ f = 0)
    (h_kummer : oneSub (pointOrTorusTwist χ) ≫ α = gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f)
    (h_gen : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A)) :
    ∃ (δ : freeAb twoDiscs ⟶ freeAb twoDiscs)
      (q : freeAb twoDiscs ⟶ freeAb (projLineAlong (genericTestOver A)))
      (B K : AbFunctor PadicTest) (j : B ⟶ freeAb (projLineAlong (genericTestOver A)))
      (y : freeAb (onePointFunctor PadicTest) ⟶ K) (ω : TotalH B K),
      IsTodaCancellation gluing δ q (etaClass (genericTestOver A)) (tateGen (genericTestOver A))
        j y ω := by
  -- The twist of either disc fixes the origin.
  have h_origin : origin ⟨true⟩ ≫ oneSub (discTwist χ) = 0 :=
    hom_ext (by simp -dsimp [discTwist_comp_evalZero])
  obtain ⟨B, K, j, y, ω, h_toda⟩ := exists_isTodaCancellation (oneSub_comp_gluing χ) (origin ⟨true⟩)
    h_origin
    (cocycle _).shortExact_extension (shortExact_kummerSeq (genericTestOver A)) f α κ (𝟙 _) _
    h_torus h_disc h_kummer (Category.comp_id _)
  -- The 2-extension along the identity is `η`.
  have h_eta : (cocycle (genericTestOver A)).shortExact_extension.extClass.comp
      (H.map _ (𝟙 _) 1 (shortExact_kummerSeq (genericTestOver A)).extClass) rfl =
      etaClass (genericTestOver A) := by
    rw [H.map_id, etaClass]
  refine ⟨oneSub (discTwist χ), f ≫ (cocycle (genericTestOver A)).extension.g, B, K, j, y, ω, ?_⟩
  rw [← h_eta, ← h_gen]
  exact h_toda

open AddMonoidAlgebra Period freeAb in
/-- On the cover of the perfect projective line by two discs glued along the torus (`gluing`), the
class `η` is cancelled, with `ε` the generator `tateGen` of the Tate module. That is, some `δ`, `q`,
`j`, `y`, `ω` satisfy `IsTodaCancellation`. So after any exact functor making `coker gluing`
acyclic, product with `ω` is onto and `j^*(η m)` determines `ε^* m`. -/
lemma exists_isTodaCancellation_etaClass [Algebra A ℂ_[ℓ]] :
    ∃ (δ : freeAb twoDiscs ⟶ freeAb twoDiscs)
      (q : freeAb twoDiscs ⟶ freeAb (projLineAlong (genericTestOver A)))
      (B K : AbFunctor PadicTest) (j : B ⟶ freeAb (projLineAlong (genericTestOver A)))
      (y : freeAb (onePointFunctor PadicTest) ⟶ K) (ω : TotalH B K),
      IsTodaCancellation gluing δ q (etaClass (genericTestOver A)) (tateGen (genericTestOver A))
        j y ω := by
  -- The gluing map commutes with the operators `1 - charTwist χ _` (`oneSub_comp_gluing`); read `η`
  -- on this square by `exists_isTodaCancellation_etaClass_of_squares`. First, the character `χ` of
  -- `ℚ` with values in the tilt that lifts the roots of unity `compatibleRootsOfUnity`, which are
  -- `1` at `1`.
  have h_root : (compatibleRootsOfUnity (A := A)).val (.ofAdd 1) = 1 :=
    (compatibleRootsOfUnity (A := A)).property.left
  obtain ⟨χ, hχ⟩ := exists_tilt_lift_compatibleRootsOfUnity (A := A)
  -- The row `(1 + x.1 * x.2, x.2)` is the unit `ε x` times the chosen row of its class. `F c x` is
  -- this frame, a unit and a point of `ℙ¹`; it is natural in `c`.
  let R : PadicTest ⥤ CommRingCat := ringOf (genericTestOver A)
  have h_row : ∀ (B : CommRingCat) (x : B × B),
      ∃ ε : Bˣ, (1 + x.1 * x.2, x.2) = ε.val • unimodularRow ⟨⟦x⟧⟩ :=
    fun _ x ↦ exists_unit_smul_unimodularRow x
  choose ε hε using h_row
  let F (c : PadicTest) (x : R c × R c) : (cocycle (genericTestOver A)).extension.X₂ c :=
    (⟨ε (R.obj c) x⟩, .of ⟨⟦x⟧⟩)
  have F_nat (c d : PadicTest) (f : c ⟶ d) (x : R c × R c) :
      (cocycle _).extension.X₂.map f (F c x) = F d (R.map f x.1, R.map f x.2) := by
    -- `R.map f` sends `ε x` times the row of `⟦x⟧`, that is `(1 + x.1 * x.2, x.2)`, to the row of
    -- the image pair.
    have h_image : Prod.map (R.map f) (R.map f) ((ε (R.obj c) x).val • unimodularRow ⟨⟦x⟧⟩) =
        (1 + R.map f x.1 * R.map f x.2, R.map f x.2) := by
      rw [← hε (R.obj c) x]
      simp only [Prod.map_apply, RingHom.map_add, RingHom.map_one, RingHom.map_mul]
    have h_row := hε (R.obj d) (R.map f x.1, R.map f x.2)
    exact Prod.ext (add_rowUnit_eq (R.map f) _ (h_image.trans h_row)) rfl
  -- The untilt `ρ` is natural, and it sends a constant `s` from `OFlat` to the untilt of `s`.
  let ρ (c : PadicTest) : PadicTest.tilt c →*₀ c.GenericRing :=
    .comp (.ofClass (algebraMap ..)) (Perfection.teichmuller₀ ..)
  have ρ_nat (c d : PadicTest) (f : c ⟶ d) (x : PadicTest.tilt c) :
      R.map f (ρ c x) = ρ d (tiltMap f.1 x) := by
    -- `erw` and `rfl`: these lemmas match `R.map f` and `ρ` only up to unfolding definitions.
    erw [c.mapGeneric_algebraMap, ← untilt_tiltMap]
    rfl
  have ρ_const (c : PadicTest) (s : OFlat) :
      ρ c (algebraMap _ _ s) = c.genericStructureMap s.untilt := by
    -- `erw` and `rfl`: as for `ρ_nat`, these lemmas match only up to unfolding definitions.
    erw [c.genericStructureMap_coe, ← untilt_tiltMap c.structureMap s]
    rfl
  -- With `X` the untilt of the coordinate, `f` is `[(1, 0)] - [(X, 1)]` on the disc `true` and
  -- `[(1, 0)] - [(1, X)]` on the other one.
  let f : freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂ := desc
    (fun c y ↦ F c (0, 0) -
      F c (cond y.fst.down (fun X ↦ (X - 1, 1)) (fun X ↦ (0, X))
        (ρ c (y.snd.down.hom (single 1 1)))))
    (by
      -- On each disc, `twoDiscs.map` keeps the disc and composes the point, by definition.
      rintro _ _ c ⟨⟨_ | _⟩, y⟩
      · simp only [Bool.cond_false, AddMonoidHom.map_sub, F_nat, RingHom.map_zero, ρ_nat]
        rfl
      · simp only [Bool.cond_true, AddMonoidHom.map_sub, F_nat, RingHom.map_zero, RingHom.map_sub,
          RingHom.map_one, ρ_nat]
        rfl)
  -- `α` sends a point `t` of the torus to `pow c t`, the untilts of the powers of the coordinate.
  let pow (c : PadicTest) (t : (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
      (kummerSeq (genericTestOver A)).X₂ c :=
    .comp (.mk' ULift.up fun _ _ ↦ rfl)
      ((ρ c).toMonoidHom.comp
        (t.down.hom.toRingHom.toMonoidHom.comp (of OFlat ℚ))).toHomUnits.toAdditiveRight
  let α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂ :=
    projFirst ≫ desc pow fun c d φ t ↦ AddMonoidHom.ext fun s ↦ Gm.ext.2 (ρ_nat c d φ _).symm
  let κ : freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁ :=
    projFirst ≫ freeAb.map (toUnit _) ≫ tateGen _
  -- The three squares that `exists_isTodaCancellation_etaClass_of_squares` needs, each checked on
  -- the generators of a free functor.
  have h_torus : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f := by
    -- On the torus the frames `(X, 1)` and `(1, X⁻¹)` differ by the unit `X`.
    refine hom_ext ?_
    rintro c ⟨⟨_ | _⟩, y⟩
    · simp [f, α, AddMonoidHom.map_zero, MonoidWithZeroHom.map_zero, -map_zero, -Functor.comp_obj]
    · let X : R c := ρ c (y.down.hom (single 1 1))
      let X' : R c := ρ c (y.down.hom (single (-1) 1))
      let v : (cocycle (genericTestOver A)).extension.X₂ c :=
        ((cocycle (genericTestOver A)).extension.f.app c).hom
          (((kummerSeq (genericTestOver A)).g.app c).hom (pow c y))
      -- The first component of `v` is the unit `X`, with inverse `X'`.
      have h_rows : (v + F c (0, X')).1.down.val • unimodularRow (B := R c) ⟨⟦(0, X')⟧⟩ =
          (F c (X - 1, 1)).1.down.val • unimodularRow (B := R c) ⟨⟦(X - 1, 1)⟧⟩ := by
        -- `erw`: the rows of the two frames match `hε` only up to unfolding definitions.
        erw [mul_smul, ← hε, ← hε]
        simpa only [zero_mul, add_zero, Prod.smul_mk, smul_eq_mul, mul_one, add_sub_cancel,
          Prod.mk.injEq] using ⟨rfl, Units.mul_inv _⟩
      obtain ⟨h_unit, h_point⟩ := eq_and_eq_of_smul_unimodularRow_eq h_rows
      have h_frame : v + F c (0, X') = F c (X - 1, 1) :=
        Prod.ext (ULift.down_injective h_unit)
          ((zero_add _).trans (congrArg FreeAbelianGroup.of h_point))
      -- `using!`: the two sides of the square are these terms up to unfolding `v`, `X`, `X'`.
      simpa [f, α, -Functor.comp_obj] using! eq_sub_of_add_eq h_frame
  have h_disc : oneSub (discTwist χ) ≫ f = 0 := by
    -- `charTwist χ` fixes `X`, as the roots of unity are trivial at `1` and `-1`.
    refine hom_ext ?_
    rintro c ⟨⟨_ | _⟩, y⟩ <;>
      simp [f, discTwist, charTwist, ρ_const, hχ, h_root, -coe_algebraMap, -Functor.comp_obj]
  have h_kummer : oneSub (pointOrTorusTwist χ) ≫ α =
      gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f := by
    -- `charTwist χ` multiplies the untilted powers by the roots of unity of `tateGen`.
    refine hom_ext ?_
    rintro c ⟨⟨_ | _⟩, y⟩
    · simp [α, κ, pointOrTorusTwist, -Functor.comp_obj]
    · simp [α, pow, κ, pointOrTorusTwist, charTwist, ← neg_eq_iff_eq_neg, -Functor.comp_obj]
      refine sub_eq_of_eq_add (AddMonoidHom.ext fun s ↦ Gm.ext.2 ?_)
      -- The twist sends the power `X^s` to `χ s · X^s`, whose untilt is the root of unity at `s`
      -- times the untilt of `X^s`.
      have h_twist : ρ c (y.down.hom (lift OFlat OFlat[ℚ] ℚ
            (((algebraMap OFlat OFlat[ℚ] : OFlat →* OFlat[ℚ])).comp χ * of OFlat ℚ)
            (of OFlat ℚ (.ofAdd s)))) =
          c.genericStructureMap (algebraMap A ℂ_[ℓ]
              ((compatibleRootsOfUnity (A := A)).val (.ofAdd s) : A)) *
            ρ c (y.down.hom (of OFlat ℚ (.ofAdd s))) := by
        rw [lift_of, MonoidHom.mul_apply, map_mul, map_mul, ← hχ, ← ρ_const]
        exact congrArg (fun z ↦ ρ c z * _) (y.down.hom.commutes _)
      refine h_twist.trans ?_
      -- `erw` and `rfl`: `tateGen` is the family of these roots of unity by definition.
      erw [desc_of]
      rfl
  have h_gen : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A) := hom_ext fun _ _ ↦ rfl
  exact exists_isTodaCancellation_etaClass_of_squares χ f α κ h_torus h_disc h_kummer h_gen

open Period in
/-- Let `O^♭` be the inverse limit of `O_C/ℓ` along `x ↦ x^ℓ`, `M` an `O^♭`-module, and `ℂ_ℓ` an
`A`-algebra. Suppose every perfect `O^♭`-algebra `b` is acyclic for `M` (`h_acyclic_perfect`): on
`ℓ`-adic tests, the functor `S ↦ Hom(b, S^♭)` with coefficients `S ↦ S^♭ ⊗_{O^♭} M` has cohomology
`b ⊗_{O^♭} M`, concentrated in degree 0. Then the tilted theory `tiltTheory` (on `ℓ`-adic tests
along `R ↦ R[1/ℓ]`, with coefficients `R ↦ R^♭ ⊗_{O^♭} M`) satisfies the projective line formula
`H(ℙ¹ × S) = H(S) ⊕ η H(S)`: the classes `1` and `η` are a basis over the cohomology of every
`S`. -/
lemma hasLineFormula_tiltTheory (M : ModuleCat OFlat) [Algebra A ℂ_[ℓ]]
    (h_acyclic_perfect : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    (tiltTheory A M h_acyclic_perfect).HasLineFormula := by
  -- Cancel `η` on the cover of the perfect projective line by two discs.
  obtain ⟨δ, q, B, K, j, y, ω, h_toda⟩ := exists_isTodaCancellation_etaClass (A := A)
  -- Every flat `S ⊗ coker gluing` is acyclic for the coefficient, so `h_toda` applies.
  let Θ : Theory (genericTestOver A) := tiltTheory A M h_acyclic_perfect
  have h_acyclic (S : AbFunctor PadicTest) [HasFlatValues S] (n : ℕ) :
      Subsingleton (H (abTensor S (cokernel gluing)) Θ.functor n) :=
    subsingleton_H_cokernel_gluing (F := Θ.functor)
      (fun c ↦ (isCohomEquiv_gluing_tilt c h_acyclic_perfect).right.right) S n
  exact hasLineFormula_of_isTodaCancellation Θ h_toda h_acyclic

end Existence.Variety

end TiltedLineFormula
