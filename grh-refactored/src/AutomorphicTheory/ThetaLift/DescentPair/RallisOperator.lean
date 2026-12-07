module

public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData

/-!
# The Rallis Gram operator for one descent pair

At the principal level of a descent pair the adjoint followed by the lift is the
unramified Rallis series, multiplied by the real Petersson factor, the weight dimension,
the target level index and the mass of the finite block datum.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space

@[expose] public section


open Exchange

open Exchange

open PoincareMap

noncomputable section

namespace ThetaLift

open Matrix Finset Fintype SiegelWeil Rows Space LevelPlaces AutChar NumberField Module Gf

section

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [WeilData E] {s : r → ℤˣ}

open UnitaryGroups.Space in
/-- The coefficient of the Rallis series against `x` is the sum of the vacuum coefficients
times the pairings of `x` with the corresponding right translates of `y`. -/
lemma _root_.UnitaryGroups.Space.hasSum_cosetTerm_of_eq_rallisSeries (V : Space E r s) {e : GInf E s → ℂ}
    {J : Subgroup (Gf E r)} (b : AutChar E) (A : Set (FinPlace E))
    (h_rank : 2 * card r < card n) (x : V.levelFormSubmodule e J 1)
    {y z : V.levelFormSubmodule e J 1}
    (hz : ⇑z.val = rallisSeries (card n) b A ⇑y.val) :
    HasSum (cosetTerm (card n) b A x.val y.val) (inner ℂ x z) := by
  have h_inner : inner ℂ x z = V.petersson x.val (rallisSeries (card n) b A y.val) :=
    congrArg (V.petersson x.val) hz
  have h_series := hasSum_petersson_rallisSeries (S := V) h_rank b A
    y.val.property.isBoundedMeasurable (x.val.property.memLp.integrable one_le_two) 1
  simp only [mul_one] at h_series
  rwa [h_inner]

open UnitaryGroups.Space in
/-- The Rallis series as an endomorphism of the forms of type `e` fixed by `J`. -/
def _root_.UnitaryGroups.Space.rallisOperatorAtLevel (V : Space E r s) (e : GInf E s → ℂ)
    (J : Subgroup (Gf E r)) (b : AutChar E) (A : Set (FinPlace E))
    (h_rank : 2 * card r < card n) (hb : IsUnramifiedOn b r A)
    (h_ge : stdLevel E r ⊓ supportedOn r A ≤ J) (h_le : J ≤ localLevel r A) :
    End ℂ (V.levelFormSubmodule e J 1) :=
  let forms := V.levelFormSubmodule e J 1
  let series (y : forms) : forms :=
    let h := rallisSeries_form_level h_rank hb h_ge h_le (mem_levelSpace_formRep_iff.1 y.property)
    ⟨⟨rallisSeries (card n) b A ⇑y.val, h.1⟩, mem_levelSpace_formRep_iff.2 h.2⟩
  have h_sum (x y : forms) : HasSum (cosetTerm (card n) b A x.val y.val) (inner ℂ x (series y)) :=
    V.hasSum_cosetTerm_of_eq_rallisSeries b A h_rank x (y := y) (z := series y) rfl
  let term (x : forms) (γ : Gf E r ⧸ localLevel r A) : forms →ₗ[ℂ] ℂ :=
    (vacuumCoeff (card n) b (cosetRep γ : Gf E r) •
      (innerₛₗ ℂ x.val).comp (V.formRep e (cosetRep γ))).comp forms.subtype
  { toFun := series
    map_add' := fun y y' ↦ ext_inner_left ℂ fun x ↦ by
      rw [inner_add_right]
      exact (h_sum x (y + y')).unique
        (((h_sum x y).add (h_sum x y')).congr_fun fun γ ↦ (term x γ).map_add y y')
    map_smul' := fun a y ↦ ext_inner_left ℂ fun x ↦ by
      rw [RingHom.id_apply, inner_smul_right x (series y) a]
      exact (h_sum x (a • y)).unique
        (((h_sum x y).mul_left a).congr_fun fun γ ↦ (term x γ).map_smul a y) }

open UnitaryGroups.Space in
/-- The function underlying the Rallis operator is the Rallis series of the underlying form. -/
@[simp] lemma _root_.UnitaryGroups.Space.coe_rallisOperatorAtLevel_apply (V : Space E r s) (e : GInf E s → ℂ)
    (J : Subgroup (Gf E r)) (b : AutChar E) (A : Set (FinPlace E))
    (h_rank : 2 * card r < card n) (hb : IsUnramifiedOn b r A)
    (h_ge : stdLevel E r ⊓ supportedOn r A ≤ J) (h_le : J ≤ localLevel r A)
    (y : V.levelFormSubmodule e J 1) :
    ⇑(V.rallisOperatorAtLevel e J b A h_rank hb h_ge h_le y).val =
      rallisSeries (card n) b A ⇑y.val := rfl

end

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- Forms of parameter `l` on the source of the pair, fixed by the principal level at the
chosen places. -/
abbrev PrincipalFormW (l : InfinitePlace E → r → ℤ) :=
  O.W.levelFormSubmodule (FormKernel.ofHC l O.signs) (levelOf O.chosenPlace ⊥) 1

variable [WeilData E]

/-- The theta lift of the pair restricted to forms of principal level on the source. -/
def thetaLiftAtPrincipalLevel {l : InfinitePlace E → r → ℤ} [Nonempty r] (h_fit : O.FitsParams l) :
    O.PrincipalFormW l →ₗ[ℂ] O.FormV :=
  (O.thetaLift h_fit).domRestrict (O.PrincipalFormW l)

/-- On principal forms, the function underlying the adjoint of the lift is the normalized
descent of the pair. -/
theorem coe_adjoint_thetaLiftAtPrincipalLevel
    {l : InfinitePlace E → r → ℤ} [Nonempty r]
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (Ξ : O.FormV) :
    (((O.thetaLiftAtPrincipalLevel h_fit).adjoint Ξ).val : G E O.signs → ℂ) =
      O.normalizedDescent Ξ := by
  have h_level : HasLevel (O.normalizedDescent Ξ) (levelOf O.chosenPlace ⊥) := by
    rintro _ ⟨k, hk : stdLevel.reduceFamily O.chosenPlace k = 1, rfl⟩ g
    simpa using O.normalizedDescent_mul_eq_normalizedDescent_formAction k hk Ξ g
  let descentForm : O.PrincipalFormW l :=
    ⟨⟨O.normalizedDescent Ξ, O.isForm_normalizedDescent h_fit Ξ⟩,
      UnitaryGroups.Space.mem_levelSpace_formRep_iff.2 h_level⟩
  have h_eq : (O.thetaLiftAtPrincipalLevel h_fit).adjoint Ξ = descentForm :=
    ext_inner_left ℂ fun y ↦ by
      rw [LinearMap.adjoint_inner_right, Submodule.coe_inner, UnitaryGroups.Space.inner_eq_petersson]
      exact O.inner_thetaLift h_fit y.val Ξ
  rw [h_eq]

/-- The Rallis series at the principal level of the pair. -/
def rallisOperator (l : InfinitePlace E → r → ℤ) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (levelOf O.chosenPlace ⊥) O.blockMass) : End ℂ (O.PrincipalFormW l) :=
  O.W.rallisOperatorAtLevel _ _ O.charV (O.levelModulus 1).places.conjClosureᶜ h_stable
    h_sharp.isUnramifiedOn h_sharp.inf_supportedOn_le (levelOf_le_stdLevel.trans stdLevel_le_localLevel)

/-- The real Petersson normalization of the pair's Rallis formula for the source parameter `l`. -/
noncomputable def rallisPeterssonFactor (l : InfinitePlace E → r → ℤ) : ℂ :=
  ThetaLift.SiegelWeil.rallisPeterssonFactor (stdSpace E n) (fun _ ↦ Exchange.negCount O.signs)
    (fun w ↦ (card n / 2 : ℕ) + O.weight w)
    (typeKernel l O.signs) (O.fockPoly (highestVector O.columnCount O.paramV))

/-- The Archimedean factor of the pair's Rallis formula, including the target weight dimension. -/
noncomputable def rallisArchimedeanFactor (l : InfinitePlace E → r → ℤ) : ℂ :=
  O.rallisPeterssonFactor l * card (WeylIndex n O.columnCount)

/-- The factor of the Rallis Gram formula from the infinite and chosen places, with the factor
of the twisting places kept separate. -/
noncomputable def rallisGramFactorAtChosenPlaces (l : InfinitePlace E → r → ℤ) : ℂ :=
  O.rallisArchimedeanFactor l * O.chosenFactor

/-- The scalar multiplying the Rallis operator: the real Petersson factor, the weight dimension,
the target level index and the finite block mass. -/
def rallisGramFactor (l : InfinitePlace E → r → ℤ) : ℂ :=
  O.rallisArchimedeanFactor l * stdLevelIndex O.levelGroup * O.blockMass

/-- The pairing of two lifted forms is the sum of the Rallis coset coefficients multiplied
by the Gram factor of this pair. -/
theorem hasSum_inner_thetaLiftAtPrincipalLevel {l : InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (levelOf O.chosenPlace ⊥) O.blockMass) (x y : O.PrincipalFormW l) :
    HasSum (fun q ↦ O.rallisGramFactor l * cosetTerm (card n) O.charV
      (O.levelModulus 1).places.conjClosureᶜ x.val y.val q)
      (inner ℂ (O.thetaLiftAtPrincipalLevel h_fit x) (O.thetaLiftAtPrincipalLevel h_fit y)) := by
  let V := stdSpace E n
  let L : O.FormW l →ₗ[ℂ] V.Form (typeKernel O.paramV 1) :=
    formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV))
  let C := O.rallisPeterssonFactor l
  have h_rallis := (rallis_inner_product_cosetTerm_spec (S := O.W) (T := V)
    h_fit.isEdge h_stable).2
  have h_gram : HasSum (fun q ↦ C * O.blockMass * cosetTerm (card n) O.charV
      (O.levelModulus 1).places.conjClosureᶜ x.val y.val q) (V.petersson (L x.val) (L y.val)) :=
    (h_rallis O.charW O.charV h_sharp y.val (mem_levelSpace_formRep_iff.1 y.property)).2 x.val
  have h_inner : inner ℂ (O.thetaLiftAtPrincipalLevel h_fit x) (O.thetaLiftAtPrincipalLevel h_fit y) =
      stdLevelIndex O.levelGroup * card (WeylIndex n O.columnCount) *
        V.petersson (L x.val) (L y.val) := by
    rw [O.inner_formV_eq_mul_petersson]
    simp only [thetaLiftAtPrincipalLevel, LinearMap.domRestrict_apply, O.ofAlgForm_thetaLift, L]
    rfl
  rw [h_inner]
  refine (h_gram.mul_left _).congr_fun fun q ↦ ?_
  dsimp only [rallisGramFactor, rallisArchimedeanFactor, C, V]
  ring

/-- The Gram operator of the theta lift on principal forms is the Rallis series times the Gram
factor of the pair. -/
theorem adjoint_thetaLiftAtPrincipalLevel_comp_eq {l : InfinitePlace E → r → ℤ} [Nonempty r]
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (levelOf O.chosenPlace ⊥) O.blockMass) :
    (O.thetaLiftAtPrincipalLevel h_fit).adjoint ∘ₗ O.thetaLiftAtPrincipalLevel h_fit =
      O.rallisGramFactor l • O.rallisOperator l h_stable h_sharp := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.smul_apply, inner_smul_right]
  exact (O.hasSum_inner_thetaLiftAtPrincipalLevel h_fit h_stable h_sharp x y).unique
    ((O.W.hasSum_cosetTerm_of_eq_rallisSeries O.charV _ h_stable x (y := y)
      (z := O.rallisOperator l h_stable h_sharp y) rfl).mul_left _)

end DescentPair

end ThetaLift

end
