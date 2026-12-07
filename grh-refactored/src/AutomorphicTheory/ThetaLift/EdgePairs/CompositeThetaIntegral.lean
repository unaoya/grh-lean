module

public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.ThetaLift.EdgePairs.Evaluation -- shake: keep
public import AutomorphicTheory.ThetaLift.EdgePairs.DoubleLiftData
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Theta integrals for composites of two lifts

On definite unitary groups a double theta integral gives a coefficient of the composite lift.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

namespace ThetaLift.Seesaw
open AutomorphicForm.Seesaw Weil.Seesaw

open Matrix MeasureTheory Space Subtype Fintype Splitting Grading LinearMap MvPolynomial
  Subgroup Fock CoordChange Finset

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {N : E}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  {Y : Grading V N X s} {Y' : Grading V' N X' s'} {Y'' : Grading V'' N X₀ s''}

/-- The real vector of the zero term for two consecutive lifts. The first arrow
is carried to the opposite space before taking the product in the Fock model. -/
noncomputable def DoubleLiftData.realZeroTerm (R : DoubleLiftData X'' q Y Y' Y'')
    (g : G E (homSigns ε' (Sum.elim (-ε) ε'')))
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε ε'))))
    (v' : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε' ε'')))) :=
  zeroTermRealFactor R.splitting g
    (V'.homAtPoint (flipSum V V'') (stackedStringMap Y Y' Y''))
    (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl))
      ((flipCoords star_normNegOne_mul_self rfl).realMap v) v')

/-- The zero term of the joined data separates into its real Fock vector and
the finite evaluation of the joined finite data. -/
theorem DoubleLiftData.zeroTerm_arrowProduct_integrated (R : DoubleLiftData X'' q Y Y' Y'')
    (g : G E (homSigns ε' (Sum.elim (-ε) ε''))) (hg : R.splitting.IsAdapted g 1)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε ε'))))
    (v' : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε' ε''))))
    (f : (V.hom V').finitePart) (f' : (V'.hom V'').finitePart) :
    R.splitting.zeroTerm (homHeisenbergOp (stackedStringMap Y Y' Y'')
      (arrowProduct ((V.hom V').integrated v f.val) ((V'.hom V'').integrated v' f'.val))) =
      ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))).integrated
        (R.realZeroTerm g v v') (arrowTensor (R.finEval g (arrowProduct f.val f'.val))) := by
  rw [R.arrowTensor_finEval g hg]
  simp only [realZeroTerm, arrowProduct, ContinuousLinearMap.comp_apply,
    CoordChange.map_integrated, boxProd_integrated, zeroTermAt_rho_integrated_eq R.splitting g hg]
  all_goals rfl

/-- A coefficient of an algebraic form times the theta function of a triple Weil translate is
integrable over the compact quotients of the two definite unitary groups. -/
lemma integrable_algFormCoeff_mul_theta_tripleWeil {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e : NumberField.InfinitePlace E → ℤ} (a b : AutChar E)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : ↥(AlgForm X κ e)) (g : G E (1 : X'' → ℤˣ))
    (f : 𝒮 ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))) :
    Integrable (fun x : G E (1 : X → ℤˣ) × G E (1 : X' → ℤˣ) ↦ algFormCoeff 1 t φ x.1 *
        θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
          (tripleWeil a b (x.1, x.2, g) f))
      ((stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure) := by
  obtain ⟨h_cont, h_rat, -⟩ := (stdSpace E X).isAutomorphic_algFormCoeff (L := t) φ
  refine integrable_of_isCocompact (isCocompact_prod (stdSpace E X).isCocompact_Gamma
    (stdSpace E X').isCocompact_Gamma) ?_ ?_
  · -- the coefficient is continuous and the Weil action is continuous in the group points
    simp [tripleWeil, pairChar, mul_assoc, -circleChar_inv_apply]
    fun_prop
  · -- both factors are invariant under rational points
    rintro ⟨γ, δ⟩ ⟨hγ, hδ⟩ ⟨x, r⟩
    simp only [Prod.mk_mul_mk, h_rat γ hγ x, theta_tripleWeil_rat_mul a b f γ hγ δ hδ x r g]

/-- Write `P ⊗ Φ` for `integrated` applied to the Fock vector `polyVector P` and the finite datum
`Φ`. Combining with `arrowProduct` the data `P ⊗ Φ` on `Hom(X, X')` and `Q ⊗ Φ'` on `Hom(X', X'')`,
for polynomials `P` and `Q`, gives the datum `P Q ⊗ arrowTensor (Φ ⊗ Φ')` on `Hom(X', X⁻ ⊕ X'')`.
The variables of `P` are transposed into the block of `X`, and those of `Q` go into the block of
`X''`. -/
lemma arrowProduct_integrated_polyVector (P : MvPolynomial (NumberField.InfinitePlace E × X' × X) ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × X'' × X') ℂ)
    (Φ : ((stdSpace E X).hom (stdSpace E X')).finitePart)
    (Φ' : ((stdSpace E X').hom (stdSpace E X'')).finitePart) :
    arrowProduct
        (integrated ((stdSpace E X).hom (stdSpace E X'))
          (polyVector (realSigns E (homSigns (1 : X → ℤˣ) (1 : X' → ℤˣ))) P) Φ)
        (integrated ((stdSpace E X').hom (stdSpace E X''))
          (polyVector (realSigns E (homSigns (1 : X' → ℤˣ) (1 : X'' → ℤˣ))) Q) Φ') =
      integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
        (polyVector (realSigns E (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ))))
          (rename (fun (v, j, i) ↦ (v, Sum.inl i, j)) P *
            rename (fun (v, i, j) ↦ (v, Sum.inr i, j)) Q))
        (arrowTensor (Φ ⊗ₜ Φ')) := by
  simp [arrowProduct, flipPoly, pairSign, rename_eq_aeval, bind₁_bind₁, map_integrated,
    realMap_flipCoords_polyVector, boxProd_integrated, realBoxProd_polyVector]
  -- the two descriptions of the renamed variables of `P` and `Q` agree by definition
  rfl

/-- Write U(X) for the adelic unitary group of the standard definite space `stdSpace E X`, and
`flipSum` for the sum X⁻ ⊕ X'' of X with its form negated and X''. Let the families `k`, `k'`
compute the theta lifts of algebraic forms from `X` to `X'` and from `X'` to `X''` (`IsThetaLift`)
for the characters `rankTwist (a o)` and `rankTwist (b o)`, the twists of the automorphic characters
`a o`, `b o` of U(1) by a power of a fixed character that depends on the rank. Let `L o` be the
composite lift, which sends `Φ ⊗ Φ'` to `k' o Φ' ∘ k o Φ`. For every vector `u` of the Fock space of
`Hom(X', X⁻ ⊕ X'')` and every linear form `t` there is a linear form `t''` with the following
property for all `o`, finite data `y`, forms `φ` and points `g` of U(X''). Carry `y` to
`Hom(X', X⁻ ⊕ X'')` by `arrowTensor`, tensor it with `u` (`integrated`), and move it by `(x, r, g)`
under the Weil action `tripleWeil (a o) (b o)` of U(X) × U(X') × U(X''). Integrate its theta value
over `r`, and then over `x` against the coefficient of `φ` at `t`, both modulo rational points. The
result is the coefficient of `L o y φ` at `t''`, taken at `g`. -/
lemma integral_theta_tripleWeil_eq_lift_comp {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e e' e'' : NumberField.InfinitePlace E → ℤ} {O : Type*}
    {k : O → ↥((stdSpace E X).hom (stdSpace E X')).finitePart →ₗ[ℂ]
      ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X' κ e')}
    {k' : O → ↥((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
      ↥(AlgForm X' κ e') →ₗ[ℂ] ↥(AlgForm X'' κ e'')}
    {a b : O → AutChar E} (hk : IsThetaLift κ e e' (fun o : O ↦ rankTwist (a o)) k)
    (hk' : IsThetaLift κ e' e'' (fun o : O ↦ rankTwist (b o)) k')
    (u : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E
      (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ))))))
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) :
    -- the composite lift: `L o (Φ ⊗ₜ Φ')` is `k' o Φ'` after `k o Φ`
    let L (o : O) : TensorProduct ℂ ↥((stdSpace E X).hom (stdSpace E X')).finitePart
        ↥((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
          ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X'' κ e'') :=
      TensorProduct.lift (LinearMap.flip
        (compl₁₂ (llcomp ℂ (AlgForm X κ e) (AlgForm X' κ e') (AlgForm X'' κ e'')) (k' o) (k o)))
    ∃ t'' : (WeylIndex X'' κ → ℂ) →ₗ[ℂ] ℂ, ∀ (o : O)
      (y : TensorProduct ℂ ↥((stdSpace E X).hom (stdSpace E X')).finitePart
        ↥((stdSpace E X').hom (stdSpace E X'')).finitePart)
      (φ : ↥(AlgForm X κ e)) (g : G E (1 : X'' → ℤˣ)),
      ∫ x : G E (1 : X → ℤˣ), algFormCoeff 1 t φ x *
          ∫ r : G E (1 : X' → ℤˣ),
            θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
              (tripleWeil (V'' := stdSpace E X'') (a o) (b o) (x, r, g)
                (integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) u
                  (arrowTensor y))) ∂(stdSpace E X').quotMeasure
        ∂(stdSpace E X).quotMeasure =
      algFormCoeff 1 t'' (L o y φ) g := by
  intro L
  let Λ := IsLinearMap.mk' (R := ℂ)
    (fun (t'' : (WeylIndex X'' κ → ℂ) →ₗ[ℂ] ℂ) (o : O) y (φ : AlgForm X κ e) ↦
      algFormCoeff 1 t'' (L o y φ))
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let z := arrowProductPhase (stdSpace E X) (stdSpace E X')
  obtain ⟨-, hz⟩ := theta_arrowProduct (stdSpace E X) (stdSpace E X') (stdSpace E X'')
  let F (o : O) (φ : AlgForm X κ e) (g : G E (1 : X'' → ℤˣ))
      (x : G E (1 : X → ℤˣ) × G E (1 : X' → ℤˣ)) :
      𝒮 ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) →L[ℂ] ℂ :=
    algFormCoeff 1 t φ x.1 •
      θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) ∘L
        tripleWeil (V'' := stdSpace E X'') (a o) (b o) (x.1, x.2, g)
  have hF {o : O} {φ : AlgForm X κ e} {g : G E (1 : X'' → ℤˣ)}
      (f : 𝒮 ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))) :
      Integrable (F o φ g · f) ((stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure) := by
    simpa [F] using integrable_algFormCoeff_mul_theta_tripleWeil (a o) (b o) t φ g f
  let J (u : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E
        (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ)))))) (o : O)
      (y : TensorProduct ℂ ↥((stdSpace E X).hom (stdSpace E X')).finitePart
        ↥((stdSpace E X').hom (stdSpace E X'')).finitePart)
      (φ : AlgForm X κ e) (g : G E (1 : X'' → ℤˣ)) : ℂ :=
    strongIntegral ((stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure) (F o φ g)
      (integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) u (arrowTensor y))
  have hJ (u) (o : O) (y) (φ : AlgForm X κ e) (g : G E (1 : X'' → ℤˣ)) : J u o y φ g =
      ∫ x : G E (1 : X → ℤˣ) × G E (1 : X' → ℤˣ), F o φ g x
        (integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) u
          (arrowTensor y)) ∂(stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure := by
    simp [J, strongIntegral_apply, hF]
  have h_mem : J u ∈ Λ.range := by
    refine isClosed_property denseRange_polyVector
      (Λ.range.closed_of_finiteDimensional.preimage (f := J) (by fun_prop)) (fun R ↦ ?_) u
    -- `R` is a sum of products of a polynomial on `Hom(X, X')` and one on `Hom(X', X'')`.
    let inl : NumberField.InfinitePlace E × X' × X → NumberField.InfinitePlace E × (X ⊕ X'') × X' :=
      fun (v, j, i) ↦ (v, Sum.inl i, j)
    let inr : NumberField.InfinitePlace E × X'' × X' → NumberField.InfinitePlace E × (X ⊕ X'') × X' :=
      fun (v, i, j) ↦ (v, Sum.inr i, j)
    have hR : R ∈ (rename inl).range.toSubmodule * (rename (R := ℂ) inr).range.toSubmodule :=
      mem_rename_range_mul inl inr (by simp [inl, inr]) R
    -- the polynomials that satisfy the claim are closed under addition, so products suffice
    have h_add (u₁ u₂) : J (u₁ + u₂) = J u₁ + J u₂ := by
      ext
      simp [J]
    refine Submodule.mul_induction_on hR ?_ fun P₁ P₂ h₁ h₂ ↦ by
      simpa only [Set.mem_preimage, SetLike.mem_coe, map_add, h_add] using add_mem h₁ h₂
    rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
    obtain ⟨t', ht'⟩ := hk P t
    obtain ⟨t'', ht''⟩ := hk' (z • Q) t'
    use t''
    ext o y φ g
    simp only [Λ, IsLinearMap.mk'_apply]
    induction y with
    | tmul Φ Φ' =>
      -- Unfold the left side by `ht''` and `ht'`: both sides are iterated integrals, and by `hz`
      -- the kernel of `P Q` is `z` times the product of the two theta kernels.
      have h_lift : L o (Φ ⊗ₜ Φ') φ = k' o Φ' (k o Φ φ) := by simp [L]
      rw [h_lift, ← ht'', hJ, integral_prod_symm _ (hF _)]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      simp only [← ht', ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [F, map_smul, smul_eq_mul, mul_assoc, _root_.smul_apply,
        ContinuousLinearMap.comp_apply]
      have h_reorder (θQ θP c : ℂ) : z * (θQ * (θP * c)) = c * (z * (θP * θQ)) := by ring
      rw [h_reorder, ← hz, arrowProduct_twistedPairWeil, arrowProduct_integrated_polyVector]
      rfl
    | add y y' ih ih' =>
      rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, ih, ih']
      simp [J]
  obtain ⟨t'', ht''⟩ := h_mem
  refine ⟨t'', fun o y φ g ↦ ?_⟩
  have h_eval := (congrFun (congrFun (congrFun (congrFun ht'' o) y) φ) g).symm
  rw [hJ, integral_prod _ (hF _)] at h_eval
  simpa [F, Λ, IsLinearMap.mk', integral_const_mul] using h_eval

end ThetaLift.Seesaw
