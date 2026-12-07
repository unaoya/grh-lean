module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.HyperbolicPlaneStep
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.InitialDescentVanishing
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Vanishing descents up the hyperbolic tower

The lowest descent vanishes for the harmonic vector and then for every polynomial. The Hecke
condition passes vanishing to the higher spaces. Real translation extends vanishing from the
highest coefficient to every coefficient of the false lift.

## Relation to the literature

Source: undetermined. The induction uses the general hyperbolic-plane vanishing step.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

namespace ThetaLift.Rows
end ThetaLift.Rows

@[expose] public section

open ThetaLift

open Exchange

open Exchange


section MemberOrthogonality

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Matrix MeasureTheory ComplexConjugate Sum Fintype SiegelWeil Exchange Space DescentPair
  WeilData Fock Gf G ThetaKernel AutChar Prod

variable {E r n N ι l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [WeilData E]
  {O : DescentPair E r n}

/-- Let `O` be a descent pair `(W, I_n)` that fits the parameter `l₀` on `W`, and let the descent
`O.normalizedDescent` to `W` kill the form `Ξ` on `I_n`. Then the descent to `W`, twisted by the
character `O.charW`, of the conjugate matrix coefficient (`algFormCoeff`) of `Ξ` at the highest
vector vanishes for every datum `v_P ⊗ O.blockDatum`, where `v_P` is the Fock vector of a polynomial
`P` and `O.blockDatum` is the finite datum of the pair. -/
lemma lift_polyVector_blockDatum_eq_zero {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fits : O.FitsParams l₀) {Ξ : O.FormV} (h_theta : O.normalizedDescent Ξ = 0)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) :
    lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        O.blockDatum.val)
      (star (algFormCoeff 1 (gramForm (highestVector O.columnCount O.paramV)) Ξ.val)) = 0 := by
  let y : G E 1 → ℂ := star (ofAlgForm O.paramV 1 Ξ.val)
  let φ : 𝒮 (O.W.hom (stdSpace E n)) := integrated (O.W.hom (stdSpace E n))
    (polyVector (realSigns E (homSigns O.signs 1)) P) O.blockDatum.val
  -- `O.normalizedDescent Ξ` is a nonzero multiple of the conjugate of the descent `F` by the
  -- harmonic datum.
  let F : G E O.signs → ℂ :=
    lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV)) y
  have h_harmonic : F = 0 := by
    rw [normalizedDescent_eq_smul_star_lift_swap, smul_eq_zero, star_eq_zero] at h_theta
    exact h_theta.resolve_left (by simp [-card_pi])
  -- The descent by `φ` is `F` convolved with a test function `α` on the real points of `U(W)`.
  obtain ⟨α, hα⟩ := h_fits.isEdge.swapped.lift_isForm_and_eq_realConv _ ⟨P, rfl⟩
  obtain ⟨-, h_conv : lift O.pairThetaKernel.swap φ y = realConv α F⟩ :=
    hα O.pairThetaKernel.swap (f := O.blockDatum.val)
      (by simp [pairWeil_integrated O.W (stdSpace E n) O.charW O.charV])
      (isForm_ofAlgForm O.isHCParam_paramV Ξ.val).conj
  have h_poly : lift (pairThetaKer O.W (stdSpace E n) O.charW O.charV).swap φ y = 0 := by
    simp [h_conv, h_harmonic, realConv, funext_iff]
  -- The character `O.charV` only multiplies the descent by a character of `det g`.
  change lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap φ y = 0
  funext g
  simpa [lift_pairThetaKer_swap_apply, pairWeil_apply, mul_left_comm _ _⁻¹, mul_assoc,
    integral_const_mul] using congrFun h_poly g

open scoped Classical in
/-- A vanishing descent for the coefficient at the highest vector implies vanishing for every
coefficient, by real translation and the span of the translates of the highest vector. -/
private lemma descentsVanish_hyperbolicSum_of_highestVector {Ξ : O.FormV}
    (h_top : DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (star (algFormCoeff 1
        (gramForm (highestVector O.columnCount O.paramV)) Ξ.val)))
    (ζ : WeylIndex n O.columnCount → ℂ) :
    DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (star (algFormCoeff 1 (gramForm ζ) Ξ.val)) := by
  let y (ζ : WeylIndex n O.columnCount → ℂ) : G E 1 → ℂ := star (algFormCoeff 1 (gramForm ζ) Ξ.val)
  have hy (ζ : WeylIndex n O.columnCount → ℂ) : (stdSpace E n).IsAutomorphic (y ζ) :=
    isAutomorphic_star_algFormCoeff _ Ξ
  let ζ₀ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  -- For real `x` the translate of `y ζ₀` by `x` is the coefficient at `x ζ₀`, and these vectors
  -- span.
  refine fun φ hφ ↦ funext fun g ↦ ?_
  let coeff : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] (stdSpace E n).RapidAutomorphicForm.toSubmodule :=
    { toFun ζ := ⟨y ζ, (hy ζ).mem_rapidAutomorphicForm fun _ _ ↦ rfl⟩
      map_add' := by simp [y, algFormCoeff, funext_iff]
      map_smul' := by simp [y, algFormCoeff, funext_iff] }
  let Θ : ThetaKernel (𝒮 ((hyperbolicSum N O.W).hom (stdSpace E n))) (stdSpace E n)
    (hyperbolicSum N O.W) :=
    (pairThetaKer (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N) 1).swap
  let descent : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ := .proj g ∘ₗ Θ.liftBilin φ ∘ₗ coeff
  suffices h_descent : descent = 0 from LinearMap.congr_fun h_descent ζ
  refine eq_zero_of_forall_map_translate_highestVector_eq_zero O.isHCParam_paramV.injective
    O.detExp descent fun x ↦ ?_
  have h_translate : y (conjWeylRep O.columnCount O.detExp x ζ₀) = fun h ↦ y ζ₀ (h * (x, 1)) := by
    simp [funext_iff, y, algFormCoeff_apply, ← gramForm_conjWeylRep (e := O.detExp) x ζ₀]
  have h_eval (v : WeylIndex n O.columnCount → ℂ) : descent v = lift Θ φ (y v) g := rfl
  rw [h_eval, h_translate]
  exact congrFun (h_top.comp_mul_right (hy ζ₀) (by simp) φ hφ) g

open scoped Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`,
compatibly with the weights of `O` (`O.FitsParams`), and let the residue characters
`χ_v = O.tamePart v` be nontrivial at the twist places. Let the algebraic form `Ξ` on `U(I_n)` be
killed by
* each product over the chosen places `v` of the sums `∑ χ_v(det s)⁻¹ s` over the invertible
  `s = 1 + u λ_v`, for rows `λ_v` that are not all zero,
* the theta descent `O.normalizedDescent` to `W`,
* the Hecke polynomial at the number `O.liftHeckeRoot w`, for a split place `w` of norm `q` off the
  level.

If `2 card r + 2 card N + 3 < card n`, then the theta descents to `W ⊕ ℍ^N` of the conjugate matrix
coefficient of `Ξ` at any vector `ζ` vanish, for all data of the Weil representation that are the
vacuum at the finite places other than those of the level and their conjugates
(`DescentsVanish`). -/
lemma descentsVanish_hyperbolicSum {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fits : O.FitsParams l₀) (h_ramified : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    {Ξ : O.FormV} (h_hyperplane : O.HyperplaneSumsAnnihilate Ξ)
    (h_theta : O.normalizedDescent Ξ = 0) {w : FinPlace E} {hw : star w ≠ w}
    {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ζ : WeylIndex n O.columnCount → ℂ) :
    DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (star (algFormCoeff 1 (gramForm ζ) Ξ.val)) := by
  let y (ζ : WeylIndex n O.columnCount → ℂ) : G E 1 → ℂ := star (algFormCoeff 1 (gramForm ζ) Ξ.val)
  have hy (ζ : WeylIndex n O.columnCount → ℂ) : (stdSpace E n).IsAutomorphic (y ζ) :=
    isAutomorphic_star_algFormCoeff _ Ξ
  let ζ₀ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  -- First take the highest vector `ζ₀`. The descents to `W` vanish, and
  -- `descentsVanish_add_planes` applies at `w`, to the conjugate of the point `O.liftHeckeRoot w`.
  have h_bottom : DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ (y ζ₀) :=
    descentsVanish_of_hyperplaneSumsAnnihilate _ h_ramified h_hyperplane
      (lift_polyVector_blockDatum_eq_zero h_fits h_theta)
  have h_disj : O.places.IsConjDisjoint := by grind [O.apart.star_ne]
  have h_sph : y ζ₀ ∈ sphericalAt (finRightRep E 1) w := by
    have h_fix (k : ↥(stdLevel E n ⊓ supportedOn n {w})) :
        algFormRep O.columnCount O.detExp k Ξ.val = Ξ.val := by
      simpa using mem_levelSpace.1 (Ξ.mem_sphericalAt hw_off) k
    simp [y, funext_iff, ← algFormCoeff_algFormRep, h_fix]
  have h_norm : ‖conj (O.liftHeckeRoot w)‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹ := by
    simp [liftHeckeRoot, frobValue, -HeckeChar.atUniformizer_apply]
  have hy_hecke : heckePolyOp (finRightRep E 1) hw (conj (O.liftHeckeRoot w)) (y ζ₀) = 0 := by
    -- The conjugate coefficient is a conjugate-linear equivariant map `L` on forms.
    let L : AlgForm (E := E) n O.columnCount O.detExp →ₗ⋆[ℂ] G E 1 → ℂ :=
      (starLinearEquiv ℂ).toLinearMap ∘ₛₗ algFormCoeff 1 (gramForm ζ₀)
    calc _ = L (heckePolyOp (algFormRep O.columnCount O.detExp) hw (O.liftHeckeRoot w) Ξ.val) :=
        (map_heckePolyOp L _ (by simp [L, funext_iff, algFormCoeff_algFormRep])).symm
      _ = L 0 := congrArg L (congrArg Subtype.val h_hecke)
      _ = 0 := map_zero L
  have h_top : DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (y ζ₀) :=
    descentsVanish_add_planes h_disj h_bottom (removePlanes N O.W) (hy ζ₀) hw hw_off
      (HasWeight.charUnramifiedAt rfl rfl) h_sph h_norm hy_hecke h_rank
  exact descentsVanish_hyperbolicSum_of_highestVector h_top ζ

end ThetaLift.Rows

end MemberOrthogonality
