module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.RationalCoordinates
public import AutomorphicTheory.Weil.Construction.FiniteCocycle
public import AutomorphicTheory.Weil.Fock.Basic
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import AutomorphicTheory.Weil.Construction.AdelicWeilAction
public import AutomorphicTheory.Weil.Construction.ThetaFunctional

/-!
# The theta functional and theta functions of a hermitian space

The theta functional of a standard space is transported to a hermitian space. Applying it to the
Heisenberg translates gives theta functions and their evaluation laws.

## Relation to the literature

Source: undetermined.

See `AutomorphicTheory.Weil.MixedModel.ZeroTerm` for the
references for the adelic model.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

/-!
## The theta functional of a space

* `Weil.lineTheta`, `Weil.exists_isThetaFunctional_signedSpace`: a theta functional of the standard
  space whose values on translates of the vacuum are products of rank one values; this fixes its
  phase.
-/

namespace Weil

open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-! ### The theta functional of the standard space -/

/-- For a sign c and an adele a, the number θ(ϱ(a)vac), θ a chosen theta functional of the
standard line of sign c. -/
def lineTheta (c : ℤˣ) (a : 𝔸 E) : ℂ :=
  (signedSpace E fun _ ↦ c).exists_isThetaFunctional.choose
    (heisenbergOp (fun () ↦ a) IsVacuum.vacElem)

/-- The standard space `signedSpace E s` has a theta functional θ with θ(ϱ(x)vac) = ∏_i
θ_i(ϱ(x_i)vac) for all x in 𝔸^n. Here θ is a bounded functional on the Heisenberg model
`Model (adelicHeisenberg E s)`, invariant under the rational Heisenberg operators and with mean of
|θ(ϱ(x)vac)|² equal to 1. Also, ϱ(x) = `heisenbergOp x`, vac is the vacuum vector, and
θ_i(ϱ(x_i)vac) = `lineTheta (s i) (x i)` for a chosen theta functional θ_i of the line of sign
s_i. -/
lemma exists_isThetaFunctional_signedSpace :
    ∃ θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
      (signedSpace E s).IsThetaFunctional θ ∧
      ∀ x : n → 𝔸 E, θ (heisenbergOp x IsVacuum.vacElem) = ∏ i : n, lineTheta (s i) (x i) := by
  -- Take any theta functional θ. The identity θ(f) conj θ(f') = ∑_γ ⟨f', ϱ(γ) f⟩
  -- (`hasSum_modelInner`) factors over the coordinates, so θ(ϱ(x) vac) is proportional to the
  -- product; rescale θ by a factor of modulus 1.
  obtain ⟨θ, h_inv, h_mean⟩ := (signedSpace E s).exists_isThetaFunctional
  let a (x : n → 𝔸 E) : ℂ := θ (heisenbergOp x IsVacuum.vacElem)
  -- On the line of sign `s i`: `v i x = ϱ(x) vacElem`, and `t i x y γ = 1 * ⟨v i y, ϱ(γ) (v i x)⟩`
  -- is the term of the series, the factor `1` being the mean that normalises a theta functional.
  let v (i : n) (x : 𝔸 E) : Model (adelicHeisenberg E fun _ : Unit ↦ s i) :=
    heisenbergOp (fun () ↦ x) IsVacuum.vacElem
  let t (i : n) (x y : 𝔸 E) (γ : E) : ℂ :=
    1 *
      modelInner (v i y) (heisenbergOp ((signedSpace E fun _ : Unit ↦ s i).vecAtPoint fun _ ↦ γ)
        (v i x))
  have h_line (i : n) (x y : 𝔸 E) :
      HasSum (t i x y) (lineTheta (s i) x * star (lineTheta (s i) y)) := by
    obtain ⟨h_inv₁, h_mean₁⟩ :=
      (signedSpace E fun _ : Unit ↦ s i).exists_isThetaFunctional.choose_spec
    exact (piUnique _).symm.hasSum_iff.mpr
      (h_inv₁.hasSum_modelInner h_inv₁ h_mean₁ (v i y) (v i x))
  -- The term of the series of θ at `γ : n → E` is the product of the terms at the `γ i`.
  have h_term (x y : n → 𝔸 E) (γ : n → E) :
      ∏ i, t i (x i) (y i) (γ i) =
        1 * modelInner (H := adelicHeisenberg E s) (heisenbergOp y IsVacuum.vacElem)
          (heisenbergOp ((signedSpace E s).vecAtPoint γ) (heisenbergOp x IsVacuum.vacElem)) := by
    simp [t, v, adelicHeisenberg_beta_eq_prod (s := s), vacuumFn_eq_prod (n := n), signedSpace,
      ← map_inv, vecAtPoint, Rep.mul, prod_mul_distrib, mulVec_diagonal, Pi.smul_def, Pi.add_def,
      Pi.sub_def, Function.comp_def, smul_eq_mul]
  have h_all (x y : n → 𝔸 E) :
      HasSum (fun γ : n → E ↦ ∏ i, t i (x i) (y i) (γ i)) (a x * star (a y)) :=
    (h_inv.hasSum_modelInner h_inv h_mean (heisenbergOp y IsVacuum.vacElem)
      (heisenbergOp x IsVacuum.vacElem)).congr_fun (h_term x y)
  let P (x : n → 𝔸 E) : ℂ := ∏ i, lineTheta (s i) (x i)
  -- Compare the two sums along the boxes Fⁿ, F a finite subset of E.
  have h_prod_eq (x y : n → 𝔸 E) : P x * star (P y) = a x * star (a y) := by
    have h_box : Tendsto (fun F : Finset E ↦ Fintype.piFinset fun _ : n ↦ F) atTop atTop :=
      tendsto_atTop_finset_of_monotone
        (fun F G h_le ↦ Fintype.piFinset_subset _ _ fun _ ↦ h_le) fun γ ↦ ⟨univ.image γ, by simp⟩
    -- Along the boxes, the partial sums of the series of `θ` are products of those of the lines.
    have h_lim_lines : Tendsto (fun F : Finset E ↦ ∏ i, ∑ γ ∈ F, t i (x i) (y i) γ) atTop
        (nhds (∏ i, lineTheta (s i) (x i) * star (lineTheta (s i) (y i)))) :=
      tendsto_finsetProd _ fun i _ ↦ h_line i (x i) (y i)
    have h_lim_boxes : Tendsto (fun F : Finset E ↦ ∏ i, ∑ γ ∈ F, t i (x i) (y i) γ) atTop
        (nhds (a x * star (a y))) :=
      .congr (fun F ↦ sum_prod_piFinset F _) ((h_all x y).comp h_box)
    simpa [P, prod_mul_distrib] using tendsto_nhds_unique h_lim_lines h_lim_boxes
  -- As |a|² has mean 1, a does not vanish identically.
  obtain ⟨y, hy⟩ : ∃ y : n → 𝔸 E, a y ≠ 0 := by
    by_contra! h_zero
    simp_all [a]
  -- By `h_prod_eq`, c = P(y) / a(y) has modulus one (take x = y) and c · a(x) = P(x).
  let c : ℂ := P y / a y
  have hc_norm : c * star c = 1 := by
    rw [star_div₀, div_mul_div_comm, h_prod_eq, div_self (mul_ne_zero hy (star_ne_zero.mpr hy))]
  have hc_mul (x : n → 𝔸 E) : c * a x = P x := by
    -- From `h_prod_eq x y` and `h_prod_eq y y`, dividing by `star (a y) ≠ 0`.
    grind [h_prod_eq x y, h_prod_eq y y, star_ne_zero.mpr hy]
  refine ⟨c • θ, ⟨fun γ hγ f ↦ by simp [h_inv γ hγ f], ?_⟩, hc_mul⟩
  -- |c · a|² = |a|², which has mean 1.
  have h_norm (x : n → 𝔸 E) : c * a x * star (c * a x) = a x * star (a x) := by
    rw [star_mul', mul_mul_mul_comm, hc_norm, one_mul]
  exact (congrArg _ (funext h_norm)).trans h_mean

variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

end Weil
namespace UnitaryGroups.Space
open Weil
open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical
variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

/-- Transport of theta functionals. Let `θ` be a theta functional of `V`, and `T` a `σ`-semilinear
map that intertwines the Heisenberg operators along an isomorphism `φ` of adelic vectors. If `φ`
sends the rational vectors of `V₁` to those of `V` and `T vacElem` has inner square one, then
`σ ∘ θ ∘ T` is a theta functional of `V₁`. -/
lemma IsThetaFunctional.comp {V₁ : Space E n' s'} {θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ}
    {σ : ℂ →+* ℂ} [RingHomIsometric σ] [RingHomInvPair σ σ] (h : V.IsThetaFunctional θ)
    (T : Model (adelicHeisenberg E s') →SL[σ] Model (adelicHeisenberg E s))
    (φ : (n' → 𝔸 E) ≃ₜ+ (n → 𝔸 E)) (hφ : ∀ x ∈ V₁.ratVectors, φ x ∈ V.ratVectors)
    (hρ : ∀ (x : n' → 𝔸 E) (v : Model (adelicHeisenberg E s')),
      T (heisenbergOp x v) = heisenbergOp (φ x) (T v))
    (h_norm : modelInner (T IsVacuum.vacElem) (T IsVacuum.vacElem) = 1) :
    V₁.IsThetaFunctional (σ.toSemilinearMap.mkContinuous 1 (by simp) ∘SL θ ∘SL T) := by
  obtain ⟨h_inv, h_mean⟩ := h
  -- `T` carries `heisenbergOp γ` to `heisenbergOp (φ γ)`, and `θ` is invariant under the latter.
  refine ⟨fun γ hγ v ↦ by simp [hρ, h_inv (φ γ) (hφ γ hγ) (T v)], ?_⟩
  -- σ keeps absolute values, and the surjection induced by φ on the quotients keeps means.
  let F (x : n → 𝔸 E) : ℂ :=
    θ (heisenbergOp x (T IsVacuum.vacElem)) * star (θ (heisenbergOp x (T IsVacuum.vacElem)))
  calc
    _ = quotMean V₁.ratVectors fun x ↦ F (φ x) := by simp [F, hρ, mul_conj']
    _ = quotMean V.ratVectors F :=
      quotMean_comp _ (.mk' φ (map_add φ))
        (h_inv.isContPeriodic h_inv (T IsVacuum.vacElem) (T IsVacuum.vacElem)) hφ φ.surjective
        φ.continuous
    -- By `quotMean_eq_mul_modelInner`, the mean of `F` is the inner product of `T vacElem` with
    -- itself.
    _ = 1 := (h_inv.quotMean_eq_mul_modelInner h_inv h_mean _ _).trans (by rw [h_norm, one_mul])

/-! ### The choice of the theta functional of `V` -/

/-- The functional θ₀ = θ_s ∘ ω(g) on 𝒮(V), where θ_s is the theta functional of the standard space
of signs s chosen in `Weil.exists_isThetaFunctional_signedSpace`, and g is a chosen element carrying
the rational vectors of V to those of the standard space. Such a g exists by Landherr's theorem
(`UnitaryGroups.Space.exists_mapsTo_ratVectors`), so the second branch of the definition does not occur. -/
def rawTheta : 𝒮 V →L[ℂ] ℂ :=
  if h : ∃ g : G E s, ∀ γ ∈ V.ratVectors, G.adeleMatrix g *ᵥ γ ∈ (signedSpace E s).ratVectors then
    exists_isThetaFunctional_signedSpace.choose ∘L V.ω h.choose
  else
    V.exists_isThetaFunctional.choose

/-- The theta functional of `V`. It equals `UnitaryGroups.Space.rawTheta` (`UnitaryGroups.Space.theta_eq_rawTheta`),
since `ϱ 0` is the identity. The factor `ϱ 0` makes `V.θ f = f 0` hold by definition, where
`f x = V.rawTheta (ϱ x f)` is the theta function of `f`. -/
def θ : 𝒮 V →L[ℂ] ℂ := V.rawTheta ∘L V.ϱ 0

lemma theta_eq_rawTheta : V.θ = V.rawTheta := by
  ext
  simp [θ]

/-- The functional `V.rawTheta` is a theta functional of `V`: it is invariant under the rational
points, and |θ(ϱ(x)vac)|² has mean 1 over adelic vectors x modulo these. -/
lemma isThetaFunctional_rawTheta : V.IsThetaFunctional V.rawTheta := by
  -- In the second branch of the definition, `rawTheta` is a theta functional by choice.
  refine dite_mem (s := {θ | V.IsThetaFunctional θ}).2
    ⟨fun h_move ↦ ?_, fun _ ↦ V.exists_isThetaFunctional.choose_spec⟩
  have h_constSMul : ContinuousConstSMul (G E s) (n → 𝔸 E) := ContinuousSMul.continuousConstSMul
  -- Transport the standard theta functional along the chosen g, which acts by ω(g) on data and
  -- by its matrix on adelic vectors. As ω(g) keeps inner products, the image of the vacuum has
  -- inner square one.
  obtain ⟨h_std, -⟩ := (exists_isThetaFunctional_signedSpace (E := E) (s := s)).choose_spec
  let φ : (n → 𝔸 E) ≃ₜ+ (n → 𝔸 E) := .mk' (.smul h_move.choose) (by simp)
  have h_norm : modelInner (weilRep adelicAction h_move.choose IsVacuum.vacElem)
      (weilRep adelicAction h_move.choose IsVacuum.vacElem) = 1 := by simp [vacuumFn]
  exact h_std.comp (φ := φ) _ _ h_move.choose_spec (weilRep_heisenbergOp adelicAction _) h_norm

/-- A vector `f` is read as its theta function: `f x` is θ(ϱ(x) f). -/
instance : FunLike (𝒮 V) (n → 𝔸 E) ℂ where
  coe f x := V.rawTheta (V.ϱ x f)
  coe_injective := V.isThetaFunctional_rawTheta.injective_apply_heisenbergOp

end UnitaryGroups.Space
namespace Weil
open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical
variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

end Weil

/-!
## Laws of theta functions

Convention: applying `f : 𝒮 V` to an adelic vector gives the theta function `f x = θ (ϱ x f)`, while
`f.1 x` is the value of the underlying integrable function.
-/

namespace Weil
end Weil
namespace UnitaryGroups.Space
open Weil

open Matrix ComplexConjugate Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (c : ℂ) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- The value of `f : 𝒮 V` at an adelic vector `x` is its theta function at `x`: the theta
functional `V.rawTheta` (see `UnitaryGroups.Space.rawTheta`) applied to the Heisenberg translate `V.ϱ x f`. -/
private lemma apply_eq_rawTheta : f x = V.rawTheta (V.ϱ x f) := rfl

/-- The theta function of a translate: `(ϱ y f) x = β x y * f (x + y)`. -/
lemma rho_apply : V.ϱ y f x = (adelicHeisenberg E s).β x y * f (x + y) := by
  -- The value `f x` is `V.rawTheta (V.ϱ x f)`; apply `V.rawTheta` to the Heisenberg relation.
  have h_mul : V.ϱ x (V.ϱ y f) = (adelicHeisenberg E s).β x y • V.ϱ (x + y) f :=
    V.heisenbergRep.mul x y f
  simp only [apply_eq_rawTheta, h_mul, map_smul, smul_eq_mul]

lemma theta_apply : V.θ f = f 0 := rfl

lemma add_apply : (f + f') x = f x + f' x := map_add (V.rawTheta ∘L V.ϱ x) f f'

lemma smul_apply : (c • f) x = c * f x := map_smul (V.rawTheta ∘L V.ϱ x) c f

lemma zero_apply : (0 : 𝒮 V) x = 0 := map_zero (V.rawTheta ∘L V.ϱ x)

@[ext (iff := false)]
lemma data_ext {f f' : 𝒮 V} : (∀ x : n → 𝔸 E, f x = f' x) → f = f' := DFunLike.ext f f'

instance : ContinuousEval (𝒮 V) (n → 𝔸 E) ℂ := ⟨V.rawTheta.cont.comp (by fun_prop)⟩

/-- Quasi-periodicity under rational vectors: for γ in E^n with adelic vector γ′ = `V.vecAtPoint γ`
(that is, x⁻¹γ for the point x of `V`) and any adelic x, we have β(γ′, x) f(γ′ + x) = f(x), where
f(x) = θ(ϱ(x)f). Here β(x, y) = ψ(½ȷ h(y, x)) is the bicharacter of the Heisenberg datum
`adelicHeisenberg E s`, and h is the hermitian form with matrix `stdForm E s`. -/
lemma apply_vecAtPoint_add (γ : n → E) (x : n → 𝔸 E) :
    (adelicHeisenberg E s).β (V.vecAtPoint γ) x * f (V.vecAtPoint γ + x) = f x := by
  -- The left side is `V.rawTheta (V.ϱ (V.vecAtPoint γ) (V.ϱ x f))`, and `V.rawTheta` is invariant
  -- under the operators of rational vectors.
  obtain ⟨h_inv, -⟩ := V.isThetaFunctional_rawTheta
  rw [← rho_apply]
  exact h_inv _ ⟨γ, rfl⟩ _

/-- The form ⟨f, f'⟩ on 𝒮(V) equals the mean of conj(f(x)) f'(x) over adelic vectors x modulo
the rational vectors of V, data being read as functions by f(x) = θ(ϱ(x)f). -/
lemma dataInner_eq_quotMean :
    V.dataInner f f' = quotMean V.ratVectors fun x : n → 𝔸 E ↦ f' x * conj (f x) := by
  -- The mean is `c ⟨f, f'⟩`, where `c` is the mean for the vacuum (`quotMean_eq_mul_modelInner`);
  -- here `c = 1`.
  obtain ⟨h_inv, h_mean⟩ := V.isThetaFunctional_rawTheta
  exact ((h_inv.quotMean_eq_mul_modelInner h_inv h_mean f f').trans (one_mul _)).symm

attribute [simp] rho_apply theta_apply Space.add_apply Space.smul_apply Space.zero_apply dataInner_rho dataInner_omega
  dataInner_vacElem_vacElem dataInner_vacElem_rho_vacElem dataInner_vacElem_omega_vacElem

/-- For `f : 𝒮 V` and `y : n → 𝔸 E`, the theta functional `V.θ` takes the Heisenberg translate
`V.ϱ y f` of `f` by `y` to the value `f y`. -/
lemma theta_rho : V.θ (V.ϱ y f) = f y := by simp

/-- A theta function is bounded by the norm of the theta functional times the norm of `f`. -/
lemma norm_apply_le : ‖f x‖ ≤ ‖V.θ‖ * ‖f‖ := by
  simpa [Heisenberg.Rep.norm_map] using V.θ.le_opNorm (V.ϱ x f)

/-- For f, f' in 𝒮(V), the family ⟨f', ϱ(γ)f⟩, γ running over the rational vectors of V, is summable
with sum θ(f) times the complex conjugate of θ(f').

This is Fourier inversion at 0 on the compact group of adelic vectors modulo rational vectors, for
the function x ↦ θ(ϱ(x)f)·conj(θ(ϱ(x)f')), whose Fourier coefficients, suitably indexed, are the
⟨f', ϱ(γ)f⟩. -/
lemma hasSum_dataInner :
    HasSum (fun γ : n → E ↦ V.dataInner f' (V.ϱ (V.vecAtPoint γ) f)) (V.θ f * conj (V.θ f')) := by
  -- This is the summation formula `hasSum_modelInner`, whose constant (the mean for the vacuum) is
  -- `1`.
  obtain ⟨h_inv, h_mean⟩ := V.isThetaFunctional_rawTheta
  rw [theta_eq_rawTheta]
  exact (h_inv.hasSum_modelInner h_inv h_mean f' f).congr_fun fun _ ↦ (one_mul _).symm

end UnitaryGroups.Space
namespace Weil
end Weil

end
