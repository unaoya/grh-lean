module

public import AutomorphicTheory.ThetaLift.DescentPair.FiniteDatum
public import AutomorphicTheory.ThetaLift.DescentPair.Harmonics

/-!
# Normalized descent as the conjugate of a theta lift

The class sum of the conjugate kernel agrees with the conjugate of the transposed lift,
scaled by the Weyl module dimension and the level index.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

open Exchange

noncomputable section

namespace ThetaLift.DescentPair

open Matrix NumberField ComplexConjugate Finset Fintype Fock Space «GL» MvPolynomial Exchange
open Subgroup WeilData Rows Sum

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

variable (O : DescentPair E r n) [WeilData E]

/-- The datum v_{P_ξ} ⊗ Ψ_bl ⊗ vac in 𝒮(Hom(W, V)): the Fock vector of the polynomial
P_ξ = `ThetaLift.DescentPair.fockPoly` ξ tensored with the finite datum `ThetaLift.DescentPair.blockDatum`. -/
@[simp]
abbrev fockDatum (ξ : WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) :
    𝒮 (O.W.hom (stdSpace E n)) :=
  integrated (O.W.hom (stdSpace E n)) (O.fockPoly ξ) O.blockDatum.val

/-- The linear form ξ ↦ conj θ(ω_{ν_W,ν_V}(g, h)(v_{P_ξ̄} ⊗ Ψ_bl ⊗ vac)) for g in U(W)(𝔸) and finite
h in U(V). Here ν_W = `O.charW`, ν_V = `O.charV`, and v_{P_ξ} is the Fock vector of the polynomial
P_ξ. -/
def conjKernel (g : G E O.signs) (h : Gf E n) :
    (WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) →ₗ[ℂ] ℂ :=
  IsLinearMap.mk' (R := ℂ)
    (fun ξ ↦ conj (pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ξ)) (g, 1, h)))
    ⟨fun ξ η ↦ by simp [pairTheta], fun c ξ ↦ by simp [pairTheta]⟩

/-- The normalized descent, a linear map from forms Ξ on V to functions on U(W)(𝔸): θΞ(g) is the
class sum over h, for `ThetaLift.DescentPair.levelGroup`, of `ThetaLift.DescentPair.conjKernel` at g and h
applied to Ξ(h). -/
def normalizedDescent : O.FormV →ₗ[ℂ] G E O.signs → ℂ where
  toFun Ξ g := stdClassSum O.levelGroup fun h ↦ O.conjKernel g h (Ξ h)
  -- The double cosets are finite; `↓` turns each `∑ᶠ` into a sum before its summand is rewritten.
  map_add' Ξ Ξ' := funext fun g ↦ by
    simp [apply_eq_evalForm, classSum, ↓ finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c Ξ := funext fun g ↦ by
    simp [apply_eq_evalForm, classSum, ↓ finsum_eq_sum_of_fintype, Finset.mul_sum]

/-! ### The descent as the conjugate of a lift -/

/-- For a descent pair (W, V), x real in U(V) and k in the level of V, the Weil operator of (1, (x,
k)) of the theta kernel sends `O.fockDatum` at conj ξ to `O.levelChar k` times `O.fockDatum` at
conj(ρ(x)ξ), where ρ = `DiscreteSeries.conjWeylRep`. -/
lemma omega_fockDatum_star (x : GInf E 1) (k : O.levelGroup) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.pairThetaKernel.ω (1, x, k.val) (O.fockDatum (star ξ)) =
      O.levelChar k • O.fockDatum (star (conjWeylRep O.columnCount O.detExp x ξ)) := by
  -- `x` acts on the Fock vector by `realPairWeil_fockPoly`, and `k` multiplies `O.blockDatum` by
  -- the character of the level (`omega_blockDatum_eq_smul` with trivial component in `U(W)`).
  let j := levelOf.reduction O.placeAt (descentResidueLevel O.toLevelPlaces O.incl) k
  have h_reduce : stdLevel.reduceFamily O.placeAt ⟨k, levelOf_le_stdLevel k.prop⟩ =
      firstBlockHom O.toLevelPlaces O.incl (stdLevel.reduceFamily O.chosenPlace 1) * j.val := by
    rw [map_one, map_one, one_mul]
    rfl
  have h_fin : pairWeil O.W (stdSpace E n) O.charW O.charV ((1, 1), 1, k.val) O.blockDatum.val =
      O.levelChar k • O.blockDatum.val := by
    simpa [j] using O.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.prop⟩ j h_reduce
  refine (pairWeil_integrated_all 1 1 x k.val _ O.blockDatum.val).trans ?_
  rw [realPairWeil_fockPoly, h_fin, map_smul]

open ComplexConjugate in
/-- For rational γ in U(I_n) and k in the level, the kernel `ThetaLift.DescentPair.conjKernel` with vector
c(k)ρ(γ)v at (g, γxk) equals that with vector v at (g, x). Here ρ = `UnitaryGroups.Space.weightRep` and
c = `ThetaLift.DescentPair.levelChar`. -/
lemma conjKernel_equivariant (γ : U (stdSpace E n).J) (k : O.levelGroup)
    (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) (x : Gf E n) :
    O.conjKernel g (stdEmbFin γ * x * k.val)
        (O.levelChar k • (stdSpace E n).weightRep O.columnCount O.detExp γ v) =
      O.conjKernel g x v := by
  -- Move the real part of `γ` and `k⁻¹` onto the datum by `omega_fockDatum_star`; the character has
  -- modulus 1, so its value at `k⁻¹` is the conjugate of its value at `k`.
  have h_inv : O.levelChar k⁻¹ = conj (O.levelChar k) := by
    rw [map_inv, Complex.inv_eq_conj (LevelPlaces.isOfFinOrder_level_char k).norm_eq_one]
  have h_move : O.fockDatum (star (O.levelChar k • (stdSpace E n).weightRep O.columnCount O.detExp γ
    v)) =
      O.pairThetaKernel.ω (1, ((stdSpace E n).ratEmbed γ).1, (k⁻¹).val) (O.fockDatum (star v)) := by
    rw [O.omega_fockDatum_star]
    simp [h_inv, weightRep_apply]
  have h_point : ((g, 1, stdEmbFin γ * x * k.val) *
      (1, ((stdSpace E n).ratEmbed γ).1, (k⁻¹).val) : G E O.signs × G E (1 : n → ℤˣ)) =
      (g, (stdSpace E n).ratEmbed γ * (1, x)) := by
    simp [Prod.mul_def]
    rfl
  simp only [conjKernel, IsLinearMap.mk'_apply, h_move, ← pairTheta_mul, h_point]
  -- The theta kernel is left invariant under rational points.
  exact congrArg conj (O.pairThetaKernel.swap.theta_rat_mul _ ⟨γ, rfl⟩ (1, x))

/-- The normalized descent θΞ = `O.normalizedDescent Ξ`, for a form `Ξ : O.FormV` on V, equals
d · [`stdLevel` : `O.levelGroup`] times the descent of Ξ♮ from V to W by the datum
`O.fockDatum v⁺` = v_{P_{v⁺}} ⊗ `O.blockDatum`. Here d, the dimension of the Weyl module of
`O.columnCount`, is the number of elements of `WeylIndex n O.columnCount`. v⁺ is the highest vector
for `O.paramV`. Ξ♮ = `ofAlgForm O.paramV 1 Ξ` is the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) Ξ(g_f)⟩ on U(V)(𝔸),
the signs 1 saying that V is definite. -/
lemma normalizedDescent_eq_smul_star_lift_swap (Ξ : O.FormV) :
    O.normalizedDescent Ξ = (Fintype.card (WeylIndex n O.columnCount) * stdLevelIndex O.levelGroup :
      ℂ) •
      star (lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV))
        (star (ofAlgForm O.paramV 1 Ξ.val))) := by
  ext y
  let v : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  let Φ : G E (1 : n → ℤˣ) → ℂ :=
    star fun x ↦ pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star v)) (y, x)
  -- The conjugate lift at `y` is the integral of the conjugate kernel `Φ` against the form.
  have h_lift :
      star (lift O.pairThetaKernel.swap (O.fockDatum v) (star (ofAlgForm O.paramV 1 Ξ.val))) y =
        ∫ x, Φ x * ofAlgForm O.paramV 1 Ξ.val x ∂(stdSpace E n).quotMeasure := by
    simp [lift, ← integral_conj, Φ, v, star_highestVector, pairTheta]
  have h_aut : (stdSpace E n).IsAutomorphic Φ := by
    let K := pairWeilSourceLevel O.charW O.charV O.blockDatum.val O.blockDatum.prop
    let K' := pairWeilTargetLevel O.charW O.charV O.blockDatum.val O.blockDatum.prop
    refine (O.pairThetaKernel.swap.isAutomorphic K' (fun k hk ↦ ?_) y).conj
    change pairWeil O.W (stdSpace E n) O.charW O.charV ((1, 1), 1, k) (O.fockDatum (star v)) = _
    rw [pairWeil_integrated_fin, pairWeilLevels_spec O.charW O.charV O.blockDatum.val
      O.blockDatum.prop (one_mem K) hk]
  -- `Φ (x, g)` is `O.conjKernel y g` of the translate of the highest vector by the real point `x`.
  have h_real (x : GInf E (1 : n → ℤˣ)) (g : Gf E n) :
      Φ (x, g) = O.conjKernel y g (conjWeylRep O.columnCount O.detExp x v) := by
    have h_move : pairWeil O.W (stdSpace E n) O.charW O.charV (1, x, 1) (O.fockDatum (star v)) =
        O.fockDatum (star (conjWeylRep O.columnCount O.detExp x v)) := by
      simpa using O.omega_fockDatum_star x 1 v
    simp [conjKernel, Φ, ← h_move, ← pairTheta_mul]
  -- The function `g ↦ O.conjKernel y g (Ξ g)` is invariant under the level, so its integral over
  -- the finite points is the class sum that defines `O.normalizedDescent`.
  have h_inv : O.levelGroup ≤ rightStabilizer fun g : Gf E n ↦ O.conjKernel y g (Ξ.val.val g) := by
    intro k hk g
    have h_law := O.conjKernel_equivariant 1 ⟨k, hk⟩ (Ξ.val.val g) y g
    rw [← levelSpace_smoothFormRep_apply Ξ.prop] at h_law
    simpa using h_law
  rw [Pi.smul_apply, h_lift,
    integral_mul_eq_classIntegral O.isHCParam_paramV O.levelGroup h_aut (O.conjKernel y) h_real,
    classIntegral_eq_classSum h_inv]
  simp [field, normalizedDescent, -Fintype.card_pi]

end ThetaLift.DescentPair

end
