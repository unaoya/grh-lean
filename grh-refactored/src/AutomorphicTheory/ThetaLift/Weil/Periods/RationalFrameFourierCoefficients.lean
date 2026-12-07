module

public import Foundations.Analysis.Adelic.QuotientMeasure.UnfoldingInStages
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.Weil.DualPairIntegrals.ThetaIntegrals
public import AutomorphicTheory.Weil.MixedModel.AdelicInvolutions
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Fourier coefficients of theta descents via rational frames

A coefficient along the centre keeps the rational frames with the specified Gram matrix. When the
matrix is invertible, Witt's theorem writes the coefficient as an integral modulo a stabiliser.

## Relation to the literature

Source: variant of known. P. Walls, *The theta correspondence, periods of automorphic forms and
special values of standard automorphic L-functions* (2015), Proposition 2.1.1. Here a single
non-degenerate coefficient of a theta lift to a split unitary group is unfolded.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace MatrixAlgebra.U
end MatrixAlgebra.U
namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace ThetaLift.SiegelWeil
end ThetaLift.SiegelWeil

@[expose] public section


open Exchange

/-!
## Fourier coefficients of a theta integral via rational frames

Fourier coefficients of the theta lift of `y` from `U(V)` to `U(W)`, where `W` has the splitting `D`
(`UnitaryGroups.Space.Splitting`) with isotropic frames of rank `p`. The element `j` of `E` is the imaginary
element of `Weil.WeilData`.
-/

namespace ThetaLift
end ThetaLift
namespace UnitaryGroups.Space
open ThetaLift
namespace Splitting

open Matrix MeasureTheory

/-- A monoid that acts on columns acts on matrices, column by column. -/
instance (priority := low) {m p M R : Type*} [Monoid M] [MulAction M (m → R)] :
    MulAction M (Matrix m p R) :=
  (Equiv.piComm _).mulAction M

open MatrixAlgebra.U in
/-- The unitary group acts on frames by matrix multiplication. -/
private lemma _root_.MatrixAlgebra.U.smul_matrix_eq_mul {m p E : Type*} [CommRing E] [StarRing E] [Fintype m]
    [DecidableEq m] {J : Matrix m m E} (γ : U J) (x : Matrix m p E) :
    γ • x = (γ : Matrix m m E) * x :=
  rfl

section Stabilizer

variable {E m p : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
  {t : m → ℤˣ} {V : Space E m t}

/-- The rational stabiliser of a rational frame `x`: the image in `U(V)(𝔸)` of the group of the
rational points `γ` of `U(V)` with `γ x = x`. -/
noncomputable def _root_.UnitaryGroups.Space.ratStabilizer (V : Space E m t) (x : Matrix m p E) :
    Subgroup (G E t) :=
  (MulAction.stabilizer (U V.J) x).map V.ratEmbed

/-- The elements of the rational stabiliser of `x` are the images of the rational points of the
unitary group that fix `x`. -/
private lemma _root_.UnitaryGroups.Space.mem_ratStabilizer {x : Matrix m p E} {k : G E t} :
    k ∈ V.ratStabilizer x ↔ ∃ γ : U V.J, (γ : Matrix m m E) * x = x ∧ V.ratEmbed γ = k :=
  Subgroup.mem_map

instance (x : Matrix m p E) : DiscreteTopology (V.ratStabilizer x) :=
  inferInstanceAs (DiscreteTopology ((MulAction.stabilizer (U V.J) x).map V.ratEmbed))

end Stabilizer

/-- Witt's theorem for frames: if the rational frame `x` has invertible Gram matrix for the form
`V.J`, the rational frames with the same Gram matrix are those whose orbit under the rational
unitary group `U V.J` contains `x`. -/
private lemma _root_.UnitaryGroups.Space.gram_eq_iff_mem_orbit {E m p : Type} [Field E] [CMType E] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] {t : m → ℤˣ} {V : Space E m t} {x : Matrix m p E}
    (h_gram : IsUnit (xᴴ * V.J * x)) (z : Matrix m p E) :
    zᴴ * V.J * z = xᴴ * V.J * x ↔ x ∈ MulAction.orbit (U V.J) z := by
  simp only [MulAction.mem_orbit_iff, U.smul_matrix_eq_mul]
  constructor
  · exact fun hz ↦ V.witt (.of_isUnit_gram (by rwa [hz])) (.of_isUnit_gram h_gram) hz
  · rintro ⟨γ, rfl⟩
    exact (U.gram_invariant γ z z).symm

variable {E n n₀ m p : Type} [Field E] [CMType E] [H : WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {t : m → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀} (D : W.Splitting W₀ p)
  {V : Space E m t} {a b : AutChar E} {f : 𝒮 (W.hom V)} {g : G E s} {y : G E t → ℂ}

/-- By definition `radicalCentre z` is the element `radicalElement` of the unipotent radical with
zero vector and central part `-2 j z`. -/
private lemma radicalCentre_apply (z : Matrix p p (𝔸 E)) :
    D.radicalCentre z = D.radicalElement 0 (-toAdele (H.j * 2 : E) • z) :=
  rfl

/-- The theta kernel of the datum `f` at `(g, h)` is the sum of its terms `D.thetaTerm` over the
rational frames `x`, where `D` is the splitting of `W`. -/
private lemma hasSum_thetaTerm (h : G E t) :
    HasSum (fun x : Matrix m p E ↦ D.thetaTerm V a b f g x h) (pairTheta W V a b f (g, h)) :=
  D.hasSum_theta_homSlice V (pairWeil W V a b (g, h) f)

/-- Multiplying `g` on the left by the central unipotent element `radicalCentre z` multiplies the
term of the frame `x` in the theta kernel by `ψ (tr (-j β z))`, where `β` is the Gram matrix of `x`
and `ψ` the standard additive character of the adeles. -/
private lemma thetaTerm_radicalCentre_mul (z : Matrix p p (𝔸 E)) (x : Matrix m p E) (h : G E t) :
    D.thetaTerm V a b f (D.radicalCentre z * g) x h =
      stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace * D.thetaTerm V a b f g x h := by
  have h_scalar : toAdele (2⁻¹ : E) * -toAdele (H.j * 2 : E) = toAdele (-H.j) := by
    simp [← map_neg, ← map_mul, mul_comm H.j]
  have h_phase :
      toAdele (2⁻¹ : E) * (-toAdele (H.j * 2 : E) • z * (xᴴ * V.J * x).map toAdele).trace =
        ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace := by
    rw [Matrix.map_smul' _ _ _ (map_mul toAdele), Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      trace_smul, trace_mul_comm z, smul_eq_mul, smul_eq_mul, ← mul_assoc, h_scalar]
  have h_split : pairWeil W V a b (D.radicalCentre z * g, h) f =
      pairWeil W V a b (D.radicalCentre z, 1) (pairWeil W V a b (g, h) f) := by
    simp [rep_apply_apply]
  rw [thetaTerm, h_split, radicalCentre_apply, homSlice_radicalElement, gram_at_point_eq_map,
    h_phase]
  -- The Heisenberg translation in `homSlice_radicalElement` is by the zero vector.
  simp [thetaTerm]

/-- For `y` left invariant under the rational points `V.Γ`, the term of the frame `x` in the theta
kernel at `(g, h)`, times `y h`, does not change when `(x, h)` is replaced by `(γ x, γ h)` with `γ`
rational. -/
private lemma thetaTerm_mul_ratEmbed_mul (hΓ : V.Γ.FixesLeft y) (γ : U V.J) (x : Matrix m p E) (h : G E t) :
    D.thetaTerm V a b f g ((γ : Matrix m m E) * x) (V.ratEmbed γ * h) * y (V.ratEmbed γ * h) =
      D.thetaTerm V a b f g x h * y h := by
  rw [thetaTerm_ratEmbed_mul, hΓ (V.ratEmbed γ) ⟨γ, rfl⟩]

/-- For `y` left invariant under the rational points `V.Γ`, the term of the frame `x` in the theta
kernel, times `y`, is left invariant under the rational stabiliser of `x`. -/
lemma fixesLeft_thetaTerm_mul (hΓ : V.Γ.FixesLeft y) (x : Matrix m p E) :
    (V.ratStabilizer x).FixesLeft fun h : G E t ↦ D.thetaTerm V a b f g x h * y h := by
  intro k hk h
  obtain ⟨γ, hγ, rfl⟩ := mem_ratStabilizer.mp hk
  simpa only [hγ] using D.thetaTerm_mul_ratEmbed_mul hΓ γ x h

/-- Let `y` be continuous on `U(V)(𝔸)`, and let the terms of the theta kernel at `g` be absolutely
integrable against `y`. Then the theta lift of `y` at `radicalCentre z * g` is the sum over all
rational frames `x` of `ψ (tr (-j β(x) z))` times the integral over `[U(V)]` of the term of `x` at
`g` against `y`, where `β(x)` is the Gram matrix of `x`. -/
private lemma integral_pairTheta_radicalCentre_mul (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (z : Matrix p p (𝔸 E)) :
    ∫ h : G E t, pairTheta W V a b f (D.radicalCentre z * g, h) * y h ∂V.quotMeasure =
      ∑' x : Matrix m p E, stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace *
        ∫ h : G E t, D.thetaTerm V a b f g x h * y h ∂V.quotMeasure := by
  -- Expand the kernel into its terms, each the term at `g` times a number `χ x` of modulus one,
  -- and exchange sum and integral.
  let χ (x : Matrix m p E) : ℂ := stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace
  have h_expand (h : G E t) : pairTheta W V a b f (D.radicalCentre z * g, h) * y h =
      ∑' x : Matrix m p E, χ x * (D.thetaTerm V a b f g x h * y h) := by
    simp_rw [← (D.hasSum_thetaTerm h).tsum_eq, D.thetaTerm_radicalCentre_mul, ← tsum_mul_right,
      mul_assoc, χ]
  have h_swap : ∑' x : Matrix m p E, ∫ h, χ x * (D.thetaTerm V a b f g x h * y h) ∂V.quotMeasure =
      ∫ h, ∑' x : Matrix m p E, χ x * (D.thetaTerm V a b f g x h * y h) ∂V.quotMeasure :=
    (hasSum_integral_of_lintegral_tsum_lt_top
      (by simpa [← ofReal_norm, χ, Circle.norm_coe] using h_int) -- since `|χ x| = 1`
      fun x ↦ .const_mul (by fun_prop [thetaTerm]) (χ x)).tsum_eq
  simp_rw [h_expand, ← h_swap, integral_const_mul, χ]

/-- Let `D` split `W`, and take the theta kernel of the datum `f` twisted by the characters `a`,
`b`. Let `y` be continuous on `U(V)(𝔸)`, and let the terms of the kernel at `g` be absolutely
integrable against `y` (`HasIntegrableTerms`). Then the Fourier coefficient along the centre of the
unipotent radical, at `j β` and `g`, of the theta lift of `y` is the sum, over the rational frames
`x` with Gram matrix `β`, of the integrals over `[U(V)]` of the term of `x` times `y`. Here `j` is
the imaginary element of `E` given by `WeilData`. -/
lemma centreCoeff_integral_eq_tsum (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (β : Matrix p p E) :
    D.centreCoeff (H.j • β)
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∑' x : {x : Matrix m p E | xᴴ * V.J * x = β},
        ∫ h : G E t, D.thetaTerm V a b f g (x : Matrix m p E) h * y h ∂V.quotMeasure := by
  have h_summable :
      Summable fun x : Matrix m p E ↦ ∫ h, D.thetaTerm V a b f g x h * y h ∂V.quotMeasure :=
    (hasSum_integral_of_lintegral_tsum_lt_top h_int (by fun_prop [thetaTerm])).summable
  -- With the character of `j • β` from `centreCoeff`, the frequency of `x` is zero exactly when
  -- `x` has Gram matrix `β`. So the right side is the mean over `z` of a sum over all `x`.
  have h_freq (x : Matrix m p E) : -H.j • (xᴴ * V.J * x) + H.j • β = 0 ↔
      x ∈ {x : Matrix m p E | xᴴ * V.J * x = β} := by
    simp [neg_add_eq_zero, WeilData.j_ne_zero]
  rw [isDualFamily_ratMatrices.tsum_coeff_eq_quotMean _ h_freq h_summable, centreCoeff]
  congr with z
  -- The means over `z` have the same integrand: the characters of `j β` and of `x` multiply.
  simp_rw [D.integral_pairTheta_radicalCentre_mul h_int hy, ← tsum_mul_left,
    isDualFamily_ratMatrices.add_left, mul_assoc, mul_left_comm]

/-- Unfolding. Let `y` be continuous on `U(V)(𝔸)` and left invariant under the rational points, and
let the terms of the theta kernel at `g` be absolutely integrable against `y`. Let `x` be a rational
frame with invertible Gram matrix `β`. Then the term of `x` times `y` is integrable modulo the
rational stabiliser of `x`, and its integral is the Fourier coefficient along the centre of the
unipotent radical, at `j β` and `g`, of the theta lift of `y`. -/
lemma centreCoeff_eq_integral_ratStabilizer (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (hΓ : V.Γ.FixesLeft y) {x : Matrix m p E}
    (h_gram : IsUnit (xᴴ * V.J * x)) :
    Integrable (fun h : G E t ↦ D.thetaTerm V a b f g x h * y h) (V.ratStabilizer x).quotMeasure ∧
    D.centreCoeff (H.j • (xᴴ * V.J * x))
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∫ h : G E t, D.thetaTerm V a b f g x h * y h ∂(V.ratStabilizer x).quotMeasure := by
  -- By Witt's theorem the frames with the Gram matrix of `x` form one orbit of `U V.J`, and the
  -- sum of `centreCoeff_integral_eq_tsum` over it unfolds.
  rw [D.centreCoeff_integral_eq_tsum h_int hy]
  obtain ⟨h_integrable, -, h_sum⟩ := integral_tsum_orbit_of_lt_top_or_integrable (Γ := V.Γ)
    (μ := volume)
    (S := V.ratStabilizer x) (D := {z : Matrix m p E | zᴴ * V.J * z = xᴴ * V.J * x})
    V.ratEmbed_injective rfl (fun z ↦ by fun_prop [thetaTerm]) (D.thetaTerm_mul_ratEmbed_mul hΓ)
    rfl (gram_eq_iff_mem_orbit h_gram) (.inl h_int)
  exact ⟨h_integrable, h_sum⟩

/-- Unfolding, for a subgroup `S` of `U(V)(𝔸)` that consists of the rational points fixing the
rational frame `x₀`. Let `x₀` have invertible Gram matrix `β`, let `y` be continuous and left
invariant under the rational points, and let the terms of the theta kernel at `g` be absolutely
integrable against `y`. Then the term of `x₀` times `y` is left invariant under `S` and integrable
modulo `S`, and its integral is the Fourier coefficient at `j β` and `g` of the theta lift of
`y`. -/
lemma centreCoeff_eq_integral_stabilizer (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (hΓ : V.Γ.FixesLeft y) {x₀ : Matrix m p E}
    (h_gram : IsUnit (x₀ᴴ * V.J * x₀)) {S : Subgroup (G E t)}
    (hS : ∀ k : G E t, k ∈ S ↔ ∃ γ : U V.J, (γ : Matrix m m E) * x₀ = x₀ ∧ V.ratEmbed γ = k) :
    (S.FixesLeft fun h : G E t ↦ D.thetaTerm V a b f g x₀ h * y h) ∧
    Integrable (fun h : G E t ↦ D.thetaTerm V a b f g x₀ h * y h) S.quotMeasure ∧
    D.centreCoeff (H.j • (x₀ᴴ * V.J * x₀))
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∫ h : G E t, D.thetaTerm V a b f g x₀ h * y h ∂S.quotMeasure := by
  obtain rfl : S = V.ratStabilizer x₀ := S.ext fun k ↦ (hS k).trans mem_ratStabilizer.symm
  exact ⟨D.fixesLeft_thetaTerm_mul hΓ x₀,
    D.centreCoeff_eq_integral_ratStabilizer h_int hy hΓ h_gram⟩

end Splitting
end UnitaryGroups.Space
namespace ThetaLift
end ThetaLift
