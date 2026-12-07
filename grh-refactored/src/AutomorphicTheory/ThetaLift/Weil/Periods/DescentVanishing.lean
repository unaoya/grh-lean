module

public import Foundations.Analysis.Adelic.QuotientMeasure.UnfoldingInStages
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.Weil.DualPairIntegrals.ThetaIntegrals
public import AutomorphicTheory.Weil.MixedModel.AdelicInvolutions
public import AutomorphicTheory.ThetaLift.Weil.Periods.DescentsVanish
public import AutomorphicTheory.ThetaLift.Weil.Periods.RationalFrameFourierCoefficients
public import AutomorphicTheory.ThetaLift.Weil.Periods.FrameBlockPeriods
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Vanishing of block periods from vanishing theta descents

Fourier coefficients pair the periods with characters of the moving frame. Approximating
continuous functions by these characters gives vanishing of the block periods.

## Relation to the literature

Source: variant of known. P. Walls, *The theta correspondence, periods of automorphic forms and
special values of standard automorphic L-functions* (2015), Proposition 2.1.1.
Here the period is obtained from a non-degenerate coefficient of the descent to a split group.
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

namespace ThetaLift.SiegelWeil
open UnitaryGroups.SiegelWeil Weil.SiegelWeil

open Matrix MeasureTheory Measure WeilData Space Gf Exchange G Splitting Subgroup
  ContinuousMap AddChar

variable {E n n₁ n₂ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (o : n₁ ⊕ n₂ ≃ n)
  (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))

variable [WeilData E]

/-- Let `f` be the Heisenberg translate of the vacuum along the vector of the isotropic subspace of
`A.homSource V` that has coordinates `α₀ ū` in the adapted basis, where `α₀ = scaleIdele E` and the
components of `u` at `T` and its conjugates are removed. The theta value of the mixed model of `f`
at the frame `α₀ x` is `c · ψ_u(x) · vac[α₀ x]`, with `c ≠ 0` independent of `x`. Here `ψ_u` is
`frameChar T · u` and `vac[α₀ ·]` is `frameWeight`. The complement of `A` is the zero space
`stdSpace E Empty`, and `θ` is the theta function of its `hom V`. -/
private lemma exists_theta_homSlice_eq_mul_frameChar (T : Set (FinPlace E)) (u : n × n₁ → 𝔸 E) :
    let V : Space E n 1 := stdSpace E n
    let A : (hyperbolicSpace E n₁).Splitting (stdSpace E Empty) n₁ := hyperbolicSplitting E n₁
    let f : 𝒮 ((hyperbolicSpace E n₁).hom V) := ((hyperbolicSpace E n₁).hom V).ϱ
      (((A.homSource V).kAdelic * (adaptedHomBasis n₁ V).val) *ᵥ
        (scaleIdele E).val • star ((1 - idemAdele T.conjClosure) • u))
      ((hyperbolicSpace E n₁).hom V).vacElem
    ∃ c ≠ (0 : ℂ), ∀ x : Matrix n n₁ (𝔸 E),
      ((stdSpace E Empty).hom V).θ (A.homSlice V ((scaleIdele E).val • x) f) =
        c * (frameChar T x u * frameWeight x) := by
  intro V A f
  have h_base : IsBaseAdapted A := by
    refine ⟨isOrthoIntegral_hyperbolicSpace.2.of_eq_submatrix_mul (id ⊕ᵥ Empty.elim) .one ?_⟩
    simp [lAdelic, kAdelic, A, hyperbolicSplitting, Matrix.mul_apply, ← ext_iff, Matrix.one_apply]
  -- In the mixed model the vacuum is a nonzero constant times the square norm of `vacuumFn`.
  let c := (A.homSource V).sliceVacuumCoefficient 1
  have h_adapted := isAdapted_homSource A V (h := h_base)
  have hc_ne := h_adapted.sliceVacuumCoefficient_ne_zero
  have h_vac (z : n × n₁ → 𝔸 E) :
      (A.homSource V).slice z ((hyperbolicSpace E n₁).hom V).vacElem =
        (c * ‖vacuumFn ((adaptedHomBasis n₁ V).valᴴ *ᵥ z)‖ ^ 2) •
          ((stdSpace E Empty).hom V).vacElem := by
    simpa [c] using h_adapted.sliceVacuumCoefficient_spec z
  refine ⟨c, hc_ne, fun x ↦ ?_⟩
  have h_slice : A.homSlice V ((scaleIdele E).val • x) ((hyperbolicSpace E n₁).hom V).vacElem =
      (c * frameWeight x) • ((stdSpace E Empty).hom V).vacElem := by
    simp [homSlice_eq_adapted_slice, h_vac, frameWeight, ← conjTranspose_mul]
  -- The Heisenberg translation multiplies the mixed model at `α₀ x` by `ψ_u(x)`.
  have h_half (a r : 𝔸 E) : toAdele (j / 2 : E) * ((a + a) * r) = toAdele (j : E) * (a * r) := by
    conv_rhs => rw [← add_halves (j : E), map_add]
    ring
  have h_shift : A.homSlice V ((scaleIdele E).val • x) f = (frameChar T x u : ℂ) •
      A.homSlice V ((scaleIdele E).val • x) ((hyperbolicSpace E n₁).hom V).vacElem := by
    simp [homSlice_eq_adapted_slice, f, V, adelicHeisenberg, star_mulVec, dotProduct_mulVec,
      ← conjTranspose_mul, ← add_mul, h_half, frameChar, invDifferentIdele, mul_assoc]
  have h_one : ((stdSpace E Empty).hom V).θ ((stdSpace E Empty).hom V).vacElem = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta, Finset.univ_eq_empty, funext_iff]
  simp [h_shift, h_slice, h_one, mul_left_comm]

/-- Let `Y` be a continuous function on `[U(n)]` whose descents to the split space
`hyperbolicSpace E n₁` vanish for all data that are vacuum at `T`. Then `ψ_u(x) · vac[α₀ x] · Y(g)`,
with the frame `x = g⁻¹ o₁ h₁` and `o₁ = firstFrame E o`, is integrable over `U(n)(𝔸)` modulo the
rational points of `U(n₂)`, with integral zero. Here `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})`
(`frameChar T`), where `δ` generates the inverse different and the terms at `T` and their conjugates
are dropped. Also `vac[α₀ x] = |e(α₀ x)|²` (`frameWeight`), with `e` the vacuum function and
`α₀ = scaleIdele E`. The character of the split space is that of the zero space, `1`, times
`upsilonU1` for each of the `n₁` hyperbolic planes. -/
private lemma DescentsVanish.integral_frameChar_eq_zero {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (u : n × n₁ → 𝔸 E) :
    let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g)
    let ν : Measure (G E (1 : n → ℤˣ)) :=
      ((stdSpace E n₂).Γ.map (secondBlock o hs)).quotMeasure
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ frameChar T (x g) u * frameWeight (x g) • Y g) ν ∧
      ∫ g : G E (1 : n → ℤˣ), frameChar T (x g) u * frameWeight (x g) • Y g ∂ν = 0 := by
  -- The integral is, up to a nonzero factor, a Fourier coefficient of the descent by a Heisenberg
  -- translate `f` of the vacuum; `f` is vacuum at `T`, so this descent is zero.
  intro x ν
  let V : Space E n 1 := stdSpace E n
  let A : (hyperbolicSpace E n₁).Splitting (stdSpace E Empty) n₁ := hyperbolicSplitting E n₁
  let υ : AutChar E := 1 * upsilonU1 ^ Fintype.card n₁
  let f : 𝒮 ((hyperbolicSpace E n₁).hom V) := ((hyperbolicSpace E n₁).hom V).ϱ
    (((A.homSource V).kAdelic * (adaptedHomBasis n₁ V).val) *ᵥ
      (scaleIdele E).val • star ((1 - idemAdele T.conjClosure) • u))
    ((hyperbolicSpace E n₁).hom V).vacElem
  have hf_vac : projOn ((hyperbolicSpace E n₁).hom V) T f = f := by
    simp +contextual [f, mulVec_smul]
  have h_killed : (fun g : G E (hyperbolicSigns n₁) ↦
      ∫ h, pairTheta (hyperbolicSpace E n₁) V υ 1 f (g, h) * Y h ∂V.quotMeasure) = 0 :=
    hkill f hf_vac
  -- Unfold the coefficient at the rational frame `x₀` and the Levi element `g₀` given by `α₀ h₁`.
  let x₀ : Matrix n n₁ E := inclMatrix E (o ∘ .inl)
  let m : GL n₁ (𝔸 E) := scaleIdele E • h₁.toUnitary
  let g₀ : G E (hyperbolicSigns n₁) := A.levi (m, 1)
  have h_terms : A.HasIntegrableTerms V υ 1 f g₀ Y :=
    hasIntegrableTerms_hyperbolicSplitting_of_isRapid
      (isRapid_of_isCocompact hY_cont hY_inv V.isCocompact_Gamma) υ f g₀
  have h_gram : IsUnit (x₀ᴴ * V.J * x₀) :=
    ⟨1, by simp [x₀, V, inclMatrix, Matrix.mul_apply, ← ext_iff, Matrix.one_apply]⟩
  obtain ⟨h_int, h_coeff⟩ : Integrable (fun g ↦ A.thetaTerm V υ 1 f g₀ x₀ g * Y g) ν ∧
      A.centreCoeff (j (E := E) • (x₀ᴴ * V.J * x₀))
          (fun g ↦ ∫ h, pairTheta (hyperbolicSpace E n₁) V υ 1 f (g, h) * Y h ∂V.quotMeasure) g₀ =
        ∫ g, A.thetaTerm V υ 1 f g₀ x₀ g * Y g ∂ν :=
    (A.centreCoeff_eq_integral_stabilizer h_terms hY_cont hY_inv h_gram
      (mem_map_Gamma_secondBlock o hs)).right
  have h_zero : ∫ g, A.thetaTerm V υ 1 f g₀ x₀ g * Y g ∂ν = 0 := by
    rw [← h_coeff, h_killed]
    simp [centreCoeff]
  -- The term of `x₀` is `c · ψ_u(x) · vac[α₀ x]` with `c = c₁ c₂ ≠ 0`: the Levi element contributes
  -- the factor `c₁` and moves the frame to `α₀ x`.
  obtain ⟨c₂, hc₂_ne, h_theta⟩ : ∃ c₂ ≠ (0 : ℂ), ∀ y : Matrix n n₁ (𝔸 E),
      ((stdSpace E Empty).hom V).θ (A.homSlice V ((scaleIdele E).val • y) f) =
        c₂ * (frameChar T y u * frameWeight y) :=
    exists_theta_homSlice_eq_mul_frameChar T u
  -- `c₁` is the scalar by which the Levi element acts in the mixed model.
  let c₁ : ℂ := ((AutChar.spaceChar (1 : AutChar E) (Fintype.card n)).val m.det : ℂ)⁻¹ *
    (√(ideleAbs m.det) : ℝ) ^ Fintype.card n
  have hc_ne : c₁ * c₂ ≠ 0 := by simp [c₁, hc₂_ne]
  have h_frame (g : G E (1 : n → ℤˣ)) :
      g⁻¹.adeleMatrix * (V.x⁻¹.val * x₀.map toAdele) * m.val = (scaleIdele E).val • x g := by
    simp [x, movedFrame_inv_blockEmb_mul, V, m, x₀, firstFrame, Matrix.mul_assoc, Units.smul_def,
      adeleMatrix]
  have h_trivial (g : G E (1 : n → ℤˣ)) (φ : 𝒮 ((stdSpace E Empty).hom V)) :
      pairWeil (stdSpace E Empty) V 1 1 (1, g) φ = φ := by
    simp [pairWeil_apply, Subsingleton.eq_one (G.onHom (1, g))]
  have h_term (g : G E (1 : n → ℤˣ)) : A.thetaTerm V υ 1 f g₀ x₀ g * Y g =
      c₁ * c₂ * (frameChar T (x g) u * frameWeight (x g) • Y g) := by
    rw [Splitting.thetaTerm, homSlice_levi, h_frame, h_trivial, map_smul, h_theta]
    simp only [c₁, smul_eq_mul, Complex.real_smul, mul_assoc]
  simp only [h_term, integral_const_mul, mul_eq_zero_iff_left hc_ne] at h_int h_zero
  exact ⟨(integrable_const_mul_iff hc_ne.isUnit _).1 h_int, h_zero⟩

/-- Integrating first over `[U(n₂)]`. Let `Y` be a continuous function on `[U(n)]` whose descents to
`hyperbolicSpace E n₁`, with character `upsilonU1 ^ n₁`, vanish for all data that are vacuum at `T`.
Set `h = diag(h₁, 1)⁻¹ g`, the frame `x = h⁻¹ o₁` with `o₁ = firstFrame E o`, and
`I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over `[U(n₂)]`. Then `ψ_u(x) · vac[α₀ x] · I(h)` is integrable over
`U(n₂)(𝔸) \ U(n)(𝔸)` with integral zero. Here `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})` without the terms at
`T` and their conjugates, and `vac[α₀ x] = |e(α₀ x)|²`, with `e` the vacuum function and
`α₀ = scaleIdele E`. -/
lemma DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero {T : Set (FinPlace E)}
    {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y)
    (h₁ : G E (1 : n₁ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (u : n × n₁ → 𝔸 E) :
    let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g)
    let I (g : G E (1 : n → ℤˣ)) : ℂ := blockPeriod o hs Y h₁ ((blockEmb hs (h₁, 1))⁻¹ * g)
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ frameChar T (x g) u * frameWeight (x g) • I g)
        (blockQuotMeasure o hs) ∧
      ∫ g : G E (1 : n → ℤˣ), frameChar T (x g) u * frameWeight (x g) • I g
        ∂blockQuotMeasure o hs = 0 := by
  intro x I
  let F (g : G E (1 : n → ℤˣ)) : ℂ := frameChar T (x g) u * frameWeight (x g) • Y g
  have x_inv (v : G E (1 : n₂ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
      x (secondBlock o hs v * g) = x g := by
    simp only [x, inv_blockEmb_mul_secondBlock_mul, movedFrame_secondBlock_mul]
  have inner (g : G E (1 : n → ℤˣ)) :
      ∫ h₂, F (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure =
        frameChar T (x g) u * frameWeight (x g) • I g := by
    have I_eq : I g = ∫ h₂, Y (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure := by
      refine integral_congr_ae (.of_forall fun h₂ ↦ ?_)
      simp only [blockEmb_eq_secondBlock_mul o hs h₁ h₂, mul_assoc, mul_inv_cancel_left]
    simp only [F, x_inv, integral_const_mul, integral_smul, I_eq]
  let ν : Measure (G E (1 : n → ℤˣ)) := ((stdSpace E n₂).Γ.map (secondBlock o hs)).quotMeasure
  obtain ⟨F_int, F_zero⟩ : Integrable F ν ∧ ∫ g, F g ∂ν = 0 :=
    hkill.integral_frameChar_eq_zero o hs hY_cont hY_inv h₁ u
  have F_cont : Continuous F :=
    (continuous_subtype_val.comp <| (continuous_apply u).comp <|
      (continuous_frameChar T).comp (by fun_prop)).mul (by fun_prop)
  have F_inv : ((stdSpace E n₂).Γ.map (secondBlock o hs)).FixesLeft F := by
    rintro _ ⟨v, hv, rfl⟩ g
    simp only [F, x_inv, hY_inv _ ((comap_Gamma_secondBlock o hs).ge hv)]
  have stages : Integrable (fun g ↦ ∫ h₂, F (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure)
        (blockQuotMeasure o hs) ∧
      ∫ g, F g ∂ν = ∫ g, ∫ h₂, F (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure
        ∂blockQuotMeasure o hs :=
    integral_quotMeasure_eq_integral_cosetMeasure (stdSpace E n₂).Γ volume volume
      (isClosedEmbedding_secondBlock o hs) F_cont.measurable F_inv F_int
  simp only [inner, F_zero] at stages
  exact ⟨stages.left, stages.right.symm⟩

/-- Let `Y` be a continuous function on `[U(n)]` that is right invariant under the integral points
supported on `T` and its conjugates. At points with finite part in `stdLevel E n`, the group of
integral points, the period `I(a)` depends only on the values `ψ_u(a⁻¹ o₁)` of the characters. -/
private lemma blockPeriod_eq_of_frameChar_eq {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T)) {a b : G E (1 : n → ℤˣ)}
    (ha : a.2 ∈ stdLevel E n) (hb : b.2 ∈ stdLevel E n)
    (hab : frameChar T (movedFrame o a) = frameChar T (movedFrame o b)) :
    blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b := by
  -- The part `k` of `a⁻¹ b` at `T.conjClosure` fixes `Y`, and `a k` has the frame of `b`.
  let k : G E (1 : n → ℤˣ) := closurePart T (a⁻¹ * b)
  have hk_fix (g : G E (1 : n → ℤˣ)) : Y (g * k) = Y g :=
    hY_level k.2 ⟨componentOn_mem_stdLevel (mul_mem (inv_mem ha) hb), componentOn_mem_supportedOn⟩ g
  let e : 𝔸 E := idemAdele T.conjClosure
  have h_away : (1 - e) • movedFrame o a = (1 - e) • movedFrame o b := smul_eq_of_frameChar_eq hab
  have h_moved : (a⁻¹ * b)⁻¹.adeleMatrix * movedFrame o a = movedFrame o b := by
    simp [movedFrame, ← Matrix.mul_assoc, ← adeleMatrix_mul]
  have h_frame : movedFrame o (a * k) = movedFrame o b :=
    calc movedFrame o (a * k) = k⁻¹.adeleMatrix * movedFrame o a := by
          rw [movedFrame, _root_.mul_inv_rev, adeleMatrix_mul, Matrix.mul_assoc, movedFrame]
      _ = e • ((a⁻¹ * b)⁻¹.adeleMatrix * movedFrame o a) + (1 - e) • movedFrame o a := by
          rw [← map_inv, adeleMatrix_closurePart, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.one_mul]
      _ = movedFrame o b := by rw [h_moved, h_away, ← add_smul, add_sub_cancel, one_smul]
  rw [← blockPeriod_eq_of_movedFrame_eq o hs hY_cont hY_inv h₁ h_frame]
  simp only [blockPeriod, ← mul_assoc, hk_fix]

/-- Split the basis of the definite space of rank `n` by `o : n₁ ⊕ n₂ ≃ n`, and let `o₁` be the
frame of the first `n₁` basis vectors. Let `Y` be a continuous function on `U(n)(𝔸)`. It is left
invariant under the rational points. It is right invariant (`HasLevel`) under the integral points
(`stdLevel`) supported on the places of `T` and their conjugates (`supportedOn`). Fix `h₁` in
`U(n₁)(𝔸)` and let `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over `[U(n₂)]` (`blockPeriod`). Then there is a
continuous `χ` on the product of circles indexed by the adelic `n × n₁` frames `u` with
`star I(h) = χ(u ↦ ψ_u(h⁻¹ o₁))` (`frameChar T`). This holds whenever the frame `x = h⁻¹ o₁`
(`movedFrame`) has `frameWeight x = |e(α₀ x)|² ≠ 0`, where `e` is the vacuum function and
`α₀ = scaleIdele E`. Here `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})`, with `ψ` the standard additive character,
`δ = invDifferentIdele E`, and the components at the places of `T` and their conjugates set to
zero. -/
private lemma exists_continuousMap_eq_conj_blockPeriod (o : n₁ ⊕ n₂ ≃ n)
    (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T)) :
    ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ h : G E (1 : n → ℤˣ),
      frameWeight (movedFrame o h) ≠ 0 →
        χ (frameChar T (movedFrame o h)) = star (blockPeriod o hs Y h₁ h) := by
  -- On the compact set `K` of points with integral finite part the period depends only on the
  -- values of the characters, and every frame of nonzero weight comes from a point of `K`.
  let K : Set (G E (1 : n → ℤˣ)) := Set.univ ×ˢ (stdLevel E n : Set (Gf E n))
  have mem_K (a : G E (1 : n → ℤˣ)) : a ∈ K ↔ a.2 ∈ stdLevel E n :=
    and_iff_right (Set.mem_univ a.1)
  have K_compact : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_stdLevel)
  have I_cont : Continuous (blockPeriod o hs Y h₁) := continuous_blockPeriod o hs hY_cont hY_inv h₁
  let chars : C(K, (n × n₁ → 𝔸 E) → Circle) :=
    ⟨fun a ↦ frameChar T (movedFrame o (a : G E (1 : n → ℤˣ))), by fun_prop⟩
  let conjPeriod : C(K, ℂ) := ⟨fun a ↦ star (blockPeriod o hs Y h₁ a), by fun_prop⟩
  have h_fibre (a b : K) (hab : chars a = chars b) : conjPeriod a = conjPeriod b := by
    have h_period : blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b :=
      blockPeriod_eq_of_frameChar_eq o hs hY_cont hY_inv h₁ hY_level
        ((mem_K a).1 a.property) ((mem_K b).1 b.property) hab
    exact congrArg star h_period
  obtain ⟨χ, hχ⟩ : ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ a : K, χ (chars a) = conjPeriod a :=
    exists_continuousMap_comp_eq chars conjPeriod h_fibre
  refine ⟨χ, fun h h_weight ↦ ?_⟩
  obtain ⟨γ, hγ, h_frame⟩ :
      ∃ γ : G E (1 : n → ℤˣ), γ.2 ∈ stdLevel E n ∧ movedFrame o γ = movedFrame o h :=
    exists_movedFrame_eq o h_weight
  calc χ (frameChar T (movedFrame o h)) = χ (frameChar T (movedFrame o γ)) := by rw [h_frame]
    _ = star (blockPeriod o hs Y h₁ γ) := hχ ⟨γ, (mem_K γ).2 hγ⟩
    _ = star (blockPeriod o hs Y h₁ h) := by
        rw [blockPeriod_eq_of_movedFrame_eq o hs hY_cont hY_inv h₁ h_frame]

omit [DecidableEq n] [DecidableEq n₁] in
/-- Stone–Weierstrass: let `x` be a continuous family of frames. Let `ψ_u = frameChar T · u` be
`x ↦ ψ(δ ∑ u_{ij} x_{ij})`, where `ψ` is the standard additive character, `δ` is an idele generating
the inverse different, and the components at the places of `T` and their conjugates are set to zero.
If `ψ_u(x(g)) w(g)` is integrable with integral zero for all `u`, then the same holds with `ψ_u`
replaced by any continuous function `χ` of the values `u ↦ ψ_u(x(g))`. -/
private lemma integral_continuousMap_frameChar_eq_zero {T : Set (FinPlace E)} {Z : Type}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {ν : Measure Z}
    {x : Z → Matrix n n₁ (𝔸 E)} (hx : Continuous x) {w : Z → ℂ}
    (hw_int : ∀ u : n × n₁ → 𝔸 E, Integrable (fun g : Z ↦ frameChar T (x g) u * w g) ν)
    (hw_zero : ∀ u : n × n₁ → 𝔸 E, ∫ g : Z, frameChar T (x g) u * w g ∂ν = 0)
    (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
    Integrable (fun g : Z ↦ χ (frameChar T (x g)) * w g) ν ∧
      ∫ g : Z, χ (frameChar T (x g)) * w g ∂ν = 0 := by
  have w_int : Integrable w ν := by simpa [frameChar] using hw_int 0
  have integrable (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
      Integrable (fun g ↦ χ (frameChar T (x g)) * w g) ν :=
    w_int.bdd_mul (by fun_prop) (.of_forall fun g ↦ χ.norm_coe_le_norm _)
  -- The integral is a continuous functional `Λ` of `χ`.
  let Λ : C((n × n₁ → 𝔸 E) → Circle, ℂ) →L[ℂ] ℂ :=
    strongIntegral ν fun g ↦ (evalCLM (M := ℂ) ℂ (frameChar T (x g))).smulRight (w g)
  have Λ_apply (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
      Λ χ = ∫ g, χ (frameChar T (x g)) * w g ∂ν := strongIntegral_apply _ _ integrable χ
  -- The functions that agree with some `ψ_u` on frames form a monoid that is closed under
  -- conjugation and separates points, and `Λ` vanishes on it.
  let chars : Submonoid C((n × n₁ → 𝔸 E) → Circle, ℂ) :=
    { carrier := {χ | ∃ u : n × n₁ → 𝔸 E, ∀ y : Matrix n n₁ (𝔸 E),
        χ (frameChar T y) = frameChar T y u}
      mul_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
        ⟨u + v, by simp [hu, hv, frameChar, mul_add, map_add_eq_mul]⟩
      one_mem' := ⟨0, by simp [frameChar]⟩ }
  have dense : Dense (Submodule.span ℂ (chars : Set C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
      Set C((n × n₁ → 𝔸 E) → Circle, ℂ)) := by
    refine stone_weierstrass_span chars ?_ ?_
    · rintro χ ⟨u, hu⟩
      exact ⟨-u, by simp [frameChar, hu, map_neg_eq_inv, ← Circle.coe_inv_eq_conj]⟩
    · intro z z' hz
      funext u
      exact Circle.ext (hz ⟨fun c ↦ c u, by fun_prop⟩ ⟨u, fun _ ↦ rfl⟩)
  have Λ_zero : Λ = 0 := Λ.ext_on dense fun χ ⟨u, hu⟩ ↦ by simpa [Λ_apply, hu] using hw_zero u
  exact ⟨integrable χ, by simp [← Λ_apply, Λ_zero]⟩

/-- From descents to periods. Let `Y` be a continuous function on `[U(n)]` that is right invariant
(`HasLevel`) under the elements of `stdLevel E n` with component 1 at every place outside `T` and
its conjugate places, and split the basis as `n₁ ⊕ n₂`. Suppose the integrals over `[U(n)]` of `Y`
against the theta kernels of the hyperbolic space of rank `2 n₁`, twisted by `upsilonU1 ^ card n₁`
of the determinant, vanish for all data on `Hom` that are vacua at the places of `T` and their
conjugates. Then `∫ Y(diag(h₁, h₂)) dh₂ = 0` over `[U(n₂)]`, for all `h₁`. -/
lemma integral_blockEmb_eq_zero_of_descentsVanish {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T))
    (o : n₁ ⊕ n₂ ≃ n) (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (h₁ : G E (1 : n₁ → ℤˣ)) :
    ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂)) ∂(stdSpace E n₂).quotMeasure = 0 := by
  -- A Fourier coefficient of the descents, integrated first over `[U(n₂)]`, makes `vac[α₀ x] · I`
  -- orthogonal to every character `ψ_u` of the frame `x`, hence to every continuous function of
  -- these characters. Where `vac[α₀ x] ≠ 0` the conjugate of `I` is such a function, so
  -- `vac[α₀ x] · |I|²` has integral zero. Below `I` is shifted by `g₀⁻¹`, and `I g₀` is the period.
  let g₀ : G E (1 : n → ℤˣ) := blockEmb hs (h₁, 1)
  let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o (g₀⁻¹ * g)
  let I (g : G E (1 : n → ℤˣ)) : ℂ := blockPeriod o hs Y h₁ (g₀⁻¹ * g)
  have I_cont : Continuous I :=
    (continuous_blockPeriod o hs hY_cont hY_inv h₁).comp (continuous_const_mul g₀⁻¹)
  obtain ⟨χ, hχ⟩ : ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ h : G E (1 : n → ℤˣ),
      frameWeight (movedFrame o h) ≠ 0 →
        χ (frameChar T (movedFrame o h)) = star (blockPeriod o hs Y h₁ h) :=
    exists_continuousMap_eq_conj_blockPeriod o hs hY_cont hY_inv h₁ hY_level
  have h_orth (u : n × n₁ → 𝔸 E) :
      Integrable (fun g ↦ frameChar T (x g) u * frameWeight (x g) • I g) (blockQuotMeasure o hs) ∧
        ∫ g, frameChar T (x g) u * frameWeight (x g) • I g ∂blockQuotMeasure o hs = 0 :=
    hkill.integral_frameChar_mul_blockPeriod_eq_zero o hs hY_cont hY_inv h₁ u
  let F (g : G E (1 : n → ℤˣ)) : ℂ := χ (frameChar T (x g)) * frameWeight (x g) • I g
  obtain ⟨F_int, F_zero⟩ :
      Integrable F (blockQuotMeasure o hs) ∧ ∫ g, F g ∂blockQuotMeasure o hs = 0 :=
    integral_continuousMap_frameChar_eq_zero (by fun_prop) (fun u ↦ (h_orth u).left)
      (fun u ↦ (h_orth u).right) χ
  let ρ (g : G E (1 : n → ℤˣ)) : ℝ := frameWeight (x g) * ‖I g‖ ^ 2
  have F_eq : F = fun g ↦ (ρ g : ℂ) := by
    funext g
    obtain hg | hg := eq_or_ne (frameWeight (x g)) 0
    · simp [F, ρ, hg]
    · have hχg : χ (frameChar T (x g)) = star (I g) := hχ (g₀⁻¹ * g) hg
      calc F g = frameWeight (x g) • (star (I g) * I g) := by simp only [F, hχg, mul_smul_comm]
        _ = ρ g := by simp [ρ, Complex.conj_mul']
  have ρ_inv (v : G E (1 : n₂ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
      ρ (secondBlock o hs v * g) = ρ g := by
    have x_inv : x (secondBlock o hs v * g) = x g := by
      simp only [x, g₀, inv_blockEmb_mul_secondBlock_mul, movedFrame_secondBlock_mul]
    simp only [ρ, x_inv, I, blockPeriod_eq_of_movedFrame_eq o hs hY_cont hY_inv h₁ x_inv]
  have ρ_int : Integrable ρ (blockQuotMeasure o hs) := by simpa [F_eq] using F_int.re
  have ρ_integral : ∫ g, ρ g ∂blockQuotMeasure o hs = 0 := by
    simpa [F_eq, integral_complex_ofReal] using F_zero
  have ρ_zero : ρ = 0 := eq_zero_of_integral_cosetMeasure_eq_zero volume volume
    (isClosedEmbedding_secondBlock o hs) (by fun_prop)
    (fun g ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ρ_inv ρ_int ρ_integral
  -- At `g₀` the frame is `o₁`, which is integral.
  have weight_ne : frameWeight (x g₀) ≠ 0 := by
    simp only [x, inv_mul_cancel]
    exact frameWeight_ne_zero_iff.2
      (by simp [movedFrame, firstFrame, Matrix.one_apply, apply_ite])
  have I_zero : I g₀ = 0 := by simpa [ρ, weight_ne] using congrFun ρ_zero g₀
  simpa [I, blockPeriod] using I_zero

end ThetaLift.SiegelWeil
