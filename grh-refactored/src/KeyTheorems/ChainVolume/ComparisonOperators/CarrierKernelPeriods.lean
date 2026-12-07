module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.ChainVolume.ComparisonOperators.ThetaKernelIsolation
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurTableauBasis
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-! # Carrier periods of the reproducing kernel -/

open Analysis AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open Weil

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open Exchange

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

open NumberField Matrix MvPolynomial Finset Norms.L2Operator ThetaLift.Rows Rows Fock WeilData Fintype Prod Sum

/-- `(q / π²) * α * z` is integral at the finite adeles for any integral adele `z`
whose reduction modulo the ideal `(π²)` vanishes, provided `q * α` is integral. -/
private lemma mul_alpha_mul_mem_integralAdeles_of_reduction_eq_zero
    {E : Type} [Field E] [CMType E] [WeilData E] (𝔪 : Modulus E) (π : 𝓞 E)
    {q : ℕ} (h_principal : 𝔪.ideal = Ideal.span {π ^ 2})
    (hπ_sq : algebraMap (𝓞 E) E (π ^ 2) ≠ 0)
    (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E) (z : Ô E) (hz : 𝔪.reduction z = 0) :
    algebraMap E (𝔸f E) (q / algebraMap (𝓞 E) E (π ^ 2)) *
      (α.val * z.val) ∈ Ô E := by
  rw [Modulus.reduction_eq_zero_iff, h_principal, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton] at hz
  obtain ⟨y, rfl⟩ := hz
  have h_cancel : algebraMap E (𝔸f E) (q / algebraMap (𝓞 E) E (π ^ 2)) *
      (algebraMap (𝓞 E) (Ô E) (π ^ 2) : Ô E) = q := by
    have h_embed : ((algebraMap (𝓞 E) (Ô E) (π ^ 2) : Ô E) : 𝔸f E) =
        algebraMap E (𝔸f E) (algebraMap (𝓞 E) E (π ^ 2)) := rfl
    rw [h_embed, ← map_mul, div_mul_cancel₀ _ hπ_sq, map_natCast]
  rw [MulMemClass.coe_mul, mul_left_comm α.val, ← mul_assoc, h_cancel, ← mul_assoc]
  exact mul_mem h_alpha y.prop

/-- `‖Φ w (q / π²)‖ = q / M` at every infinite place when `π * star π = M`. -/
private lemma norm_div_square_eq_div_of_mul_star
    {E : Type} [Field E] [CMType E] (π : 𝓞 E)
    {q M : ℕ} (h_normPi : π * star π = M) (w : InfinitePlace E) :
    ‖Φ w (q / algebraMap (𝓞 E) E (π ^ 2))‖ = (q : ℝ) / M := by
  simpa [sq, -Nat.cast_mul] using
    congrArg (fun x : 𝓞 E ↦ (q : ℝ) / ‖Φ w (x : E)‖) h_normPi

/-- The first minimum of `Hom(V, V')` is at least
`minimumBound / (6 * conductor * (f * t)^2 * t * t)` when `minimumBound` bounds the
product of the two minima from below and `t` bounds both ranks. Here `f` counts the infinite places. -/
private lemma div_le_firstMinimum_hom_of_rank_le
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (V : Space E n s) (V' : Space E n' s') {conductor t : ℕ} [NeZero conductor]
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (h_rank : card n ≤ t) (h_rank' : card n' ≤ t) {minimumBound : ℝ}
    (h_min : minimumBound ≤ V.firstMinimum * V'.firstMinimum) :
    minimumBound / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t) ≤
      (V.hom V').firstMinimum := by
  have h_cond : conductor ≠ 0 := NeZero.ne _
  have ht_pos : 0 < t := Fintype.card_pos.trans_le h_rank
  have h_product : 0 ≤ V.firstMinimum * V'.firstMinimum :=
    mul_nonneg V.firstMinimum_pos.le V'.firstMinimum_pos.le
  refine (div_le_div_of_nonneg_right h_min (by positivity)).trans ?_
  grw [← firstMinimum_mul_le_hom _ h_diff, Space.shortBasisConst, h_rank, h_rank', h_rank]
  simp [Nat.cast_mul]

/-- `(100 * (d + 2 * q) / ρ^2)^q` is the coefficient of the kernel approximation error for
degree `d`, separation distance `ρ`, and exponent `q`. The factor `100` comes from the sparse
lattice sum estimate. -/
noncomputable def separatedLatticeKernelErrorCoefficient (d q : ℕ) (ρ : ℝ) : ℝ :=
  (100 * (d + 2 * (q : ℕ)) / ρ ^ 2) ^ q

/-- If the homomorphism lattice in the principal-square construction is `ρ`-separated,
the kernel error has coefficient `(100 * (d + 2 * q) / ρ^2)^q`, where `q` is twice the
separation exponent. The factor `100` comes from the sparse lattice sum estimate. -/
theorem averagedKernelDatum_error_le_of_separation
    {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (𝔪 : Modulus E) (π : 𝓞 E) {M q conductor t : ℕ} [NeZero M] [NeZero q] [NeZero conductor]
    (h_principal : 𝔪.ideal = Ideal.span {π ^ 2}) (h_normPi : π * star π = M)
    (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E)
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {ρ minimumBound : ℝ} (hρ : 0 < ρ)
    (h_scale : ∀ w : InfinitePlace E, ρ * ((q : ℝ) / M) ≤
      √(2 * .pi * (Φ w WeilData.j).im) *
        (minimumBound / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t)))
    (V : Space E n s) (V' : Space E n' s') (h_rank : card n ≤ t) (h_rank' : card n' ≤ t)
    {χ χ' : AutChar E} {γ e : InfinitePlace E → ℤ} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : InfinitePlace E × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    {g : UnitaryGroups.G E s} {g' : UnitaryGroups.G E s'}
    (h_min : minimumBound ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    let Ψ := averagedKernelDatum (S := V) V' χ χ' 𝔪 Q g g'
    ∀ (h : GInf E s) (h' : GInf E s'),
      ‖modKernel V V' χ χ' 𝔪 Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        separatedLatticeKernelErrorCoefficient d
          (2 * kernelSeparationExponent (Core.numInfPlaces E) t) ρ *
          (maxOpNorm h * maxOpNorm h') ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) *
          ‖polyMatrixCoeff s s' γ e Q 1 1‖ := by
  -- The scale `c = q / π ^ 2` clears the denominators of `α` times the ideal of the modulus.
  let c : E := q / algebraMap (𝓞 E) E (π ^ 2)
  have hπ : π ≠ 0 := by
    intro h
    have hM : (M : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    exact hM (by simpa [h] using h_normPi.symm)
  have hπ_sq : algebraMap (𝓞 E) E (π ^ 2) ≠ 0 :=
    fun h ↦ pow_ne_zero 2 hπ (RingOfIntegers.coe_injective h)
  have h_int : ∀ z : Ô E, 𝔪.reduction z = 0 →
      algebraMap E (𝔸f E) c * (α.val * z.val) ∈ Ô E :=
    mul_alpha_mul_mem_integralAdeles_of_reduction_eq_zero 𝔪 π h_principal hπ_sq h_alpha
  have h_sep (w : InfinitePlace E) : ρ * ‖Φ w c‖ ≤
      √(2 * .pi * (Φ w WeilData.j).im) * ((V.move g).hom (V'.move g')).firstMinimum := by
    have h_norm : ‖Φ w c‖ = (q : ℝ) / M := norm_div_square_eq_div_of_mul_star π h_normPi w
    rw [h_norm]
    exact (h_scale w).trans (mul_le_mul_of_nonneg_left
      (div_le_firstMinimum_hom_of_rank_le (V.move g) (V'.move g') h_diff h_rank h_rank' h_min)
      (Real.sqrt_nonneg _))
  have h_dim : card (InfinitePlace E × n' × n) < 2 * kernelSeparationExponent (Core.numInfPlaces E) t := by
    have ht : 0 < t := Fintype.card_pos.trans_le h_rank
    have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
    have h_card : card (InfinitePlace E × n' × n) ≤ Core.numInfPlaces E * (t * t) := by
      simp only [card_prod, Core.numInfPlaces]
      gcongr
    refine h_card.trans_lt ?_
    rw [kernelSeparationExponent_eq, Nat.mul_left_comm 2]
    have h_pow : t ^ 2 ≤ t ^ 3 := by
      rw [pow_succ t 2]
      exact Nat.le_mul_of_pos_right _ ht
    have hp : 0 < t ^ 3 := pow_pos ht 3
    exact Nat.mul_lt_mul_of_pos_left (by rw [← pow_two]; omega) hf
  have hΨ := averagedKernelDatum_spec (g := g) V' hχ hχ'
    (div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne q)) hπ_sq) h_int g' ρ
    (2 * kernelSeparationExponent (Core.numInfPlaces E) t) hρ h_sep h_dim Q rfl d hQ
  dsimp only
  intro h h'
  refine (hΨ h h').trans_eq ?_
  have h_exponent : 3 * (2 * kernelSeparationExponent (Core.numInfPlaces E) t) =
      6 * kernelSeparationExponent (Core.numInfPlaces E) t := by omega
  simp only [separatedLatticeKernelErrorCoefficient, polyMatrixCoeff, Prod.mk_one_one, map_one,
    one_apply_eq_self, h_exponent, mul_pow]
  ring

/-- Reproduce the integral against a theta kernel using periods of the kernel
on the sum with a definite complement. The coefficient for a complementary
datum and a residue matrix is the product of its reproducing coefficient
and the finite Fourier coefficient of the two-block datum. -/
private theorem exists_sum_thetaKernelPeriod_eq_integral_of_reproducing
    {E n n' nf I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype nf] [DecidableEq nf]
    {s : n → ℤˣ} {s' : n' → ℤˣ}
    (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E) (a b : AutChar E)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (δ : Matrix nf n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Q : I → MvPolynomial (InfinitePlace E × nf × n) ℂ) (v : I → Gf E nf)
    (φ : UnitaryGroups.G E s → ℂ) (g₀ : UnitaryGroups.G E s)
    (u : InfinitePlace E → n → ℤ) (level : 𝓞 E) :
    let θ₁ (g : UnitaryGroups.G E s') (x : UnitaryGroups.G E s) :=
      modKernel S T a b 𝔪 Ψ P x g
    let θ₂ (r : I) (x : UnitaryGroups.G E s) :=
      modKernelStdSpace S a 1 𝔪 δ (Q r) x (v r)
    let θ (i : Matrix n (n' ⊕ nf) 𝔪.ResidueRing × I) (g : UnitaryGroups.G E s')
        (x : UnitaryGroups.G E s) :=
      modKernel S (T.sum (stdSpace E nf)) a b 𝔪 (traceChar i.1)
        (carrierTracePolynomial P (Q i.2)) x (G.sum (g, (1, v i.2)))
    (∃ c : I → ℂ, ∀ ψ ∈ rapidOfLevel S level,
      ∫ h : GInf E s, ψ (g₀ * (h, 1)) * holMinorsPi s u h =
        ∑ r, c r * ∫ x, ψ x * θ₂ r x ∂S.quotMeasure) →
    (∀ g, φ * θ₁ g ∈ rapidOfLevel S level) →
    (∀ i g, φ * θ i g ∈ rapidOfLevel S level) →
    ∃ c : Matrix n (n' ⊕ nf) 𝔪.ResidueRing × I → ℂ, ∀ g,
      ∑ i, c i * (∫ x, φ x * θ i g x ∂S.quotMeasure) =
        ∫ h : GInf E s, φ (g₀ * (h, 1)) * θ₁ g (g₀ * (h, 1)) * holMinorsPi s u h := by
  intro θ₁ θ₂ θ h_repro h_level₁ h_level
  obtain ⟨c, h_repro⟩ := h_repro
  let f : Matrix n (n' ⊕ nf) 𝔪.ResidueRing → ℂ :=
    matrixFourierCoefficients 𝔪.primAddChar (fun z ↦ Ψ z.toRows₁ * δ z.toRows₂)
  have h_fourier : ∑ Λ, f Λ • traceChar Λ = fun z ↦ Ψ z.toRows₁ * δ z.toRows₂ :=
    sum_smul_addChar_trace_eq 𝔪.isPrimitive_primAddChar _
  have h_seesaw (r : I) (g : UnitaryGroups.G E s') (x : UnitaryGroups.G E s) :
      θ₁ g x * θ₂ r x = ∑ Λ, f Λ * θ (Λ, r) g x := by
    simp only [θ₁, θ₂, θ]
    rw [← modKernel_sum_right, ← h_fourier, mul_one]
    simp only [← modKernelBilin_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, carrierTracePolynomial]
  have h_pairing (r : I) (g : UnitaryGroups.G E s') :
      ∫ x, (φ * θ₁ g) x * θ₂ r x ∂S.quotMeasure =
        ∑ Λ, f Λ * ∫ x, φ x * θ (Λ, r) g x ∂S.quotMeasure := by
    simp only [Pi.mul_apply, mul_assoc, h_seesaw]
    exact integral_mul_sum_const_mul fun Λ ↦ h_level (Λ, r) g
  refine ⟨fun i ↦ c i.2 * f i.1, fun g ↦ ?_⟩
  calc
    _ = ∑ r, c r * ∑ Λ, f Λ * ∫ x, φ x * θ (Λ, r) g x ∂S.quotMeasure := by
      simp only [mul_sum, ← mul_assoc]
      exact sum_prod_type_right _
    _ = ∑ r, c r * ∫ x, (φ * θ₁ g) x * θ₂ r x ∂S.quotMeasure := by simp only [h_pairing]
    _ = _ := (h_repro (φ * θ₁ g) (h_level₁ g)).symm

/-- Reproduce the integral of a theta kernel by adding the definite companion
and expanding its paired determinants in the basis of each principal class. -/
theorem exists_sum_thetaKernelPeriod_eq_integral_of_pairedDetProd
    {E n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n'] [DecidableEq n']
    {m d : ℕ} {s' : n' → ℤˣ} {o : CarrierIndex m → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) o)
    (S : Space E (CarrierIndex m) (1 ⊕ᵥ -1)) (T : Space E n' s')
    (𝔪 : Modulus E) {level : 𝓞 E} [Fact (level ≠ 0)]
    (h_modulus : 𝔪.ideal = Ideal.span {level}) (h_places : Nonempty 𝔪.places)
    {a b : AutChar E} {γ e : InfinitePlace E → ℤ} (ha : a.HasWeight γ 1) (hb : b.HasWeight e 1)
    (Ψ : Matrix n' (CarrierIndex m) 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × CarrierIndex m) ℂ)
    (Y : StdClasses (principalLevel (FlatIndex m) level) → Matrix (FlatIndex m) (FlatIndex m) E)
    (hY : ∀ c, IsUnit (Y c))
    (φ : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) → ℂ) (g₀ : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ))
    (h_rapid : φ ∈ rapidOfLevel S level)
    (h_int : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ)
      (fun _ : InfinitePlace E ↦ (-d ⊕ᵥ card (FlatIndex m) : CarrierIndex m → ℤ)))) :
    let u := fun _ : InfinitePlace E ↦ (-d ⊕ᵥ card (FlatIndex m) : CarrierIndex m → ℤ)
    let I := StdClasses (principalLevel (FlatIndex m) level) ×
      (InfinitePlace E → Fin d → Fin (2 * m) → FlatIndex m)
    let Q (i : I) := Exchange.carrierClassMinorProduct i.2 (Y i.1)
    let θ (i : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I)
        (g : UnitaryGroups.G E s') (x : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ)) :=
      modKernel S (T.sum (stdSpace E (FlatIndex m))) a b 𝔪 (traceChar i.1)
        (carrierTracePolynomial P (Q i.2)) x (G.sum (g, (1, i.2.1.out)))
    ∃ c : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I → ℂ, ∀ g,
      ∑ i, c i * (∫ x, φ x * θ i g x ∂S.quotMeasure) =
        ∫ h : GInf E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ),
          φ (g₀ * (h, 1)) * modKernel S T a b 𝔪 Ψ P (g₀ * (h, 1)) g * holMinorsPi _ u h := by
  intro u I Q θ
  have h_rank : 2 * card (CarrierIndex m) < card (FlatIndex m) := by
    simp only [CarrierIndex, FlatIndex, card_sum, Fintype.card_fin]
    omega
  obtain ⟨inc⟩ : Nonempty (CarrierIndex m ↪ FlatIndex m) :=
    Function.Embedding.nonempty_of_card_le (by omega)
  obtain ⟨Q_ne, Q_hol⟩ := prod_variableMinor_mem_holomorphicData (E := E) ho
    (Function.Embedding.inl.trans inc) d γ
  have h_dom (τ : InfinitePlace E) : IsKDominant (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) o (u τ) := by
    simp [u, IsKDominant]
  exact exists_sum_thetaKernelPeriod_eq_integral_of_reproducing S T 𝔪 a b Ψ
    (Pi.single (inclMatrix 𝔪.ResidueRing inc) 1) P Q (fun i ↦ i.1.out) φ g₀ u level
    (reproducing_formula_modKernel ho h_modulus h_places S ha .one h_dom h_int
      h_rank inc Q_ne Q_hol (fun p rows ↦ Q (p, rows))
      (fun p ↦ realPairWeil_mem_span_pairedDetProd _ (hY p) _ _) g₀)
    (fun _ ↦ mul_modKernel_mem_rapidOfLevel h_modulus (hb := hb) (fun _ _ ↦ rfl) h_rapid ..)
    (fun _ _ ↦ mul_modKernel_mem_rapidOfLevel h_modulus (hb := hb) (fun _ _ ↦ rfl) h_rapid ..)

/-- The definite-group translates of the Fock polynomial of a Weyl vector
are in the span of the Fock images of the basis minor products. -/
private lemma realPairWeil_fockLetters_mem_span_nablaBasis
    {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (s : n → ℤˣ) (ord : n → ℕ) (η : ℤˣ) (γ : InfinitePlace E → ℤ)
    (y : GInf E (1 : n' → ℤˣ)) {κ : InfinitePlace E → ℕ → ℕ}
    (v : WeylIndexFamily (fun _ : InfinitePlace E ↦ n') κ → ℂ) :
    realPairWeil (s := s) (s' := 1) (fun _ ↦ negCount s) γ (1, y)
      (polyVector (realSigns E (homSigns s 1))
        (fockLetters s ord η (toPoly (fun _ ↦ n') κ v))) ∈
      Submodule.span ℂ (Set.range fun i : WeylIndexFamily (fun _ : InfinitePlace E ↦ n') κ ↦
        polyVector (realSigns E (homSigns s 1)) (fockLetters s ord η (nablaBasis ℂ (fun _ ↦ n') κ i))) := by
  rw [realPairWeil_fockLetters]
  simp [toPoly, linearCombination_apply]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Orthogonality to the class pairings of a definite theta kernel forces the
real reproducing integral to vanish. The polynomial in each reproducing term
is represented by a vector supported at its class. -/
private theorem integral_mul_sum_eq_zero_of_kernelClassPairing
    {E n n' I J V : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype I] [Finite J]
    [AddCommMonoid V] [StarAddMonoid V] [Module ℂ V]
    {s : n → ℤˣ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)]
    (ho : IsPosFirstOrder s o) (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places)
    (S : Space E n s) {a b : AutChar E} {γ' γ : InfinitePlace E → ℤ}
    (ha : a.HasWeight γ' 1) (hb : b.HasWeight γ 1)
    (h_dom : ∀ w, IsKDominant s o (u w)) (h_int : MeasureTheory.Integrable (holMinorsPi s u))
    (h_rank : 2 * Fintype.card n < Fintype.card n') (e : n ↪ n')
    {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_hol : polyVector (realSigns E (homSigns s 1)) Q₀ ∈ holomorphicData s 1 o u γ' γ)
    (Q : StdClasses (principalLevel n' N) → J → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h_span : ∀ (p : StdClasses (principalLevel n' N)) (y : GInf E 1),
      realPairWeil (s := s) (s' := 1) γ' 0 (1, y) (polyVector (realSigns E (homSigns s 1)) Q₀) ∈
        Submodule.span ℂ (Set.range fun i : J ↦ polyVector (realSigns E (homSigns s 1)) (Q p i)))
    (kernel : UnitaryGroups.G E s → StdClasses (principalLevel n' N) → V →ₗ[ℂ] ℂ)
    (h_kernel : ∀ p i, ∃ v : V, ∀ x,
      kernel x p v = modKernelStdSpace S a b 𝔪
        (Pi.single (inclMatrix 𝔪.ResidueRing e) 1) (Q p i) x p.out)
    (F : UnitaryGroups.G E s → ℂ) (period : I → UnitaryGroups.G E s → ℂ)
    (h_level : ∀ i, F * period i ∈ rapidOfLevel S N)
    (h_orth : ∀ i ζ, ∫ x, F x * period i x * kernelClassPairing kernel ζ x ∂S.quotMeasure = 0)
    (c : I → ℂ) (g : UnitaryGroups.G E s) :
    ∫ h : GInf E s, F (g * (h, 1)) * (∑ i, c i * period i (g * (h, 1))) *
      holMinorsPi s u h = 0 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨a₀, h_repro⟩ :=
    reproducing_formula_modKernel ho hN h𝔪 S ha hb h_dom h_int h_rank e hQ₀_ne hQ₀_hol Q h_span g
  refine (h_repro _ (mul_sum_mem_rapidOfLevel h_level)).trans
    (sum_eq_zero fun p _ ↦ mul_eq_zero_of_right _ ?_)
  let K (x : UnitaryGroups.G E s) : ℂ :=
    modKernelStdSpace S a b 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1) (Q p.1 p.2) x p.1.out
  obtain ⟨v, hv⟩ := h_kernel p.1 p.2
  have h_pair (i : I) :
      ∫ x, F x * (period i * K) x ∂S.quotMeasure = 0 := by
    simpa only [kernelClassPairing_single, star_star, hv, K, Pi.mul_apply, mul_assoc]
      using h_orth i (Pi.single p.1 (star v))
  calc
    _ = ∫ x, F x * ∑ i, c i * (period i * K) x ∂S.quotMeasure := by
      simp [K, mul_assoc, sum_mul]
    _ = ∑ i, c i * ∫ x, F x * (period i * K) x ∂S.quotMeasure := by
      refine integral_mul_sum_const_mul (a := N) fun i ↦ ?_
      rw [← mul_assoc]
      exact mul_modKernel_mem_rapidOfLevel hN (hb := hb) (fun _ _ ↦ rfl) (h_level i) ..
    _ = 0 := by simp only [h_pair, mul_zero, sum_const_zero]

/-- Orthogonality to the definite class pairings in the negative letters forces
the corresponding real integral at the staircase weight to vanish. -/
private theorem integral_mul_sum_eq_zero_of_staircase_class_pairing
    {E n n' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype I]
    {s : n → ℤˣ} {o : n → ℤ} {ord : n → ℕ} {l : n → ℤ}
    (ho : IsPosFirstOrder s o)
    (hl : ∀ a b, s a = s b → o a < o b → l a < l b) (hl_inj : l.Injective)
    (ho_count : ∀ a, ord a = #{b : n | s b = s a ∧ s a * l a < s a * l b})
    {κ : InfinitePlace E → ℕ → ℕ}
    (hκ : ∀ τ i, card {a : n // s a = -1} < i → κ τ i = 0)
    (S : Space E n s) (𝔪 : Modulus E) {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places)
    {a b : AutChar E} {w : InfinitePlace E → ℤ}
    (ha : a.HasWeight (fun _ ↦ Exchange.negCount s) 1) (hb : b.HasWeight w 1)
    (h_rank : 2 * card n < card n') (e : n ↪ n')
    (F : UnitaryGroups.G E s → ℂ) (period : I → UnitaryGroups.G E s → ℂ)
    (h_level : ∀ i, F * period i ∈ rapidOfLevel S N) :
    let u (τ : InfinitePlace E) := staircaseWeight n' s ord (Pi.single (-1) (κ τ)) (-w τ)
    let kernel (x : UnitaryGroups.G E s) (p : StdClasses (principalLevel n' N)) :=
      negativeColumnInclusionKernel S a b 𝔪 e ord κ x p.out
    (∀ τ, IsKDominant s o (u τ)) →
    MeasureTheory.Integrable (holMinorsPi s u) →
    (∀ i ζ, ∫ x, F x * period i x * kernelClassPairing kernel ζ x ∂S.quotMeasure = 0) →
    ∀ (c : I → ℂ) (g : UnitaryGroups.G E s),
      ∫ h : GInf E s, F (g * (h, 1)) * (∑ i, c i * period i (g * (h, 1))) *
        holMinorsPi s u h = 0 := by
  classical
  intro u kernel h_dom h_int h_orth c g
  let Q := fockLetters s ord (-1) ∘ nablaBasis ℂ (fun _ : InfinitePlace E ↦ n') κ
  obtain ⟨h_top_ne, h_top_hol⟩ :=
    letterPoly_highestVector_mem_holomorphicData (n' := n') (γ := fun _ ↦ Exchange.negCount s) (w := w)
      ho hl hl_inj ho_count (-1) hκ
  refine integral_mul_sum_eq_zero_of_kernelClassPairing ho hN h𝔪 S ha hb h_dom h_int
    h_rank e h_top_ne h_top_hol (fun _ ↦ Q) ?_ kernel ?_ F period h_level h_orth c g
  · intro p y
    simpa only [Q, Function.comp_apply, letterPoly, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
      realPairWeil_fockLetters_mem_span_nablaBasis s ord (-1) 0 y
        (highestVector κ fun _ i ↦ equivFin n' i)
  · intro p i
    obtain ⟨v, hv⟩ : ∃ v, toPoly _ κ v = nablaBasis ℂ _ _ i :=
      range_toPoly.ge prod_tableauPoly_mem_nabla
    exact ⟨v, fun x ↦ by simp [kernel, Q, letterPoly, hv, nablaBasis, modKernelStdSpace]⟩

end ThetaLift.Rows

end
