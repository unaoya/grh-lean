module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import Representations.UnitaryGroups.Adelic.Reduction.DefiniteClassSums
public import KeyTheorems.Exchange.ExchangeIdentity
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import KeyTheorems.Exchange.DefiniteSpace.ModifiedKernelDecay -- shake: keep
public import KeyTheorems.Exchange.MatchedFunctions.MatchingPartners
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantCircleMeans
public import KeyTheorems.Exchange.DefiniteSpace.StackedDeterminantEvaluation

/-!
# Class-sum matching for determinant kernels

The exchange identity for the positive definite standard space gives an explicit comparison
between the class sum of one determinant kernel and the integral of the other. This includes
the case of a complementary space of rank zero.

The first term identity and the harmonic polynomials used in the construction are related to
Gan–Qiu–Takeda (2014), Kashiwara–Vergne (1978), and Böcherer–Schulze-Pillot (1991).
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil DiscreteSeries SchurModule AutomorphicForm ClassField

@[expose] public section

noncomputable section

section ExplicitMatching

open MeasureTheory WeilData Fock Fintype Space NumberField Rows

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

variable {E : Type} [Field E] [CMType E] [WeilData E] {n m a b p l : Type}
  [Fintype n] [DecidableEq n] [Fintype m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype p] [DecidableEq p] [Fintype l] [DecidableEq l]

/-- The theta functional for a modulus datum is the lift functional of the constant function
composed with tensoring against the finite datum. -/
noncomputable def modDatumThetaFunctional {s : n → ℤˣ} (S : Space E n s) (α β : AutChar E)
    {𝔪 : Modulus E} (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (g : G E s) :
    PairFock E s (1 : a → ℤˣ) →L[ℂ] ℂ :=
  let V := stdSpace E a
  let φ := schrodingerOp (S.hom V) 𝔪.places (𝔪.liftFn (Φ ∘ vecToMatrix)) (vacElem _)
  (pairThetaKer S V α β).swap.liftFunctional (fun _ ↦ 1) g ∘L (integrated (S.hom V)).flip φ

/-- Evaluating at the real Fock vector `w` gives
`thetaIntegral S (stdSpace E a) α β (modDatum S (stdSpace E a) 𝔪 Φ w) g`.
Here the integration is in the definite group attached to `stdSpace E a`. -/
lemma modDatumThetaFunctional_apply {s : n → ℤˣ} (S : Space E n s) (α β : AutChar E)
    {𝔪 : Modulus E} (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (g : G E s)
    (w : PairFock E s (1 : a → ℤˣ)) :
    modDatumThetaFunctional S α β Φ g w =
      thetaIntegral S (stdSpace E a) α β (modDatum S (stdSpace E a) 𝔪 Φ w) g := by
  have h_one : (fun _ : G E (1 : a → ℤˣ) ↦ (1 : ℂ)) ∈ (stdSpace E a).RapidAutomorphicForm :=
    (isAutomorphic_const _ 1).mem_rapidAutomorphicForm fun _ _ ↦ rfl
  simp [modDatumThetaFunctional, ← (pairThetaKer S (stdSpace E a) α β).swap.liftFunctional_apply h_one,
    lift, thetaIntegral, modDatum, pairTheta]

omit [DecidableEq b] [DecidableEq l] [Fintype m] [Fintype b] in
/-- Let `W` have `card l` negative signs and let `I_a` be the positive definite standard space
`stdSpace E a`. Let the character `α` be tame for `(𝔪, χ)` of weight `card l - card (ι τ)`. Let `Φ`
have a matched function `Ψ` for `χ⁻¹` (`AreMatched`): for invertible `k` modulo `𝔪` they vanish off
the rows `a` of `k⁻¹` and the columns `b` of `k` respectively, with `Φ = χ⁻¹ (det k) Ψ` there. Take
the theta kernel `modKernel` of `(W, I_a)` with the characters `α`, `1` and the data `Φ`,
`stackedDetProd e η`; `modKernelStdSpace` is its restriction to the finite points `h` of `U(I_a)`.
The integral of the kernel over `U(I_a)` is the class sum of this restriction: the sum of its values
over the double cosets of the rational points and of the integral finite points `stdLevel E a`, each
divided by the number of automorphisms of the class. -/
lemma integral_modKernel_stackedDetProd (σW : m ⊕ l ≃ n) (W : Space E n (blockSigns σW))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ}
    (h_tame : IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ)
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
    {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (h_matched : AreMatched ⊤ σ χ⁻¹ Φ Ψ) (g : G E (blockSigns σW)) :
    ∫ h : G E (1 : a → ℤˣ), modKernel W (stdSpace E a) α 1 𝔪 Φ
        (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h ∂(stdSpace E a).quotMeasure =
      stdClassSum (stdLevel E a) fun h : Gf E a ↦
        modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h := by
  classical
  let : Fintype m := Fintype.ofInjective (σW ∘ Sum.inl) (σW.injective.comp Sum.inl_injective)
  let : Fintype b := Fintype.ofInjective (σ ∘ Sum.inl) (σ.injective.comp Sum.inl_injective)
  set Q : MvPolynomial (InfinitePlace E × a × n) ℂ :=
    renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)
  set K : G E (1 : a → ℤˣ) → ℂ := modKernel W (stdSpace E a) α 1 𝔪 Φ Q g with hK
  -- The kernel is invariant under right translation by the real points and by `stdLevel E a`, so
  -- its integral is a class sum. `h_weight` is the instance that `pairWeil_integrated_right` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  -- The kernel does not depend on the real part of `h`, since `U(I_a)(ℝ)` fixes the vector of `Q`.
  have h_real (u : GInf E (1 : a → ℤˣ)) (h : Gf E a) : K (u, h) = K (1, h) := by
    have h_fixed : realPairWeil (s := blockSigns σW)
        (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) (polyVector _ Q) =
        polyVector _ Q := by
      simpa using realPairWeil_stackedDetProd σW e rfl η 1 u
    simp only [hK, modKernel, modDatum]
    conv_rhs => rw [← h_fixed, ← pairWeil_integrated_right α, ← pairTheta_mul]
    simp
  -- Translation by `k` in `stdLevel E a` replaces `Φ` by `α (det k) Φ (k⁻¹ ·)`, which is `Φ` since
  -- `α (det k) = χ (det k)` and `Φ (k⁻¹ y) = χ (det k)⁻¹ Φ y`.
  have h_level : stdLevel E a ≤ rightStabilizer fun h : Gf E a ↦ K (1, h) := by
    intro k hk h
    have h_datum : ((α.val (detFin (1 : a → ℤˣ) k) : ℂ) •
        fun y : Matrix a n 𝔪.ResidueRing ↦ Φ ((𝔪.reductionGL ⟨k, hk⟩)⁻¹.val * y)) = Φ :=
          funext fun y ↦
      by simpa [h_tame.apply_det ⟨k, hk⟩, χ.inv_apply, Ring.inverse_inverse] using
        h_matched.left_mul (g := (𝔪.reductionGL ⟨k, hk⟩)⁻¹) (x := y) (by simp [mem_intGL])
    simp only [hK, modKernel_mul_stdLevel_right W (stdSpace E a) α 1 𝔪 ⟨k, hk⟩ Φ Q g 1 h, h_datum]
  have h_left : (stdSpace E a).Γ.FixesLeft K := (pairThetaKer W _ α 1).swap.theta_rat_mul
  rw [integral_quotMeasure_eq_classSum h_left (fun h ↦ integral_eq_const (.of_forall (h_real · h)))
    (stdLevel E a) h_level (by fun_prop [modKernel])]
  simp [hK]

open scoped Classical in
/-- Let `W` and `V'` both have `card l` negative signs (`σW` and `f` split their bases by sign), let
`I_a` be the positive definite standard space `stdSpace E a` with `a` non-empty, and let `σ` give
`n = b ⊕ a`; `e` orders the columns of the determinants, of which `ι τ` indexes those at the place
`τ`. Put `Q₀ = standardFrameDeterminantPoly f σW e`. For each real datum `v` in the Fock
space `PairFock` of `(W, I_a)`, the circle coefficient `c'` has the following property. Let the character `α` be
tame for `(𝔪, χ)` of weight `card l - card (ι τ)`, let `Φ`, `Ψ` be matched functions for `χ⁻¹`, and
suppose that at every point the theta integral over `U(I_a)` with datum `Φ`, `v` is `c` times the
integral over `U(V')` of the kernel with data `Ψ`, `Q₀`. Then `c'` times the class sum for `Φ`,
`stackedDetProd e η` is `c` times the integral for `Ψ`, `signedBlockDeterminantPoly f σW η`. Here
`stackedDetProd e η` is the product of the determinants of the `p × m` matrices `η τ i` stacked over
the variables `a × m`, and `signedBlockDeterminantPoly f σW η` the product of the `det (η τ i * y_τ)`, with `y_τ`
the block of `n × b` variables with both signs `+1`, and of powers of the determinants of the blocks
with both signs `-1`. The class sum `stdClassSum` runs over the double cosets of the finite points
of `U(I_a)` by the rational points and the integral points `stdLevel E a`, each weighted by the
inverse of its number of automorphisms. -/
lemma standardFrameDeterminantPoly_classSum (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (σW : m ⊕ l ≃ n) (W : Space E n (blockSigns σW))
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] [Nonempty a] :
    let Q₀ := standardFrameDeterminantPoly f σW e (ι := ι)
    ∀ v : PairFock E (blockSigns σW) (1 : a → ℤˣ),
      let c' := determinantCircleCoefficient σW e ι (fun τ ↦ card l - card (ι τ)) v
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) w) = ℓ w) →
        c' * ℓ (fockVectorOnPositiveColumns σW
            (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
          (2 * Real.pi)⁻¹ • ∫ θ : ℝ in 0..2 * Real.pi,
            ℓ (standardDeterminantCircleOrbit σW e ι (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) v (Circle.exp θ))) ∧
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∀ {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
        AreMatched ⊤ σ χ⁻¹ Φ Ψ →
      ∀ c : ℂ,
        (∀ y : G E (blockSigns σW),
          thetaIntegral W (stdSpace E a) α 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
            c * ∫ x : G E (blockSigns f), modKernel V' W α α 𝔪 Ψ Q₀ x y ∂V'.quotMeasure) →
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns σW)),
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            c * ∫ x : G E (blockSigns f),
              modKernel V' W α α 𝔪 Ψ (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure := by
  -- Both sides of the hypothesis are functionals of the real datum, so
  -- `standardFrameDeterminantPoly` moves it from `v`, `Q₀` to the products of
  -- determinants. The integral over `U(I_a)` is then a class sum.
  classical
  have h_match_real := standardFrameDeterminantPoly_circleMean_and_eval f σW e (ι := ι) rfl
  intro Q₀ v c'
  obtain ⟨h_mean, hc'⟩ := h_match_real v
  refine ⟨h_mean, ?_⟩
  intro 𝔪 α χ h_tame Φ Ψ h_matched c h_exchange η g
  -- The two functionals: `L (g * (y, 1))` of the real datum on the left and `ℓ'` of the polynomial
  -- on the right. `h_weight` is the instance that `pairWeil_integrated` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  let L := modDatumThetaFunctional (a := a) W α 1 Φ
  have hL (x : G E (blockSigns σW)) (w : PairFock E (blockSigns σW) 1) :
      L x w = thetaIntegral W (stdSpace E a) α 1 (modDatum W (stdSpace E a) 𝔪 Φ w) x :=
    modDatumThetaFunctional_apply W α 1 Φ x w
  -- A first-column block of an invertible matrix has a left inverse.
  have hΨ (y : Matrix n b 𝔪.ResidueRing) (hy : Ψ y ≠ 0) : HasLeftInv y := by
    obtain ⟨k, -, rfl⟩ := h_matched.supp_right y hy
    exact ⟨invFirstRows σ k, invFirstRows_mul_firstCols σ k⟩
  let ℓ' := modKernelIntegralForm V' W α α h_tame.1 hΨ g
  have hℓ' := modKernelIntegralForm_spec V' W α α h_tame.1 hΨ g
  have h_equivariant (y : GInf E (blockSigns σW))
      (z : GInf E (blockSigns σW) × GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) 1) :
      L (g * (y, 1)) (realPairWeil (fun τ ↦ card l - card (ι τ)) 0 z w) =
        L (g * (y * z.1, 1)) w := by
    simp [hL, modDatum, ← pairWeil_integrated W (stdSpace E a) α 1, thetaIntegral_pairWeil,
      mul_assoc]
  have h_match : c' * L (g * (1, 1)) (fockVectorOnPositiveColumns σW (stackedDetProd e η)) =
      (c • ℓ') (signedBlockDeterminantPoly f σW η) := by
    refine hc' (fun y ↦ L (g * (y, 1))) (c • ℓ') h_equivariant (fun y Q hQ ↦ ?_) η
    -- If `y` carries `Q₀` to `Q`, this is the hypothesis at `g * (y, 1)`.
    have h_translate (x : G E (blockSigns f)) :
        modKernel V' W α α 𝔪 Ψ Q₀ x (g * (y, 1)) = modKernel V' W α α 𝔪 Ψ Q x g := by
      simp [Q₀, modKernel, modDatum, ← hQ, ← pairWeil_integrated_right α α, ← pairTheta_mul]
    show L (g * (y, 1)) v = c * ℓ' Q
    rw [hL, h_exchange, hℓ']
    congr 1
    exact integral_congr_ae (.of_forall h_translate)
  rw [← integral_modKernel_stackedDetProd σW W σ e h_tame η h_matched g, ← hℓ']
  rw [hL, Prod.mk_one_one, mul_one] at h_match
  exact h_match

open scoped Classical in
/-- Explicit exchange of theta kernels with the positive definite standard partner `I_a`.
Let `W` have rank `n` and let `V'` have rank `b`, with `l` negative signs in each. The rank
relations are
`n = m + l = a + b = 2*l + 2*s₀`,
`m = p + a`, `b = p + l`, `a = b + 2*gap`, and `1 ≤ s₀`.
The equivalences `σW` and `f` identify the positive and negative blocks of `W` and `V'`;
`σ` orders the two partners' indices in `W`, and `e` orders the columns of the determinants.
The index `ι τ` counts the determinants at the place `τ`. The standard characters are
`υ ^ l` on `W` and `V'`, and `1` on `I_a`, with `υ = upsilonU1`.

The normalization multiplier `K` is positive. The comparison `κ` may be zero. It scales the
determinant-polynomial Fock vector to the circle mean of the real exchange datum when tested against
the invariant functionals using the displayed circle average. Every character `α` of weight
`-card (ι τ)` that is tamely ramified exactly at the places of `𝔪 ≠ 1`, with character `χ` of the
residue ring, has a number `c` with (a) and (b). (a) `c ≠ 0` and `‖c‖² = K * lValueProd 𝔪.places ν⁻¹ gap` for
`ν = α / υ ^ s₀`. Here `lValueProd 𝔪.places ν d`, for a character `ν`, is the norm factor
`(∏_{w ∣ 𝔪} Nw) ^ (d ^ 2)` times `∏_{1 ≤ z ≤ d} |L^S(z, ν)| ^ 2`, where `L^S(z, ν)` is the Euler
product at `z` of the base change of `ν` outside the places `S` of `𝔪` and their conjugates.
(b) For all matrices `η`, all `g` and all matched functions `Φ`, `Ψ` for `χ⁻¹` (`AreMatched`: for
invertible `k` modulo `𝔪` they vanish off the rows `a` of `k⁻¹` and the columns `b` of `k`
respectively, with `Φ = χ⁻¹ (det k) Ψ` there), set `rankCharacter = υ ^ l * α`.
Then `κ` times the class sum at level `stdLevel E a` of the kernel of `(W, I_a)` with characters
`rankCharacter`, `1` and data `Φ`, `stackedDetProd e η` (in the variables `a × n` through `σW`)
equals `c` times the integral over `U(V')` of the kernel of `(V', W)` with characters
`rankCharacter`, `rankCharacter` and data `Ψ`, `signedBlockDeterminantPoly f σW η`. The first polynomial is the product of the determinants of `η τ k` stacked over
the `a × m` matrix of variables; the second is the product of the `det (η τ k * y_τ)`, for `y_τ` the
`m × p` block of variables with positive signs, and of powers of the determinants of the `l × l`
blocks with negative signs. -/
theorem exists_twistedClassSum_comparison (σW : m ⊕ l ≃ n) (W : Space E n (blockSigns σW))
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {gap s₀ : ℕ} (hd : card a = card b + 2 * gap)
    (hs₀ : card n = 2 * card l + 2 * s₀) (hs₀_pos : 1 ≤ s₀)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ K > (0 : ℝ),
      ∃ v : PairFock E (blockSigns σW) (1 : a → ℤˣ),
      let κ := determinantCircleCoefficient σW e ι (fun τ ↦ card l - card (ι τ)) v
      IsSchwartzVector v ∧
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) w) = ℓ w) →
        κ * ℓ (fockVectorOnPositiveColumns σW
            (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
          (2 * Real.pi)⁻¹ • ∫ θ : ℝ in 0..2 * Real.pi,
            ℓ (standardDeterminantCircleOrbit σW e ι (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) v (Circle.exp θ))) ∧
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of `c`
        c ≠ 0 ∧ ‖c‖ ^ 2 = K *
          lValueProd 𝔪.places (α / upsilonU1 ^ s₀)⁻¹ gap ∧
        -- (b) the class sum for `I_a` against the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns σW))
          (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          κ * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W (upsilonU1 ^ card l * α) 1 𝔪 Φ
                (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h) =
            c * ∫ x : G E (blockSigns f),
              modKernel V' W (upsilonU1 ^ card l * α) (upsilonU1 ^ card l * α) 𝔪 Ψ
                (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure := by
  -- The exchange identity for the polynomial `Q₀` gives the positive scale, the real datum
  -- `v` and coefficient `c`. The class-sum lemma moves it to the products of determinants,
  -- at the cost of the factor `κ`.
  classical
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  have h_neg : negCount (blockSigns σW) = card l := by simp [negCount]
  have h_nonempty : Nonempty a := card_pos_iff.1 (by omega)
  let Q₀ := standardFrameDeterminantPoly f σW e (ι := ι)
  have h_transfer := standardFrameDeterminantPoly_classSum f V' σ e σW W ι
  obtain ⟨K, hK, v, hv, h_exch⟩ :=
    exchange_identity W (stdSpace E a) V' σ (by simp [negCount]) hd
      (μ := fun τ : InfinitePlace E ↦ card (ι τ) + s₀) ⟨by omega, fun τ ↦ by omega⟩
      fun k : ℕ ↦ fockMoment_polyVector_ne_top k Q₀
  obtain ⟨h_mean, h_transfer_eq⟩ := h_transfer v
  refine ⟨K, hK, v, hv, h_mean, fun {𝔪 α χ} hα ↦ ?_⟩
  set ν : AutChar E := α / upsilonU1 ^ s₀ with hν
  have h_tame_inv : IsTameFor 𝔪 ν⁻¹ (fun τ : InfinitePlace E ↦ card (ι τ) + s₀) χ⁻¹ := by
    rw [hν, inv_div, div_eq_inv_mul]
    simpa [Pi.add_def, Pi.neg_def] using hα.inv.mul (hasWeight_upsilonU1_pow s₀)
  obtain ⟨c, hc_ne, hc_norm, hc⟩ := h_exch 𝔪 ν⁻¹ χ⁻¹ h_tame_inv
  refine ⟨c, hc_ne, hc_norm, fun η g Φ Ψ h_matched ↦ ?_⟩
  -- In the exchange identity `W` and `V'` have the character `rankCharacter = υ ^ l α`, and `I_a` has `1`.
  set rankCharacter : AutChar E := upsilonU1 ^ card l * α with hγ
  have h_tame : IsTameFor 𝔪 rankCharacter (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ := by
    rw [hγ, mul_comm]
    simpa [Pi.add_def, neg_add_eq_sub] using hα.mul (hasWeight_upsilonU1_pow (card l))
  have h_rank : rankTwist ν⁻¹⁻¹ n = rankCharacter := by
    rw [inv_inv, rankTwist, show card n / 2 = s₀ + card l by omega, pow_add, ← mul_assoc, hν,
      div_mul_cancel, mul_comm]
  have h_split : (1 : AutChar E).spaceChar (card a) * rankCharacter.spaceChar (card b) = ν⁻¹.baseChange⁻¹ := by
    rw [← map_inv, ← spaceChar_rankTwist (n := n) ⟨card l + s₀, by omega⟩, h_rank, h_card]
    simp [AutChar.spaceChar, pow_add, mul_comm (υ ^ card a)⁻¹, mul_assoc]
  have h_exchange (y : G E (blockSigns σW)) :
      thetaIntegral W (stdSpace E a) rankCharacter 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
        c * ∫ x : G E (blockSigns f), modKernel V' W rankCharacter rankCharacter 𝔪 Ψ Q₀ x y ∂V'.quotMeasure := by
    simpa only [h_rank, modKernel] using hc 1 rankCharacter h_split Φ Ψ h_matched y
  exact h_transfer_eq h_tame h_matched c h_exchange η g

omit [WeilData E] in
/-- With no rows to stack, the determinant polynomial on the positive columns is the product
of the standard determinants at the infinite places. -/
lemma renameRowsCols_stackedDetProd_emptyRows (k : InfinitePlace E → ℕ) :
    renameRowsCols id (⇑(Equiv.sumEmpty a Empty) ∘ Sum.inl)
      (stackedDetProd (Equiv.emptySum Empty a)
        (0 : (τ : InfinitePlace E) → Fin (k τ) → Matrix Empty a ℂ)) =
      ∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ := by
  simp [stackedDet, ← Matrix.det_reindex_self (.emptySum Empty a), Matrix.det_apply,
    variableMinor, stackedDetProd]

omit [WeilData E] in
omit [WeilData E] [DecidableEq n] [Fintype b] [DecidableEq b] in
/-- For `b` empty the polynomial `signedBlockDeterminantPoly` is `1`, being a product of empty determinants. -/
lemma signedBlockDeterminantPoly_of_isEmpty [IsEmpty b] (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    signedBlockDeterminantPoly f σW η = 1 := by
  have hp : IsEmpty p := Function.isEmpty (f ∘ Sum.inl)
  have hl : IsEmpty l := Function.isEmpty (f ∘ Sum.inr)
  simp [signedBlockDeterminantPoly, pairedDetProd, variableMinor, Matrix.det_isEmpty]

/-- Let `V'`, `W` be hermitian spaces over the CM field `E` with signs `t`, `s` at the infinite
places, and let `V'` have rank zero. The theta kernel `modKernel` of `(V', W)` twisted by the
characters `α`, `β` of the norm-one ideles, for the constant function `1` modulo `𝔪` and the
constant polynomial `1`, takes the value `α (det g)` at `(x, g)`: the theta series is a sum over
the zero space. -/
lemma modKernel_one_of_isEmpty [IsEmpty b] {t : b → ℤˣ} {s : n → ℤˣ} (V' : Space E b t)
    (W : Space E n s) (α β : AutChar E) (𝔪 : Modulus E) (x : G E t) (g : G E s) :
    modKernel V' W α β 𝔪 1 1 x g = α.val g.det := by
  obtain rfl : x = 1 := Subsingleton.eq_one x
  have h_triv : G.onHom ((1 : G E t), g) = 1 := Subsingleton.eq_one _
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  have h_char : pairChar α β ((1 : G E t), g) = (α.val g.det : ℂ) := by
    simp [pairChar, h_coe]
  -- The datum is the vacuum, and the only lattice vector is `0`.
  have h_vac : (V'.hom W).vacElem 0 = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta, funext_iff, Fintype.prod_empty]
  simp [modKernel, modDatum, pairTheta, pairWeil, h_triv, h_vac, Modulus.liftFn_one,
    schrodingerOp_boxIndicator, Modulus.isConjDisjoint_places]

/-- For a space `V'` of rank zero, the signed-block polynomial is constant and the theta integral
over `U(V')` gives the character `α` evaluated at the determinant of `g`.
This generalises `integral_modKernel_signedBlockDeterminantPoly_of_isEmpty`. -/
lemma integral_modKernel_signedBlockDeterminantPoly_eq_char_of_isEmpty
    [IsEmpty b] {s : n → ℤˣ} (W : Space E n s)
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (σW : m ⊕ l ≃ n) {𝔪 : Modulus E}
    (α β : AutChar E) {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E s) :
    ∫ x : G E (blockSigns f), modKernel V' W α β 𝔪 1 (signedBlockDeterminantPoly f σW η) x g
      ∂V'.quotMeasure = α.val g.det := by
  calc
    _ = (α.val g.det : ℂ) * ∫ _ : G E (blockSigns f), (1 : ℂ) ∂V'.quotMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simpa only [signedBlockDeterminantPoly_of_isEmpty, mul_one] using
        modKernel_one_of_isEmpty V' W α β 𝔪 x g
    _ = _ := by rw [V'.integral_one_quotMeasure_of_isEmpty, mul_one]

end Exchange

end ExplicitMatching

end
