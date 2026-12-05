module

public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import New.LowerBound.RegularFamily.SelmerHypothesesData
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryPrimes -- shake: keep
public import KeyTheorems.Exchange.DefiniteClassSums
public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import New.ThetaLift.Kernels.DefiniteKernelSize
public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import KeyTheorems.GoodTwists.Periods.DeterminantKernel
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import New.AutomorphicForm.Levels.ExchangeModuli

/-!
# L-values of a pair as integral measures, and avatars of tame characters

For a critical pair `pair`, with character `ν` of U(1) and point `z`, the ratios of
`L(z, (ν ϑ)⁻¹)` as `ϑ` runs over tame characters are interpolated by integral measures over `ℂ`.
The passage to the `p`-adic form is in `New.LowerBound.RegularFamily.Twisting.LValueSystems`.

* `ClassField.CriticalPair.criticalTwistMeasure_spec` selects between the interpolation
  at `z ≥ 2` from the algebraic part (`isTwistMeasure_of_mul_L`) and the interpolation
  at `z = 1` from a determinant period (`isTwistMeasure_detPeriodMeasure`).
* `GoodTwists.Selmer.exists_tameChar_invAvatar_eq`: an anticyclotomic Galois character of auxiliary
  modulus that is trivial above `p` is the `p`-adic avatar of the inverse of a tame character
  (`ClassField.TameChar.invAvatar`).

A `ClassField.TameChar` is a weight-zero character of U(1) with residue characters supported on
a finite set `Q` of places. A `ClassField.Twist` has nontrivial residue character at every place
of `Q`. An integral measure (`ClassField.TameChar.IsIntegralMeasure`) evaluates such characters
at a fixed finite set of points for each `Q`, with coefficients integral away from the norm of `Q`.
The ratio `ClassField.CriticalPair.ratio` omits the Euler factors at the allowed places and their
conjugates, and in the twisted numerator also at the places of `Q` and their conjugates.

## Relation to the literature
Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
relations. The form proved here concerns tame anticyclotomic twists of a fixed modulus, and the
elements are integral at every prime away from it at once. At integers from 2 on, the element is the
squared norm of a theta lift from U(1); at 1 it is a theta period on U(2) times its conjugate and
gives the squared value. Adding a place multiplies the element by Euler factors. Source: N. Katz,
p-adic L-functions for CM fields, Invent. Math. 49 (1978); construction as theta elements:
Bertolini, Darmon, Invent. Math. 126 (1996), adelic form Chida, Hsieh, J. reine angew. Math. 741
(2018); Euler factor: Tamagawa, Ann. of Math. 77 (1963).
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open PoincareMap

open New Matrix Finset Complex Rows WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary

namespace ClassField.CriticalPair

open scoped Classical in
/-- The properties of a family `F` of values, one for each tame character, by which it interpolates
ratios of twisted and untwisted `L`-values (`pair.ratio`). The set `I` holds the exponents of the
inverse Euler factors that a new place in the modulus contributes. At a twist the ratio occurs to
the power `m + 1`, times the `m`-th power of the norm of the modulus. Formerly
`New.Data.CriticalPair.IsTwistMeasure`. -/
structure IsTwistMeasure
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper) (I : Finset ℕ) (m : ℕ)
    (F : TameChar E level → ℂ) :
  Prop where
  /-- The value at the trivial character is not zero. -/
  apply_one_ne_zero : F ClassField.TameChar.one ≠ 0
  /-- At each modulus, `F` is evaluation on one combination of points whose coefficients are
  integral at every prime that does not divide the norm of the modulus. -/
  isIntegralMeasure : ∀ ϑ : TameChar E level, ϑ.IsIntegralMeasure F
  /-- Adding a place `v` to the modulus multiplies `F` by the inverse Euler factors at `v` with
  the exponents in `I`. -/
  apply_insert : ∀ (ϑ ϑ' : TameChar E level) (v : FinPlace E), v ∉ ϑ.Q → ϑ'.Q = insert v ϑ.Q →
    ϑ'.toAutChar = ϑ.toAutChar → ϑ'.tamePart = ϑ.tamePart →
    F ϑ' = F ϑ * ∏ l ∈ I, ∏ ε : ℤˣ,
      (1 - (pair.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ l)
  /-- At a twist, `F` is its value at the trivial character times the `m`-th power of the norm of
  the modulus and the `(m + 1)`-th power of the ratio. -/
  apply_twist : ∀ ϑ : Twist E level, F ϑ = F ClassField.TameChar.one * (ϑ.normQ ^ m * pair.ratio ϑ.toTameChar ^ (m + 1))

open scoped Classical in
/-- Inserting a new place into the tame support multiplies the inverse-character
L-value by the two reciprocal Euler factors for the place and its conjugate.
This is the L-value calculation used to interpolate the integral algebraic part. -/
lemma L_inv_insert
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper}
    {ϑ ϑ' : TameChar E level} {v : FinPlace E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar)
    (hv_allowed : v ∉ allowed) (hstar_allowed : star v ∉ allowed) (hz : 2 ≤ pair.z) :
    (pair.character * ϑ'.toAutChar)⁻¹.L (allowed ∪ ϑ'.Q) pair.z =
      (pair.character * ϑ.toAutChar)⁻¹.L (allowed ∪ ϑ.Q) pair.z *
        ∏ ε : ℤˣ, (1 - (pair.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val /
          v.q ^ pair.z) := by
  have hv_star' : star v ∉ ϑ'.Q := ϑ'.star_notMem v (by simp [hQ])
  have hv_star : star v ∉ ϑ.Q := fun h_mem ↦ hv_star' (by simp [hQ, h_mem])
  have at_star :
      (pair.character * ϑ.toAutChar).baseChange.atUniformizer (star v) =
        ((pair.character * ϑ.toAutChar).baseChange.atUniformizer v)⁻¹ := by
    apply (pair.hasWeight.mul ϑ.hasWeight).atUniformizer_star
    · simp [pair.tamePart_eq_one v hv_allowed, ϑ.tamePart_eq_one v hv]
    · simp [pair.tamePart_eq_one (star v) hstar_allowed, ϑ.tamePart_eq_one (star v) hv_star]
  let φ := (pair.character * ϑ.toAutChar)⁻¹.baseChange.finPart
  let S (Q : Finset (FinPlace E)) : Set (FinPlace E) :=
    (allowed ∪ ↑Q).conjClosure
  simp_rw [hχ, AutChar.L]
  -- Setting the coefficients at `{v, star v}` to zero multiplies the Euler product by the two
  -- inverse Euler factors.
  obtain ⟨-, -, h_erase⟩ := eulerProd_erase
    (pair.hasWeight.mul ϑ.hasWeight).inv.isHeckeOfType.norm_heckeCoeff_le {v, star v}
  have h_coeff : heckeCoeff φ (S ϑ'.Q) = Set.indicator {v, star v}ᶜ (heckeCoeff φ (S ϑ.Q)) := by
    -- The places removed for `ϑ'` are those for `ϑ` together with `v` and `star v`.
    simp [φ, S, funext_iff, heckeCoeff, Set.indicator, hQ]
    grind [star_star]
  have h_factors :
      ∏ w ∈ {v, star v}, (1 - heckeCoeff φ (S ϑ.Q) w * (w.q : ℂ) ^ (-(pair.z : ℂ))) =
        ∏ ε : ℤˣ, (1 - (pair.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^
          pair.z) := by
    simp_all [φ, S, HeckeChar.atUniformizer, heckeCoeff, cpow_neg, Ne.symm]
    grind
  rw [h_coeff, ← h_factors]
  simpa [φ, S] using h_erase pair.z (mod_cast hz)

/-- The product of the tame parts is trivial outside the allowed places of the
critical pair and the modulus of the twist. Formerly
`New.Data.CriticalPair.tamePart_mul_tamePart_apply_eq_one_of_notMem`. -/
lemma mul_tamePart_eq_one_off_union {E : Type} [Field E] [CMType E]
    {allowed : Set (FinPlace E)} {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E level) :
    ∀ w ∉ allowed ∪ (ϑ.Q : Set (FinPlace E)), (pair.tamePart * ϑ.tamePart) w = 1 := by
  intro w hw
  change pair.tamePart w * ϑ.tamePart w = 1
  rw [pair.tamePart_eq_one w (fun h ↦ hw (.inl h)), ϑ.tamePart_eq_one w (fun h ↦ hw (.inr h)),
    one_mul]

/-- For `pair = (ν, z)` a critical pair with `ν = pair.character` of weight `-c`, where `c = pair.negWeight`,
and `ϑ` a tame character, `ν ϑ υ` has weight `-(c - 1)` and the product of the tame parts of `ν`
and `ϑ` as tame part. Here `υ = upsilonU1` is the restriction to the norm-one ideles of the fixed
splitting Hecke character of `E`. Formerly
`New.Data.CriticalPair.hasWeight_mul_upsilonU1`. -/
lemma hasWeight_mul_upsilonU1
    {E : Type} [Field E] [CMType E] [WeilData E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E level) :
    (pair.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight
      (fun τ : NumberField.InfinitePlace E ↦ -((pair.negWeight τ - 1 : ℕ) : ℤ)) (pair.tamePart * ϑ.tamePart) := by
  have h_one_le (τ : NumberField.InfinitePlace E) : 1 ≤ pair.negWeight τ := pair.z_mem.1.trans (pair.le_negWeight τ)
  exact ((pair.hasWeight.mul ϑ.hasWeight).mul_upsilonU1_pow 1).of_weight_eq (by grind [add_zero])

open scoped Classical in
/-- Inserting a place into the modulus multiplies the rank-two determinant
period by its local q-Pochhammer factor. The modulus before insertion contains
exactly the allowed places and the support of the tame character. Formerly
`New.Data.CriticalPair.detPeriod_mul_upsilonU1_insert`. -/
lemma detPeriod_mul_upsilonU1_insert
    {E : Type} [Field E] [CMType E] [WeilData E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper}
    {ϑ ϑ' : TameChar E level} {v : FinPlace E} {𝔪 𝔪' : Modulus E}
    (h_support : 𝔪.places = allowed ∪ (ϑ.Q : Set (FinPlace E)))
    (hv : v ∉ 𝔪.places) (h_places : 𝔪'.places = insert v 𝔪.places)
    (hχ : ϑ'.toAutChar = ϑ.toAutChar) (hψ : ϑ'.tamePart = ϑ.tamePart) :
    detPeriod (Fin 2) (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1)
        (fun τ ↦ pair.negWeight τ - 1) 𝔪' (pair.tamePart * ϑ'.tamePart) =
      SiegelWeil.qPochhammer v.q 2
          ((pair.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ *
        detPeriod (Fin 2) (pair.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ ↦ pair.negWeight τ - 1) 𝔪 (pair.tamePart * ϑ.tamePart) := by
  have h_off : ∀ w ∉ 𝔪.places, (pair.tamePart * ϑ'.tamePart) w = 1 := by
    simpa only [h_support, hψ] using mul_tamePart_eq_one_off_union pair ϑ
  simpa only [hχ, hψ, Fintype.card_fin] using
    detPeriod_insert (n := Fin 2) (h := hasWeight_mul_upsilonU1 pair ϑ') h_off v hv h_places

end ClassField.CriticalPair

namespace CyclotomicTower.Parameters

/-- The rank-two kernel scale for the square of the primary level and the
determinant powers given by the negative weights. Formerly
`New.Data.CriticalPair.detPeriodScale`. -/
noncomputable def rankTwoDetPeriodKernelScale
    (P : Parameters) (s level : ℕ) (weight : NumberField.InfinitePlace (P.E s) → ℕ) : ℂ :=
  modKernelScaleAt P s (level ^ 2) ((∑ τ, (weight τ - 1)) * 2) (Fin 2) (Fin 2)

end CyclotomicTower.Parameters

namespace ClassField.CriticalPair

/-- A local integrality bound for the scaled determinant kernel on integral points
makes the squared determinant period an integral measure after clearing the class stabilizers.
Formerly `detPeriodScale_spec` supplied the local bound from the kernel scale of the tower. -/
lemma isIntegralMeasure_norm_sq_scaled_detPeriod
    {E : Type} [Field E] [CMType E] [WeilData E] {level groupOrder : ℕ}
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper)
    (modulus : TameChar E level → Modulus E) {scale : ℂ}
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace E)))
    (h_same : ∀ ϑ ϑ', ϑ'.Q = ϑ.Q → modulus ϑ' = modulus ϑ)
    (h_aut : ∀ x : Gf E (Fin 2), Nat.card (classAut stdRatPoints (stdLevel E (Fin 2)) x) ∣ groupOrder)
    (h_kernel : ∀ (ϑ : TameChar E level) {p : ℕ} [Fact p.Prime] [PadicPlace p],
      p.Coprime ϑ.normQ → ∀ g ∈ integralAbove (Fin 2) p,
        ‖ιₚ (scale * detKernel (Fin 2)
          (pair.character * (ClassField.TameChar.one : TameChar E level).toAutChar * upsilonU1 ^ 1)
          (fun τ ↦ pair.negWeight τ - 1) (modulus ϑ) (Pi.single 1 1) g)‖ ≤ 1)
    (ϑ : TameChar E level) :
    ϑ.IsIntegralMeasure fun ϑ' : TameChar E level ↦
      ‖groupOrder * scale *
        detPeriod (Fin 2) (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1)
          (fun τ ↦ pair.negWeight τ - 1) (modulus ϑ') (pair.tamePart * ϑ'.tamePart)‖ ^ 2 := by
  classical
  let c (τ : NumberField.InfinitePlace E) : ℕ := pair.negWeight τ - 1
  have weight (ϑ' : TameChar E level) :
      (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·) (pair.tamePart * ϑ'.tamePart) :=
    ClassField.CriticalPair.hasWeight_mul_upsilonU1 pair ϑ'
  let g (x : StdClasses (stdLevel E (Fin 2)) × GL (Fin 2) (modulus ϑ).ResidueRing) :
    Gf E (Fin 2) :=
    x.1.out * (Rows.liftMod x.2).1
  let θ : Gf E (Fin 2) → ℂ :=
    detKernel (Fin 2)
      (pair.character * (ClassField.TameChar.one : TameChar E level).toAutChar *
        upsilonU1 ^ 1) c (modulus ϑ) (Pi.single 1 1)
  -- The point of the measure at `x` is `det (g x)`; its coefficient is `groupOrder` over
  -- the order of the automorphism group of the class, times `scale * θ`.
  let coeff (x : StdClasses (stdLevel E (Fin 2)) × GL (Fin 2) (modulus ϑ).ResidueRing) :
    ℂ :=
    groupOrder / Nat.card (classAut stdRatPoints (stdLevel _ (Fin 2)) x.1.out) *
      (scale * θ (g x))
  have h_coeff : ∀ x, coeff x ∈ Seesaw.integralAway ϑ.normQ := by
    refine fun x ↦ mul_mem ?_ fun pair _ hp j ↦ ?_
    · exact Seesaw.div_mem_integralAway ((h_aut x.1.out).mul_right (_ ^ 0))
    -- Move `g x` by a rational point until it is integral at `p`.
    obtain ⟨r, hr, -⟩ := exists_mul_mem_integralAbove pair (g x) 1
    simp_rw [θ, ← detKernel_stdEmbFin_mul _ r (g x)]
    let _ : PadicPlace pair := ⟨j⟩
    exact h_kernel ϑ hp _ hr
  have h_twist (μ : AutChar E) (x : Gf E (Fin 2)) :
      detKernel (Fin 2) (pair.character * μ * upsilonU1 ^ 1) c (modulus ϑ) (Pi.single 1 1) x =
        μ.1 (detFin 1 x) * θ x := by
    simp [θ, detKernel, modKernel_twist]
    ac_rfl
  -- So the period at a character of modulus `ϑ.Q` is a sum of multiples of its values.
  have h_period (ϑ' : TameChar E level) (hQ : ϑ'.Q = ϑ.Q) :
      detPeriod (Fin 2) (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1) c (modulus ϑ')
        (pair.tamePart * ϑ'.tamePart) =
        stdClassSum (stdLevel E (Fin 2)) fun x ↦ ∑ y :
          GL (Fin 2) (modulus ϑ).ResidueRing,
          ϑ'.toAutChar.1 (detFin 1 (x * (liftMod y).1)) * θ (x * (liftMod y).1) := by
    have h_weight : (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·)
      (pair.tamePart * ϑ'.tamePart) := weight ϑ'
    rw [h_same ϑ ϑ' hQ]
    simp_rw [← h_twist]
    refine detPeriod_eq_stdClassSum_sum (hα := h_weight) fun w hw ↦ ?_
    exact ClassField.CriticalPair.mul_tamePart_eq_one_off_union pair ϑ' w
      (by simpa only [h_support ϑ, hQ] using hw)
  refine ClassField.TameChar.IsIntegralMeasure.norm_sq ϑ
    ⟨_, inferInstance, fun x ↦ detFin 1 (g x), coeff, h_coeff, fun ϑ' hQ ↦ ?_⟩
  simp [↓h_period ϑ' hQ, coeff, g, c, classSum, mul_sum, Fintype.sum_prod_type, Rat.smul_def,
    division_def, ↓finsum_eq_sum_of_fintype]
  ac_rfl

/-- For a ramified critical pair, the nonzero rank-two determinant period
of each full tame twist has squared norm proportional to the product of the
partial (L)-value and the norms of the omitted places. The positive
proportionality constant is independent of the twist. Formerly
`New.Data.CriticalPair.exists_pos_mul_norm_detPeriod_sq_eq_lValueProd`. -/
lemma exists_pos_mul_norm_detPeriod_sq_eq_lValueProd
    {E : Type} [Field E] [CMType E] [WeilData E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper} (h_ram : pair.IsRamified)
    (modulus : TameChar E level → Modulus E)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace E)))
    (h_nonempty : ∀ ϑ, Nonempty ↑(modulus ϑ).places)
    (h_disjoint : ∀ ϑ : TameChar E level, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    ∃ C > (0 : ℝ), ∀ ϑ : Twist E level,
      let Λ := detPeriod (Fin 2) (pair.character * ϑ.toAutChar * upsilonU1 ^ 1)
        (fun τ ↦ pair.negWeight τ - 1) (modulus ϑ.toTameChar) (pair.tamePart * ϑ.tamePart)
      Λ ≠ 0 ∧ C * ‖Λ‖ ^ 2 =
        Exchange.lValueProd (allowed ∪ ϑ.Q) (pair.character * ϑ.toAutChar)⁻¹ 1 := by
  obtain ⟨C, hC, periodInv⟩ := Exchange.exists_pos_stdDetClassSumReciprocal_spec E even_two
    (fun τ ↦ pair.negWeight τ - 1)
  refine ⟨C, hC, fun ϑ ↦ ?_⟩
  let c (τ : NumberField.InfinitePlace E) := pair.negWeight τ - 1
  let α := pair.character * ϑ.toAutChar * upsilonU1 ^ 1
  let ψ := pair.tamePart * ϑ.tamePart
  let 𝔪 := modulus ϑ.toTameChar
  set Λ := detPeriod (Fin 2) α c 𝔪 ψ
  change Λ ≠ 0 ∧ _
  let γ := Exchange.stdDetClassSumReciprocal E (m := 2) c α (𝔪.charOfTamePart ψ)
  have h_tame : Exchange.IsTameFor 𝔪 α (fun τ ↦ -c τ) (𝔪.charOfTamePart ψ) := by
    refine ⟨h_nonempty ϑ.1, ψ, hasWeight_mul_upsilonU1 pair ϑ.1, fun w ↦ ?_, rfl⟩
    have h_twist : ϑ.tamePart w ≠ 1 ↔ w ∈ ϑ.Q :=
      ⟨fun h ↦ not_not.mp fun hw ↦ h (ϑ.tamePart_eq_one w hw), ϑ.tamePart_ne_one w⟩
    have h_fixed (h : pair.tamePart w ≠ 1) : ϑ.tamePart w = 1 :=
      ϑ.tamePart_eq_one w (fun hw ↦ Set.disjoint_left.1 (h_disjoint ϑ.1) ((h_ram w).1 h) hw)
    change (pair.tamePart * ϑ.tamePart) w ≠ 1 ↔ w ∈ (modulus ϑ.1).places
    rw [Pi.mul_apply, h_support, Set.mem_union, ← h_ram w, Finset.mem_coe, ← h_twist]
    by_cases hw : pair.tamePart w = 1
    · simp [hw]
    · simp [hw, h_fixed hw]
  obtain ⟨norm_γ, eq_γ⟩ := periodInv h_tame
  change ‖γ‖ ^ 2 = _ at norm_γ
  have h_inv : γ * Λ = 1 := eq_γ 1
  have h_norm : ‖γ‖ * ‖Λ‖ = 1 := by rw [← norm_mul, h_inv, norm_one]
  have h_sq : ‖γ‖ ^ 2 =
      C / Exchange.lValueProd (allowed ∪ ϑ.Q) (pair.character * ϑ.toAutChar)⁻¹ 1 := by
    simpa [α, 𝔪, h_support, inv_mul_cancel_comm] using norm_γ
  grind [norm_zero]

/-- The squared norm of the rank-two determinant period scaled by the
kernel scale and the supplied group order. Formerly
`New.Data.CriticalPair.detPeriodMeasure`. -/
noncomputable def detPeriodMeasure
    {P : Parameters} {s level : ℕ} {allowed : Set (FinPlace (P.E s))}
    {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) (primary groupOrder : ℕ)
    (modulus : Modulus (P.E s)) (ϑ : TameChar (P.E s) level) : ℂ :=
  ‖groupOrder * P.rankTwoDetPeriodKernelScale s primary pair.negWeight *
    detPeriod (Fin 2) (pair.character * ϑ.toAutChar * upsilonU1 ^ 1)
      (fun τ ↦ pair.negWeight τ - 1) modulus (pair.tamePart * ϑ.tamePart)‖ ^ 2

open scoped Classical in
/-- A nonzero scale that makes the squared rank-two determinant period integral gives
the twist measure at critical point one. The insertion exponents are zero and one,
and the measure interpolates squared ratios. Formerly `isTwistMeasure_detPeriodMeasure`
used the kernel scale and group order of the arithmetic family. -/
theorem isTwistMeasure_of_scaled_detPeriod
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ} {allowed : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper} (h_ram : pair.IsRamified)
    (hz : pair.z = 1) (h_allowed : allowed.Finite)
    (modulus : TameChar E level → Modulus E) {scale : ℂ} (h_scale : scale ≠ 0)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace E)))
    (h_nonempty : ∀ ϑ, Nonempty ↑(modulus ϑ).places)
    (h_disjoint : ∀ ϑ : TameChar E level, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    let Λ (ϑ : TameChar E level) :=
      detPeriod (Fin 2) (pair.character * ϑ.toAutChar * upsilonU1 ^ 1) (fun τ ↦ pair.negWeight τ - 1)
        (modulus ϑ) (pair.tamePart * ϑ.tamePart)
    (∀ ϑ : TameChar E level, ϑ.IsIntegralMeasure (fun ϑ' ↦ ‖scale * Λ ϑ'‖ ^ 2)) →
    pair.IsTwistMeasure {0, 1} 1 (fun ϑ ↦ ‖scale * Λ ϑ‖ ^ 2) := by
  intro Λ h_measure
  obtain ⟨C, hC, h_period⟩ :=
    exists_pos_mul_norm_detPeriod_sq_eq_lValueProd h_ram modulus h_support h_nonempty h_disjoint
  have Λ_twist (ϑ : Twist E level) : Λ ϑ.1 ≠ 0 ∧ C * ‖Λ ϑ.1‖ ^ 2 =
      Exchange.lValueProd (allowed ∪ ϑ.Q) (pair.character * ϑ.toAutChar)⁻¹ 1 :=
    h_period ϑ
  refine ⟨?_, h_measure, fun ϑ ϑ' v hv hQ hχ hψ ↦ ?_, fun ϑ ↦ ?_⟩
  · have h_ne_zero : Λ ClassField.TameChar.one ≠ 0 := (Λ_twist 1).1
    simp [h_scale, h_ne_zero]
  · -- The squared norm of `(1 - X) * (1 - v.q * X)` is the stated product of inverse Euler factors.
    have h_allowed_v : v ∉ allowed := fun ha ↦
      Set.disjoint_left.1 (h_disjoint ϑ') ha (show v ∈ ϑ'.Q by simp [hQ])
    have h_notMem : v ∉ (modulus ϑ).places := by
      simp [h_support, h_allowed_v, hv]
    have h_places : (modulus ϑ').places = insert v (modulus ϑ).places := by
      ext w
      simp only [h_support, hQ, Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
      tauto
    have h_period : Λ ϑ' = SiegelWeil.qPochhammer v.q 2
        ((pair.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ * Λ ϑ :=
      ClassField.CriticalPair.detPeriod_mul_upsilonU1_insert
        (h_support ϑ) h_notMem h_places hχ hψ
    simp [h_period, ↓← mul_conj', AutChar.frobValue, AutChar.spaceChar, ← ofReal_pow,
      prod_range, inv_eq_conj, prod_mul_distrib, -HeckeChar.atUniformizer_apply]
    ring
  · -- Compare `Λ_twist` at `ϑ` and at `1`: the two values of `lValueProd` differ by the factor
    -- in `lValueProd_eq_mul_prod_ratio_sq`, and `C ≠ 0` cancels.
    have h_sq : (‖Λ ϑ.1‖ : ℂ) ^ 2 =
        ‖Λ ClassField.TameChar.one‖ ^ 2 * (ϑ.normQ * pair.ratio ϑ.toTameChar ^ 2) := by
      have h_ratio : Exchange.lValueProd (allowed ∪ ϑ.Q)
          (pair.character * ϑ.toAutChar ^ (1 : ℤˣ).val)⁻¹ pair.z = ϑ.normQ ^ pair.z ^ 2 *
            (Exchange.lValueProd allowed pair.character⁻¹ pair.z *
              ∏ k ∈ Icc 1 pair.z, (pair.lowerPoint k).ratio ϑ.1 1 ^ 2) :=
        ClassField.CriticalPair.lValueProd_eq_mul_prod_ratio_sq pair 1 ϑ.toTameChar h_allowed (h_disjoint ϑ.toTameChar)
      have hC_ne : C ≠ 0 := hC.ne'
      have h_one : C * ‖Λ ClassField.TameChar.one‖ ^ 2 = _ := (Λ_twist 1).2
      have h_ϑ := (Λ_twist ϑ).2
      -- With `z = 1` the product has one factor, the square of the ratio; divide by `C` after
      -- casting the identities for `ϑ` and `1` to `ℝ`.
      simp [ClassField.CriticalPair.ratio, ClassField.CriticalPair.lowerPoint, hz,
        Twist.toAutChar_one, Twist.Q_one] at h_ratio h_one h_ϑ ⊢
      norm_cast at *
      apply mul_left_cancel₀ hC_ne
      rw [h_ϑ, h_ratio, ← h_one]
      ring
    simp only [norm_mul, mul_pow, ofReal_mul, pow_one, h_sq]
    ring

/-- `F` interpolates the partial critical `L`-values with a single nonzero factor,
takes nonnegative values, and is an integral measure at each tame modulus. -/
structure IsIntegralLValueMeasure
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper) (F : TameChar E level → ℂ) : Prop where
  /-- The same nonzero complex factor applies to every tame character. -/
  interpolates : ∃ A : ℂ, A ≠ 0 ∧ ∀ ϑ,
    F ϑ = A * (pair.character * ϑ.toAutChar)⁻¹.L (allowed ∪ ϑ.Q) pair.z
  /-- The values are fixed by taking the complex norm. -/
  norm_eq : ∀ ϑ, (‖F ϑ‖ : ℂ) = F ϑ
  /-- At each modulus the values come from one integral measure. -/
  isIntegralMeasure : ∀ ϑ : TameChar E level, ϑ.IsIntegralMeasure F

open scoped Classical in
/-- A nonnegative integral measure proportional to the partial `L`-values
at a critical point at least two interpolates their norm ratios. At a new place
and its conjugate the two omitted Euler factors have exponent `pair.z`. -/
theorem isTwistMeasure_of_mul_L
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper}
    (hz : 2 ≤ pair.z) (h_allowed : allowed.Finite)
    (h_disjoint : ∀ (ϑ : TameChar E level) (v : FinPlace E),
      v ∈ ϑ.Q → v ∉ allowed ∧ star v ∉ allowed)
    {F : TameChar E level → ℂ} (h_measure : pair.IsIntegralLValueMeasure F) :
    pair.IsTwistMeasure {pair.z} 0 F := by
  obtain ⟨⟨A, hA, h_value⟩, h_abs, h_measure⟩ := h_measure
  have h_one : F TameChar.one = A * pair.character⁻¹.L allowed pair.z := by
    simpa [show (TameChar.one : TameChar E level).toAutChar = 1 from rfl,
      show (TameChar.one : TameChar E level).Q = ∅ from rfl] using h_value TameChar.one
  have h_ne : F TameChar.one ≠ 0 := by
    rw [h_value, pair.L_inv_mul]
    exact mul_ne_zero hA (pair.L_mul_ne_zero TameChar.one h_allowed)
  refine ⟨h_ne, h_measure, fun ϑ ϑ' v hv hQ hχ _ ↦ ?_, fun ϑ ↦ ?_⟩
  · have hv_Q : v ∈ ϑ'.Q := by simp [hQ]
    obtain ⟨hv_allowed, hstar_allowed⟩ := h_disjoint ϑ' v hv_Q
    have hL := L_inv_insert (pair := pair) hv hQ hχ hv_allowed hstar_allowed hz
    simp only [Finset.prod_singleton, h_value, hL, mul_assoc]
  · have h_ratio :
        (‖F ϑ.toTameChar‖ : ℂ) / ‖F TameChar.one‖ = pair.ratio ϑ.toTameChar := by
      rw [h_value ϑ.toTameChar, h_one, norm_mul, norm_mul, ← ofReal_div,
        mul_div_mul_left _ _ (norm_ne_zero_iff.2 hA)]
      simp [ClassField.CriticalPair.ratio, AutChar.lValueNormRatio]
    rw [h_abs, h_abs] at h_ratio
    simp [← h_ratio, mul_div_cancel₀ _ h_ne]

/-- Select the integral measure for the critical point: the algebraic part
from the lift at points at least two, or the determinant-period measure at
point one. Formerly `New.Data.CriticalPair.criticalTwistMeasure`. -/
noncomputable def criticalTwistMeasure
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper)
    (atLargerPoint : 2 ≤ pair.z → TameChar E level → ℂ) (atOne : TameChar E level → ℂ) :
    TameChar E level → ℂ :=
  if hz : 2 ≤ pair.z then atLargerPoint hz else atOne

/-- The interpolation exponents for the measure selected by the critical
point. Formerly `New.Data.CriticalPair.criticalTwistMeasure_spec`. -/
theorem criticalTwistMeasure_spec
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper}
    (atLargerPoint : 2 ≤ pair.z → TameChar E level → ℂ) (atOne : TameChar E level → ℂ)
    (h_larger : ∀ hz, pair.IsTwistMeasure {pair.z} 0 (atLargerPoint hz))
    (h_one : pair.z = 1 → pair.IsTwistMeasure {0, 1} 1 atOne) :
    pair.IsTwistMeasure (if pair.z = 1 then {0, 1} else {pair.z}) (if pair.z = 1 then 1 else 0)
      (pair.criticalTwistMeasure atLargerPoint atOne) := by
  by_cases hz : pair.z = 1
  · simpa [criticalTwistMeasure, hz] using h_one hz
  · have h_large : 2 ≤ pair.z := by have := pair.z_mem.1; omega
    simpa [criticalTwistMeasure, hz, h_large] using h_larger h_large

end ClassField.CriticalPair

namespace GoodTwists.Selmer

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer _root_.Selmer

variable {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] {p level : ℕ}

/-- The product of the norms of auxiliary primes outside the places dividing
`p * level` is coprime to both factors. Formerly
`New.Selmer.coprime_prod_q_of_isAuxiliary`. -/
lemma coprime_prod_q_of_isAuxiliary [NeZero (p * level)] {I : Finset (FinPlace E)}
    (hI : IsAuxiliary (badPlaces E (p * level)) I) :
    p.Coprime (∏ w ∈ I, w.q) ∧ level.Coprime (∏ w ∈ I, w.q) := by
  -- If `w.q` divided the full modulus, the prime ideal of `w` would contain it.
  have h_coprime : ∀ w ∈ I, w.q.Coprime (p * level) := by
    intro w hw
    obtain ⟨h_notMem, h_prime, -⟩ := hI w hw
    refine h_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ h_notMem ?_
    simpa [badPlaces] using w.asIdeal.mem_of_dvd h_dvd.natCast w.asIdeal.absNorm_mem
  exact Nat.coprime_mul_iff_left.1 (Nat.Coprime.prod_left h_coprime).symm

variable [ThePrime p] [PadicIso p] [WeilData E]

/-- At the Artin symbol of a finite idele, the inverse avatar is the p-adic
image of the inverse value of the base-changed character. Formerly
`New.Selmer.invAvatar_eq_of_artinMap_eq`. -/
lemma invAvatar_eq_of_artinMap_eq {τ : ClassField.TameChar E level}
    {x : (𝔸f E)ˣ} {g : Gal(Ω/E)} (hx : artinMap Gal(Ω/E) x = g) :
    τ.invAvatar g = ιℓ (τ.toAutChar.baseChange.finPart x)⁻¹ := by
  -- The formula for the avatar; the type is `0`, so the product over the embeddings is `1`.
  refine (AlgHeckeChar.avatar_apply_of_artinMap_eq _ hx).trans ?_
  simp [toAlgebraic, IsHeckeOfType.toAlgebraic, AlgHeckeChar.character, AlgHeckeChar.infinityType]

/-- A character of the norm-one torus is the inverse avatar of a tame
character of modulus `I` when its modulus satisfies the disjointness and
coprimality conditions of that tame character. Formerly
`New.Selmer.exists_tameChar_invAvatar_eq`. -/
lemma exists_tameChar_invAvatar_eq {I : Finset (FinPlace E)}
    (h_star : ∀ w ∈ I, star w ∉ I) (h_coprime : level.Coprime (∏ w ∈ I, w.q))
    {ψ : Gal(Ω/E) →* PadicAlgCl p} (hψ : IsFromU1 (placesDividing E p) I ψ) :
    ∃ τ : ClassField.TameChar E level, τ.Q = I ∧ ψ = τ.invAvatar := by
  -- `ψ (Art x) = η (x / star x)` for a character `η` of the finite ideles that kills the
  -- principal ones. Restricted to U(1), `η` factors through the class group of tame level `I`, so
  -- it comes from a tame character `μ`; then `ψ` is `TameChar.invAvatar` of `μ⁻¹`.
  obtain ⟨η, η_rat, η_int, η_art⟩ : ∃ η : (𝔸f E)ˣ →* PadicAlgCl p,
      (∀ y : Eˣ, η (principalIdele y) = 1) ∧
      (∀ a ∈ idelesUnitOff (placesDividing E p).conjClosure,
        (∀ w ∈ ↑I \ (placesDividing E p).conjClosure,
          Valued.v ((ideleAt w a : LocField w) - 1) < 1) → η a = 1) ∧
      ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → ψ g = η (x / star x) :=
    hψ.exists_ideleChar
  let toFinIdele : unitary (𝔸 E) →* (𝔸f E)ˣ :=
    (Units.map (MonoidHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).comp Unitary.toUnits
  let η' : unitary (𝔸 E) →* PadicAlgCl p := η.comp toFinIdele
  -- `η'` is trivial on rational points and on integral points that are `1` modulo `I`.
  have rat_le : rationalU1 ≤ η'.ker := by
    intro u hu
    let y := unitaryOfRationalAdele u hu
    have hy : toAdele (y : E) = (u : 𝔸 E) := toAdele_unitaryOfRationalAdele u hu
    have h_principal : toFinIdele u = principalIdele (Unitary.toUnits y) :=
      Units.ext (by simp [toFinIdele, ← hy])
    simp [η', h_principal, η_rat]
  have int_le : integralU1 I ≤ η'.ker := fun u ⟨hu, hu_red⟩ ↦
    η_int _ (idelesUnitOff_mono bot_le (idelesUnitOff_empty.ge ⟨hu, star_mem_Ô hu⟩))
      fun w hw ↦ residue_eq_iff_valuation_sub_lt_one.1 (hu_red w hw.1)
  let χ : unitary (𝔸 E) ⧸ (rationalU1 ⊔ integralU1 I) →* ℂ :=
    MonoidHom.comp ιℓ.symm (QuotientGroup.lift _ η' (sup_le rat_le int_le))
  -- The character `χ` is that of a member `μ` of `tameChars I`.
  obtain ⟨μ, hμ⟩ := AutChar.exists_mem_tameChars χ
  let τ : ClassField.TameChar E level := ⟨I, μ⁻¹, h_star, h_coprime⟩
  refine ⟨τ, rfl, MonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/E) g
  let u : unitary (𝔸 E) := divStar (finIdeleIncl x)
  have h_baseChange : (μ.val.1.baseChange.finPart x : ℂ) = μ.val.1.val u := rfl
  calc ψ g = η (x / star x) := η_art x g hx
    _ = η' u := congrArg η (Units.ext rfl)
    _ = ιℓ (μ.val.1.val u) := ιℓ.symm_apply_eq.1 (hμ u).symm
    _ = τ.invAvatar g := by
      simp [τ, invAvatar_eq_of_artinMap_eq hx, ClassField.TameChar.toAutChar, h_baseChange, -map_inv₀]

end GoodTwists.Selmer

/-- At an integral point the kernel scale bounds the determinant kernel by one,
with degree given by the rank times the sum of the exponents at infinity.
Formerly `ClassField.CriticalPair.detPeriodScale_spec` supplied homogeneity and integral
coefficients for the rank-two determinant polynomial. -/
lemma New.Rows.IsModKernelScale.norm_scaled_detKernel_le_one
    {P : Parameters} {s δ q p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n]
    {c : NumberField.InfinitePlace (P.E s) → ℕ} {scale : ℂ}
    (h_scale : IsModKernelScale n n P s δ (univ.sum c * Fintype.card n) scale)
    {α : AutChar (P.E s)}
    {ψ : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (h_weight : α.HasWeight (-c ·) ψ)
    {𝔪 : Modulus (P.E s)} {Ψ : Matrix n n 𝔪.ResidueRing → ℂ}
    (h_modulus : (↑(q * δ) : NumberField.RingOfIntegers (P.E s)) ∈ 𝔪.ideal)
    (h_datum : ∀ x, Ψ x ∈ Seesaw.integralAway q) (hp : p.Coprime q)
    {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p) :
    ‖ιₚ (scale * detKernel n α c 𝔪 Ψ g)‖ ≤ 1 := by
  classical
  have h_homog :
      (∏ τ, (variableMinor τ id id : MvPolynomial (NumberField.InfinitePlace (P.E s) × n × n) ℂ) ^ c τ)
        |>.IsHomogeneous (univ.sum c * Fintype.card n) := by
    rw [isHomogeneous_iff_aeval_smul_X]
    simp [variableMinor, det_apply', prod_pow_eq_pow_sum, prod_smul, ← smul_sum, smul_pow, pow_mul]
    intro t _
    rw [← pow_mul, ← pow_mul, mul_comm (Fintype.card n) (∑ i, c i)]
  refine h_scale.norm_le_one h_weight h_weight h_modulus h_datum h_homog hp (by simp) hg
    ⟨∏ τ, det (of (.X ⟨τ, ·, ·⟩)) ^ c τ, ?_⟩
  simp [variableMinor, det_apply]

/-! ## Standard data -/

namespace ClassField.CriticalPair

/-- Multiplying the rank-two determinant period by the kernel scale and a
common multiple of the stabilizer orders gives, after taking the squared norm,
an integral measure. For twists with a fixed support, the periods use the same
modulus, and their values are finite sums of character evaluations with
coefficients integral away from the support. Formerly
`New.Data.CriticalPair.detPeriodScale_spec`. -/
lemma detPeriodScale_spec
    {P : Parameters} {s level primary chosenGroupOrder : ℕ}
    {allowed : Set (FinPlace (P.E s))} {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair (P.E s) allowed pointUpper weightUpper)
    (modulus : TameChar (P.E s) level → Modulus (P.E s))
    (h_primary : primary ≠ 0)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace (P.E s))))
    (h_same : ∀ ϑ ϑ', ϑ'.Q = ϑ.Q → modulus ϑ' = modulus ϑ)
    (h_modulus : ∀ ϑ,
      (↑(ϑ.normQ * primary ^ 2) : NumberField.RingOfIntegers (P.E s)) ∈ (modulus ϑ).ideal)
    (h_aut : ∀ x : Gf (P.E s) (Fin 2),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin 2)) x) ∣ chosenGroupOrder) :
    let N := P.rankTwoDetPeriodKernelScale s primary pair.negWeight
    N ≠ 0 ∧ ∀ ϑ : TameChar (P.E s) level, ϑ.IsIntegralMeasure fun ϑ' : TameChar (P.E s) level ↦
      ‖chosenGroupOrder * N *
        detPeriod (Fin 2) (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1)
          (fun τ ↦ pair.negWeight τ - 1) (modulus ϑ') (pair.tamePart * ϑ'.tamePart)‖ ^ 2 := by
  classical
  let c (τ : NumberField.InfinitePlace (P.E s)) : ℕ := pair.negWeight τ - 1
  have weight (ϑ : TameChar (P.E s) level) :
      (pair.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·) (pair.tamePart * ϑ.tamePart) :=
    ClassField.CriticalPair.hasWeight_mul_upsilonU1 pair ϑ
  obtain ⟨hN, ker_int⟩ := modKernelScale_spec (Fin 2) (Fin 2) P s (primary ^ 2)
    (univ.sum c * 2) (pow_ne_zero _ h_primary)
  refine ⟨hN, isIntegralMeasure_norm_sq_scaled_detPeriod pair modulus h_support h_same h_aut ?_⟩
  intro ϑ p _ _ hp g hg
  exact New.Rows.IsModKernelScale.norm_scaled_detKernel_le_one
    (by simpa only [Fintype.card_fin, Parameters.rankTwoDetPeriodKernelScale, c] using ker_int)
    (weight .one) (h_modulus ϑ)
    (by simp [ite_mem, Pi.single_apply]) hp hg

open scoped Classical in
/-- At a ramified critical pair with point `1`, the scaled rank-two
determinant-period measure is nonzero at the trivial character and
interpolates the squared ratios of the twisted and untwisted `L`-values.
The insertion factors have exponents `0` and `1`. Formerly
`New.Data.CriticalPair.isTwistMeasure_detPeriodMeasure`. -/
theorem isTwistMeasure_detPeriodMeasure
    {P : Parameters} {s level primary groupOrder : ℕ} {allowed : Set (FinPlace (P.E s))}
    {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair (P.E s) allowed pointUpper weightUpper} (h_ram : pair.IsRamified)
    (hz : pair.z = 1) (h_allowed : allowed.Finite)
    (modulus : TameChar (P.E s) level → Modulus (P.E s))
    (h_primary : primary ≠ 0) (h_group : groupOrder ≠ 0)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace (P.E s))))
    (h_same : ∀ ϑ ϑ', ϑ'.Q = ϑ.Q → modulus ϑ' = modulus ϑ)
    (h_modulus : ∀ ϑ,
      (↑(ϑ.normQ * primary ^ 2) : NumberField.RingOfIntegers (P.E s)) ∈ (modulus ϑ).ideal)
    (h_aut : ∀ x : Gf (P.E s) (Fin 2),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin 2)) x) ∣ groupOrder)
    (h_nonempty : ∀ ϑ, Nonempty ↑(modulus ϑ).places)
    (h_disjoint : ∀ ϑ : TameChar (P.E s) level,
      Disjoint allowed (ϑ.Q : Set (FinPlace (P.E s)))) :
    pair.IsTwistMeasure {0, 1} 1 (fun ϑ ↦ pair.detPeriodMeasure primary groupOrder (modulus ϑ) ϑ) := by
  obtain ⟨hN, h_measure⟩ := detPeriodScale_spec (chosenGroupOrder := groupOrder)
    pair modulus h_primary h_support h_same h_modulus h_aut
  exact isTwistMeasure_of_scaled_detPeriod h_ram hz h_allowed modulus
    (mul_ne_zero (Nat.cast_ne_zero.2 h_group) hN) h_support h_nonempty h_disjoint h_measure

end ClassField.CriticalPair
