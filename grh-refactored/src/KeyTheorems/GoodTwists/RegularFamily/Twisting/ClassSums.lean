module

public import GaloisRepresentations.PadicHodge.HeckeAvatars.TameTwists
public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.GoodTwists.Periods.DeterminantKernel
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryPrimes

/-! # Tame characters and inverse avatars -/

open AutomorphicForm ClassField CyclotomicTower MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Rows

open Exchange FormalSeries GoodTwists.Rows Matrix PoincareMap Weil.Rows
open Complex Finset WeilData HeckeChar AlgHeckeChar AutChar HasWeight Unitary

namespace GoodTwists.Selmer

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer _root_.Selmer

variable {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] {p level : ℕ}

/-- The product of the norms of auxiliary primes outside the places dividing
`p * level` is coprime to both factors. Formerly
`Selmer.coprime_prod_q_of_isAuxiliary`. -/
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
`Selmer.invAvatar_eq_of_artinMap_eq`. -/
lemma invAvatar_eq_of_artinMap_eq {τ : ClassField.TameChar E level}
    {x : (𝔸f E)ˣ} {g : Gal(Ω/E)} (hx : artinMap Gal(Ω/E) x = g) :
    τ.invAvatar g = ιℓ (τ.toAutChar.baseChange.finPart x)⁻¹ := by
  -- The formula for the avatar; the type is `0`, so the product over the embeddings is `1`.
  refine (AlgHeckeChar.avatar_apply_of_artinMap_eq _ hx).trans ?_
  simp [toAlgebraic, IsHeckeOfType.toAlgebraic, AlgHeckeChar.character, AlgHeckeChar.infinityType]

/-- A character of the norm-one torus is the inverse avatar of a tame
character of modulus `I` when its modulus satisfies the disjointness and
coprimality conditions of that tame character. Formerly
`Selmer.exists_tameChar_invAvatar_eq`. -/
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

namespace ClassField.CriticalPair

open scoped Classical in
/-- The properties of a family `F` of values, one for each tame character, by which it interpolates
ratios of twisted and untwisted `L`-values (`pair.ratio`). The set `I` holds the exponents of the
inverse Euler factors that a new place in the modulus contributes. At a twist the ratio occurs to
the power `m + 1`, times the `m`-th power of the norm of the modulus. Formerly
`AdmissibleData.CriticalPair.IsTwistMeasure`. -/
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
`AdmissibleData.CriticalPair.tamePart_mul_tamePart_apply_eq_one_of_notMem`. -/
lemma mul_tamePart_eq_one_off_union {E : Type} [Field E] [CMType E]
    {allowed : Set (FinPlace E)} {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E level) :
    ∀ w ∉ allowed ∪ (ϑ.Q : Set (FinPlace E)), (pair.tamePart * ϑ.tamePart) w = 1 := by
  intro w hw
  change pair.tamePart w * ϑ.tamePart w = 1
  rw [pair.tamePart_eq_one w (fun h ↦ hw (.inl h)), ϑ.tamePart_eq_one w (fun h ↦ hw (.inr h)),
    one_mul]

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
point one. Formerly `AdmissibleData.CriticalPair.criticalTwistMeasure`. -/
noncomputable def criticalTwistMeasure
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper level : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair E allowed pointUpper weightUpper)
    (atLargerPoint : 2 ≤ pair.z → TameChar E level → ℂ) (atOne : TameChar E level → ℂ) :
    TameChar E level → ℂ :=
  if hz : 2 ≤ pair.z then atLargerPoint hz else atOne

/-- The interpolation exponents for the measure selected by the critical
point. Formerly `AdmissibleData.CriticalPair.criticalTwistMeasure_spec`. -/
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

/-- For `pair = (ν, z)` a critical pair with `ν = pair.character` of weight `-c`, where `c = pair.negWeight`,
and `ϑ` a tame character, `ν ϑ υ` has weight `-(c - 1)` and the product of the tame parts of `ν`
and `ϑ` as tame part. Here `υ = upsilonU1` is the restriction to the norm-one ideles of the fixed
splitting Hecke character of `E`. Formerly
`AdmissibleData.CriticalPair.hasWeight_mul_upsilonU1`. -/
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
`AdmissibleData.CriticalPair.detPeriod_mul_upsilonU1_insert`. -/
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
`AdmissibleData.CriticalPair.exists_pos_mul_norm_detPeriod_sq_eq_lValueProd`. -/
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

end ClassField.CriticalPair
