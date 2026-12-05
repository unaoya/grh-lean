module

public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import New.LowerBound.AuxiliaryForms.SpanningForms
public import New.ThetaLift.LowerRow.TargetLattice
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import AutomorphicTheory.ThetaLift.Chains.AuxiliaryLiftSpanning
public import New.ThetaLift.LowerRow.RowChain
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Integral twists and norm bounds for auxiliary forms
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

open NumberField Matrix in
/-- A modulus level with trivial reduction lies in every level requiring trivial
reduction at a family of places of that modulus. -/
lemma NumberFields.Modulus.levelOfSubgroup_bot_le_levelOf_bot
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (𝔪 : Modulus E) (w : I → FinPlace E) (h_mem : ∀ i, w i ∈ 𝔪.places) :
    𝔪.levelOfSubgroup (n := n) ⊥ ≤ levelOf w ⊥ := by
  refine Subgroup.map_mono fun k hk ↦ funext fun i ↦ Units.ext ?_
  have h_reduction : 𝔪.reductionGL k = 1 := hk
  simpa using! congrArg (fun u ↦ u.1.map (Weil.Rows.modulusResidue 𝔪 (h_mem i))) h_reduction

/-- Power bounds for the norm of an integral CM generator at any complex embedding. -/
lemma NumberFields.pow_le_norm_embedding_int_pow_of_mul_star_eq_natCast
    {E : Type} [Field E] [CMType E] (φ : E →+* ℂ)
    {a : NumberField.RingOfIntegers E} {M depth : ℕ}
    (h_a : (a : E) * star (a : E) = (M : E)) (hM : 1 ≤ M)
    {β : ℝ} {c N : ℕ} (hβ : 0 ≤ β) (h_scale : β ≤ Real.sqrt M ^ c)
    (h_depth : c * N ≤ depth) :
    β ^ N ≤ ‖φ (algebraMap (NumberField.RingOfIntegers E) E (a ^ depth))‖ := by
  calc
    β ^ N ≤ (Real.sqrt M ^ c) ^ N := pow_le_pow_left₀ hβ h_scale _
    _ = Real.sqrt M ^ (c * N) := (pow_mul _ _ _).symm
    _ ≤ Real.sqrt M ^ depth :=
      pow_le_pow_right₀ (Real.one_le_sqrt.2 (by exact_mod_cast hM)) h_depth
    _ = _ := by
      rw [map_pow, map_pow, norm_pow, norm_embedding_eq_sqrt_of_mul_star_eq_natCast φ h_a]

open NumberField in
/-- The diagonal Petersson map is surjective if `V.petersson y (φ ∘ embed) = 0`
for every upper-level form `φ` forces `y = 0`, where `embed` is the translated
inclusion into the orthogonal sum with the line. -/
theorem UnitaryGroups.Space.surjective_diagonalPeterssonMap_of_vanishing
    {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    {K : Subgroup (Gf E n)} {J : Subgroup (Gf E n')}
    {k : Bool → GInf E s → ℂ} {k' : GInf E t → ℂ}
    (hK : ThetaLift.Exchange.IsConjKernelPair k)
    (line : Unit → ℤˣ) (σ : n ⊕ Unit ≃ n')
    (h_signs : Sum.elim s line ∘ σ.symm = t)
    (h_sum : W = (V.sum (signedSpace E line)).reindex σ h_signs)
    (q : Gf E Unit) (g : GInf E t)
    [finite : Module.Finite ℂ (levelSpace (V.formRep (k false)) K)]
    (h_zero : ∀ y : levelSpace (V.formRep (k false)) K,
      (∀ φ : levelSpace (W.formRep k') J,
        V.petersson y.val (fun x ↦ φ.val (G.reindex σ h_signs (G.sum (x, 1, q)) * (g, 1))) = 0) →
      y = 0) :
    Function.Surjective (diagonalPeterssonMap
      (levelSpace (V.formRep (k false)) K) (levelSpace (W.formRep k') J)
      (conjugateDiagonalPeriod (hK false).right
        (ThetaLift.diagonalLinePeriod (d := true) hK line σ h_signs h_sum q g))) := by
  let A := levelSpace (V.formRep (k false)) K
  let B := levelSpace (W.formRep k') J
  let P := ThetaLift.diagonalLinePeriod (d := true) (k' := k') hK line σ h_signs h_sum q g
  let r := diagonalPeterssonMap A B (conjugateDiagonalPeriod (hK false).right P)
  refine LinearMap.range_eq_top.1 (range_eq_top_of_petersson_restrictions r
    (LinearMap.id : B →ₗ[ℂ] B) (fun x ↦ G.reindex σ h_signs (G.sum (x, 1, q)) * (g, 1))
    Function.surjective_id ?_ h_zero)
  intro φ y
  refine star_injective ?_
  calc
    star (V.petersson y.val (r φ).val) = innerₛₗ ℂ (r φ).val y.val :=
      inner_conj_symm (𝕜 := ℂ) (r φ).val y.val
    _ = conjugateDiagonalPeriod (hK false).right P φ.val y.val :=
      diagonalPeterssonMap_inner A B (conjugateDiagonalPeriod (hK false).right P) φ y
    _ = star (V.petersson y.val (fun x ↦ φ.val (G.reindex σ h_signs
        (G.sum (x, 1, q)) * (g, 1)))) := by
      refine congrArg star ?_
      exact (ThetaLift.diagonalLinePeriod_apply (d := true) hK line σ h_signs h_sum q g
        (conjForm (hK false).right y.val) φ.val).trans (by simp [petersson])

open NumberField Fintype in
/-- At the stationary point, the diagonal Petersson map reaches every form at
the shallow level. Orthogonality to the deep-level restrictions forces a form to vanish. -/
theorem UnitaryGroups.Space.surjective_diagonalPeterssonMap_of_stationary_restrictions
    {E n X : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype X]
    {M conductor A L depth : ℕ} [NeZero M] [NeZero conductor]
    {a : RingOfIntegers E} [Fact (a ≠ 0)] {β : ℝ}
    {s : n → ℤˣ} {t : n ⊕ Unit → ℤˣ} {V : Space E n s}
    {K : Subgroup (Gf E n)} [IsLevel K]
    {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam (Sum.elim s (1 : Unit → ℤˣ))}
    {B : InfinitePlace E → ℝ} {e : X ⊕ Fin depth ≃ n}
    {e' : X ⊕ Fin (depth + 1) ≃ n ⊕ Unit}
    (h_signs : Sum.elim s (1 : Unit → ℤˣ) = t)
    (h_even : Even depth)
    (h_steep : ∀ w, IsSteep (l w) (B w) e)
    (h_steep' : ∀ w, IsSteep (-(l' w)) (B w) e')
    (hB : ∀ w, 1 ≤ B w)
    {gap : ℕ} (hl : ∀ w, (l w).HasLargeGap gap)
    (hl' : ∀ w, (l' w).HasLargeGap gap)
    (h_lower_gap : ∀ w, (l w).HasLargeGap (4 * A))
    (h_upper_gap : ∀ w, (toHCParam t (l' w)).HasLargeGap (2 * A))
    (hL : ∀ w i, |l w i| ≤ L) (hL' : ∀ w i, |l' w i| ≤ L)
    (hβ : 10 ^ 12 ≤ β)
    (h_rank_entry : card (n ⊕ Unit) + card n + L ≤ β)
    (h_weight : ∀ w, card (n ⊕ Unit) ^ 4 * (6 * B w) ^ (2 * depth + 2) ≤ β)
    (h_log : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ gap)
    (h_sizes : HasDeepLevelSizes E n M conductor a A L
      (20 * (card (n ⊕ Unit) + card n) ^ 2) β (β ^ (20 * A * (card (InfinitePlace E) + 1))))
    (h_shallow : principalLevel n (M : RingOfIntegers E) ≤ K)
    (h_deep : principalLevel n a ≤ K)
    (h_different : (conductor : RingOfIntegers E) ∈ differentIdeal ℤ (RingOfIntegers E))
    (hK : ThetaLift.Exchange.IsConjKernelPair (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s)) :

    let g := reindexedStationaryRestrictionPoint h_signs h_even h_steep h_steep' hB hl
    let W := (V.sum (signedSpace E (1 : Unit → ℤˣ))).reindex (.refl (n ⊕ Unit)) h_signs
    let A₀ := levelSpace (V.formRep (typeKernel l s)) K
    let A₁ := levelSpace (W.formRep (typeKernel (fun w ↦ toHCParam t (l' w)) t)) (principalLevel (n ⊕ Unit) a)
    have : Module.Finite ℂ A₀ := V.finite_levelSpace (hK false).left ⟨K, IsLevel.isOpen⟩
    let P := ThetaLift.diagonalLinePeriod (d := true)
      (k' := typeKernel (fun w ↦ toHCParam t (l' w)) t) hK 1 (.refl (n ⊕ Unit)) h_signs
      (rfl : W = (V.sum (signedSpace E (1 : Unit → ℤˣ))).reindex (.refl (n ⊕ Unit)) h_signs) 1 g
    Function.Surjective (diagonalPeterssonMap A₀ A₁ (conjugateDiagonalPeriod (hK false).right P)) := by
  intro g W A₀ A₁ h_finite P
  refine UnitaryGroups.Space.surjective_diagonalPeterssonMap_of_vanishing
    (K := K) (J := principalLevel (n ⊕ Unit) a) (finite := h_finite) hK 1
    (.refl (n ⊕ Unit)) h_signs rfl 1 g ?_
  intro y h_orth
  refine Subtype.ext (Subtype.ext ?_)
  exact eq_zero_of_stationary_petersson_restrictions h_signs h_even h_steep h_steep' hB hl hl'
    h_lower_gap h_upper_gap hL hL' hβ h_rank_entry h_weight h_log h_sizes h_shallow h_deep h_different
    y.val y.prop (fun φ hφ ↦ h_orth ⟨φ, hφ⟩)

open NumberField Fintype in
/-- When the chosen residue fields are large enough for the rank, short integral
forms span the principal-level space. -/
lemma UnitaryGroups.Space.span_isIntegralAndWeylNormSqLe_principalLevel_of_chosenPlaces
    {E n I : Type} [Field E] [CMType E] [Nontrivial (InfinitePlace E)]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype I]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (h : IsHCParam (n := n) κ e l)
    {gen : RingOfIntegers E} [Fact (gen ≠ 0)] (depth : ℕ) [NeZero depth]
    (w : I → FinPlace E) (h_injective : w.Injective) (h_mem : ∀ i, gen ∈ (w i).asIdeal)
    (h_card : card I = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (w i).q = q) (h_size : (2 * card n) ^ 2 < q)
    {N M : ℕ} [NeZero N] (hN : ↑N ∈ differentIdeal ℤ (RingOfIntegers E))
    (hM : card n * card (InfinitePlace E) + boxes κ (card n) ≤ M)
    {B : ℝ} (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    Submodule.span ℂ {y : levelSpace (V.formRep (FormKernel.ofWeight V κ e h))
        (principalLevel n (gen ^ depth)) |
      IsIntegralAndWeylNormSqLe B ((V.algFormEquiv h (principalLevel n (gen ^ depth))).symm y).1} = ⊤ := by
  have : Fact (gen ^ depth ≠ 0) := ⟨pow_ne_zero _ Fact.out⟩
  have h_level := principalLevel_le_levelOf_of_dvd (n := n) h_mem (dvd_pow_self gen (NeZero.ne depth))
  exact V.span_isIntegralAndWeylNormSqLe_levelSpace h
    (AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard h_injective h_card h_q h_size h_level)
    hN hM hB

namespace ThetaLift

/-- The logarithmic bound for the conjugates of an auxiliary form's squared norm. -/
noncomputable def auxiliaryFormLogNormSqBound (x b : ℝ) : ℝ :=
  x ^ 99 + x ^ 202 * b ^ 2

/-- The first-path scalar at a twist divided by its value at the trivial twist. -/
noncomputable def firstPathScalarRatio {T : Type*} [One T]
    (scalar : T → ℂˣ) (ϑ : T) : ℂ :=
  (scalar ϑ : ℂ) / (scalar 1 : ℂ)

open Finset in
/-- The normalized first-path scalar has the product norm of the ramified turn ratios. -/
lemma firstPathScalarRatio_spec_of_liftWeights
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus m halfGap t : ℕ}
    {χ₀ χ : AutChar E} {κ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} {allowed : Set (FinPlace E)}
    {B : ℝ} {e : ℤ} (scalar : ClassField.MFoldTwist E levelModulus m → ℂˣ)
    (h_modulus : ClassField.HasAbsUpToNormPower
      (fun ϑ : ClassField.MFoldTwist E levelModulus m ↦ ϑ.normQ) (fun ϑ ↦ (scalar ϑ : ℂ))
      (∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
        turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) allowed t i j) e)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (κ v) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (hOff : ∀ w ∉ allowed, ω w = 1)
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_bound : ∀ i < m, ∀ v, (liftWeightAt (κ v) halfGap (i + 1) : ℝ) ≤ B)
    (h_ram : ∀ i < m, ∀ j < m, ∀ w,
      (ω ^ (i + 1 + (j + 1) : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (h_finite : allowed.Finite) :
    (∀ ϑ, firstPathScalarRatio scalar ϑ ≠ 0) ∧ firstPathScalarRatio scalar 1 = 1 ∧
    ∀ ϑ, ‖firstPathScalarRatio scalar ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
        turnRatio χ₀ χ (2 * halfGap) allowed t i j ϑ := by
  let F : ClassField.MFoldTwist E levelModulus m → ℝ :=
    ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
      turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) allowed t i j
  have hF (ϑ : ClassField.MFoldTwist E levelModulus m) :
      F ϑ = ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m,
        turnRatio χ₀ χ (2 * halfGap) allowed t i j ϑ := by
    simp only [F, Finset.prod_apply]
  have h_ratio (i j : ℕ) (hi : i < m) (hj : j < m) :
      ClassField.IsRamifiedRatio allowed t (2 * B)
        (turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) allowed t i j) := by
    let p := squarePair halfGap t i j allowed (2 * B) h₀ hχ hOff ht h_half
      (fun v ↦ by
        rw [Nat.cast_add]
        linarith [h_bound i hi v, h_bound j hj v])
    exact isRamifiedRatio_turnRatio χ₀ χ (2 * halfGap) p (h_ram i hi j hj) rfl rfl hj
  have h_one : F 1 = 1 := by
    rw [hF]
    exact prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      (h_ratio i j (mem_range.1 hi) (mem_range.1 hj)).apply_one h_finite
  have h_nonneg (ϑ : ClassField.MFoldTwist E levelModulus m) : 0 ≤ F ϑ := by
    rw [hF]
    exact prod_nonneg fun i hi ↦ prod_nonneg fun j hj ↦
      (h_ratio i j (mem_range.1 hi) (mem_range.1 hj)).nonneg ϑ
  have h_norm := ClassField.HasAbsUpToNormPower.norm_div_eq h_modulus
    (base := (1 : ClassField.MFoldTwist E levelModulus m))
    (by simp [ClassField.toAutChar_one_and_toTwist_one_and_Q_one (E := E) (levelModulus := levelModulus) (m := m)])
    h_one h_nonneg (scalar 1).ne_zero
  refine ⟨fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero,
    div_self (scalar 1).ne_zero, fun ϑ ↦ ?_⟩
  simpa only [firstPathScalarRatio, Finset.prod_apply] using h_norm ϑ

open Finset in
/-- The class-sum cost of a central projection is bounded by the number of classes and the fourth power of the group order. -/
lemma scaledCentralProjectionClassFactor_le_card_mul_card_pow
    {E n H : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Group H] [Fintype H] (ε : MonoidAlgebra ℂ H)
    (level : Subgroup (Gf E n)) (σ : ℂ ≃+* ℂ)
    (h_proj : IsCentralProj ε) :
    scaledCentralProjectionClassFactor ε level σ ≤
      Nat.card (StdClasses level) * (Nat.card H : ℝ) ^ 4 := by
  have h_coeff := h_proj.sum_norm_map_coeff_le_card σ Finset.univ
  have h_sum : (∑ i : H, ‖σ (Nat.card H * ε.coeff i)‖) ≤ (Nat.card H : ℝ) ^ 2 := by
    simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← Finset.mul_sum, pow_two]
    exact mul_le_mul_of_nonneg_left h_coeff (Nat.cast_nonneg _)
  unfold scaledCentralProjectionClassFactor
  calc
    _ ≤ Nat.card (StdClasses level) * ((Nat.card H : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

open NumberField Real in
/-- The principal-level class count and the order of the projection group
bound the class-sum cost of a central projection. -/
lemma scaledCentralProjectionClassFactor_le_exp_of_principalLevel
    {E n H : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Group H] [Fintype H] {ε : MonoidAlgebra ℂ H}
    {K : Subgroup (Gf E n)} (σ : ℂ ≃+* ℂ) (h_proj : IsCentralProj ε)
    {gen : RingOfIntegers E} (hK : principalLevel n gen ≤ K)
    {G : ℕ} [NeZero G] (h_dvd : gen ∣ (G : RingOfIntegers E))
    {d : ℕ} [NeZero d] (hd : (d : RingOfIntegers E) ∈ differentIdeal ℤ (RingOfIntegers E))
    {r : ℕ} (hn : Fintype.card n ≤ r) {B₀ B₁ B C : ℝ}
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
      (4 * f * r ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces E * r ^ 2 : ℕ) ≤ B₁)
    (h_class : B₀ + B₁ * Real.log G ≤ B)
    (h_scale : exp B * Nat.card H ^ 4 ≤ exp C) :
    scaledCentralProjectionClassFactor ε K σ ≤ exp C := by
  have h_count := UnitaryGroups.Space.card_stdClasses_le_exp_add_log_of_shortBasis
    hd G r hn ((principalLevel_le_of_dvd h_dvd).trans hK) h_basis h_index
  exact (scaledCentralProjectionClassFactor_le_card_mul_card_pow ε K σ h_proj).trans
    ((mul_le_mul_of_nonneg_right (h_count.trans (exp_le_exp.2 h_class)) (by positivity)).trans h_scale)

/-- A bound on the prime sum of logarithmic allowances for the inverse squared auxiliary-form
scalar. Formerly `auxiliaryScalarInverseNormSqHeightBound`. -/
noncomputable def auxiliaryScalarInverseNormSqLogBound (m t : ℕ) (x₁ : ℝ) : ℝ :=
  2 * (m * m * (t * x₁))

open NumberField Matrix Space in
/-- Read the value of an algebraic form against a dual vector by an automorphic delta
form, transfer its first-path period, and normalize the resulting last-path period. -/
lemma dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer
    {E n T X : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (K : Subgroup (Gf E n)) [IsLevel K] [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ' → ℂ) (φ : levelSpace (algFormRep κ e) K)
    (θ₀ : T) {scalar : T → ℂˣ} {first last : X → ℂ} {twist : X → T} {β : ℂ}
    (h_transfer : IsFirstPathPeriodTransfer first last twist scalar β)
    (y : X) (levelFactor period : ℂ)
    (h_first : ∫ g : G E s, (V.automorphicDeltaForm hl' K x v).val g *
        ofAlgForm l s φ.val g ∂V.quotMeasure = levelFactor * first y)
    (h_last : last y = period / stdLevelIndex K) :
    v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ
        (((scalar (twist y) : ℂ) / (scalar θ₀ : ℂ)) • φ.val.val x) =
      lowerChainPairingFactor n κ (levelFactor * β) (scalar θ₀) * period := by
  have h_delta := V.stdLevelIndex_mul_integral_automorphicDeltaForm_mul_ofAlgForm hl hl' K x v φ
  rw [h_first, h_transfer y, h_last] at h_delta
  let dim : ℂ := Fintype.card (WeylIndex n κ)
  let index : ℂ := stdLevelIndex K
  let current : ℂ := scalar (twist y)
  let base : ℂ := scalar θ₀
  let value := v ⬝ᵥ (dualPairingMatrix hl hl').map (Int.cast : ℤ → ℂ) *ᵥ φ.val.val x
  have h_dim : dim ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h_index : index ≠ 0 := Nat.cast_ne_zero.2
    (isCompact_stdLevel.relIndex_ne_zero (inferInstance : IsLevel K).isOpen)
  have h_current : current ≠ 0 := (scalar (twist y)).ne_zero
  have h_base : base ≠ 0 := (scalar θ₀).ne_zero
  have h_value : value = dim * levelFactor * β * period / current := by
    calc
      value = dim * (value / dim) := by field_simp [h_dim]
      _ = _ := by
        rw [← h_delta]
        field_simp [h_index, h_current]
        rfl
  rw [Matrix.mulVec_smul, dotProduct_smul]
  calc
    _ = (current / base) * value := rfl
    _ = (dim * (levelFactor * β) / base) * period := by
      rw [h_value]
      field_simp [h_base, h_current]
    _ = _ := rfl

open NumberField Matrix Space in
/-- Normalize the last-path period by the general linear group of the
level modulus before evaluating the dual pairing. -/
lemma dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer_at_levelOf
    {E n T X : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (places : T → LevelPlaces E) (θ₀ : T)
    {scalar : T → ℂˣ} {first period : X → ℂ} {twist : X → T} {β : ℂ}
    (h_transfer : IsFirstPathPeriodTransfer first
      (fun y ↦ period y / Fintype.card (GL n ((places (twist y)).levelModulus 1).ResidueRing))
      twist scalar β)
    (y : X) :
    let K := levelOf (n := n) (places (twist y)).placeAt ⊥
    ∀ (x : Gf E n) (v : WeylIndex n κ' → ℂ) (φ : levelSpace (algFormRep κ e) K) (levelFactor : ℂ),
    (∫ g : G E s, (V.automorphicDeltaForm hl' K x v).val g *
      ofAlgForm l s φ.val g ∂V.quotMeasure = levelFactor * first y) →
    v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ
        (((scalar (twist y) : ℂ) / (scalar θ₀ : ℂ)) • φ.val.val x) =
      lowerChainPairingFactor n κ (levelFactor * β) (scalar θ₀) * period y := by
  intro K x v φ levelFactor h_first
  apply dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer V hl hl' K x v φ θ₀
    h_transfer y levelFactor (period y) h_first
  rw [LevelPlaces.card_GL_levelModulus]

open NumberField Matrix Space in
/-- A first-path integral and its transfer to a normalized last period determine the
dual pairings of a family of level forms. -/
theorem isLiftPeriodPairing_of_firstPathPeriodTransfer
    {E n T X U : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup U] [Module ℂ U]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [instStd : V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    {S : T → LevelPlaces E}
    {H : (θ : T) → Subgroup (∀ i : (S θ).ChosenIndex ⊕ (S θ).TwistIndex,
      GL n (ResField ((S θ).placeAt i)))}
    {χ : (θ : T) → H θ →* ℂ}
    {r : X →ₗ[ℂ] U} {L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (H θ) (χ θ) κ e}
    (θ₀ : T) {scalar : T → ℂˣ} {β levelFactor : ℂ}
    {first : T × X × Gf E n × (WeylIndex n κ' → ℂ) → ℂ}
    {period : T → X → Gf E n → (WeylIndex n κ' → ℂ) → ℂ}
    (h_transfer : IsFirstPathPeriodTransfer first
      (fun y ↦ period y.1 y.2.1 y.2.2.1 y.2.2.2 /
        Fintype.card (GL n ((S y.1).levelModulus 1).ResidueRing)) Prod.fst scalar β)
    (h_first : ∀ θ φ x v,
      ∫ g : G E s, (V.automorphicDeltaForm hl' (levelOf (S θ).placeAt ⊥) x v).val g *
          ofAlgForm l s (L θ (r φ)).val g ∂V.quotMeasure =
        levelFactor * first (θ, φ, x, v)) :
    IsLiftPeriodPairing r L (dualPairingMatrix hl hl')
      (fun θ ↦ (scalar θ : ℂ) / (scalar θ₀ : ℂ))
      (lowerChainPairingFactor n κ (levelFactor * β) (scalar θ₀)) period := by
  intro θ φ x v
  let terminal : levelSpace (algFormRep κ e) (levelOf (S θ).placeAt ⊥) :=
    ⟨(L θ (r φ)).val, fun k ↦ by
      simpa using (L θ (r φ)).algFormRep_eq_self_of_mem k.prop⟩
  exact dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer_at_levelOf
    V hl hl' S θ₀ h_transfer (θ, φ, x, v) x v terminal levelFactor (h_first θ φ x v)

open NumberField Matrix Space Fintype ThetaLift.Exchange _root_.Exchange in
/-- The weighted lift and the first grid period read the terminal dual pairing
through a normalized period transfer. -/
theorem dualPairing_automorphicDeltaForm_eq_of_firstPathArrowData
    {E I A X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [AddCommGroup X] [Module ℂ X]
    {levelModulus m t depth : ℕ} [NeZero depth] (hm : 0 < m)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m, IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (ϑ : MFoldTwist E levelModulus m)
    {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (k : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    {χ₀ χ : AutChar E} {w₀ : InfinitePlace E → ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (gap : ℕ) (h₀ : χ₀.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1) (hχ : χ.HasWeight 0 ω)
    (hOff : ∀ w ∉ Set.range chosen, ω w = 1)
    (σ : GridNodeIndex I t false 0 0 ⊕ Unit ≃ GridNodeIndex I t true 0 0)
    (ε : ℤˣ)
    (h_sign : Sum.elim (sgn false 0 0) (fun _ : Unit ↦ ε) ∘ σ.symm = sgn true 0 0)
    (h_space : V true 0 0 = ((V false 0 0).sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ h_sign)
    (a : Gf E Unit) (g : GInf E (sgn true 0 0))
    (pDown : ∀ z i j, MvPolynomial (InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
    (pRight : ∀ z i j, MvPolynomial (InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ)
    {A₀ : Submodule ℂ ((V false 0 0).Form (k false 0 0 false))}
    (r : X →ₗ[ℂ] A₀) (toForm : X →ₗ[ℂ] (V true 0 m).Form (k true 0 m true))
    [Nonempty (GridNodeIndex I t false 0 m)] [instStd : (V false 0 m).IsStd]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → GridNodeIndex I t false 0 m → ℤ}
    (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (h_type : k false 0 m false = FormKernel.ofWeight (V false 0 m) κ e hl)
    (h_dual : k false 0 m true = FormKernel.ofWeight (V false 0 m) κ' e' hl')
    (θ₀ : MFoldTwist E levelModulus m) {scalar : MFoldTwist E levelModulus m → ℂˣ} {β : ℂ} :
    let Θ := MFoldTwist E levelModulus m
    let ι (p : GridNode) := GridNodeIndex I t p.1 p.2.1 p.2.2
    let levels (θ : Θ) := LevelPlaces.ofFamilyAndFinset chosen θ.Q (apart θ)
    let M (θ : Θ) := (levels θ).levelModulus depth
    let T (θ : Θ) (z : Bool) := bif z then (levels θ).levelModulus depth false else (levels θ).levelModulus 1
    let h (z : Bool) := gridModulusIdeal_le_triangleIdeal (levels ϑ) (depth := depth) NeZero.one_le (T ϑ) rfl rfl z
    let α (θ : Θ) (z : Bool) (j : ℕ) (L : Type) [Fintype L] :=
      gridLiftChar χ₀ χ gap θ.toTameChar z j (card L)
    let χM := gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart)
    let reference (z : Bool) (j : ℕ) : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T ϑ z).ResidueRing := inclMatrix _ .inl
    let weight (z : Bool) (j : ℕ) := (card (GL (ι (z, 0, j)) (T ϑ z).ResidueRing) : ℂ)
    let step (z : Bool) (j : ℕ) := weight z j •
      modTransposedLift (V z 0 j) (V z 0 (j + 1)) (α ϑ (!z) j) (pDown z 0 j) (Pi.single (reference z j) 1)
        (k z 0 (j + 1) true) (k z 0 j true)
    let ascend (j : ℕ) := modLift (V false 0 j) (V false 0 (j + 1)) (α ϑ true j)
      (pDown false 0 j) (Pi.single (reference false j) 1) (k false 0 j false) (k false 0 (j + 1) false)
    let down (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i, j + 1)) (ι (z, i, j)) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (α ϑ (!z) j) (pDown z i j) (Pi.single Y 1)
        (k z i (j + 1) true) (k z i j true)
    let right (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i + 1, j)) (ι (z, i, j)) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (α ϑ z i) (pRight z i j) (Pi.single Y 1)
        (k z i j true) (k z (i + 1) j true)
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple (M ϑ).ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (fun i j ↦ k z i j true) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    ∀ (h_edge : ∀ z j, j < m → IsEdgeFamily (fun θ ↦ α θ (!z) j)
      (k z 0 j) (k z 0 (j + 1)) false (pDown z 0 j)),
    let J := levelOf (n := ι (false, 0, 0)) (levels ϑ).placeAt ⊥
    let hK := (h_edge false 0 hm).isConjKernelPair_source
    let P := diagonalLinePeriod (d := true) hK (fun _ ↦ ε) σ h_sign h_space a g
    Space.HasPeterssonDiagonalPeriodFormula (Θ := Unit)
      (fun _ ↦ levelSpace ((V false 0 0).formRep (k false 0 0 false)) J)
      (hK false).right (fun _ ↦ P) ((LinearMap.descendingChain (F := fun j ↦ (V true 0 j).Form (k true 0 j true)) (step true) m 0).comp toForm) r →
    let K := levelOf (n := ι (false, 0, m)) (levels ϑ).placeAt ⊥
    let first (y : (V false 0 m).Form (k false 0 m true) × X) :=
      ∑ S ∈ gridTuplesOn (M ϑ).ResidueRing ι (TwoGridPath.first m).edges,
        firstPathDatum m level (blockInlGL σ) χM (firstPointDatum ρ m reference) S *
          P (map S false y.1) (map S true (toForm y.2))
    ∀ {period : (V false 0 m).Form (k false 0 m true) × X → ℂ},
      IsFirstPathPeriodTransfer first
        (fun y ↦ period y / card (GL (ι (false, 0, m)) (T ϑ false).ResidueRing))
        (fun _ ↦ ϑ) scalar β →
    ∀ (x : Gf E (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) κ' → ℂ) (φ : X),
    let lift := compUpTo (fun j ↦ weight false j • ascend j) m (r φ).val
    let analytic : (V false 0 m).Form (FormKernel.ofWeight (V false 0 m) κ e hl) :=
      ⟨lift.val, h_type ▸ lift.property⟩
    let terminal := (V false 0 m).toAlgForm hl analytic
    let delta := (V false 0 m).automorphicDeltaForm hl' K x v
    let delta' : (V false 0 m).Form (k false 0 m true) := ⟨delta.val, h_dual.symm ▸ delta.property⟩
    terminal ∈ levelSpace (algFormRep κ e) K →
    v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ
        (((scalar ϑ : ℂ) / (scalar θ₀ : ℂ)) • terminal.val x) =
      lowerChainPairingFactor (ι (false, 0, m)) κ
        (firstPathLevelFactor (T 1 false) (M 1) m (fun i ↦ ι (false, 0, i)) * β) (scalar θ₀) *
        period (delta', φ) := by
  intro Θ ι levels M T h α χM reference weight step ascend down right ρ level p map h_edge J hK P hr K
    first period h_transfer x v φ lift analytic terminal delta delta' h_level
  have h_integral := integral_compUpTo_eq_firstPathPeriod_of_levelPlaces
    hm chosen apart ϑ V k gap h₀ hχ hOff σ ε h_sign h_space a g pDown pRight r toForm h_edge hr delta' φ
  refine dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer_at_levelOf
    (V false 0 m) hl hl' levels θ₀ h_transfer (delta', φ) x v ⟨terminal, h_level⟩ _ ?_
  rw [ofAlgForm_toAlgForm]
  exact h_integral

open NumberField Matrix Space Fintype ThetaLift.Exchange _root_.Exchange in
/-- The diagonal Petersson map on the chosen level and the weighted first-path
lift give the terminal dual pairing after normalizing the period transfer. -/
theorem dualPairing_automorphicDeltaForm_eq_of_firstPathPeterssonMap
    {E I A X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [AddCommGroup X] [Module ℂ X]
    {levelModulus m t depth : ℕ} [NeZero depth] (hm : 0 < m)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m, IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (ϑ : MFoldTwist E levelModulus m) {gen : RingOfIntegers E}
    (h_ideal : ((LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)).levelModulus depth false).ideal =
      Ideal.span {gen})
    {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (k : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    {χ₀ χ : AutChar E} {w₀ : InfinitePlace E → ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (gap : ℕ) (h₀ : χ₀.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1) (hχ : χ.HasWeight 0 ω)
    (hOff : ∀ w ∉ Set.range chosen, ω w = 1)
    (σ : GridNodeIndex I t false 0 0 ⊕ Unit ≃ GridNodeIndex I t true 0 0)
    (h_sign : Sum.elim (sgn false 0 0) 1 ∘ σ.symm = sgn true 0 0)
    (h_space : V true 0 0 = ((V false 0 0).sum (signedSpace E (1 : Unit → ℤˣ))).reindex σ h_sign)
    (g : GInf E (sgn true 0 0))
    (pDown : ∀ z i j, MvPolynomial (InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
    (pRight : ∀ z i j, MvPolynomial (InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ)
    (toForm : X →ₗ[ℂ] (V true 0 m).Form (k true 0 m true))
    [Nonempty (GridNodeIndex I t false 0 m)] [instStd : (V false 0 m).IsStd]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → GridNodeIndex I t false 0 m → ℤ}
    (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (h_type : k false 0 m false = FormKernel.ofWeight (V false 0 m) κ e hl)
    (h_dual : k false 0 m true = FormKernel.ofWeight (V false 0 m) κ' e' hl')
    (θ₀ : MFoldTwist E levelModulus m) {scalar : MFoldTwist E levelModulus m → ℂˣ} {β : ℂ} :
    let Θ := MFoldTwist E levelModulus m
    let ι (p : GridNode) := GridNodeIndex I t p.1 p.2.1 p.2.2
    let levels (θ : Θ) := LevelPlaces.ofFamilyAndFinset chosen θ.Q (apart θ)
    let M (θ : Θ) := (levels θ).levelModulus depth
    let T (θ : Θ) (z : Bool) := bif z then (levels θ).levelModulus depth false else (levels θ).levelModulus 1
    let h (z : Bool) := gridModulusIdeal_le_triangleIdeal (levels ϑ) (depth := depth) NeZero.one_le (T ϑ) rfl rfl z
    let α (θ : Θ) (z : Bool) (j : ℕ) (L : Type) [Fintype L] :=
      gridLiftChar χ₀ χ gap θ.toTameChar z j (card L)
    let χM := gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart)
    let reference (z : Bool) (j : ℕ) : Matrix (ι (z, 0, j + 1)) (ι (z, 0, j)) (T ϑ z).ResidueRing := inclMatrix _ .inl
    let weight (z : Bool) (j : ℕ) := (card (GL (ι (z, 0, j)) (T ϑ z).ResidueRing) : ℂ)
    let step (z : Bool) (j : ℕ) := weight z j •
      modTransposedLift (V z 0 j) (V z 0 (j + 1)) (α ϑ (!z) j) (pDown z 0 j) (Pi.single (reference z j) 1)
        (k z 0 (j + 1) true) (k z 0 j true)
    let ascend (j : ℕ) := modLift (V false 0 j) (V false 0 (j + 1)) (α ϑ true j)
      (pDown false 0 j) (Pi.single (reference false j) 1) (k false 0 j false) (k false 0 (j + 1) false)
    let down (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i, j + 1)) (ι (z, i, j)) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (α ϑ (!z) j) (pDown z i j) (Pi.single Y 1)
        (k z i (j + 1) true) (k z i j true)
    let right (z : Bool) (i j : ℕ) (Y : Matrix (ι (z, i + 1, j)) (ι (z, i, j)) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (α ϑ z i) (pRight z i j) (Pi.single Y 1)
        (k z i j true) (k z (i + 1) j true)
    let ρ (z : Bool) := Ideal.Quotient.factor (h z)
    let level (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := ι) (ρ true) (z, 0, i)
    let p : GridPath 0 m 0 0 := .column m.zero_le
    let map (S : GridEdgeTuple (M ϑ).ResidueRing ι) (z : Bool) :=
      gridPathFormMap (V z) (fun i j ↦ k z i j true) (fun i j ↦ down z i j (S (columnEdge z i j)))
        (fun i j ↦ right z i j (S (rowEdge z i j))) p
    ∀ (h_edge : ∀ z j, j < m → IsEdgeFamily (fun θ ↦ α θ (!z) j)
      (k z 0 j) (k z 0 (j + 1)) false (pDown z 0 j)),
    let hK := (h_edge false 0 hm).isConjKernelPair_source
    let P := diagonalLinePeriod (d := true) hK 1 σ h_sign h_space 1 g
    let A₀ := levelSpace ((V false 0 0).formRep (k false 0 0 false)) (levelOf chosen ⊥)
    let B := levelSpace ((V true 0 0).formRep (k true 0 0 true)) (principalLevel (ι (true, 0, 0)) gen)
    let descent := ((LinearMap.descendingChain (F := fun j ↦ (V true 0 j).Form (k true 0 j true))
      (step true) m 0).comp toForm)
    ∀ (chain : X →ₗ[ℂ] B), B.subtype.comp chain = descent →
    letI : Module.Finite ℂ A₀ := (V false 0 0).finite_levelSpace (hK false).left ⟨_, isOpen_levelOf⟩
    let r := (diagonalPeterssonMap A₀ B (conjugateDiagonalPeriod (hK false).right P)).comp chain
    let K := levelOf (n := ι (false, 0, m)) (levels ϑ).placeAt ⊥
    let first (y : (V false 0 m).Form (k false 0 m true) × X) :=
      ∑ S ∈ gridTuplesOn (M ϑ).ResidueRing ι (TwoGridPath.first m).edges,
        firstPathDatum m level (blockInlGL σ) χM (firstPointDatum ρ m reference) S *
          P (map S false y.1) (map S true (toForm y.2))
    ∀ {period : (V false 0 m).Form (k false 0 m true) × X → ℂ},
      IsFirstPathPeriodTransfer first
        (fun y ↦ period y / card (GL (ι (false, 0, m)) (T ϑ false).ResidueRing))
        (fun _ ↦ ϑ) scalar β →
    ∀ (x : Gf E (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) κ' → ℂ) (φ : X),
    let lift := compUpTo (fun j ↦ weight false j • ascend j) m (r φ).val
    let analytic : (V false 0 m).Form (FormKernel.ofWeight (V false 0 m) κ e hl) :=
      ⟨lift.val, h_type ▸ lift.property⟩
    let terminal := (V false 0 m).toAlgForm hl analytic
    let delta := (V false 0 m).automorphicDeltaForm hl' K x v
    let delta' : (V false 0 m).Form (k false 0 m true) := ⟨delta.val, h_dual.symm ▸ delta.property⟩
    terminal ∈ levelSpace (algFormRep κ e) K →
    v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ
        (((scalar ϑ : ℂ) / (scalar θ₀ : ℂ)) • terminal.val x) =
      lowerChainPairingFactor (ι (false, 0, m)) κ
        (firstPathLevelFactor (T 1 false) (M 1) m (fun i ↦ ι (false, 0, i)) * β) (scalar θ₀) *
        period (delta', φ) := by
  intro Θ ι levels M T h α χM reference weight step ascend down right ρ level p map h_edge hK P
    A₀ B descent chain h_chain r K first period h_transfer x v φ lift analytic terminal delta delta' h_level
  let J := levelOf (n := ι (false, 0, 0)) (levels ϑ).placeAt ⊥
  have hr : Space.HasPeterssonDiagonalPeriodFormula (Θ := Unit)
      (fun _ ↦ levelSpace ((V false 0 0).formRep (k false 0 0 false)) J)
      (hK false).right (fun _ ↦ P) descent r := by
    rw [← h_chain]
    intro f _ y hy
    exact Space.diagonalPeterssonMap_eq_diagonalLinePeriod hK σ h_sign h_space
      (levels ϑ) h_ideal g (chain f) y hy
  exact dualPairing_automorphicDeltaForm_eq_of_firstPathArrowData
    hm chosen apart ϑ V k gap h₀ hχ hOff σ 1 h_sign h_space 1 g pDown pRight r toForm
    hl hl' h_type h_dual θ₀ h_edge hr h_transfer x v φ h_level

open Real in
/-- Separate the two factors of the denominator of an algebraic lift. -/
lemma log_liftDenominator
    (M natB infinitePlaces columnRank d r : ℕ) (hM : M ≠ 0) (hd : d ≠ 0) :
    Real.log (liftDenominator M natB infinitePlaces columnRank d r : ℝ) =
      2 * infinitePlaces * (2 * columnRank * (2 * columnRank)) * (natB * Real.log M) +
        natB * (r : ℝ) ^ 4 * (natB * Real.log M + Real.log d) := by
  simp [liftDenominator, log_mul, hM, hd]

open Real NumberField in
/-- The last path has the branching denominator and one common lift denominator
for every edge on each of its two rows. -/
lemma lastPathPeriodDenominator_branching_ne_zero_and_log
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
    (d a m lift : ℕ) (hd : d ≠ 0) (ha : a ≠ 0) (h_lift : lift ≠ 0) :
    let N := gridPathPeriodDenominator (TwoGridPath.last m)
      (branchingPairingDenominator n' κ e l d a m) (fun _ ↦ lift)
    N ≠ 0 ∧ Real.log (N : ℝ) =
      (∑ τ : InfinitePlace E,
        m * ((branchingLineExponent (n' := n') κ e l τ).natAbs : ℝ) * (Real.log d + Real.log a)) +
        (m * Real.log lift + m * Real.log lift) := by
  dsimp only
  rw [gridPathPeriodDenominator_last_const]
  have h_pairing : branchingPairingDenominator n' κ e l d a m ≠ 0 := by
    simp [branchingPairingDenominator, hd, ha, Finset.prod_eq_zero_iff]
  refine ⟨mul_ne_zero h_pairing (mul_ne_zero (pow_ne_zero _ h_lift) (pow_ne_zero _ h_lift)), ?_⟩
  calc
    _ = log (branchingPairingDenominator n' κ e l d a m : ℝ) +
        (m * log lift + m * log lift) := by
      simp [log_mul, h_pairing, h_lift]
    _ = _ := by
      simp [branchingPairingDenominator, log_prod, log_mul, hd, ha, -Nat.cast_natAbs]

open Real NumberField Matrix in
/-- The branching line exponent is bounded by the number of boxes and the terminal
Harish-Chandra parameter bound. This bounds the logarithm of the last path denominator. -/
lemma lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_param_bound
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
    {hσ : (s ⊕ᵥ r) ∘ σ.symm = t}
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ} {C : GInf E t → ℂ}
    (h_branch : IsBranchingPairing hσ e e' l l' B C)
    (hl' : IsHCParam κ e l') {boxBound paramBound : ℕ}
    (h_boxes : boxes κ (Fintype.card n') ≤ boxBound)
    (h_param : ∀ τ a, |l' τ a| ≤ (paramBound : ℤ))
    (d a m lift : ℕ) (hd : d ≠ 0) (ha : a ≠ 0) (h_lift : lift ≠ 0) :
    let N := gridPathPeriodDenominator (TwoGridPath.last m)
      (branchingPairingDenominator n' κ e l d a m) (fun _ ↦ lift)
    N ≠ 0 ∧ Real.log (N : ℝ) ≤
      (∑ _τ : InfinitePlace E, (m : ℝ) * ((boxBound + paramBound : ℕ) : ℝ) *
        (Real.log d + Real.log a)) + (m * Real.log lift + m * Real.log lift) := by
  dsimp only
  have h_exact := lastPathPeriodDenominator_branching_ne_zero_and_log
    (n' := n') κ e l d a m lift hd ha h_lift
  refine ⟨h_exact.1, ?_⟩
  rw [h_exact.2]
  apply add_le_add_left
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  have h_exponent :
      (branchingLineExponent (n' := n') κ e l τ).natAbs ≤ boxBound + paramBound :=
    (h_branch.equivariant_spec.2 τ).trans
      (add_le_add h_boxes (DiscreteSeries.Exchange.natAbs_le_of_isHCParam hl' (h_param τ)))
  have h_exponent_real :
      ((branchingLineExponent (n' := n') κ e l τ).natAbs : ℝ) ≤ ((boxBound + paramBound : ℕ) : ℝ) := by
    exact_mod_cast h_exponent
  have h_log_d : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  have h_log_a : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_exponent_real (Nat.cast_nonneg m))
    (add_nonneg h_log_d h_log_a)

open Real NumberField Matrix in
/-- The interlacing parameters determine the branching matrix, and the lift
denominator gives the common edge contribution to the last-path bound. -/
lemma lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_liftDenominator
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n]
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} {l' : NumberField.InfinitePlace E → n' → ℤ}
    (hσ : (s ⊕ᵥ r) ∘ σ.symm = t) (ht : t = 1)
    (hl' : IsHCParam κ e l') (hl : IsHCParam κ' e' (-l))
    (h_interlace : ∀ (τ : NumberField.InfinitePlace E) (x : ℤ),
      ((Finset.univ.filter (fun j : n' ↦ x < l' τ j)).card -
        (Finset.univ.filter (fun i : n ↦ x < l τ i)).card : ℤ) ∈ Finset.Icc 0 1)
    {boxBound paramBound : ℕ}
    (h_boxes : boxes κ (Fintype.card n') ≤ boxBound)
    (h_param : ∀ τ a, |l' τ a| ≤ (paramBound : ℤ))
    (M a m depth columnRank fieldDegree rowRank : ℕ) (hM : M ≠ 0) (ha : a ≠ 0) (hd : fieldDegree ≠ 0) :
    let f := Core.numInfPlaces E
    let N := gridPathPeriodDenominator (TwoGridPath.last m)
      (branchingPairingDenominator n' κ e l (M ^ depth) a m)
      (fun _ ↦ liftDenominator M depth f columnRank fieldDegree rowRank)
    let logLift := 2 * f * (2 * (columnRank : ℝ) * (2 * columnRank)) * (depth * Real.log M) +
      depth * (rowRank : ℝ) ^ 4 * (depth * Real.log M + Real.log fieldDegree)
    N ≠ 0 ∧ Real.log (N : ℝ) ≤
      (∑ _τ : NumberField.InfinitePlace E, (m : ℝ) * ((boxBound + paramBound : ℕ) : ℝ) *
        (depth * Real.log M + Real.log a)) + (m * logLift + m * logLift) := by
  intro f N logLift
  let : Nonempty n' := ⟨σ (.inr ())⟩
  have h_branch := branchingPairingMatrix_spec hσ ht hl' hl h_interlace
  let lift := liftDenominator M depth f columnRank fieldDegree rowRank
  have h_lift : lift ≠ 0 := by simp [lift, liftDenominator, hM, hd]
  have h_log : Real.log (lift : ℝ) = logLift := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      log_liftDenominator M depth f columnRank fieldDegree rowRank hM hd
  simpa only [Nat.cast_pow, Real.log_pow, h_log] using
    lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_param_bound
      h_branch hl' h_boxes h_param (M ^ depth) a m lift (pow_ne_zero _ hM) ha h_lift

/-- Count the powers from all turns, both paths' edge matrices, the endpoint branching
pairing and the class and edge bounds in the last path norm estimate. -/
lemma log_lastPathBranchingNormFactor
    (R : Type*) [Fintype R] [Nonempty R] (m rank boxBound : ℕ)
    (G H : ℝ) (hG : G ≠ 0) (hH : H ≠ 0) :
    let matrices := edgeMatrixCountBound R rank ^ (2 * m)
    let terms := gridPathDatumRootCountBound (TwoGridPath.last m) (vectorCountBound R rank) matrices * matrices
    let branchBound := (boxBound ^ boxBound) ^ 3
    Real.log ((terms : ℝ) * (H ^ m * H ^ (m + 1)) * ((branchBound : ℝ) * G ^ m * G ^ m)) =
      ((rank : ℝ) * m ^ 2 + 4 * m * (rank : ℝ) ^ 2) * Real.log (Fintype.card R) +
        (2 * (m : ℝ) + 1) * Real.log H + 3 * (boxBound : ℝ) * Real.log boxBound +
        2 * (m : ℝ) * Real.log G := by
  dsimp only
  rw [gridPathDatumRootCountBound_last]
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h_branch : ((boxBound : ℝ) ^ boxBound) ≠ 0 := by
    cases boxBound with
    | zero => simp
    | succ n => exact pow_ne_zero _ (Nat.cast_ne_zero.2 n.succ_ne_zero)
  push_cast
  simp [Real.log_mul, Real.log_pow, hG, hH, hR, h_branch]
  ring

/-- The diagram bound for the hook number gives a squared norm bound when
combined with the denominator and the bound for the period. -/
lemma hookNumber_mul_periodBound_sq_le_exp
    {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (rank : Φ → ℕ)
    {N boxBound : ℕ} {sourceLog denominatorLog periodLog productLog : ℝ}
    (h_boxes : (∑ τ : Φ, ∑ h ∈ Finset.range (rank τ), h * κ τ h) ≤ boxBound)
    (h_denominator : (N : ℝ) ≤ Real.exp denominatorLog)
    (h_product : (((boxBound : ℝ) ^ boxBound) ^ 3) *
      Real.exp denominatorLog * Real.exp periodLog ≤ Real.exp productLog) :
    ((hookNumber κ rank : ℝ) * N * (Real.exp periodLog * Real.sqrt (Real.exp sourceLog))) ^ 2 ≤
      Real.exp (2 * productLog + sourceLog) := by
  have h_hook : (0 : ℝ) ≤ hookNumber κ rank := by exact_mod_cast hookNumber_pos.le
  have h_hook_le : (hookNumber κ rank : ℝ) ≤ ((boxBound : ℝ) ^ boxBound) ^ 3 := by
    exact_mod_cast (hookNumber_le h_boxes)
  have h_scale : (hookNumber κ rank : ℝ) * N * Real.exp periodLog ≤ Real.exp productLog :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul h_hook_le h_denominator (Nat.cast_nonneg N) (by positivity))
      (Real.exp_nonneg _)).trans h_product
  calc
    _ ≤ (Real.exp productLog * Real.sqrt (Real.exp sourceLog)) ^ 2 := by
      apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg h_hook (Nat.cast_nonneg N)) (by positivity))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_scale (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (Real.exp_nonneg _), ← Real.exp_nat_mul, Nat.cast_ofNat, Real.exp_add]

open NumberField Space in
/-- The delta form at the lower node and an automorphic form at the upper node
give a family of algebraic forms at the respective sublevels. -/
lemma hasAlgebraicLevels_automorphicDeltaForm_and_levelForm
    {E : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] {s : ∀ z, n z → ℤˣ}
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → InfinitePlace E → ℤ}
    {l : ∀ z, InfinitePlace E → n z → ℤ}
    (V : ∀ z, Space E (n z) (s z)) [∀ z, (V z).IsStd]
    (hl : ∀ z, IsHCParam (κ z) (e z) (l z)) (level : ∀ z, Subgroup (Gf E (n z)))
    (K₀ : Subgroup (Gf E (n false)))
    [HasFiniteType (stdEmbFin (E := E) (n := n false)).range K₀]
    {K₁ : Subgroup (Gf E (n true))}
    (h_left : level false ≤ K₀) (h_right : level true ≤ K₁)
    (x : Gf E (n false)) (v : WeylIndex (n false) (κ false) → ℂ)
    (φ : levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true) (hl true))) K₁) :
    HasAlgebraicLevels V hl level
      (fun z ↦ z.rec ((V false).automorphicDeltaForm (hl false) K₀ x v) φ.val) := by
  rw [hasAlgebraicLevels_iff]
  refine Bool.forall_bool.2 ⟨(V false).toAlgForm_automorphicDeltaForm_mem_levelSpace
    (hl false) K₀ x v h_left, ?_⟩
  exact levelSpace_anti h_right (((V true).algFormEquiv (hl true) K₁).symm φ).prop

/-- At the start of the last path, the delta form has the lower grid level and
the principal-level form has the upper grid level. -/
lemma hasAlgebraicLevels_automorphicDeltaForm_and_principalLevel
    {E I : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {m : ℕ}
    {s : ∀ z : Bool, ι (z, 0, m) → ℤˣ}
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ} {e : Bool → NumberField.InfinitePlace E → ℤ}
    {l : ∀ z, NumberField.InfinitePlace E → ι (z, 0, m) → ℤ}
    (V : ∀ z, Space E (ι (z, 0, m)) (s z)) [∀ z, (V z).IsStd]
    (hl : ∀ z, IsHCParam (κ z) (e z) (l z))
    {M N : Modulus E} (hM : M.ideal ≤ N.ideal)
    {a : NumberField.RingOfIntegers E} (hN : N.ideal = Ideal.span {a})
    (w : I → FinPlace E) (h_places : ∀ i, w i ∈ M.places)
    [HasFiniteType (stdEmbFin (E := E) (n := ι (false, 0, m))).range (levelOf w ⊥)]
    (x : Gf E (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ)
    (φ : levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true) (hl true)))
      (principalLevel (ι (true, 0, m)) a)) :
    HasAlgebraicLevels V hl (fun z ↦ gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (z, 0, m))
      (fun z ↦ z.rec ((V false).automorphicDeltaForm (hl false) (levelOf w ⊥) x v) φ.val) := by
  exact hasAlgebraicLevels_automorphicDeltaForm_and_levelForm V hl
    (fun z ↦ gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (z, 0, m))
    (levelOf w ⊥) (M.levelOfSubgroup_bot_le_levelOf_bot w h_places)
    (gridNodeLevel_le_principalLevel (ι := ι) hM hN (true, 0, m)) x v φ

namespace IsGridPathDatum

open NumberField Space Finset Matrix in
/-- Clearing the denominator of the terminal period of a delta form and a
short form gives a local integer at every prime away from the twist. -/
lemma mul_branchingClassPeriod_mem_embValRing_of_delta_and_shortForm
    {P : Parameters} {tower : ℕ} {I J : Type}
    [Fintype I] [Fintype J] [Nontrivial (InfinitePlace (P.E tower))]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M T : Modulus (P.E tower)) (hM : M.ideal ≤ T.ideal) {m N rank : ℕ}
    (σ : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar (P.E tower))
    {base twist : ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace (P.E tower))} (h_places : chosen ∪ Q ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_source : ∀ z j, (source z j).HasWeight (sourceWeight z j) (gridLiftTamePart base twist z j))
    (h_target : ∀ z j, (target z j).HasWeight (targetWeight z j) (gridLiftTamePart base twist z j))
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel (Ideal.Quotient.factor hM) (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (σ j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    {κ : Bool → NumberField.InfinitePlace (P.E tower) → ℕ → ℕ}
    {e : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_weight : ∀ z j, sourceWeight z j = e z (j + 1))
    (h_lift : ∀ z j, IsLiftWeight (ι (z, j, m)) (ι (z, j + 1, m)) (κ z) (targetWeight z j) (e z j))
    {s : ∀ z : Bool, ι (z, 0, m) → ℤˣ}
    {l₀ : ∀ z, InfinitePlace (P.E tower) → ι (z, 0, m) → ℤ}
    (V : ∀ z, Space (P.E tower) (ι (z, 0, m)) (s z)) [∀ z, (V z).IsStd]
    (hl₀ : ∀ z, IsHCParam (κ z) (e z 0) (l₀ z))
    {a : RingOfIntegers (P.E tower)} (hT : T.ideal = Ideal.span {a})
    (u : J → FinPlace (P.E tower)) (h_places_u : ∀ i, u i ∈ M.places)
    (f : levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true 0) (hl₀ true)))
      (principalLevel (ι (true, 0, m)) a))
    {B : ℝ} (hf : IsIntegralAndWeylNormSqLe B ((V true).toAlgForm (hl₀ true) f.val))
    [Nonempty (ι (false, m, m))]
    {l : NumberField.InfinitePlace (P.E tower) → ι (false, m, m) → ℤ}
    {l' : NumberField.InfinitePlace (P.E tower) → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace (P.E tower)) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' w j} - #{i : ι (false, m, m) | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : I → FinPlace (P.E tower)) (hw : w.Injective)
    (h_card : Fintype.card I = Core.numInfPlaces (P.E tower)) {qPlaces : ℕ}
    (h_q : ∀ i, (w i).q = qPlaces)
    (h_size_places : ∀ (z : Bool) (j : ℕ), j ≤ m → (2 * Fintype.card (ι (z, j, m))) ^ 2 < qPlaces)
    (h_chosenLevel : ∀ (z : Bool) (j : ℕ), j ≤ m →
      gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (z, j, m) ≤ levelOf w ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    {p q A₀ depth columnRank rowRank lineScale : ℕ} [Fact p.Prime] [PadicPlace p] [NeZero A₀]
    (hp : p.Coprime q) (h_modulus : ((q * A₀ ^ depth : ℕ) : 𝓞 (P.E tower)) ∈ M.ideal)
    (hα : (lineScale : 𝔸f (P.E tower)) * (WeilData.α (E := P.E tower)).val ∈ Ô (P.E tower))
    (hα_inv : (WeilData.α (E := P.E tower))⁻¹.val ∈ Ô (P.E tower))
    (h_column : ∀ z j, j ≤ m → Fintype.card (ι (z, j, m)) ≤ 2 * columnRank)
    (h_boxes : ∀ z j, j < m → boxes (κ z) (Fintype.card (ι (z, j + 1, m))) ≤ depth * rowRank ^ 4)
    (x : Gf (P.E tower) (ι (false, 0, m))) (hx : x ∈ integralAbove (ι (false, 0, m)) p)
    (v : WeylIndex (ι (false, 0, m)) (κ false) → ℤ) :
    let K := levelOf (n := ι (false, 0, m)) u ⊥
    let y (z : Bool) : (V z).Form (FormKernel.ofWeight (V z) (κ z) (e z 0) (hl₀ z)) :=
      z.rec ((V false).automorphicDeltaForm (hl₀ false) K x (Int.cast ∘ v)) f.val
    let φ (z : Bool) := (V z).toAlgForm (hl₀ z) (y z)
    let d := liftDenominator A₀ depth (Core.numInfPlaces (P.E tower)) columnRank P.d rowRank
    let k (z : Bool) (j : ℕ) := thetaKernel (h_lift z j) (1 * P.jetScale tower)
      (h_weight z j ▸ h_source z j) (h_target z j) (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (z, j, m))
    let pairingDenominator := branchingPairingDenominator (ι (true, m, m))
      (κ true) (e true m) l (A₀ ^ depth) lineScale m
    let denominator := gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ d)
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M (P.vacuumScale tower) S (rowEdge z j m)) m (φ z)
    denominator * branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
      (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (false, m, m)) (σ m) hl
      (branchingFlipPoint M (σ m) m) terminal ∈ embValRing := by
  intro K y φ d k pairingDenominator denominator terminal
  have hφ := (hasAlgebraicLevels_iff _ _ _ _).1
    (hasAlgebraicLevels_automorphicDeltaForm_and_principalLevel V hl₀ hM hT u h_places_u
      x (Int.cast ∘ v) f)
  have h_int : ∀ (z : Bool) (g : Gf (P.E tower) (ι (z, 0, m))),
      weylGauge (κ z) (e z 0) g ((φ z).val g) ≤ 1 :=
    Bool.forall_bool.2
      ⟨(V false).weylGauge_toAlgForm_automorphicDeltaForm_le_one (hl₀ false) K x hx v,
        fun g ↦ by simpa only [mul_one] using hf.1 p g⟩
  exact mul_branchingClassPeriod_mem_embValRing_of_vacuumDatum M (Ideal.Quotient.factor hM)
    σ source target h_places h_base h_twist h_source h_target hΨ h_weight h_lift φ hφ hl hl'
    h_interlace w hw h_card h_q h_size_places h_chosenLevel h_rank hp h_modulus hα hα_inv h_column h_boxes h_int

open NumberField Space Finset Matrix in
/-- The initial delta vector and the short form bound the terminal period
together with the class count and the edge estimates. -/
lemma norm_branchingClassPeriod_le_of_delta_and_shortForm
    {P : Parameters} {tower : ℕ} {I : Type}
    [Fintype I] [Nontrivial (InfinitePlace (P.E tower))]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M T : Modulus (P.E tower)) (hM : M.ideal ≤ T.ideal) {m N rank : ℕ}
    (diag : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar (P.E tower))
    {base twist : ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace (P.E tower))} (h_places : chosen ∪ Q ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_source : ∀ z j, (source z j).HasWeight (sourceWeight z j) (gridLiftTamePart base twist z j))
    (h_target : ∀ z j, (target z j).HasWeight (targetWeight z j) (gridLiftTamePart base twist z j))
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel (Ideal.Quotient.factor hM) (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (diag j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    {κ : Bool → NumberField.InfinitePlace (P.E tower) → ℕ → ℕ}
    {e : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_weight : ∀ z j, sourceWeight z j = e z (j + 1))
    (h_lift : ∀ z j, IsLiftWeight (ι (z, j, m)) (ι (z, j + 1, m)) (κ z) (targetWeight z j) (e z j))
    {s : ∀ z : Bool, ι (z, 0, m) → ℤˣ}
    {l₀ : ∀ z, InfinitePlace (P.E tower) → ι (z, 0, m) → ℤ}
    (V : ∀ z, Space (P.E tower) (ι (z, 0, m)) (s z)) [∀ z, (V z).IsStd]
    (hl₀ : ∀ z, IsHCParam (κ z) (e z 0) (l₀ z))
    {a : RingOfIntegers (P.E tower)} (hT : T.ideal = Ideal.span {a})
    (S : LevelPlaces (P.E tower)) (h_places_u : ∀ i, S.placeAt i ∈ M.places)
    (f : levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true 0) (hl₀ true)))
      (principalLevel (ι (true, 0, m)) a))
    {B : ℝ} (hf : IsIntegralAndWeylNormSqLe B ((V true).toAlgForm (hl₀ true) f.val))
    [Nonempty (ι (false, m, m))]
    {l : NumberField.InfinitePlace (P.E tower) → ι (false, m, m) → ℤ}
    {l' : NumberField.InfinitePlace (P.E tower) → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace (P.E tower)) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' w j} - #{i : ι (false, m, m) | x < l w i} : ℤ) ∈ Icc 0 1)
    (selected : I → S.ChosenIndex) (hw : (S.chosenPlace ∘ selected).Injective)
    (h_card : Fintype.card I = Core.numInfPlaces (P.E tower)) {q : ℕ}
    (h_q : ∀ i, (S.chosenPlace (selected i)).q = q)
    (h_size_places : ∀ (z : Bool) (j : ℕ), j ≤ m → (2 * Fintype.card (ι (z, j, m))) ^ 2 < q)
    (h_chosenLevel : ∀ (z : Bool) (j : ℕ), j ≤ m →
      gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (z, j, m) ≤ levelOf (S.chosenPlace ∘ selected) ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    (σ : ℂ ≃+* ℂ) {G H : ℝ} {boxBound : ℕ}
    (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h_terminal : boxes (κ true) (Fintype.card (ι (true, m, m))) ≤ boxBound)
    (indexBound : ℕ) [NeZero indexBound]
    (h_level : (indexBound : RingOfIntegers (P.E tower)) ∈ M.ideal)
    {d : ℕ} [NeZero d] (hd : (d : RingOfIntegers (P.E tower)) ∈ differentIdeal ℤ (RingOfIntegers (P.E tower)))
    {B₀ B₁ : ℝ}
    (h_basis : let f := Core.numInfPlaces (P.E tower)
      let c : ℕ := 1 + 2 * (6 * d * (f * rank) ^ 2) ^ 3
      (4 * f * rank ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces (P.E tower) * rank ^ 2 : ℕ) ≤ B₁)
    (h_count : Real.exp (B₀ + B₁ * Real.log indexBound) ≤ H)
    (h_boxes : ∀ z j, j < m → boxes (κ z) (Fintype.card (ι (z, j + 1, m))) ≤ boxBound)
    (h_size : ∀ z j, j < m →
      P.jetSizeBound tower (ι (z, j, m)) (ι (z, j + 1, m)) 1 1
        (Fintype.card (P.Φ tower × Fin (Fintype.card (ι (z, j, m)))) *
          ((boxBound : ℝ) / 1 + Real.log boxBound.factorial +
            boxBound * |Real.log (‖σ 1‖ ^ 2 / P.bigOmega tower)|) / 2) ≤ G)
    (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ) :
    let K := levelOf (n := ι (false, 0, m)) S.placeAt ⊥
    let y (z : Bool) : (V z).Form (FormKernel.ofWeight (V z) (κ z) (e z 0) (hl₀ z)) :=
      z.rec ((V false).automorphicDeltaForm (hl₀ false) K x v) f.val
    let φ (z : Bool) := (V z).toAlgForm (hl₀ z) (y z)
    let k (z : Bool) (j : ℕ) := thetaKernel (h_lift z j) (1 * P.jetScale tower)
      (h_weight z j ▸ h_source z j) (h_target z j) (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (z, j, m))
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M (P.vacuumScale tower) S (rowEdge z j m)) m (φ z)
    let terms := N * edgeMatrixCountBound M.ResidueRing rank ^ (2 * m)
    let branchBound : ℕ := (boxBound ^ boxBound) ^ 3
    ‖σ (branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
      (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor hM) (false, m, m)) (diag m) hl
      (branchingFlipPoint M (diag m) m) terminal)‖ ≤
      (terms * (H ^ m * H ^ (m + 1)) * (branchBound * G ^ m * G ^ m)) *
        √(weylNormSq (σ ∘ v)) * √B := by
  intro K y φ k terminal terms branchBound
  have hφ := (hasAlgebraicLevels_iff _ _ _ _).1
    (hasAlgebraicLevels_automorphicDeltaForm_and_principalLevel V hl₀ hM hT S.placeAt h_places_u x v f)
  let Bz (z : Bool) := if z then B else weylNormSq (σ ∘ v)
  have h_init : ∀ (z : Bool) (g : Gf (P.E tower) (ι (z, 0, m))),
      weylNormSq (σ ∘ (φ z).val g) ≤ Bz z :=
    Bool.forall_bool.2
      ⟨(V false).weylNormSq_toAlgForm_automorphicDeltaForm_le_of_chosenPlaces
        (hl₀ false) S selected hw h_card h_q (h_size_places false 0 zero_le) x v σ, hf.2 σ⟩
  exact norm_branchingClassPeriod_le_of_vacuumDatum M (Ideal.Quotient.factor hM)
    diag source target h_places h_base h_twist h_source h_target hΨ h_weight h_lift φ hφ hl hl'
    h_interlace (S.chosenPlace ∘ selected) hw h_card h_q h_size_places h_chosenLevel h_rank
    σ hG hH h_terminal indexBound h_level hd h_basis h_index h_count h_boxes h_size h_init

end IsGridPathDatum

open NumberField Space Finset Matrix in
/-- The last path gives an integral and conjugate-norm bounded period family on
the short forms, with the denominator and norm factors from the path. -/
theorem isBoundedIntegralPeriodFamily_of_lastPathData
    {P : Parameters} {tower : ℕ} {Θ I : Type}
    [Fintype I] [Nontrivial (InfinitePlace (P.E tower))]
    {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {m rank : ℕ} (M T : Θ → Modulus (P.E tower))
    (hM : ∀ θ, (M θ).ideal ≤ (T θ).ideal)
    {a : RingOfIntegers (P.E tower)} (hT : ∀ θ, (T θ).ideal = Ideal.span {a})
    (diag : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Θ → Bool → ℕ → AutChar (P.E tower))
    {base : ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ}
    (twist : Θ → ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ)
    {chosen : Set (FinPlace (P.E tower))} {Q : Θ → Set (FinPlace (P.E tower))}
    (h_places : ∀ θ, chosen ∪ Q θ ⊆ (M θ).places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ θ w, w ∉ Q θ → twist θ w = 1)
    {sourceWeight targetWeight : Bool → ℕ → InfinitePlace (P.E tower) → ℤ}
    (h_source : ∀ θ z j, (source θ z j).HasWeight (sourceWeight z j) (gridLiftTamePart base (twist θ) z j))
    (h_target : ∀ θ z j, (target θ z j).HasWeight (targetWeight z j) (gridLiftTamePart base (twist θ) z j))
    (Ψ : ∀ θ, GridEdgeTuple (M θ).ResidueRing ι → ℂ) (termsBound : Θ → ℕ)
    (hΨ : ∀ θ, IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m
        (fun z ↦ gridNodeResidueLevel (Ideal.Quotient.factor (hM θ)) (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (diag j)))
      (gridEdgeResidueCharacter (M θ) (gridLiftTamePart base (twist θ)))
      (termsBound θ) (TwoGridPath.last m).edges (Ψ θ))
    {κ : Bool → InfinitePlace (P.E tower) → ℕ → ℕ}
    {e : Bool → ℕ → InfinitePlace (P.E tower) → ℤ}
    (h_weight : ∀ z j, sourceWeight z j = e z (j + 1))
    (h_lift : ∀ z j, IsLiftWeight (ι (z, j, m)) (ι (z, j + 1, m)) (κ z) (targetWeight z j) (e z j))
    {s : ∀ z : Bool, ι (z, 0, m) → ℤˣ}
    {l₀ : ∀ z, InfinitePlace (P.E tower) → ι (z, 0, m) → ℤ}
    (V : ∀ z, Space (P.E tower) (ι (z, 0, m)) (s z)) [∀ z, (V z).IsStd]
    (hl₀ : ∀ z, IsHCParam (κ z) (e z 0) (l₀ z))
    [Nonempty (ι (false, m, m))]
    {l : InfinitePlace (P.E tower) → ι (false, m, m) → ℤ}
    {l' : InfinitePlace (P.E tower) → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (τ : InfinitePlace (P.E tower)) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' τ j} - #{i : ι (false, m, m) | x < l τ i} : ℤ) ∈ Icc 0 1)
    (S : Θ → LevelPlaces (P.E tower)) (h_places_S : ∀ θ i, (S θ).placeAt i ∈ (M θ).places)
    (selected : ∀ θ, I → (S θ).ChosenIndex) (hw : ∀ θ, ((S θ).chosenPlace ∘ selected θ).Injective)
    (h_card : Fintype.card I = Core.numInfPlaces (P.E tower)) {qPlaces : ℕ}
    (h_q : ∀ θ i, ((S θ).chosenPlace (selected θ i)).q = qPlaces)
    (h_size_places : ∀ (z : Bool) (j : ℕ), j ≤ m → (2 * Fintype.card (ι (z, j, m))) ^ 2 < qPlaces)
    (h_chosenLevel : ∀ θ (z : Bool) (j : ℕ), j ≤ m →
      gridNodeLevel (ι := ι) (M θ) (Ideal.Quotient.factor (hM θ)) (z, j, m) ≤
        levelOf ((S θ).chosenPlace ∘ selected θ) ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    {A₀ depth columnRank rowRank lineScale : ℕ} [NeZero A₀] [NeZero lineScale]
    (q : Θ → ℕ) (h_modulus : ∀ θ, ((q θ * A₀ ^ depth : ℕ) : 𝓞 (P.E tower)) ∈ (M θ).ideal)
    (hα : (lineScale : 𝔸f (P.E tower)) * (WeilData.α (E := P.E tower)).val ∈ Ô (P.E tower))
    (hα_inv : (WeilData.α (E := P.E tower))⁻¹.val ∈ Ô (P.E tower))
    (h_column : ∀ z j, j ≤ m → Fintype.card (ι (z, j, m)) ≤ 2 * columnRank)
    (h_boxes : ∀ z j, j < m → boxes (κ z) (Fintype.card (ι (z, j + 1, m))) ≤ depth * rowRank ^ 4)
    (θ₀ : Θ) {B G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h_terminal : boxes (κ true) (Fintype.card (ι (true, m, m))) ≤ depth * rowRank ^ 4)
    (indexBound : ℕ) [NeZero indexBound]
    (h_level : (indexBound : RingOfIntegers (P.E tower)) ∈ (M θ₀).ideal)
    {d : ℕ} [NeZero d] (hd : (d : RingOfIntegers (P.E tower)) ∈ differentIdeal ℤ (RingOfIntegers (P.E tower)))
    {B₀ B₁ : ℝ}
    (h_basis : let f := Core.numInfPlaces (P.E tower)
      let c : ℕ := 1 + 2 * (6 * d * (f * rank) ^ 2) ^ 3
      (4 * f * rank ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces (P.E tower) * rank ^ 2 : ℕ) ≤ B₁)
    (h_count : Real.exp (B₀ + B₁ * Real.log indexBound) ≤ H)
    (h_size : ∀ (σ : ℂ ≃+* ℂ) z j, j < m →
      P.jetSizeBound tower (ι (z, j, m)) (ι (z, j + 1, m)) 1 1
        (Fintype.card (P.Φ tower × Fin (Fintype.card (ι (z, j, m)))) *
          (((depth * rowRank ^ 4 : ℕ) : ℝ) / 1 + Real.log (depth * rowRank ^ 4).factorial +
            (depth * rowRank ^ 4 : ℕ) * |Real.log (‖σ 1‖ ^ 2 / P.bigOmega tower)|) / 2) ≤ G) :
    let F := levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true 0) (hl₀ true)))
      (principalLevel (ι (true, 0, m)) a)
    let Y : Set F := {f | IsIntegralAndWeylNormSqLe B ((V true).toAlgForm (hl₀ true) f.val)}
    let ρ (θ : Θ) := Ideal.Quotient.factor (hM θ)
    let K (θ : Θ) := levelOf (n := ι (false, 0, m)) (S θ).placeAt ⊥
    let y (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ)
        (z : Bool) : (V z).Form (FormKernel.ofWeight (V z) (κ z) (e z 0) (hl₀ z)) :=
      z.rec ((V false).automorphicDeltaForm (hl₀ false) (K θ) x v) f.val
    let k (θ : Θ) (z : Bool) (j : ℕ) := thetaKernel (h_lift z j) (1 * P.jetScale tower)
      (h_weight z j ▸ h_source θ z j) (h_target θ z j) (gridNodeLevel (ι := ι) (M θ) (ρ θ) (z, j, m))
    let terminal (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ)
        (X : GridEdgeTuple (M θ).ResidueRing ι) (z : Bool) :=
      chain (k θ z) (fun j ↦ gridEdgeVacuumDatum (M θ) (P.vacuumScale tower) X (rowEdge z j m)) m
        ((V z).toAlgForm (hl₀ z) (y θ f x v z))
    let Ξ (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ) :=
      branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
        (gridTuplesOn (M θ).ResidueRing ι (TwoGridPath.last m).edges) (Ψ θ)
        (gridNodeLevel (ι := ι) (M θ) (ρ θ) (false, m, m)) (diag m) hl
        (branchingFlipPoint (M θ) (diag m) m) (terminal θ f x v)
    let edgeDenominator := liftDenominator A₀ depth (Core.numInfPlaces (P.E tower)) columnRank P.d rowRank
    let pairingDenominator := branchingPairingDenominator (ι (true, m, m)) (κ true) (e true m) l
      (A₀ ^ depth) lineScale m
    let denominator := gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ edgeDenominator)
    let terms := termsBound θ₀ * edgeMatrixCountBound (M θ₀).ResidueRing rank ^ (2 * m)
    let boxBound := depth * rowRank ^ 4
    let C : ℝ := (terms * (H ^ m * H ^ (m + 1)) * (((boxBound ^ boxBound) ^ 3 : ℕ) * G ^ m * G ^ m)) * √B
    IsBoundedIntegralPeriodFamily θ₀ Y denominator (fun _ ↦ C) (fun p θ ↦ p.Coprime (q θ)) Ξ := by
  intro F Y ρ K y k terminal Ξ edgeDenominator pairingDenominator denominator terms boxBound C
  have h_edge : edgeDenominator ≠ 0 := by simp [edgeDenominator, liftDenominator, NeZero.ne]
  have h_denominator : denominator ≠ 0 :=
    (lastPathPeriodDenominator_branching_ne_zero_and_log
      (n' := ι (true, m, m)) (κ true) (e true m) l (A₀ ^ depth) lineScale m edgeDenominator
      (pow_ne_zero _ (NeZero.ne A₀)) (NeZero.ne lineScale) h_edge).1
  let φ (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m)))
      (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ) (z : Bool) :=
    (V z).toAlgForm (hl₀ z) (y θ f x v z)
  have h_algebraic (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m)))
      (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ) (z : Bool) :
      φ θ f x v z ∈ levelSpace (algFormRep (κ z) (e z 0))
        (gridNodeLevel (ι := ι) (M θ) (ρ θ) (z, 0, m)) :=
    (hasAlgebraicLevels_iff _ _ _ _).1
      (hasAlgebraicLevels_automorphicDeltaForm_and_principalLevel V hl₀ (hM θ) (hT θ)
        (S θ).placeAt (h_places_S θ) x v f) z
  have h_free (θ : Θ) (z : Bool) (j : ℕ) (hj : j ≤ m) (g : Gf (P.E tower) (ι (z, j, m))) :
      classAut stdRatPoints (gridNodeLevel (ι := ι) (M θ) (ρ θ) (z, j, m)) g = ⊥ :=
    AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard (hw θ) h_card (h_q θ)
      (h_size_places z j hj) (h_chosenLevel θ z j hj) g
  have h_class (z : Bool) (j : ℕ) (hj : j ≤ m) :
      (Nat.card (StdClasses (gridNodeLevel (ι := ι) (M θ₀) (ρ θ₀) (z, j, m))) : ℝ) ≤ H := by
    have hK : principalLevel (ι (z, j, m)) (indexBound : RingOfIntegers (P.E tower)) ≤
        gridNodeLevel (ι := ι) (M θ₀) (ρ θ₀) (z, j, m) :=
      Modulus.principalLevel_le_levelOfSubgroup h_level
    exact (UnitaryGroups.Space.card_stdClasses_le_exp_add_log_of_shortBasis
      hd indexBound rank (h_rank (z, j, m) ⟨hj, le_rfl⟩) hK h_basis h_index).trans h_count
  refine ⟨h_denominator, fun _ ↦ by dsimp only [C]; positivity, ?_, ?_⟩
  · intro f hf θ p _ j hp x hx v
    let : PadicPlace p := j
    have h_int : ∀ z (g : Gf (P.E tower) (ι (z, 0, m))),
        weylGauge (κ z) (e z 0) g ((φ θ f x (Int.cast ∘ v) z).val g) ≤ 1 :=
      Bool.forall_bool.2
        ⟨(V false).weylGauge_toAlgForm_automorphicDeltaForm_le_one (hl₀ false) (K θ) x hx v,
          fun g ↦ by simpa only [mul_one] using hf.1 p g⟩
    refine IsGridPathDatum.mul_branchingClassPeriod_mem_embValRing
      (M θ) (ρ θ) (P.vacuumScale tower) diag (source θ) (target θ)
      (h_places θ) h_base (h_twist θ) (h_source θ) (h_target θ) (hΨ θ) (k θ)
      (fun _ _ ↦ rfl) (φ θ f x (Int.cast ∘ v)) (h_algebraic θ f x (Int.cast ∘ v))
      hl hl' h_interlace (h_free θ) h_rank hp (h_modulus θ) hα hα_inv ?_ h_int
    intro X z j hj
    exact P.smul_vacuumDatum_indicator_mem_raises_of_rank_le
      (columnRank := columnRank) (rowRank := rowRank) (h_lift z j)
      (h_weight z j ▸ h_source θ z j) (h_target θ z j)
      (gridNodeLevel (ι := ι) (M θ) (ρ θ) (z, j, m)) (X (rowEdge z j m))
      (h_modulus θ) hp (h_column z j hj.le) (h_column z (j + 1) hj) (h_boxes z j hj)
  · intro f hf σ x v
    let Bz (z : Bool) := if z then B else weylNormSq (σ ∘ v)
    have h_init : ∀ (z : Bool) (g : Gf (P.E tower) (ι (z, 0, m))),
        weylNormSq (σ ∘ (φ θ₀ f x v z).val g) ≤ Bz z :=
      Bool.forall_bool.2
        ⟨(V false).weylNormSq_toAlgForm_automorphicDeltaForm_le_of_chosenPlaces
          (hl₀ false) (S θ₀) (selected θ₀) (hw θ₀) h_card (h_q θ₀)
          (h_size_places false 0 zero_le) x v σ, hf.2 σ⟩
    refine (IsGridPathDatum.norm_branchingClassPeriod_le_of_classCount_le
      (M θ₀) (ρ θ₀) (P.vacuumScale tower) diag (source θ₀) (target θ₀)
      (h_places θ₀) h_base (h_twist θ₀) (h_source θ₀) (h_target θ₀) (hΨ θ₀) (k θ₀)
      (fun _ _ ↦ rfl) (φ θ₀ f x v) (h_algebraic θ₀ f x v)
      hl hl' h_interlace (h_free θ₀) h_rank σ hG hH h_terminal h_class ?_ h_init).trans_eq ?_
    · intro X z j hj g h x
      exact P.sqrt_weylNormSq_vacuumDatum_indicator_le_of_boxes_le
        (ha := h_weight z j ▸ h_source θ₀ z j) (hb := h_target θ₀ z j)
        (h_lift z j) (gridNodeLevel (ι := ι) (M θ₀) (ρ θ₀) (z, j, m))
        (X (rowEdge z j m)) σ (h_boxes z j hj) (h_size σ z j hj) g h x
    · simp only [Bz, Bool.false_eq_true, ite_false, ite_true]
      dsimp only [C, terms, boxBound]
      ring

open NumberField Space Finset Matrix in
/-- The short forms at the chosen principal level and their last-path period
bounds give a spanning family after the central projection. -/
theorem span_auxiliaryLifts_of_lastPathData
    {P : Parameters} {tower : ℕ} {Θ I Hα U : Type}
    [Group Hα] [Fintype Hα] [AddCommGroup U] [Module ℂ U]
    [Fintype I] [Nontrivial (InfinitePlace (P.E tower))]
    {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {m rank : ℕ} (M T : Θ → Modulus (P.E tower))
    (hM : ∀ θ, (M θ).ideal ≤ (T θ).ideal)
    {a : RingOfIntegers (P.E tower)} (hT : ∀ θ, (T θ).ideal = Ideal.span {a})
    (diag : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Θ → Bool → ℕ → AutChar (P.E tower))
    {base : ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ}
    (twist : Θ → ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ)
    {chosen : Set (FinPlace (P.E tower))} {Q : Θ → Set (FinPlace (P.E tower))}
    (h_places : ∀ θ, chosen ∪ Q θ ⊆ (M θ).places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ θ w, w ∉ Q θ → twist θ w = 1)
    {sourceWeight targetWeight : Bool → ℕ → InfinitePlace (P.E tower) → ℤ}
    (h_source : ∀ θ z j, (source θ z j).HasWeight (sourceWeight z j) (gridLiftTamePart base (twist θ) z j))
    (h_target : ∀ θ z j, (target θ z j).HasWeight (targetWeight z j) (gridLiftTamePart base (twist θ) z j))
    (Ψ : ∀ θ, GridEdgeTuple (M θ).ResidueRing ι → ℂ) (termsBound : Θ → ℕ)
    (hΨ : ∀ θ, IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m
        (fun z ↦ gridNodeResidueLevel (Ideal.Quotient.factor (hM θ)) (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (diag j)))
      (gridEdgeResidueCharacter (M θ) (gridLiftTamePart base (twist θ)))
      (termsBound θ) (TwoGridPath.last m).edges (Ψ θ))
    {κ : Bool → InfinitePlace (P.E tower) → ℕ → ℕ}
    {e : Bool → ℕ → InfinitePlace (P.E tower) → ℤ}
    (h_weight : ∀ z j, sourceWeight z j = e z (j + 1))
    (h_lift : ∀ z j, IsLiftWeight (ι (z, j, m)) (ι (z, j + 1, m)) (κ z) (targetWeight z j) (e z j))
    {s : ∀ z : Bool, ι (z, 0, m) → ℤˣ}
    {l₀ : ∀ z, InfinitePlace (P.E tower) → ι (z, 0, m) → ℤ}
    (V : ∀ z, Space (P.E tower) (ι (z, 0, m)) (s z)) [∀ z, (V z).IsStd]
    (hl₀ : ∀ z, IsHCParam (κ z) (e z 0) (l₀ z))
    [Nonempty (ι (false, m, m))] [Nonempty (ι (true, 0, m))]
    {l : InfinitePlace (P.E tower) → ι (false, m, m) → ℤ}
    {l' : InfinitePlace (P.E tower) → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (τ : InfinitePlace (P.E tower)) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' τ j} - #{i : ι (false, m, m) | x < l τ i} : ℤ) ∈ Icc 0 1)
    (S : Θ → LevelPlaces (P.E tower)) (h_places_S : ∀ θ i, (S θ).placeAt i ∈ (M θ).places)
    (selected : ∀ θ, I → (S θ).ChosenIndex) (hw : ∀ θ, ((S θ).chosenPlace ∘ selected θ).Injective)
    (h_card : Fintype.card I = Core.numInfPlaces (P.E tower)) {qPlaces : ℕ}
    (h_q : ∀ θ i, ((S θ).chosenPlace (selected θ i)).q = qPlaces)
    (h_size_places : ∀ (z : Bool) (j : ℕ), j ≤ m → (2 * Fintype.card (ι (z, j, m))) ^ 2 < qPlaces)
    (h_chosenLevel : ∀ θ (z : Bool) (j : ℕ), j ≤ m →
      gridNodeLevel (ι := ι) (M θ) (Ideal.Quotient.factor (hM θ)) (z, j, m) ≤
        levelOf ((S θ).chosenPlace ∘ selected θ) ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    {A₀ depth columnRank rowRank lineScale : ℕ} [NeZero A₀] [NeZero lineScale]
    (q : Θ → ℕ) (h_modulus : ∀ θ, ((q θ * A₀ ^ depth : ℕ) : 𝓞 (P.E tower)) ∈ (M θ).ideal)
    (hα : (lineScale : 𝔸f (P.E tower)) * (WeilData.α (E := P.E tower)).val ∈ Ô (P.E tower))
    (hα_inv : (WeilData.α (E := P.E tower))⁻¹.val ∈ Ô (P.E tower))
    (h_column : ∀ z j, j ≤ m → Fintype.card (ι (z, j, m)) ≤ 2 * columnRank)
    (h_boxes : ∀ z j, j < m → boxes (κ z) (Fintype.card (ι (z, j + 1, m))) ≤ depth * rowRank ^ 4)
    (θ₀ : Θ) {B G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h_terminal : boxes (κ true) (Fintype.card (ι (true, m, m))) ≤ depth * rowRank ^ 4)
    (indexBound : ℕ) [NeZero indexBound]
    (h_level : (indexBound : RingOfIntegers (P.E tower)) ∈ (M θ₀).ideal)
    {d : ℕ} [NeZero d] (hd : (d : RingOfIntegers (P.E tower)) ∈ differentIdeal ℤ (RingOfIntegers (P.E tower)))
    {B₀ B₁ : ℝ}
    (h_basis : let f := Core.numInfPlaces (P.E tower)
      let c : ℕ := 1 + 2 * (6 * d * (f * rank) ^ 2) ^ 3
      (4 * f * rank ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces (P.E tower) * rank ^ 2 : ℕ) ≤ B₁)
    (h_count : Real.exp (B₀ + B₁ * Real.log indexBound) ≤ H)
    (h_size : ∀ (σ : ℂ ≃+* ℂ) z j, j < m →
      P.jetSizeBound tower (ι (z, j, m)) (ι (z, j + 1, m)) 1 1
        (Fintype.card (P.Φ tower × Fin (Fintype.card (ι (z, j, m)))) *
          (((depth * rowRank ^ 4 : ℕ) : ℝ) / 1 + Real.log (depth * rowRank ^ 4).factorial +
            (depth * rowRank ^ 4 : ℕ) * |Real.log (‖σ 1‖ ^ 2 / P.bigOmega tower)|) / 2) ≤ G)
    {gen : RingOfIntegers (P.E tower)} [Fact (gen ≠ 0)] [NeZero depth] (hgen : a = gen ^ depth)
    (h_mem_gen : ∀ i, gen ∈ ((S θ₀).chosenPlace (selected θ₀ i)).asIdeal)
    {shortBoxes : ℕ}
    (h_short_boxes : Fintype.card (ι (true, 0, m)) * Fintype.card (InfinitePlace (P.E tower)) +
      boxes (κ true) (Fintype.card (ι (true, 0, m))) ≤ shortBoxes)
    (h_short_norm : (shortBasisConst (P.E tower) (ι (true, 0, m)) d : ℝ) ^ (6 * shortBoxes) ≤ B)
    (action : Representation ℂ Hα U) (ε : MonoidAlgebra ℂ Hα) (hε : IsCentralProj ε)
    {K₁ : (θ : Θ) → Subgroup (∀ i : (S θ).ChosenIndex ⊕ (S θ).TwistIndex,
      GL (ι (false, 0, m)) (ResField ((S θ).placeAt i)))}
    {χ : (θ : Θ) → K₁ θ →* ℂ} {κ₁ : InfinitePlace (P.E tower) → ℕ → ℕ}
    {e₁ : InfinitePlace (P.E tower) → ℤ}
    (L : (θ : Θ) → U →ₗ[ℂ] (S θ).LevelForm (K₁ θ) (χ θ) κ₁ e₁)
    (t : Θ → Hα → stdLevel (P.E tower) (ι (false, 0, m)))
    (h_translate : ∀ θ i y g, L θ (action i y) g = L θ y (g * (t θ i : Gf (P.E tower) (ι (false, 0, m)))))
    {γ : Θ → ℂ} (hγ₀ : γ θ₀ = 1)
    {A : Matrix (WeylIndex (ι (false, 0, m)) (κ false)) (WeylIndex (ι (false, 0, m)) κ₁) ℤ}
    {l₁ : InfinitePlace (P.E tower) → ι (false, 0, m) → ℤ}
    (hA : IsDualPairing κ₁ (κ false) e₁ (e false 0) l₁ A)
    {β : ℂ} :
    let F := levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true 0) (hl₀ true)))
      (principalLevel (ι (true, 0, m)) a)
    let ρ (θ : Θ) := Ideal.Quotient.factor (hM θ)
    let K (θ : Θ) := levelOf (n := ι (false, 0, m)) (S θ).placeAt ⊥
    let y (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ)
        (z : Bool) : (V z).Form (FormKernel.ofWeight (V z) (κ z) (e z 0) (hl₀ z)) :=
      z.rec ((V false).automorphicDeltaForm (hl₀ false) (K θ) x v) f.val
    let k (θ : Θ) (z : Bool) (j : ℕ) := thetaKernel (h_lift z j) (1 * P.jetScale tower)
      (h_weight z j ▸ h_source θ z j) (h_target θ z j) (gridNodeLevel (ι := ι) (M θ) (ρ θ) (z, j, m))
    let terminal (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ)
        (X : GridEdgeTuple (M θ).ResidueRing ι) (z : Bool) :=
      chain (k θ z) (fun j ↦ gridEdgeVacuumDatum (M θ) (P.vacuumScale tower) X (rowEdge z j m)) m
        ((V z).toAlgForm (hl₀ z) (y θ f x v z))
    let Ξ (θ : Θ) (f : F) (x : Gf (P.E tower) (ι (false, 0, m))) (v : WeylIndex (ι (false, 0, m)) (κ false) → ℂ) :=
      branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
        (gridTuplesOn (M θ).ResidueRing ι (TwoGridPath.last m).edges) (Ψ θ)
        (gridNodeLevel (ι := ι) (M θ) (ρ θ) (false, m, m)) (diag m) hl
        (branchingFlipPoint (M θ) (diag m) m) (terminal θ f x v)
    let edgeDenominator := liftDenominator A₀ depth (Core.numInfPlaces (P.E tower)) columnRank P.d rowRank
    let pairingDenominator := branchingPairingDenominator (ι (true, m, m)) (κ true) (e true m) l
      (A₀ ^ depth) lineScale m
    let denominator := gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ edgeDenominator)
    let terms := termsBound θ₀ * edgeMatrixCountBound (M θ₀).ResidueRing rank ^ (2 * m)
    let boxBound := depth * rowRank ^ 4
    let exactC : ℝ := (terms * (H ^ m * H ^ (m + 1)) * (((boxBound ^ boxBound) ^ 3 : ℕ) * G ^ m * G ^ m)) * √B
    ∀ (r : F →ₗ[ℂ] U), Function.Surjective r →
    IsLiftPeriodPairing r L A γ β Ξ →
    ∀ {C : ℝ}, exactC ≤ C →
    Submodule.span ℂ {z : LinearMap.range (action.asAlgebraHom ε) |
      HasAuxiliaryLiftBounds L θ₀ γ (fun i θ ↦ Nat.Coprime i.prime (q θ))
        (fun σ ↦ scaledCentralProjectionClassFactor ε (levelOf (S θ₀).placeAt (K₁ θ₀)) σ *
          ((hookNumber (κ false) (rankAt fun _ ↦ ι (false, 0, m)) : ℝ) * denominator * C) ^ 2)
        z.val} = ⊤ := by
  subst a
  intro F ρ K y k terminal Ξ edgeDenominator pairingDenominator denominator terms boxBound exactC
    r h_r h_period C hC
  let Y : Set F := {f | IsIntegralAndWeylNormSqLe B ((V true).toAlgForm (hl₀ true) f.val)}
  have h_short := (V true).span_isIntegralAndWeylNormSqLe_principalLevel_of_chosenPlaces
    (hl₀ true) (gen := gen) depth ((S θ₀).chosenPlace ∘ selected θ₀)
    (hw θ₀) h_mem_gen h_card (h_q θ₀) (h_size_places true 0 zero_le) hd h_short_boxes h_short_norm
  have h_span : Submodule.span ℂ Y = ⊤ := by
    simpa only [F, Y] using! h_short
  have h_family := isBoundedIntegralPeriodFamily_of_lastPathData
    M T hM hT diag source target twist h_places h_base h_twist h_source h_target Ψ termsBound hΨ
    h_weight h_lift V hl₀ hl hl' h_interlace S h_places_S selected hw h_card h_q h_size_places h_chosenLevel
    h_rank q h_modulus hα hα_inv h_column h_boxes θ₀ (B := B) hG hH h_terminal indexBound h_level hd
    h_basis h_index h_count h_size
  have h_bounds : IsBoundedIntegralPeriodFamily θ₀ Y denominator (fun _ ↦ C) (fun p θ ↦ p.Coprime (q θ)) Ξ :=
    ⟨h_family.denominator_ne_zero, fun σ ↦ (h_family.normBound_nonneg σ).trans hC, h_family.mul_mem_embValRing,
      fun f hf σ x v ↦ (h_family.norm_le f hf σ x v).trans
        (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩
  exact span_auxiliaryLifts_of_gridRestriction h_r h_span θ₀ hγ₀ hA h_period h_bounds hε h_translate

end ThetaLift

namespace New.Data

open Submodule Module Real Finset Fintype Matrix LevelPlaces.LevelForm LinearMap Space Rows Function
open Matrix.Norms.L2Operator

variable {P : Parameters} {D : Data P}

/-! ## Standard data -/

/-- The normalized first-path scalar is nonzero, is one at the trivial twist, and has the
prescribed modulus. Its auxiliary forms span the target space. The former
`exists_span_isAuxiliaryForm_eq_top` bundled the scalar and exponent into the spanning statement. -/
theorem span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer
    {scalar : ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℂˣ} {e : ℤ} {β : ℂ}
    (h_modulus : ClassField.HasAbsUpToNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) (fun ϑ ↦ (scalar ϑ : ℂ))
      (∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, ThetaLift.turnRatio (levelModulus := D.M * D.N) (m := D.m) D.chiZero D.chiM D.gap {w | w.Divides D.piM} D.t i j) e)
    :
  letI isStdLast (z : Bool) (i : ℕ) : (D.gridSpace 0 z i D.m).IsStd := by
    have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
    have h_col : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← hm]
      exact D.isStd_spaceY_last
    rw [hm]
    exact ThetaLift.isStd_gridNodeSpace_succ (ι := D.GridIndex) D.gridSigns D.spaceY
      (((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
        D.gridSigns_true_zero.symm) (fun _ _ ↦ rfl) h_col (D.gridSigns_eq_one hm.le)
  let columnsOfLastPath (z : Bool) : D.Φ → ℕ → ℕ :=
    ThetaLift.lastPathColumnsFromHalves (fun j ↦ D.GridIndex z j D.m)
      (D.gap - D.t - z.toNat)
      (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z 1 D.m))
        (liftWeightAt (D.weight τ) D.halfGap 1))
      (-(fun (τ : D.Φ) (x : D.GridIndex z 0 D.m) ↦
        gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z 0 D.m
          (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x))
  let pathWeights (z : Bool) :=
    ThetaLift.lastPathWeights_of_gridStages (n := fun j ↦ D.GridIndex z j D.m)
      (s := D.gridSigns z 0 0 D.m) z D.t D.gap D.m
      (fun j τ ↦ liftWeightAt (D.weight τ) D.halfGap (j + 1))
      (fun j ↦ -(fun (τ : D.Φ) (x : D.GridIndex z j D.m) ↦
        gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z j D.m
          (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x))
      D.t_odd.pos D.nat_le_of_hasLogBound (fun j ↦ by
        simp only [card_gridIndex]
        ring)
      (by
        have h_half := D.k_add_t_add_one_le_halfGap
        have h_gap : D.gap = 2 * D.halfGap := rfl
        have h_z := z.toNat_le
        omega)
      (fun j τ ↦ D.liftWeight_succ (j + 1) τ)
      (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
      (fun j hj ↦ by
        simpa [gridSigns_eq_one] using! D.paramsCorrespond_grid_succ_left z j D.m hj le_rfl)
  let initial (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
    ThetaLift.firstPathDatum D.m
        (fun z i ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i))
        (Exchange.blockInlGL (D.gridDiagEquiv 0))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ)
          (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.firstPointDatum (reduceToTriangle ϑ) D.m (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl))
  let Ψ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
    ThetaLift.numberedLastPathDatum (m := D.m) (R := fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ (gridModulus ϑ).ResidueRing)
      ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t
        (ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv)
      (fun j ↦
        ThetaLift.gridSquareEquivAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t false j j)
      (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
        (gridLiftTamePart D.chiMLocal ϑ.tamePart))
      (fun j (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) ↦
        Weil.lineFlipChar ((-1) ^ (j + 1)) (gridModulus ϑ)) initial ϑ
  let g :=
    let l' (w : D.Φ) : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) :=
      D.gridParam true 0 0 0 w
    reindexedStationaryRestrictionPoint (n := RowBasisIndex (D.n 0) D.m) (s := D.signsY 0)
      (l' := fun w ↦ -(l' w)) (e := D.steepNumbering false) (e' := D.steepNumbering true)
      (B := fun w : D.Φ ↦ (D.liftWeight 0 w : ℝ))
      (h := D.r ^ 7) D.gridSigns_true_zero.symm (by grind : Even (2 * D.ϱ + 2))
      (D.steepNumbering_spec false)
      (fun w ↦ by
        have hs : DiscreteSeries.IsSteep (l' w) (D.liftWeight 0 w) (D.steepNumbering true) :=
          D.gridSigns_true_zero ▸ D.steepNumbering_spec true w
        have hss : DiscreteSeries.IsSteep (-(-(l' w))) (D.liftWeight 0 w) (D.steepNumbering true) := by
          simpa only [neg_neg] using hs
        exact hss)
      (fun w ↦ D.le_of_hasLogBound (G := (D.liftWeight 0 w : ℝ)))
      (fun w ↦ by
        have rank_ub : D.HasLogUpper (Fintype.card (RowBasisIndex (D.n 0) D.m)) (5 * D.logX + 3) :=
          D.hasLogUpper_of_le_of_nonneg (F := D.r) (by exact_mod_cast D.card_rowIndex.le) (Nat.cast_nonneg _)
        have h_real : (gapThreshold (RowBasisIndex (D.n 0) D.m) (D.r ^ 7) : ℝ) ≤ D.gap := by
          simp only [gapThreshold, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact D.le_of_hasLogBound
        exact (D.hasGap_signsY_paramW w).mono (Nat.cast_le.mp h_real))
  ThetaLift.IsFirstPathPeriodTransfer
      (fun x : D.PeriodTriple ↦ gridPeriod (.first D.m) initial g x)
      (fun x : D.PeriodTriple ↦ branchingClassPeriod (n := fun z ↦ D.GridIndex z D.m D.m) (κ := columnsOfLastPath)
            (e := fun z ↦ liftSourceDetExp (D.GridIndex z D.m D.m) (columnsOfLastPath z)
              (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (D.m + 1) D.m))
                (liftWeightAt (D.weight τ) D.halfGap (D.m + 1))))
            (gridTuplesOn (gridModulus x.1).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges)
            (Ψ x.1) (gridNodeLevel (ι := D.NodeIndex) (gridModulus x.1)
              (reduceToTriangle x.1 true) (false, D.m, D.m))
            (D.gridDiagEquiv D.m) ((pathWeights false).2.2 D.m le_rfl)
            (branchingFlipPoint (gridModulus x.1) (D.gridDiagEquiv D.m) D.m)
            (fun S z ↦ ThetaLift.chain (fun i ↦ ThetaLift.thetaKernel ((pathWeights z).1 i) (1 * P.jetScale D.towerExp)
                (Eq.subst (motive := fun e ↦ (gridChar x.1 z i (D.GridIndex z i D.m)).HasWeight e _)
                  ((pathWeights z).2.1 i) (gridChar_hasWeight x.1 z i (D.GridIndex z i D.m)))
                (gridChar_hasWeight x.1 z i (D.GridIndex z (i + 1) D.m))
                (gridNodeLevel (ι := D.NodeIndex) (gridModulus x.1) (reduceToTriangle x.1 true) (z, i, D.m))) (fun j ↦
              gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus x.1)
                (P.vacuumScale D.towerExp) S (rowEdge z j D.m)) D.m
              ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le)
                (z.rec x.2.1 x.2.2))) /
            card (GL (D.GridIndex false 0 D.m) (D.triangleModulus false x.1).ResidueRing))
      (fun x ↦ x.1) scalar β →
    (∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m, firstPathScalarRatio scalar ϑ ≠ 0) ∧
    firstPathScalarRatio scalar 1 = 1 ∧
    (∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m, ‖firstPathScalarRatio scalar ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, ThetaLift.turnRatio D.chiZero D.chiM D.gap {w | w.Divides D.piM} D.t i j ϑ) ∧
    span ℂ {y : D.TargetForm |
      ThetaLift.HasAuxiliaryLiftBounds (fun ϑ ↦ D.Θ ϑ) 1 (firstPathScalarRatio scalar)
        (fun ι ϑ ↦ Nat.Coprime ι.prime ϑ.normQ)
        (fun _ ↦ exp (auxiliaryFormLogNormSqBound D.x D.b)) y} = ⊤ := by
  intro columnsOfLastPath pathWeights initial Ψ g h_transfer
  let isStdLast (z : Bool) (i : ℕ) : (D.gridSpace 0 z i D.m).IsStd := by
    have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
    have h_col : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← hm]
      exact D.isStd_spaceY_last
    rw [hm]
    exact ThetaLift.isStd_gridNodeSpace_succ (ι := D.GridIndex) D.gridSigns D.spaceY
      (((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
        D.gridSigns_true_zero.symm) (fun _ _ ↦ rfl) h_col (D.gridSigns_eq_one hm.le)
  -- Apply `D.goodProjTranslate 1`, a multiple of the projection to the target, to the spanning
  -- forms on `Y₀` with short lifts. The lifts stay integral, and the logarithms of their squared
  -- norms are at most `x ^ 99 + x ^ 202 b²`.
  obtain ⟨h_scalar_ne, h_scalar_one, h_scalar_norm⟩ :=
    ThetaLift.firstPathScalarRatio_spec_of_liftWeights (halfGap := D.halfGap)
      (B := 2 * D.b) scalar h_modulus D.chiZero_hasWeight D.chiM_hasWeight
      (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
      (by have := D.r_add_six_le_t; omega) (by have := D.k_add_t_add_one_le_halfGap; omega)
      (fun i hi v ↦ D.liftWeight_le_two_mul_b (j := i + 1) (by omega) v)
      (fun i hi j hj ↦ D.chiMLocal_zpow_ne_one_iff_isChosen (i + 1 + (j + 1)) (by omega) (by omega))
      D.finite_isChosen
  refine ⟨h_scalar_ne, h_scalar_one, h_scalar_norm, ?_⟩
  let ρ := D.principalRep (D.spaceY 0)
  let : Fintype D.chosenGL := Fintype.ofFinite _
  have h_translate (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (t : D.chosenGL)
      (z : D.PrincipalForm (D.spaceY 0)) (g : Gf D.E (RowStageIndex (D.n 0) D.t D.m D.m)) :
      D.lowerChainAtLevel ϑ (ρ t z) g =
        D.lowerChainAtLevel ϑ z
          (g * ThetaLift.liftFirstBlockResidue (T := Fin D.t)
            (D.levelPlaces ϑ.toTameChar) D.m t) := by
    unfold lowerChainAtLevel
    apply ThetaLift.blockParabolicLevelLift_apply_firstBlock
  let trivialTameChar : ClassField.TameChar D.E (D.M * D.N) := ClassField.TameChar.one
  let trivialLevelPlaces := LevelPlaces.ofFamilyAndFinset
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) trivialTameChar.Q
    (D.levelPlaces trivialTameChar).apart
  have h_chain : D.GridLevelForm 0 = (D.GridLevelForm D.m).map
      (LinearMap.descendingChain (pointTransposedLift (D := D) 1 true) D.m 0) := by
    have : Module.Finite ℂ (D.GridLevelForm D.m) :=
      finite_levelSpace (isConjKernelPair_gridKernel (by simp) _).1
        ⟨_, isOpen_principalLevel Fact.out⟩
    let ξ : ClassField.MFoldTwist D.E (D.M * D.N) D.m := 1
    have h_arrows (i : ℕ) (hi : i < D.m) := (gridLiftChar_isEdgeFamily D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (fun _ : Unit ↦ ξ.toTameChar) false false i
      (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ (i + 1))
      (D.paramsCorrespond_grid_succ_right true 0 0 i zero_le hi (.inl rfl))).isArrow_modDatum
      (i := ()) (S := D.gridSpace 0 true 0 i) (T := D.gridSpace 0 true 0 (i + 1))
      (Ψ := Exchange.pointDatum (triangleModulus true ξ).ResidueRing)
    obtain ⟨d, h_triangle, -⟩ := D.exists_isTriangle true
    refine ThetaLift.levelSpace_eq_map_descendingChain_of_reductionGL_eq_one_and_triangle
      (fun i ↦ D.gridSpace i true 0)
      (e := fun i b ↦ ThetaLift.Exchange.kernelPair (D.gridParam true i 0 b) (D.gridSigns true i 0 b) false)
      (e' := fun b ↦ ThetaLift.Exchange.kernelPair (D.gridParam true 0 0 b) (D.gridSigns true 0 0 b) true)
      (triangleModulus true ξ)
      (fun i ↦ gridChar ξ false i (D.GridIndex true 0 i))
      (fun i ↦ gridChar ξ false i (D.GridIndex true 0 (i + 1)))
      (fun _ ↦ Exchange.pointDatum (triangleModulus true ξ).ResidueRing)
      (fun i ↦ Fock.polyVector (realSigns D.E (homSigns (D.gridSigns true 0 0 i) (D.gridSigns true 0 0 (i + 1))))
        (D.gridHarmonic 0 false false i true 0 i 0 (i + 1)))
      (fun i ↦ principalLevel (D.GridIndex true 0 i) D.gridLevelGen) (Nat.pos_of_neZero D.m)
      (w := D.triangleGLCard true) ξ (lift := D.triangleLift true) (down := d)
      h_triangle (fun _ ↦ rfl) (pointTransposedLift (D := D) 1 true)
      (isConjKernelPair_gridKernel (by simp) true).2 (isConjKernelPair_gridKernel (by simp) false).2 ?_
      (chosen := {w | D.IsChosen w}) (Q := (ξ.Q : Set (FinPlace D.E)))
      (fun i ↦ gridChar_hasWeight ξ false i (D.GridIndex true 0 i))
      (fun i ↦ gridChar_hasWeight ξ false i (D.GridIndex true 0 (i + 1)))
      (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw) ξ.tamePart_eq_one ?_
      h_arrows (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro i k hk
      let u : stdLevel D.E (D.GridIndex true 0 i) := ⟨k, hk.1⟩
      exact ⟨u, rfl, (Modulus.mem_principalLevel_iff gridModulus_one_ideal _).1 hk⟩
    · intro w hw
      rw [triangleModulus, places_twistModulus]
      exact Or.inl (by simpa using hw)
  let chain : D.GridLevelForm D.m →ₗ[ℂ] D.GridLevelForm 0 :=
    (LinearMap.descendingChain (pointTransposedLift (D := D) 1 true) D.m 0).restrict
      fun _ hφ ↦ h_chain.ge (mem_map_of_mem hφ)
  let r : D.GridLevelForm D.m →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := by
    have : Module.Finite ℂ (D.PrincipalForm (D.spaceY 0)) :=
      finite_levelSpace (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).left
        ⟨D.chosenLevel, isOpen_levelOf⟩
    exact Space.diagonalPeterssonMap (D.PrincipalForm (D.spaceY 0)) (D.GridLevelForm 0)
      (Space.conjugateDiagonalPeriod
        (isConjKernelPair_gridKernel (D := D) (z := false) ⟨D.m.zero_le, D.m.zero_le⟩ false).right
        (diagonalPeriodForm 1 zero_le g)) ∘ₗ chain
  let B := exp (D.x ^ 99 * D.b ^ 2)
  let C := exp (D.x ^ 200 * D.b ^ 2) * √B
  have h_boxes (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
      boxes (columnsOfLastPath z) (card (D.GridIndex z j D.m)) ≤ D.natB * D.r ^ 4 := by
    have h_entry (τ : D.Φ) (i : D.GridIndex z j D.m) :
        |-gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z j D.m
          (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) i| ≤ (⌈20 * D.b⌉₊ : ℕ) := by
      rw [abs_neg]
      exact D.abs_gridParam_le τ hj le_rfl i
    calc boxes (columnsOfLastPath z) (card (D.GridIndex z j D.m))
        ≤ card D.Φ * card (D.GridIndex z j D.m) * ⌈20 * D.b⌉₊ :=
          DiscreteSeries.Exchange.boxes_le_card_mul_of_isHCParam ((pathWeights z).2.2 j hj) h_entry
      _ ≤ card D.Φ * (2 * columnStageRank D.k D.t D.m) * ⌈20 * D.b⌉₊ := by grw [D.card_gridIndex_le (z := z) (j := D.m) hj le_rfl]
      -- This compares orders of magnitude of the constants of `D`.
      _ ≤ D.natB * D.r ^ 4 := by simpa using D.nat_le_of_hasLogBound
  have h_residue_size (z : Bool) (j : ℕ) (hj : j ≤ D.m) :
      (2 * Fintype.card (D.GridIndex z j D.m)) ^ 2 < D.levelPrime 0 := by
    have h_rank : Fintype.card (D.GridIndex z j D.m) ≤ 4 * D.n D.m :=
      (D.card_gridIndex_le hj le_rfl).trans (by omega)
    exact (by gcongr : (2 * Fintype.card (D.GridIndex z j D.m)) ^ 2 ≤ (2 * (4 * D.n D.m)) ^ 2).trans_lt
      D.nat_lt_of_hasLogBound
  let shortBoxes := 2 * columnStageRank D.k D.t D.m * Fintype.card D.Φ + D.natB * D.r ^ 4
  have h_short_rank : Fintype.card (D.GridIndex true 0 D.m) ≤ 2 * columnStageRank D.k D.t D.m :=
    D.card_gridIndex_le (z := true) (i := 0) (j := D.m) zero_le le_rfl
  have h_short_boxes : Fintype.card (D.GridIndex true 0 D.m) * Fintype.card D.Φ +
      boxes (columnsOfLastPath true) (Fintype.card (D.GridIndex true 0 D.m)) ≤ shortBoxes :=
    add_le_add (Nat.mul_le_mul_right _ h_short_rank) (h_boxes true zero_le)
  have h_short_const : (shortBasisConst D.E (D.GridIndex true 0 D.m)
      (P.q₁ D.towerExp * P.d) : ℝ) ^ (6 * shortBoxes) ≤ B := by
    dsimp only [shortBoxes]
    grw [shortBasisConst, h_short_rank]
    exact le_exp_of_log_le D.le_of_hasLogBound
  have h_r : Function.Surjective r := by
    have : Module.Finite ℂ (D.PrincipalForm (D.spaceY 0)) :=
      finite_levelSpace (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).left
        ⟨D.chosenLevel, isOpen_levelOf⟩
    -- The local stationary points give the lower bounds for the restriction test.
    have h_mono : Monotone fun k : ℕ ↦ √D.M ^ k := pow_right_mono₀ D.le_of_hasLogBound
    have abs_param_le (z : Bool) (w : D.Φ) (x : D.GridIndex z 0 0) :
        |gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z 0 0
          (targetParameterAt D.k (D.weight w) D.halfGap) (liftWeightAt (D.weight w) D.halfGap) x| ≤ ⌈20 * D.b⌉₊ :=
      D.abs_gridParam_le (z := z) w bot_le bot_le x
    -- These bounds for `β` and for the two ranks are found as instances by `D.le_of_hasLogBound` and
    -- its versions for natural numbers, which compare quantities by their logarithmic bounds.
    have β_lb : D.HasLogLower (√D.M ^ ⌈D.x⌉₊) (3 * (20 * D.logB / 2)) :=
      D.hasLogLower_of_le (G := √D.M ^ 3) (h_mono D.nat_le_of_hasLogBound)
    have rank_ub : D.HasLogUpper (Fintype.card (RowBasisIndex (D.n 0) D.m)) (5 * D.logX + 3) :=
      D.hasLogUpper_of_le_of_nonneg (F := D.r) (by exact_mod_cast D.card_rowIndex.le) (Nat.cast_nonneg _)
    have rank_ub' : D.HasLogUpper (Fintype.card (RowBasisIndex (D.n 0) D.m ⊕ Unit)) (max (5 * D.logX + 3) 0 + 1) :=
      D.hasLogUpper_of_le_of_nonneg (F := D.r + 1) (by
        have h_card : Fintype.card (RowBasisIndex (D.n 0) D.m) = D.r := D.card_rowIndex
        simp only [Fintype.card_sum, h_card, Fintype.card_unit, Nat.cast_add, Nat.cast_one, le_refl])
        (Nat.cast_nonneg _)
    let β : ℝ := √D.M ^ ⌈D.x⌉₊
    let A : ℕ := D.r ^ 4
    let N : ℕ := 20 * (Fintype.card (RowBasisIndex (D.n 0) D.m ⊕ Unit) + Fintype.card (RowBasisIndex (D.n 0) D.m)) ^ 2
    have h_rank : 8 * (card (RowBasisIndex (D.n 0) D.m) + 1) ^ 2 < A :=
      D.nat_lt_of_hasLogBound
    have h_exponent : N < A := D.nat_lt_of_hasLogBound
    have h_dim : 2 * card D.Φ * (card (RowBasisIndex (D.n 0) D.m) + 1) + 2 ≤ A :=
      D.nat_le_of_hasLogBound
    have h_cusp : D.M * cuspConst D.E (RowBasisIndex (D.n 0) D.m) D.cyclotomicConductor ^ 2 ≤ β := by
      rw [cuspConst]
      exact D.le_of_hasLogBound
    have h_polynomial : 2000 * (card (RowBasisIndex (D.n 0) D.m) + ⌈20 * D.b⌉₊ + 1) ^ 6 ≤ β :=
      D.le_of_hasLogBound
    have h_places : (card D.Φ : ℝ) ≤ β := D.le_of_hasLogBound
    have h_generator (w : D.Φ) :
        (β ^ (20 * A * (D.f + 1))) ^ (3 * card (RowBasisIndex (D.n 0) D.m) + 2) ≤
          ‖Φ w D.gridLevelGen.val‖ := by
      have h_piM : (D.piM : D.E) * star (D.piM : D.E) = (D.M : D.E) := by
        exact_mod_cast D.piM_mul_star
      rw [← pow_mul, gridLevelGen]
      exact NumberFields.pow_le_norm_embedding_int_pow_of_mul_star_eq_natCast (Φ w)
        h_piM NeZero.one_le (c := ⌈D.x⌉₊) (by positivity) le_rfl D.nat_le_of_hasLogBound
    -- The grid signs identify the local parameter with one on the sum with a positive line.
    let l' (w : D.Φ) : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) :=
      gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 true 0 0
        (targetParameterAt D.k (D.weight w) D.halfGap) (liftWeightAt (D.weight w) D.halfGap)
    have h_steep (w : D.Φ) : DiscreteSeries.IsSteep (-(-(l' w))) (liftWeightAt (D.weight w) D.halfGap 0) (D.steepNumbering true) := by
      have hs : DiscreteSeries.IsSteep (l' w) (liftWeightAt (D.weight w) D.halfGap 0) (D.steepNumbering true) :=
        D.gridSigns_true_zero ▸ D.steepNumbering_spec true w
      simpa only [neg_neg] using hs
    have hB (w : D.Φ) : 1 ≤ (liftWeightAt (D.weight w) D.halfGap 0 : ℝ) :=
      D.le_of_hasLogBound (G := (D.liftWeight 0 w : ℝ))
    have h_even : Even (2 * D.ϱ + 2) := by grind
    have hl (w : D.Φ) : (toHCParam (n := RowBasisIndex (D.n 0) D.m) (D.signsY 0)
        (paramWAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex))
          (targetParameterAt D.k (D.weight w) D.halfGap))).HasLargeGap (D.r ^ 7) :=
      (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound
    have h_gap' (w : D.Φ) : (l' w).HasGap D.gap :=
      D.gridSigns_true_zero ▸ D.hasGap_gridParam w true 0 0 0
    have hl' (w : D.Φ) : (-(l' w)).HasLargeGap (D.r ^ 7) :=
      (h_gap' w).neg.mono D.nat_le_of_hasLogBound
    have h_card_bound (w : D.Φ) : (Fintype.card (RowBasisIndex (D.n 0) D.m ⊕ Unit) : ℝ) ^ 4 *
        (6 * liftWeightAt (D.weight w) D.halfGap 0) ^ (2 * (2 * D.ϱ + 2) + 2) ≤ β := by
      have h_rank : (Fintype.card (RowBasisIndex (D.n 0) D.m ⊕ Unit) : ℝ) ≤ √D.M :=
        D.le_of_hasLogBound
      have h_weight : (6 * liftWeightAt (D.weight w) D.halfGap 0 : ℝ) ≤ √D.M :=
        D.le_of_hasLogBound (F := 6 * (D.liftWeight 0 w : ℝ))
      grw [h_rank, h_weight, ← pow_add]
      exact h_mono D.nat_le_of_hasLogBound
    have h_log : 10 ^ 30 * (((Fintype.card (RowBasisIndex (D.n 0) D.m ⊕ Unit) : ℝ) + Fintype.card (RowBasisIndex (D.n 0) D.m)) ^ 2 *
        Real.log β) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
      rw [Real.log_pow]
      exact D.le_of_hasLogBound
    have hn : (Fintype.card (RowBasisIndex (D.n 0) D.m ⊕ Unit) : ℝ) + Fintype.card (RowBasisIndex (D.n 0) D.m) + ⌈20 * D.b⌉₊ ≤ β :=
      D.le_of_hasLogBound
    let hK := isConjKernelPair_gridKernel (D := D) (z := false) ⟨zero_le, zero_le⟩
    have h_stationary := UnitaryGroups.Space.surjective_diagonalPeterssonMap_of_vanishing
      (V := D.spaceY 0) (W := D.gridSpace 0 true 0 0) (K := D.chosenLevel)
      (J := principalLevel (D.GridIndex true 0 0) D.gridLevelGen)
      (k' := ThetaLift.Exchange.kernelPair (D.gridParam true 0 0 0) (D.gridSigns true 0 0 0) true)
      (finite := finite_levelSpace (hK false).left ⟨_, isOpen_levelOf⟩)
      hK 1 (D.gridDiagEquiv 0) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm zero_le)
      (ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
        (fun _ _ ↦ rfl) 0 zero_le D.gridDiagEquiv
        (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)) 1 g (by
      intro y h_orth
      refine Subtype.ext (Subtype.ext ?_)
      exact Space.eq_zero_of_stationary_petersson_restrictions
        (V := D.spaceY 0) (l' := fun w ↦ -(l' w)) (K := D.chosenLevel) (a := D.gridLevelGen)
        D.gridSigns_true_zero.symm h_even (D.steepNumbering_spec false) h_steep hB hl hl'
        (fun w ↦ (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound)
        (fun w ↦ (D.hasGap_gridParam w true 0 0 0).neg.mono D.nat_le_of_hasLogBound)
        (abs_param_le false) (fun w x ↦ (abs_neg _).trans_le (abs_param_le true w x))
        D.le_of_hasLogBound hn h_card_bound h_log
        ⟨h_rank, h_exponent, h_dim, h_cusp, h_polynomial, h_places, le_rfl, h_generator⟩
        (h_shallow := principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          (fun ⟨_, _, hw, _⟩ ↦ hw) (Dvd.intro _ D.piM_mul_star))
        (h_deep := principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          (fun ⟨_, _, hw, _⟩ ↦ hw) (dvd_pow_self D.piM (NeZero.ne D.natB)))
        (h_different := P.conductor_mem_differentIdeal) y.val y.prop
        (fun φ hφ ↦ h_orth ⟨φ, hφ⟩))
    refine h_stationary.comp ?_
    intro φ
    obtain ⟨ψ, hψ, h_eq⟩ := h_chain.le φ.prop
    exact ⟨⟨ψ, hψ⟩, Subtype.ext h_eq⟩
  have h_lastPathDatum : ∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m,
      ThetaLift.IsGridPathDatum
        (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
          (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
          (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.gridPathDatumRootCountBound (TwoGridPath.last D.m)
          (ThetaLift.vectorCountBound (gridModulus ϑ).ResidueRing (2 * D.n D.m))
          (ThetaLift.edgeMatrixCountBound (gridModulus ϑ).ResidueRing (2 * D.n D.m) ^ (2 * D.m)))
        (TwoGridPath.last D.m).edges (Ψ ϑ) := by
    exact (D.exists_firstLastPathGridTransfer).1
  let Ξ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (φ : D.GridLevelForm D.m) (g : Gf D.E (RowStageIndex (D.n 0) D.t D.m D.m))
      (v : (WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m) (columnsOfLastPath false) → ℂ)) : ℂ :=
    branchingClassPeriod (n := fun z ↦ D.GridIndex z D.m D.m) (κ := columnsOfLastPath)
      (e := fun z ↦ liftSourceDetExp (D.GridIndex z D.m D.m) (columnsOfLastPath z)
        (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (D.m + 1) D.m))
          (liftWeightAt (D.weight τ) D.halfGap (D.m + 1))))
      (gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges)
      (Ψ ϑ) (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ)
        (reduceToTriangle ϑ true) (false, D.m, D.m))
      (D.gridDiagEquiv D.m) ((pathWeights false).2.2 D.m le_rfl)
      (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m)
      (fun S z ↦ ThetaLift.chain (fun i ↦ ThetaLift.thetaKernel ((pathWeights z).1 i) (1 * P.jetScale D.towerExp)
          (Eq.subst (motive := fun e ↦ (gridChar ϑ z i (D.GridIndex z i D.m)).HasWeight e _)
            ((pathWeights z).2.1 i) (gridChar_hasWeight ϑ z i (D.GridIndex z i D.m)))
          (gridChar_hasWeight ϑ z i (D.GridIndex z (i + 1) D.m))
          (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, i, D.m))) (fun j ↦
        gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
          (P.vacuumScale D.towerExp) S (rowEdge z j D.m)) D.m
        ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le)
          (z.rec (Space.automorphicDeltaForm (D.spaceY D.m)
            ((pathWeights false).2.2 0 zero_le) (D.levelY ϑ D.m) g v) φ.val)))
  let levelPlacesForTwist (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :=
    LevelPlaces.ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ.Q
      (D.levelPlaces ϑ.toTameChar).apart
  have h_period : ThetaLift.IsLiftPeriodPairing
      (S := levelPlacesForTwist)
      (K := fun ϑ ↦ blockParabolicResidueLevel (levelPlacesForTwist ϑ).placeAt
        (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m))
      (χ := fun ϑ ↦ blockParabolicResidueDetChar (levelPlacesForTwist ϑ).placeAt
        (blockNumber D.m) Fin.succ
        (fun x l ↦ chainTamePart ϑ.toTameChar l ((levelPlacesForTwist ϑ).placeAt x)))
      r (fun ϑ ↦ D.lowerChainAtLevel ϑ)
      (dualPairingMatrix D.isHCParam_paramY ((pathWeights false).2.2 0 zero_le))
      (firstPathScalarRatio scalar)
      (ThetaLift.lowerChainPairingFactor (RowStageIndex (D.n 0) D.t D.m D.m) (fun (τ : D.Φ) ↦ branchingColumnsAt
          (columnCountAt D.k D.t D.gap (liftWeightAt (D.weight τ) D.halfGap 1)
            (firstRowExcessAt D.aPlaces D.a τ)) (keptColumnsAt D.k D.t D.halfGap))
        (ThetaLift.firstPathIntegralFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m (RowStageIndex (D.n 0) D.t D.m) β) (scalar 1)) Ξ := by
    let delta (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m)
        (x : Gf D.E (RowStageIndex (D.n 0) D.t D.m D.m))
        (v : WeylIndex (RowStageIndex (D.n 0) D.t D.m D.m) (columnsOfLastPath false) → ℂ) :
        D.GridForm false 0 D.m :=
      (D.spaceY D.m).automorphicDeltaForm ((pathWeights false).2.2 0 zero_le) (D.levelY ϑ D.m) x v
    let : Nonempty (GridNodeIndex D.RowIndex D.t false 0 D.m) :=
      (inferInstance : Nonempty (D.GridIndex false 0 D.m))
    refine ThetaLift.isLiftPeriodPairing_of_firstPathPeriodTransfer
      (instStd := isStdLast false 0) (D.gridSpace 0 false 0 D.m) D.isHCParam_paramY ((pathWeights false).2.2 0 zero_le)
      (scalar := scalar) (β := β)
      (levelFactor := ThetaLift.firstPathLevelFactor (D.triangleModulus false 1) (D.gridModulus 1)
        D.m (RowStageIndex (D.n 0) D.t D.m))
      (first := fun p ↦ gridPeriod (.first D.m) initial g
        (p.1, delta p.1 p.2.2.1 p.2.2.2, p.2.1.val)) 1
      (fun p ↦ h_transfer (p.1, delta p.1 p.2.2.1 p.2.2.2, p.2.1.val)) ?_
    intro ϑ φ x v
    have h_chain_eq : compUpTo (liftY ϑ) D.m (r φ).val =
        MatrixAlgebra.Exchange.weightedChain (D.triangleGLCard false)
          (D.triangleLift false) ϑ 0 D.m (r φ).val :=
      DFunLike.congr_fun
        (ThetaLift.compUpTo_eq_weightedChain_of_levelIndex (D.levelPlaces ϑ) D.Y
          (D.triangleLift false ϑ) 0 D.m) (r φ).val
    have h_terminal_eq : (D.spaceY D.m).toAlgForm D.isHCParam_paramY
        (MatrixAlgebra.Exchange.weightedChain (D.triangleGLCard false)
          (D.triangleLift false) ϑ 0 D.m (r φ).val) = (D.lowerChainAtLevel ϑ (r φ)).val :=
      congrArg ((D.spaceY D.m).toAlgForm D.isHCParam_paramY) h_chain_eq.symm
    have h_rank (i : ℕ) :
        Fintype.card (D.GridIndex false 0 i) = Fintype.card (RowStageIndex (D.n 0) D.t D.m i) :=
      Fintype.card_congr (Equiv.cast
        (D.gridIndex_eq_gridNodeIndex false 0 i : D.GridIndex false 0 i = RowStageIndex (D.n 0) D.t D.m i))
    have h_factor : ThetaLift.firstPathLevelFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m
        (fun i ↦ D.NodeIndex (false, 0, i)) =
        ThetaLift.firstPathLevelFactor (D.triangleModulus false 1) (D.gridModulus 1) D.m
          (RowStageIndex (D.n 0) D.t D.m) := by
      simp only [ThetaLift.firstPathLevelFactor, ThetaLift.triangleLevelFactor, h_rank]
    let : (D.spaceY D.m).IsStd := isStdLast false 0
    have h_readback := Space.ofAlgForm_toAlgForm (V := D.spaceY D.m) D.isHCParam_paramY
      (MatrixAlgebra.Exchange.weightedChain (D.triangleGLCard false)
        (D.triangleLift false) ϑ 0 D.m (r φ).val)
    erw [← h_terminal_eq, h_readback, ← h_factor]
    let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
    have h_space :=
      ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
        (fun _ _ ↦ rfl) (0 : ℕ) zero_le D.gridDiagEquiv
        (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)
    refine ThetaLift.integral_compUpTo_eq_firstPathPeriod_of_levelPlaces
      (I := D.RowIndex) (sgn := fun z i j ↦ D.gridSigns z 0 i j) (depth := D.natB) (t := D.t)
      (Nat.pos_of_neZero D.m) chosen (fun θ ↦ (D.levelPlaces θ.toTameChar).apart)
      ϑ (D.gridSpace 0) (fun z i j ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j))
      D.gap D.chiZero_hasWeight D.chiM_hasWeight
      (fun w hw ↦ D.chiMLocal_eq_one_of_not_isChosen (by rwa [D.range_chosenPlace] at hw))
      (D.gridDiagEquiv 0) 1 (D.sumElim_gridSigns_comp_gridDiagEquiv_symm zero_le)
      h_space
      1 g
      (fun z i j ↦ D.gridHarmonic 0 false (!z) j z i j i (j + 1))
      (fun z i j ↦ D.gridHarmonic 0 true z i z i j (i + 1) j)
      r (D.GridLevelForm D.m).subtype
      (fun z j hj ↦ gridLiftChar_isEdgeFamily (n := D.GridIndex z 0 j) (n' := D.GridIndex z 0 (j + 1))
        D.chiZero_hasWeight D.chiM_hasWeight D.gap
        (fun θ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ θ.toTameChar) (!z) false j
        (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ (j + 1))
        (D.paramsCorrespond_grid_succ_right z 0 0 j zero_le hj (.inl rfl)))
      ?_ (delta ϑ x v) φ
    intro f _ y hy
    exact Space.diagonalPeterssonMap_eq_diagonalLinePeriod _ (D.gridDiagEquiv 0)
      (D.sumElim_gridSigns_comp_gridDiagEquiv_symm zero_le) h_space (levelPlacesForTwist ϑ) D.ideal_untwistedModulus_eq_span g (chain f) y hy
  let N := ThetaLift.gridPathPeriodDenominator (TwoGridPath.last D.m)
    (branchingPairingDenominator (D.GridIndex true D.m D.m)
      (columnsOfLastPath true) (liftSourceDetExp (D.GridIndex true D.m D.m) (columnsOfLastPath true)
        (fun τ : D.Φ ↦ gridWeightAt true (Fintype.card (D.GridIndex true (D.m + 1) D.m))
          (liftWeightAt (D.weight τ) D.halfGap (D.m + 1)))) (fun (τ : D.Φ) (x : D.GridIndex false D.m D.m) ↦
            gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 false D.m D.m
              (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x)
      (D.M ^ D.natB) D.q₁ D.m) (fun _ ↦
        ThetaLift.liftDenominator D.M D.natB (Core.numInfPlaces D.E)
          (columnStageRank D.k D.t D.m) P.d D.r)
  have h_chosenLevel (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (z : Bool) (j : ℕ) :
      gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m) ≤
        levelOf (fun w : D.ChosenPlace 0 ↦ w.val) ⊥ := by
    exact (ThetaLift.gridNodeLevel_le_principalLevel (ι := D.NodeIndex)
      (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
        (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl true)
      (gridModulus_one_ideal (D := D)) (z, j, D.m)).trans
      (principalLevel_le_levelOf_of_dvd (fun w : D.ChosenPlace 0 ↦ w.property.left)
        (dvd_pow_self D.piM (NeZero.ne D.natB)))
  have h_periodDenominator : N ≠ 0 ∧ N ≤ exp (D.x ^ 99 * D.b ^ 2) := by
    have h_bound := ThetaLift.lastPathPeriodDenominator_branching_ne_zero_and_log_le_of_liftDenominator
      (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
      (D.gridSigns_eq_one le_rfl) ((pathWeights true).2.2 D.m le_rfl)
      ((pathWeights false).2.2 D.m le_rfl) D.gridParam_interlace
      (h_boxes true le_rfl) (paramBound := ⌈20 * D.b⌉₊)
      (fun τ ↦ by simpa using! D.abs_gridParam_le (z := true) (i := D.m) (j := D.m) τ le_rfl le_rfl)
      D.M D.q₁ D.m D.natB (columnStageRank D.k D.t D.m) P.d D.r
      (NeZero.ne _) (NeZero.ne _) (NeZero.ne _)
    have h_log_q : log D.q₁ = log P.q₀ + log (towerDeg D.towerExp) := by
      simp [Data.q₁, Parameters.q₁, log_mul, NeZero.ne]
    refine ⟨h_bound.1, le_exp_of_log_le (h_bound.2.trans ?_)⟩
    rw [h_log_q]
    simpa using D.le_of_hasLogBound
  let f := Core.numInfPlaces D.E
  let classRank := 2 * D.n D.m
  let d := P.q₁ D.towerExp * P.d
  let c : ℕ := 1 + 2 * (6 * d * (f * classRank) ^ 2) ^ 3
  have h_basis : ((4 * f * classRank ^ 2 : ℕ) : ℝ) * log c ≤ D.x ^ 29 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [classRank, c, d, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
  have h_index : ((2 * f * classRank ^ 2 : ℕ) : ℝ) ≤ D.x ^ 29 := by
    push_cast
    simpa only [classRank, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
  let ϑ₀ : ClassField.MFoldTwist D.E (D.M * D.N) D.m := 1
  let modulus := gridModulus ϑ₀
  let e (z : Bool) (j : ℕ) := liftSourceDetExp (D.GridIndex z j D.m) (columnsOfLastPath z)
    (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (j + 1) D.m))
      (liftWeightAt (D.weight τ) D.halfGap (j + 1)))
  let source (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (z : Bool) (j : ℕ) :=
    gridChar ϑ z j (D.GridIndex z j D.m)
  let target (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (z : Bool) (j : ℕ) :=
    gridChar ϑ z j (D.GridIndex z (j + 1) D.m)
  let termCount (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :=
    ThetaLift.gridPathDatumRootCountBound (TwoGridPath.last D.m)
      (ThetaLift.vectorCountBound (gridModulus ϑ).ResidueRing (2 * D.n D.m))
      (ThetaLift.edgeMatrixCountBound (gridModulus ϑ).ResidueRing (2 * D.n D.m) ^ (2 * D.m))
  let G : ℝ := exp (D.x ^ 99 * D.b ^ 2)
  have h_size (σ : ℂ ≃+* ℂ) (z : Bool) (j : ℕ) (hj : j < D.m) :
      P.jetSizeBound D.towerExp (D.GridIndex z j D.m) (D.GridIndex z (j + 1) D.m) 1 1
        (card (D.Φ × Fin (card (D.GridIndex z j D.m))) *
          (((D.natB * D.r ^ 4 : ℕ) : ℝ) / 1 + log (D.natB * D.r ^ 4).factorial +
            (D.natB * D.r ^ 4 : ℕ) * |log (‖σ 1‖ ^ 2 / P.bigOmega D.towerExp)|) / 2) ≤ G := by
    have := D.hasLogUpper_of_le (D.card_gridIndex_le (z := z) (j := D.m) hj le_rfl)
    have := D.hasLogUpper_of_le (D.card_gridIndex_le (z := z) (j := D.m) hj.le le_rfl)
    simpa [Parameters.jetSizeBound, Parameters.vacuumConjugateExponent, G] using D.le_of_hasLogBound
  have h_normQ : ϑ₀.toTameChar.normQ = 1 := rfl
  have h_mem : ((1 * D.M ^ D.natB : ℕ) : NumberField.RingOfIntegers D.E) ∈ modulus.ideal := by
    rw [← h_normQ]
    exact normQ_mul_M_pow_mem_modulus (D := D) (ϑ := ϑ₀.toTameChar) (c := D.natB)
  have h_count : exp (D.x ^ 29 + D.x ^ 29 * log (1 * D.M ^ D.natB : ℕ)) ≤ G := by
    apply exp_le_exp.2
    rw [← mul_one_add]
    simpa [G] using D.le_of_hasLogBound
  let matrices := ThetaLift.edgeMatrixCountBound modulus.ResidueRing (2 * D.n D.m) ^ (2 * D.m)
  let L := termCount ϑ₀ * matrices
  let branchBound : ℕ := ((D.natB * D.r ^ 4) ^ (D.natB * D.r ^ 4)) ^ 3
  have h_card (e : ℕ) (θ : ClassField.TameChar D.E (D.M * D.N)) :
      card (D.twistModulus θ e).ResidueRing =
        (∏ i, ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) i).q) ^ e * θ.normQ :=
    LevelPlaces.card_levelModulus_ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) θ.Q (D.levelPlaces θ).apart e
  have h_log : log (L * (G ^ D.m * G ^ (D.m + 1)) * (branchBound * G ^ D.m * G ^ D.m)) ≤
      D.x ^ 200 * D.b ^ 2 := by
    dsimp only [L, termCount, matrices, branchBound]
    rw [ThetaLift.log_lastPathBranchingNormFactor _ _ _ _ G G (exp_ne_zero _) (exp_ne_zero _)]
    simpa [modulus, ϑ₀, log_mul, G, NeZero.ne,
      h_card, prod_q_chosenPlace, ClassField.MFoldTwist.toTwist_one, ClassField.Twist.Q_one] using
      D.le_of_hasLogBound
  let : Fact (D.piM ≠ 0) := ⟨D.piM_ne_zero⟩
  have hC : (L * (G ^ D.m * G ^ (D.m + 1)) * (branchBound * G ^ D.m * G ^ D.m)) * √B ≤ C :=
    mul_le_mul_of_nonneg_right (le_exp_of_log_le h_log) (sqrt_nonneg _)
  let shorts : Set (D.GridLevelForm D.m) := {f |
    IsIntegralAndWeylNormSqLe B
      ((D.gridSpace 0 true 0 D.m).toAlgForm ((pathWeights true).2.2 0 zero_le) f.val)}
  have h_short_span : span ℂ shorts = ⊤ :=
    (D.gridSpace 0 true 0 D.m).span_isIntegralAndWeylNormSqLe_principalLevel_of_chosenPlaces
      ((pathWeights true).2.2 0 zero_le) (gen := D.piM) D.natB
      (fun w : D.ChosenPlace 0 ↦ w.val) Subtype.val_injective (fun w ↦ w.property.left)
      (D.card_chosenPlace 0) (fun w ↦ D.q_eq_levelPrime w.property.right)
      (h_residue_size true 0 zero_le) P.conductor_mem_differentIdeal h_short_boxes h_short_const
  have h_family := ThetaLift.isBoundedIntegralPeriodFamily_of_lastPathData
    (ι := D.NodeIndex) (m := D.m) (rank := 2 * D.n D.m) (κ := columnsOfLastPath) (e := e)
    (P := P) (tower := D.towerExp) (fun ϑ ↦ gridModulus ϑ) (triangleModulus true)
    (fun ϑ ↦ ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
      (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl true)
    (fun _ ↦ gridModulus_one_ideal (D := D)) D.gridDiagEquiv source target (fun ϑ ↦ ϑ.tamePart)
    (fun ϑ ↦ (places_twistModulus (D := D) (c := D.natB) ϑ.toTameChar).ge)
    (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw) (fun ϑ ↦ ϑ.tamePart_eq_one)
    (fun ϑ z j ↦ gridChar_hasWeight ϑ z j (D.GridIndex z j D.m))
    (fun ϑ z j ↦ gridChar_hasWeight ϑ z j (D.GridIndex z (j + 1) D.m)) Ψ termCount h_lastPathDatum
    (fun z j ↦ (pathWeights z).2.1 j) (fun z j ↦ (pathWeights z).1 j)
    (fun z ↦ D.gridSpace 0 z 0 D.m) (fun z ↦ (pathWeights z).2.2 0 zero_le)
    ((pathWeights false).2.2 D.m le_rfl) ((pathWeights true).2.2 D.m le_rfl) D.gridParam_interlace
    levelPlacesForTwist (fun ϑ i ↦ places_levelModulus.ge ⟨i, rfl⟩)
    (fun _ (w : D.ChosenPlace 0) ↦ ⟨0, w⟩) (fun _ ↦ Subtype.val_injective)
    (D.card_chosenPlace 0) (fun _ w ↦ D.q_eq_levelPrime w.property.right) h_residue_size
    (fun ϑ z j _ ↦ h_chosenLevel ϑ z j) (fun _ hp ↦ D.card_gridIndex_le hp.1 hp.2)
    (A₀ := D.M) (depth := D.natB) (columnRank := columnStageRank D.k D.t D.m)
    (rowRank := D.r) (lineScale := D.q₁)
    (fun ϑ ↦ ϑ.normQ) (fun ϑ ↦ normQ_mul_M_pow_mem_modulus (ϑ := ϑ.toTameChar))
    P.q₁_mul_alpha_mem P.inv_alpha_mem
    (fun z _ hj ↦ D.card_gridIndex_le (z := z) (j := D.m) hj le_rfl) (fun z _ hj ↦ h_boxes z hj)
    ϑ₀ (B := B) (G := G) (H := G) (exp_pos _).le (exp_pos _).le (h_boxes true le_rfl)
    (1 * D.M ^ D.natB) h_mem P.conductor_mem_differentIdeal h_basis h_index h_count h_size
  have h_bounds : ThetaLift.IsBoundedIntegralPeriodFamily ϑ₀ shorts N
      (fun _ ↦ C) (fun p ϑ ↦ p.Coprime ϑ.normQ) Ξ :=
    ⟨h_family.denominator_ne_zero, fun σ ↦ (h_family.normBound_nonneg σ).trans hC,
      h_family.mul_mem_embValRing, fun f hf σ x v ↦ (h_family.norm_le f hf σ x v).trans
        (mul_le_mul_of_nonneg_right hC (sqrt_nonneg _))⟩
  have h_aux := ThetaLift.span_auxiliaryLifts_of_gridRestriction
    h_r h_short_span ϑ₀ (div_self (scalar 1).ne_zero)
    (dualPairingMatrix_spec D.isHCParam_paramY ((pathWeights false).2.2 0 zero_le))
    h_period h_bounds D.isCentralProj_e₀ h_translate
  let dualHook : ℤ := hookNumber (columnsOfLastPath false) (rankAt fun _ : D.Φ ↦ RowStageIndex (D.n 0) D.t D.m D.m)
  have h_short_norm : ((dualHook : ℝ) * N * C) ^ 2 ≤ exp (D.x ^ 202 * D.b ^ 2) := by
    have h_product :
        (((D.natB * D.r ^ 4 : ℕ) : ℝ) ^ (D.natB * D.r ^ 4)) ^ 3 *
          exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) ≤ exp (D.x ^ 201 * D.b ^ 2) := by
      apply le_exp_of_log_le
      simpa [log_mul, NeZero.ne] using D.le_of_hasLogBound
    have h_sq := ThetaLift.hookNumber_mul_periodBound_sq_le_exp (columnsOfLastPath false)
      (rankAt fun _ : D.Φ ↦ RowStageIndex (D.n 0) D.t D.m D.m)
      (sourceLog := D.x ^ 99 * D.b ^ 2) (h_boxes false zero_le) h_periodDenominator.2 h_product
    exact h_sq.trans (exp_le_exp.2 D.le_of_hasLogBound)
  have h_class_factor (σ : ℂ ≃+* ℂ) :
      ThetaLift.scaledCentralProjectionClassFactor (H := D.chosenGL) D.e₀
        (blockParabolicLevel trivialLevelPlaces.placeAt
          (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m)) σ ≤
        exp (D.x ^ 99) := by
    classical
    have h_mem (i) : D.piM * D.piN ∈ (trivialLevelPlaces.placeAt i).asIdeal := by
      obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
      exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
    have h_dvd : D.piM * D.piN ∣ ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) := by
      simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
    have h_class : D.x ^ 29 + D.x ^ 29 * log (D.M * D.N : ℕ) ≤ D.x ^ 30 := by
      rw [← mul_one_add, Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (NeZero.ne D.M))
        (Nat.cast_ne_zero.2 D.N_prime.ne_zero)]
      exact D.le_of_hasLogBound
    have h_scale : exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4 ≤ exp (D.x ^ 99) := by
      grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
        le_exp_log D.chosenGroupOrder]
      exact D.le_of_hasLogBound D.lt_of_hasLogBound
    exact ThetaLift.scaledCentralProjectionClassFactor_le_exp_of_principalLevel σ D.isCentralProj_e₀
      (principalLevel_le_levelOf h_mem) h_dvd P.conductor_mem_differentIdeal
      ((D.card_Y_le le_rfl).trans (by dsimp [classRank]; omega)) h_basis h_index h_class h_scale
  refine eq_top_mono (span_mono ?_) h_aux
  rintro y ⟨h_int, h_size⟩
  refine ⟨h_int, fun σ ↦ ?_⟩
  calc
    _ ≤ _ := h_size σ
    _ ≤ exp (D.x ^ 99) * exp (D.x ^ 202 * D.b ^ 2) :=
      mul_le_mul (h_class_factor σ) h_short_norm (sq_nonneg _) (exp_nonneg _)
    _ = _ := by rw [auxiliaryFormLogNormSqBound, exp_add]

end New.Data
