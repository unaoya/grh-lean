module

public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import Representations.UnitaryGroups.Adelic.Reduction.StandardMass
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.DescentPair.EmptyRowPair
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds

/-! # Test-form bounds from a character average -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section


open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ChainVolume

/-- Let `u` be a norm-one adele, rational or with integral finite part congruent to `1` at the
places of `S`, or a product of such. Let `Γ` contain the rational points of `U(1)`, and let `K`
contain the principal level at places `w i ∈ S`. Then the finite part of `u`, as a `1 × 1` matrix,
lies in `Γ ⊔ K`. -/
private lemma rationalU1_sup_integralU1_le_comap {E κ : Type} [Field E] [CMType E]
    {w : κ → FinPlace E} {S : Finset (FinPlace E)} (hS : ∀ i : κ, w i ∈ S)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K)
    {fin : unitary (𝔸 E) →* Gf E Unit}
    (h_entry : ∀ (u : unitary (𝔸 E)) (i j : Unit), (fin u).val i j = (u : 𝔸 E).2) :
    rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin := by
  refine sup_le ?_ ?_
  · rintro u ⟨γ, hγ⟩
    refine Γ.mem_sup_left (hΓ (mem_stdRatPoints_iff.2 fun i j ↦ ⟨γ, ?_⟩))
    exact (congrArg Prod.snd hγ).trans (h_entry u i j).symm
  · rintro u ⟨h_int, h_one⟩
    have h_mem : fin u ∈ stdLevel E Unit := mem_stdLevel.2 fun i j ↦ by rwa [h_entry]
    refine Γ.mem_sup_right (hK (mem_levelOf.2 ⟨h_mem, ?_⟩))
    have h_red (i : κ) : reduceAt (w i) ⟨(fin u).val () (), mem_stdLevel.1 h_mem () ()⟩ = 1 := by
      simpa only [h_entry] using h_one (w i) (hS i)
    ext i
    simpa using! h_red i

open QuotientGroup DoubleCoset IsMulCommutative in
/-- Orthogonality of characters on the classes of `U(1)(𝔸_f) = Gf E Unit`. Let `Γ` contain the
rational points, let `K` contain the principal level at the places `w i ∈ S`, let `K` be compact
open and `Γ \ U(1)(𝔸_f) / K` finite (`HasFiniteType`), and let all stabilisers be trivial, so that
`classSum Γ K` is the sum over chosen representatives of the classes. Let `p` be a prime and
`ι : ℂ → ℂ_p` an embedding. Then for every function `s` there are a translation `z` and a character
`χ` of weight zero, with tame part trivial off `S`, such that the class sum of
`g ↦ χ(det(g z)) · s(g z)`, divided by the class sum of `1`, has norm under `ι` at least that of
`s 1`. -/
private theorem exists_norm_le_norm_twisted_classSum {p : ℕ} [Fact p.Prime] {E κ : Type}
    [Field E] [CMType E] (w : κ → FinPlace E)
    (S : Finset (FinPlace E)) (hS : ∀ i : κ, w i ∈ S) (ι : ℂ →+* ℂ_[p]) (s : Gf E Unit → ℂ)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K) [HasFiniteType Γ K]
    (h_aut : ∀ g : Gf E Unit, classAut Γ K g = ⊥) :
    ∃ z : Gf E Unit, ∃ χ : tameChars S,
      ‖ι (s 1)‖ ≤ ‖ι
          (classSum Γ K (fun g : Gf E Unit ↦ χ.val.1.val (detFin 1 (g * z)) * s (g * z)) /
            classSum Γ K 1)‖ := by
  classical
  -- The group is commutative, so the double cosets are the cosets of `Γ ⊔ K`.
  have h_setoid : setoid Γ K = leftRel (Γ ⊔ K) := by
    ext x
    simp only [rel_iff, eq_comm, leftRel_apply, Γ.mem_sup, mul_left_comm x, eq_inv_mul_iff_mul_eq,
      mul_assoc]
  have : Finite (_root_.Quotient (leftRel (Γ ⊔ K))) := by
    rw [← h_setoid]
    exact HasFiniteType.finite_classes
  have : Fintype (Gf E Unit ⧸ Γ ⊔ K) := ofFinite (_root_.Quotient _)
  have h_sum (f : Gf E Unit → ℂ) : classSum Γ K f = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out :=
    calc classSum Γ K f = ∑ᶠ c : _root_.Quotient (setoid Γ K), f c.out := by
          simp only [classSum, h_aut, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul]
          rfl
      _ = ∑ᶠ c : _root_.Quotient (leftRel (Γ ⊔ K)), f c.out := by rw [h_setoid]
      _ = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out := finsum_eq_sum_of_fintype _
  -- The finite part `fin` of a norm-one adele maps the rational points and the units of tame
  -- level `S` into `Γ ⊔ K`, so every character of the classes comes from a tame character.
  let fin : unitary (𝔸 E) →* Gf E Unit :=
    (scalarFin Unit).comp (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom
  have h_entry (u : unitary (𝔸 E)) (i j : Unit) : (fin u).val i j = (u : 𝔸 E).2 := rfl
  have h_le : rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin :=
    rationalU1_sup_integralU1_le_comap hS hΓ hK h_entry
  have h_det (g : Gf E Unit) : fin (detFin 1 g) = g := by
    ext
    simp [G.det, U.det, Gf.atPlace, h_entry]
    rfl
  have h_lift (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) :
      ∃ χ : tameChars S, ∀ g : Gf E Unit, χ.val.1.val (detFin 1 g) = ψ (.ofMul ⟦g⟧) := by
    obtain ⟨χ, hχ⟩ : ∃ χ : tameChars S, ∀ u : unitary (𝔸 E), χ.val.1.val u = ψ (.ofMul ⟦fin u⟧) :=
      AutChar.exists_mem_tameChars (ψ.toMonoidHom.comp (QuotientGroup.map _ _ fin h_le))
    exact ⟨χ, fun g ↦ by rw [hχ, h_det]⟩
  -- Translate so that the representative of the trivial class becomes 1. By orthogonality the
  -- normalised class sums add up to `s 1`, and an ultrametric norm of a sum is at most one term's.
  let z : Gf E Unit := (1 : Gf E Unit ⧸ Γ ⊔ K).out⁻¹
  let term (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) : ℂ :=
    classSum Γ K (fun g ↦ ψ (.ofMul ⟦g * z⟧) * s (g * z)) / classSum Γ K 1
  have h_orth : ∑ ψ, term ψ = s 1 := by
    simp only [term, h_sum, ← sum_div]
    rw [sum_comm]
    simp [z, ← sum_mul, AddChar.sum_apply_eq_ite]
  obtain ⟨ψ, -, hψ⟩ : ∃ ψ ∈ univ, ‖∑ ψ', ι (term ψ')‖ ≤ ‖ι (term ψ)‖ :=
    exists_norm_finsetSum_le_of_nonempty univ_nonempty fun ψ ↦ ι (term ψ)
  rw [← map_sum, h_orth] at hψ
  obtain ⟨χ, hχ⟩ := h_lift ψ
  refine ⟨z, χ, ?_⟩
  simpa only [term, hχ] using hψ

end ChainVolume

namespace ThetaLift

/-- The theta kernel `modKernel` of the datum given by a function `Ψ` modulo `𝔪` and a polynomial
`Q`, with the characters `a` and `b` that twist the action, is multiplied at `(g, h)` by
`ψ (det g)` when `b`, the character of the first group, is divided by `ψ`. -/
private lemma modKernel_div_apply {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {s : r → ℤˣ} {s' : n → ℤˣ} (S : Space E r s)
    (T : Space E n s') (a b ψ : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n r 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a (b / ψ) 𝔪 Ψ Q g h = ψ.val g.det * modKernel S T a b 𝔪 Ψ Q g h := by
  simpa [div_eq_mul_inv] using modKernel_twist S T a b 𝔪 1 ψ⁻¹ Ψ Q g h

/-- For an embedding `ι` of `ℂ` in a normed field and `ρ ≠ 0`, the bound
`‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is the bound `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
private lemma norm_map_mul_le_iff_le_div {F : Type*} [NormedField F] (ι : ℂ →+* F) {V y ρ : ℂ} {a : ℝ}
    (hρ : ρ ≠ 0) : ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

/-- Sum the factorized kernel pairings over the translated classes. The
class number contributes a p-adic factor of norm at most one, and the
ratio of the second block replaces its twisted value by the untwisted one. -/
private theorem testPairing_norm_ge_of_classSum
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (Y : LValueData E n) (Ξ : Y.descentPair.FormV) (z : Gf E Unit)
    (value : Gf E Unit → ℂ) (sample : ℂ) (N : ℕ) (hN_pos : 0 < N)
    (hN : stdClassSum Y.chosenLevel 1 = (N : ℂ))
    (firstScale lastScale jetScale TaylorFactor t L₀ L W twisted ratio : ℂ)
    (ht_ne : t ≠ 0) (h_ratio : ratio = twisted / L₀) (h_ratio_ne : ratio ≠ 0)
    (h_term : ∀ g, inner ℂ Ξ (Y.kernelForm g) * (N ^ 3 * lastScale) =
      TaylorFactor * W * twisted * value g)
    {cost : ℝ} :
    let c := firstScale / t * TaylorFactor * jetScale
    let A := stdClassSum Y.chosenLevel (fun g ↦ value (g * z)) / stdClassSum Y.chosenLevel 1
    cost ≤ ‖ι c‖ * ‖ι sample‖ → ‖ι sample‖ ≤ ‖ι A‖ → ‖ι L‖ ≤ ‖ι W‖ →
      ‖ι (t * L₀ * L * ratio)‖ * cost ≤
        ‖ι (inner ℂ Ξ ((firstScale * lastScale * jetScale) • Y.pairLift))‖ := by
  intro c A h_lower h_avg h_mean
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
  have h_twisted : twisted ≠ 0 := fun hz ↦ h_ratio_ne (by simp [h_ratio, hz])
  let I : ℂ := inner ℂ Ξ Y.pairLift
  have h_adjoint : I = stdClassSum Y.chosenLevel (fun g ↦ inner ℂ Ξ (Y.kernelForm (g * z))) := by
    unfold I
    rw [pairLift_eq_stdClassSum_translate _ z]
    exact map_classSum (innerSL ℂ Ξ) _
  have h_sum : I * (N ^ 3 * lastScale) = TaylorFactor * W * twisted * (A * N) := by
    rw [← hN, div_mul_cancel₀ _ (hN.trans_ne hN_ne), hN, h_adjoint, classSum_mul, mul_classSum]
    simp only [h_term]
  have h_inner : t * L₀ * W * (c * A) =
      N ^ 2 * inner ℂ Ξ ((firstScale * lastScale * jetScale) • Y.pairLift) / ratio := by
    rw [h_ratio, inner_smul_right, div_div_eq_mul_div, eq_div_iff h_twisted]
    apply mul_left_cancel₀ hN_ne
    linear_combination -(L₀ * firstScale * jetScale) * h_sum +
      N * L₀ * W * firstScale * TaylorFactor * jetScale * A * twisted * mul_inv_cancel₀ ht_ne
  rw [norm_map_mul_le_iff_le_div ι h_ratio_ne]
  calc
    _ ≤ ‖ι (t * L₀)‖ * ‖ι W‖ * (‖ι c‖ * ‖ι A‖) := by
      grw [map_mul, norm_mul, h_lower, h_mean, h_avg]
    _ = ‖ι (N ^ 2 * inner ℂ Ξ ((firstScale * lastScale * jetScale) • Y.pairLift) / ratio)‖ := by
      simp only [← h_inner, map_mul, norm_mul]
    _ ≤ _ := by
      rw [mul_div_assoc, ← Nat.cast_pow, map_mul, norm_mul, map_natCast]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- Character averaging supplies a translated class mean with large local
norm, and the geometric mean supplies two character factors for that mean. -/
private theorem exists_testForm_norm_ge_of_characterAverage
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (Y : LValueData E n) (s : Gf E Unit → ℂ) (S : Finset (FinPlace E))
    [Fintype (tameChars S)] (h_chosen : ∀ i : Y.ChosenIndex, Y.chosenPlace i ∈ S)
    (h_free : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    (part₁ part₃ : tameChars S → ℂ) (L : ℂ)
    (hL : L ^ card (tameChars S) = ∏ χ : tameChars S, part₃ χ * part₁ χ)
    (firstScale lastScale jetScale TaylorFactor t L₀ twisted ratio : ℂ)
    (ht_ne : t ≠ 0) (h_ratio : ratio = twisted / L₀) (h_ratio_ne : ratio ≠ 0)
    {cost : ℝ} (h_lower : cost ≤ ‖ι (firstScale / t * TaylorFactor * jetScale)‖ * ‖ι (s 1)‖)
    (h_form : ∀ χ₁ χ₃ : tameChars S, ∃ Ξ : Y.descentPair.FormV, Y.descentPair.IsTestForm p Ξ ∧
      ∀ g : Gf E Unit, inner ℂ Ξ (Y.kernelForm g) * (stdClassSum Y.chosenLevel 1 ^ 3 * lastScale) =
        TaylorFactor * (part₃ χ₃ * part₁ χ₁) * twisted * ((χ₃ * χ₁).val.1.val (detFin 1 g) * s g)) :
    ∃ Ξ : Y.descentPair.FormV, Y.descentPair.IsTestForm p Ξ ∧
      ‖ι (t * L₀ * L * ratio)‖ * cost ≤
        ‖ι (inner ℂ Ξ ((firstScale * lastScale * jetScale) • Y.pairLift))‖ := by
  classical
  obtain ⟨z, ψ, h_avg⟩ := ChainVolume.exists_norm_le_norm_twisted_classSum Y.chosenPlace S h_chosen ι s
    (Γ := stdRatPoints) (K := Y.chosenLevel) le_rfl le_rfl h_free
  obtain ⟨ψ₃, ψ₁, hψ, h_mean⟩ := exists_mul_eq_le_map_mul_of_pow_eq_prod
    (nnnormHom.toMonoidHom.comp ι.toMonoidHom) hL ψ
  obtain ⟨Ξ, h_test, h_term⟩ := h_form ψ₁ ψ₃
  let N : ℕ := Nat.card (StdClasses Y.chosenLevel)
  have hN : stdClassSum Y.chosenLevel 1 = (N : ℂ) := by
    simp [classSum, h_free, N, ↓ finsum_eq_sum_of_fintype]
    rfl
  refine ⟨Ξ, h_test, testPairing_norm_ge_of_classSum ι Y Ξ z
    (fun g ↦ ψ.val.1.val (detFin 1 g) * s g) (s 1) N Nat.card_pos hN
    firstScale lastScale jetScale TaylorFactor t L₀ L (part₃ ψ₃ * part₁ ψ₁) twisted ratio
    ht_ne h_ratio h_ratio_ne ?_ h_lower h_avg (NNReal.coe_le_coe.2 h_mean)⟩
  intro g
  simpa only [hN, hψ] using h_term g

/-- Turn a local Taylor coefficient of a residue indicator into a test-form
pairing. The degree sums determine the power of the jet scale, and character
averaging supplies a test form whose pairing has the required local norm. -/
private theorem exists_testForm_norm_ge_of_taylorCoeff
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (Y : LValueData E n) (S : Finset (FinPlace E))
    [Fintype (tameChars S)] (h_chosen : ∀ i : Y.ChosenIndex, Y.chosenPlace i ∈ S)
    (h_free : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    (part₁ part₃ : tameChars S → ℂ) (L : ℂ)
    (hL : L ^ card (tameChars S) = ∏ χ : tameChars S, part₃ χ * part₁ χ)
    (𝔪 : Modulus E) (χ : AutChar E) (degree : NumberField.InfinitePlace E → ℕ)
    (α : NumberField.InfinitePlace E × Fin 12 × Unit →₀ ℕ)
    (x₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) (h_degree : ∀ τ, ∑ b : Fin 12, α (τ, b, ()) = degree τ)
    (firstScale lastScale jetBase t L₀ twisted ratio : ℂ)
    (ht_ne : t ≠ 0) (h_ratio : ratio = twisted / L₀) (h_ratio_ne : ratio ≠ 0)
    {cost : ℝ} :
    let T : ℂ := (∏ τ, (degree τ).factorial :) / α.prod fun _ k ↦ (k.factorial : ℂ)
    let s (g : Gf E Unit) : ℂ :=
      modKernel (stdSpace E Unit) (stdSpace E (Fin 12)) 1 χ 𝔪
        (Pi.single x₀ 1) (.monomial α 1) (1, g) 1
    let J := jetBase ^ (∑ τ, degree τ)
    ∀ (_h_coeff : cost ≤ ‖ι (firstScale / t * (∏ τ, (degree τ).factorial :) *
        MvPowerSeries.coeff α (((stdSpace E Unit).hom (stdSpace E (Fin 12))).jetSeries jetBase
          (modDatum (stdSpace E Unit) (stdSpace E (Fin 12)) 𝔪 (Pi.single x₀ 1) Fock.vacVector)))‖)
      (_h_form : ∀ χ₁ χ₃ : tameChars S, ∃ Ξ : Y.descentPair.FormV, Y.descentPair.IsTestForm p Ξ ∧
        ∀ g : Gf E Unit, inner ℂ Ξ (Y.kernelForm g) * (stdClassSum Y.chosenLevel 1 ^ 3 * lastScale) =
          T * (part₃ χ₃ * part₁ χ₁) * twisted * ((χ₃ * χ₁).val.1.val (detFin 1 g) * s g)),
      ∃ Ξ : Y.descentPair.FormV, Y.descentPair.IsTestForm p Ξ ∧
        ‖ι (t * L₀ * L * ratio)‖ * cost ≤
          ‖ι (inner ℂ Ξ ((firstScale * lastScale * J) • Y.pairLift))‖ := by
  intro T s J h_coeff h_form
  let c : ℂ := firstScale / t * (∏ τ, (degree τ).factorial :) *
    (jetBase ^ α.degree / α.prod fun _ k ↦ (k.factorial : ℂ))
  have h_lower : cost ≤ ‖ι c‖ * ‖ι (s 1)‖ := by
    simpa [c, s, MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil,
      modDatum, mul_assoc, Prod.mk_one_one] using h_coeff
  have h_totalDegree : α.degree = ∑ τ, degree τ := by
    simp [α.degree_eq_sum, sum_prod_type, h_degree]
  have h_scale : c = firstScale / t * T * J := by
    simp only [c, T, J, h_totalDegree]
    ring
  exact exists_testForm_norm_ge_of_characterAverage ι Y s S h_chosen h_free part₁ part₃ L hL
    firstScale lastScale J T t L₀ twisted ratio ht_ne h_ratio h_ratio_ne
    (by simpa only [← h_scale] using h_lower) h_form

/-- The chosen-only modulus is a power of the ideal of a generator that
has order one at precisely the places of the chosen family. -/
private theorem levelModulus_ideal_eq_span_pow_of_chosenFamily
    {E I : Type} [Field E] [CMType E] [Fintype I]
    (chosen : I → FinPlace E) (Q : Finset (FinPlace E))
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : Q → FinPlace E)))
    (c : ℕ) {a : NumberField.RingOfIntegers E} (h_nonzero : a ≠ 0)
    (h_support : Set.range chosen = {w : FinPlace E | a ∈ w.asIdeal})
    (h_order : ∀ {w : FinPlace E}, a ∈ w.asIdeal → w.intValuation a = WithZero.exp (-1)) :
    ((LevelPlaces.ofFamilyAndFinset chosen Q h_apart).levelModulus c false).ideal =
      Ideal.span {a ^ c} := by
  have h_injective : Function.Injective chosen :=
    h_apart.injective.comp (@Sum.inl_injective I Q)
  let places := LevelPlaces.ofFamilyAndFinset chosen Q h_apart
  let : Fintype places.ChosenIndex := places.fintypeChosen
  have h_prod := NumberFields.span_singleton_eq_prod_asIdeal places.chosenPlace
    h_nonzero h_support h_injective h_order
  rw [← Ideal.span_singleton_pow, h_prod]
  exact mul_one _

end ThetaLift

end
