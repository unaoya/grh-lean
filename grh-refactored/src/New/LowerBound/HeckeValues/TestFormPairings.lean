module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import New.ThetaLift.PairLifts.MonomialWeylCoefficients
public import New.AutomorphicForm.Levels.ChosenLevelPlaces
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness
public import New.LowerBound.CarrierForms.ClassSumExchanges
public import New.NumberTheory.Twists.TrivialTwist
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.NumberTheory.Twists.CriticalPairRamification
public import New.LowerBound.RegularFamily.Statement
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing -- shake: keep
public import New.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import New.LowerBound.HeckeValues.UntwistedPairNorm
public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import New.ThetaLift.PairLifts.CentralAction
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks

/-!
# Local pairings with test forms
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

namespace ClassField.CriticalPair

open NumberField Fintype

/-- The last of the four rank-one blocks has at least four indices, and no more than the
allowed rank, under bounds on the two endpoints for the main pair's evaluation point. -/
lemma IsMainPair.lastBlockRank_bounds
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ} {p : CriticalPair E allowed pointUpper weightUpper}
    {j m r : ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {liftWeightAtJ : InfinitePlace E → ℕ}
    (hp : p.IsMainPair j m r ω liftWeightAtJ) (hm : 11 ≤ m) (hr : 2 * r ≤ pointUpper) :
    12 ≤ p.z ∧ 2 * p.z - 20 ≤ pointUpper := by
  obtain ⟨h_min, h_max⟩ := hp.z_mem
  exact ⟨by omega, by omega⟩

end ClassField.CriticalPair

namespace ThetaLift

open Fintype AutChar

variable {E : Type} [Field E] [CMType E] [WeilData E] {allowed : Set (FinPlace E)}
  {pointUpper : ℕ} {weightUpper : ℝ}

/-- The empty-row pair for the last block of the rank-one index at `z`. The former name
`New.Data.testFormLastBlock` referred to this block of the test form. -/
def emptyRowPairAtLastBlock (hAllowed : allowed.Finite) (h_bound : (pointUpper : ℝ) ≤ weightUpper)
    (z : ℕ) (hz : 12 ≤ z) (h_rank : 2 * z - 20 ≤ pointUpper) :
    tameChars hAllowed.toFinset → CriticalPair E allowed pointUpper weightUpper :=
  emptyRowPair hAllowed h_bound (Fin (2 * z - 20)) (by simp only [card_fin]; omega)
    (by simpa only [card_fin] using h_rank)

/-- The last block has the prescribed character and has empty rows. Its rank is twice `z - 10`. -/
lemma emptyRowPairAtLastBlock_spec (hAllowed : allowed.Finite)
    (h_bound : (pointUpper : ℝ) ≤ weightUpper) {z : ℕ}
    (hz : 12 ≤ z) (h_rank : 2 * z - 20 ≤ pointUpper) (χ : tameChars hAllowed.toFinset) :
    let q := emptyRowPairAtLastBlock hAllowed h_bound z hz h_rank χ
    (rankTwist q.character (Fin (2 * z - 20)) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧
      q.HasEmptyRow (Fin (2 * z - 20)) := by
  have h_even : 2 ∣ card (Fin (2 * z - 20)) := by
    simp only [card_fin]
    exact ⟨z - 10, by omega⟩
  exact emptyRowPair_spec hAllowed h_bound _ _ _ h_even χ

end ThetaLift

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- Let `u` be a norm-one adele, rational or with integral finite part congruent to `1` at the
places of `S`, or a product of such. Let `Γ` contain the rational points of `U(1)`, and let `K`
contain the principal level at places `w i ∈ S`. Then the finite part of `u`, as a `1 × 1` matrix,
lies in `Γ ⊔ K`. -/
lemma _root_.New.rationalU1_sup_integralU1_le_comap {E κ : Type} [Field E] [CMType E]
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
theorem _root_.New.exists_norm_le_norm_twisted_classSum {p : ℕ} [Fact p.Prime] {E κ : Type}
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

/-- The point form with vector `v`, supported on one class next to the point `h`, is integral at
`j : ℂ → ℂ_p`, for a prime `p`, if `v` has gauge at most one at `h`. The gauge `weylGauge` is the
largest `p`-adic norm of a coordinate of `h⁻¹ v`, in the representation of weight `O.columnCount`
twisted by the determinant powers `O.detExp`, with coordinates indexed by
`WeylIndex n O.columnCount`. -/
theorem pointForm_mem_integralForm {p : ℕ} [Fact p.Prime] {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] (j : PadicPlace p) {O : DescentPair E r n}
    {h : Gf E n} {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    {hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective} {e : r ↪ n}
    {v : WeylIndex n O.columnCount → ℂ} (hv : weylGauge (p := p) O.columnCount O.detExp h v ≤ 1) :
    pointForm h hY e v ∈ LevelPlaces.LevelForm.IntegralForm j := by
  -- The form is supported on the class of `h * k` with `k` integral, which keeps the gauge.
  let k : stdLevel E n := pointLift hY e
  unfold pointForm classForm
  intro g
  refine (weylGauge_deltaForm_le (x := h * (k : Gf E n)) LevelPlaces.isOfFinOrder_level_char).trans ?_
  rwa [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k.2)]

section ClassSum

/-- A flat lift supplies integral class weights when its denominator clears
its integral form lattice and the twist modulus is a local unit. -/
private theorem flatPairLiftClassSum_mem
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {m p : ℕ} [Fact p.Prime] [v : PadicPlace p]
    {X : LValueData E n} {Y : LValueData E (Fin m)} (φ : Y.descentPair.FormV)
    (groupOrder den modulusNorm : ℕ) (h_flat : Y.rowLength = 0)
    (hp : p.Coprime modulusNorm)
    (h_order : ∀ g, Nat.card (classAut stdRatPoints Y.descentPair.levelGroup g) ∣ groupOrder)
    (h_lift : (den : ℂ) • φ ∈ LevelPlaces.LevelForm.IntegralForm v)
    {F : Gf E (Fin m) → X.descentPair.FormV} {N : Submodule embValRing X.descentPair.FormV}
    (hF : ∀ g, F g ∈ N) :
    groupOrder • stdClassSum Y.descentPair.levelGroup
      (fun h ↦ (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • φ h)) • F h) ∈ N := by
  have h_unit := hp.norm_natCast_eq_one ℂ_[p]
  have h_quot : (den / modulusNorm ^ (m - 1) : ℂ) ∈ embValRing := by
    simp [← NNReal.coe_le_coe, norm_natCast_le_one, h_unit]
  have h_gram (g : Gf E (Fin m)) : gramForm 1 ((den : ℂ) • φ g) ∈ embValRing :=
    gramForm_mem_embValRing v (by simp [weylGauge, weylRep, schur_eq_one, h_flat]) (h_lift g)
  exact smul_classSum_mem N h_order fun g ↦ N.smul_mem ⟨_, mul_mem h_quot (h_gram g)⟩ (hF g)

/-- Integral weighting by a flat lift preserves both conditions of being
a test form. -/
private theorem flatPairLiftClassSum_isTestForm
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {m p : ℕ} [Fact p.Prime] [PadicPlace p]
    {X : LValueData E n} {Y : LValueData E (Fin m)} (φ : Y.descentPair.FormV)
    (groupOrder den modulusNorm : ℕ) (h_flat : Y.rowLength = 0) (hp : p.Coprime modulusNorm)
    (h_order : ∀ g, Nat.card (classAut stdRatPoints Y.descentPair.levelGroup g) ∣ groupOrder)
    (h_lift : ∀ v : PadicPlace p, (den : ℂ) • φ ∈ LevelPlaces.LevelForm.IntegralForm v)
    {F : Gf E (Fin m) → X.descentPair.FormV}
    (hF : ∀ g, X.descentPair.IsTestForm p (F g)) :
    X.descentPair.IsTestForm p
      (groupOrder • stdClassSum Y.descentPair.levelGroup
        (fun h ↦ (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • φ h)) • F h)) := by
  refine ⟨?_, fun w hw hS ↦ ?_⟩
  · intro v
    let _ : PadicPlace p := v
    exact flatPairLiftClassSum_mem φ groupOrder den modulusNorm h_flat hp h_order
      (h_lift v) (fun g ↦ (hF g).1 v)
  · exact (restrictScalars_mem embValRing ..).1 <|
      flatPairLiftClassSum_mem φ groupOrder den modulusNorm h_flat hp h_order
        (h_lift inferInstance) (fun g ↦ (hF g).2 w hw hS)

variable {n : Type} [Fintype n] [DecidableEq n]
  {X : LValueData D.E n} {m : ℕ} {q : D.CriticalPair}

/-- For a pair `q = (ν, z)` that is flat (`HasEmptyRow`: the character has weight `-z` at every
infinite place, and the index type has `2 z ≥ 4` elements) on `Fin m` and a function `F` on
`U(m)(𝔸_f)` with values in the forms for `X`, this is `D.chosenGroupOrder` times the class sum over
`h` of `d / N(Q) ^ (m - 1) * ⟨1, d • Ξ h⟩ • F h`. Here `Ξ = normalizedPairLift H.hasLiftRank ϑ` is the
normalised lift of `ν ϑ`, `d = q.denomBound`, `N(Q) = ϑ.normQ` is the norm of the modulus of `ϑ`,
and `⟨ , ⟩` is the pairing `gramForm`. -/
def CriticalPair.normalizedPairLiftClassSum (H : q.HasEmptyRow (Fin m)) (ϑ : (ClassField.TameChar D.E (D.M * D.N)))
    (F : Gf D.E (Fin m) → X.descentPair.FormV) : X.descentPair.FormV :=
  NumberFields.residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (D.r * D.t) •
    stdClassSum (lValueData H.hasLiftRank ϑ).descentPair.levelGroup fun h ↦
      (q.liftDenominator D.M D.f P.d / ϑ.normQ ^ (m - 1) *
        gramForm 1 ((q.liftDenominator D.M D.f P.d : ℂ) • normalizedPairLift H.hasLiftRank ϑ h)) • F h

/-- The squared norm of the pair lift is the class sum of its pairing with the theta kernel.
The pairing is constant on the rank-one group by central invariance. -/
private theorem pairLift_norm_sq_eq_const_classSum
    {E : Type} [Field E] [CMType E] [WeilData E] (Y : LValueData E (Fin m)) (g : Gf E Unit) :
    (‖Y.pairLift‖ : ℂ) ^ 2 = stdClassSum Y.chosenLevel fun _ ↦
      starRingEnd ℂ (inner ℂ (Y.kernelForm g) Y.pairLift) := by
  have h_const (k : Gf E Unit) :
      inner ℂ (Y.kernelForm (k * g)) Y.pairLift = inner ℂ (Y.kernelForm g) Y.pairLift := by
    rw [mul_comm' k g, ← normalizedCentralOp_kernelForm, ← inner_normalizedCentralOp,
      normalizedCentralOp_pairLift]
  simpa [map_classSum, normalizedDescent_eq_inner_kernelForm, h_const] using
    congrArg (starRingEnd ℂ) (Y.inner_pairLift g Y.pairLift)

/-- A scaled descent lift contributes its squared norm to the weighted
class sum of a kernel pairing. -/
private theorem smul_apply_pairLiftClassSum
    {E V : Type} [Field E] [CMType E] [WeilData E]
    [NormedAddCommGroup V] [Module ℚ V] [NormedSpace ℂ V] {m : ℕ}
    (Y : LValueData E (Fin m))
    (vacuum : ℂ) (groupOrder den modulusNorm : ℕ)
    (g : Gf E Unit) {F : Gf E (Fin m) → V}
    {A B : ℂ} {L : V →L⋆[ℂ] ℂ}
    (h_pair : ∀ (h : Gf E (Fin m)) (i : WeylIndex (Fin m) Y.descentPair.columnCount),
      L (F h) = B * (A * Y.kernelForm g h i)) :
    ((stdClassSum Y.chosenLevel 1 * vacuum) • L)
      (groupOrder • stdClassSum Y.descentPair.levelGroup (fun h ↦
        (den / modulusNorm ^ (m - 1) *
          gramForm 1 ((den : ℂ) • (vacuum • Y.pairLift) h)) • F h)) =
      B * (((groupOrder * den ^ 2 : ℕ) : ℂ) *
        ((‖vacuum • Y.pairLift‖ : ℂ) ^ 2 / modulusNorm ^ (m - 1))) * A := by
  rw [_root_.smul_apply, map_nsmul, map_classSum]
  have h_norm := pairLift_norm_sq_eq_const_classSum Y g
  simp [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum, norm_smul, mul_pow, h_norm,
    ← Complex.mul_conj', apply_eq_evalForm, map_classSum,
    ↓classSum_mul, mul_classSum, division_def, gramForm_apply, mul_sum, sum_mul,
    dot_mulVec_eq_sum_sum, -norm_pow]
  congr! 6
  rename_i h i hi j hj
  rw [h_pair h j]
  ring!

/-- Three successive weighted class sums turn a factorized kernel pairing
into the product of the three normalized squared lift norms. -/
private theorem smul_apply_three_pairLiftClassSums
    {E V : Type} [Field E] [CMType E] [WeilData E]
    [NormedAddCommGroup V] [Module ℚ V] [NormedSpace ℂ V] {m₁ m₂ m₃ : ℕ}
    (Y₁ : LValueData E (Fin m₁)) (Y₂ : LValueData E (Fin m₂)) (Y₃ : LValueData E (Fin m₃))
    (φ₁ : Y₁.descentPair.FormV) (φ₂ : Y₂.descentPair.FormV) (φ₃ : Y₃.descentPair.FormV)
    (groupOrder den₁ den₂ den₃ Q₁ Q₂ Q₃ : ℕ) (vacuum : ℂ)
    (hφ₁ : φ₁ = vacuum ^ m₁ • Y₁.pairLift) (hφ₂ : φ₂ = vacuum ^ m₂ • Y₂.pairLift)
    (hφ₃ : φ₃ = vacuum ^ m₃ • Y₃.pairLift) (g : Gf E Unit)
    (F : Gf E (Fin m₁) → Gf E (Fin m₂) → Gf E (Fin m₃) → V)
    (L : V →L⋆[ℂ] ℂ) (B : ℂ)
    (h_pair : ∀ h₁ h₂ h₃ i₁ i₂ i₃, L (F h₁ h₂ h₃) =
      B * Y₂.kernelForm g h₂ i₂ * Y₃.kernelForm g h₃ i₃ * Y₁.kernelForm g h₁ i₁) :
    let weighted {m : ℕ} (Y : LValueData E (Fin m)) (φ : Y.descentPair.FormV) (den modulusNorm : ℕ)
        (f : Gf E (Fin m) → V) :=
      groupOrder • stdClassSum Y.descentPair.levelGroup (fun h ↦
        (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • φ h)) • f h)
    let part {m : ℕ} (Y : LValueData E (Fin m)) (φ : Y.descentPair.FormV) (den modulusNorm : ℕ) : ℂ :=
      ((groupOrder * den ^ 2 : ℕ) : ℂ) * ((‖φ‖ : ℂ) ^ 2 / modulusNorm ^ (m - 1))
    let scale {m : ℕ} (Y : LValueData E (Fin m)) : ℂ := stdClassSum Y.chosenLevel 1 * vacuum ^ m
    ((scale Y₂ * (scale Y₃ * scale Y₁)) • L)
      (weighted Y₂ φ₂ den₂ Q₂ (fun h₂ ↦ weighted Y₃ φ₃ den₃ Q₃ (fun h₃ ↦
        weighted Y₁ φ₁ den₁ Q₁ (fun h₁ ↦ F h₁ h₂ h₃)))) =
      B * part Y₂ φ₂ den₂ Q₂ * part Y₃ φ₃ den₃ Q₃ * part Y₁ φ₁ den₁ Q₁ := by
  subst φ₁
  subst φ₂
  subst φ₃
  intro weighted part scale
  let v₁ := vacuum ^ m₁ • Y₁.pairLift
  let v₂ := vacuum ^ m₂ • Y₂.pairLift
  let v₃ := vacuum ^ m₃ • Y₃.pairLift
  have h₁_apply (h₂ h₃ i₂ i₃) :
      (scale Y₁ • L) (weighted Y₁ v₁ den₁ Q₁ (fun h₁ ↦ F h₁ h₂ h₃)) =
        B * part Y₁ v₁ den₁ Q₁ * (Y₂.kernelForm g h₂ i₂ * Y₃.kernelForm g h₃ i₃) :=
    smul_apply_pairLiftClassSum Y₁ (vacuum ^ m₁) groupOrder den₁ Q₁ g fun h₁ i₁ ↦ by
      simpa only [mul_assoc] using h_pair h₁ h₂ h₃ i₁ i₂ i₃
  have h₃_apply (h₂ i₂) :
      ((scale Y₃ * scale Y₁) • L)
        (weighted Y₃ v₃ den₃ Q₃ (fun h₃ ↦ weighted Y₁ v₁ den₁ Q₁ (fun h₁ ↦ F h₁ h₂ h₃))) =
        B * part Y₁ v₁ den₁ Q₁ * part Y₃ v₃ den₃ Q₃ * Y₂.kernelForm g h₂ i₂ := by
    rw [← smul_smul]
    exact smul_apply_pairLiftClassSum Y₃ (vacuum ^ m₃) groupOrder den₃ Q₃ g fun h₃ i₃ ↦
      h₁_apply h₂ h₃ i₂ i₃
  rw [← smul_smul]
  calc
    _ = (B * part Y₁ v₁ den₁ Q₁ * part Y₃ v₃ den₃ Q₃) * part Y₂ v₂ den₂ Q₂ * 1 :=
      smul_apply_pairLiftClassSum Y₂ (vacuum ^ m₂) groupOrder den₂ Q₂ g fun h₂ i₂ ↦ by
        simpa only [one_mul] using h₃_apply h₂ i₂
    _ = _ := by ring

end ClassSum

section Seesaw

variable {mainPair q q₂ q₃ : D.CriticalPair}

/-- Embed the selected basis vector into the second of the four blocks of `RankOneIndex z`.
Formerly `twistRow`, this is the row of the block that carries the twist. -/
def secondBlockBasisEmbedding (z : ℕ) : Unit ↪ RankOneIndex z :=
  arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))

/-- At row length zero the kernel can be read at a modulus whose ideal is
contained in the ideal of the level modulus. -/
private lemma kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (Y : LValueData E n) (h_flat : Y.rowLength = 0) {𝔪 : Modulus E}
    (h_le : 𝔪.ideal ≤ (Y.levelModulus 2).ideal) (g : Gf E Unit) (h : Gf E n)
    (i : WeylIndex n Y.descentPair.columnCount) :
    Y.kernelForm g h i =
      modKernelStdSpace (stdSpace E Unit) 1 Y.descentPair.charV 𝔪
        (fun T : Matrix n Unit 𝔪.ResidueRing ↦
          Y.descentPair.residueBlockDatum fun w ↦
            (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)) 1 (1, g) h := by
  rw [kernelForm_of_rowLength_eq_zero _ _ _ h_flat, ← modKernel_factor h_le]

seal Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- When the four lifts are built from the same chosen places, the local
datum of the point form factors over the four blocks. The twist belongs
to the second block and the three auxiliary lifts have empty rows. -/
theorem _root_.ThetaLift.inner_pointForm_kernelForm_of_common_chosenPlaces
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar E levelModulus) (chosen : I → FinPlace E)
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (h_apart₀ : let u : ClassField.TameChar E levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace E)))
    {α : NumberField.InfinitePlace E × Fin 12 × Unit →₀ ℕ} {χ : AutChar E} {a : ℂ} :
    let u : ClassField.TameChar E levelModulus := .one
    let lift {n : Type} [Fintype n] (p : ClassField.CriticalPair E allowed pointUpper weightUpper)
        (H : p.HasLiftRank n) (ψ : ClassField.TameChar E levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace E))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed
          (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩))
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (c : WeylIndex (RankOneIndex mainPair.z) X.descentPair.columnCount → ℤ),
      X.descentPair.fockPoly (star ((↑) ∘ c)) =
        a • renameRowsCols (Function.Embedding.trans .inl .inl : Fin 12 ↪ RankOneIndex mainPair.z) id
          (monomial α 1) →
      χ * (Y₂.descentPair.charV * Y₃.descentPair.charV) * Y₁.descentPair.charV = X.descentPair.charV →
      ∀ (g : Gf E Unit) (h₁ : Gf E (Fin (2 * mainPair.z - 20))) (h₂ h₃ : Gf E (Fin 4))
        (i₁ : WeylIndex (Fin (2 * mainPair.z - 20)) Y₁.descentPair.columnCount)
        (i₂ : WeylIndex (Fin 4) Y₂.descentPair.columnCount)
        (i₃ : WeylIndex (Fin 4) Y₃.descentPair.columnCount),
      innerSLFlip ℂ (X.kernelForm g)
          (pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
            (stackWithBasisColumns_injective X.toLevelPlaces Y₁.descentPair.incl x₀)
            (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c)) =
        a * (modKernel (stdSpace E Unit) (stdSpace E (Fin 12)) 1 χ (X.levelModulus 1 false)
            (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
          Y₂.kernelForm g h₂ i₂ * Y₃.kernelForm g h₃ i₃ * Y₁.kernelForm g h₁ i₁) := by
  classical
  intro u lift X Y₁ Y₂ Y₃ x₀ c h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃
  have h_deg₁ : Y₁.rowLength = 0 := funext fun τ ↦ by simp [Y₁, lift, hq₁.1 τ]
  have h_deg₂ : Y₂.rowLength = 0 := funext fun τ ↦ by simp [Y₂, lift, hq₂.1 τ]
  have h_deg₃ : Y₃.rowLength = 0 := funext fun τ ↦ by simp [Y₃, lift, hq₃.1 τ]
  have h_not_allowed (i : X.TwistIndex) : X.twistPlace i ∉ allowed := by
    intro hi
    obtain ⟨j, hj⟩ := h_allowed hi
    have h_eq : Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inl j) =
        Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inr i) := hj
    exact Sum.inl_ne_inr (h_apart.injective h_eq)
  have h_no_twist : IsEmpty Y₁.TwistIndex := ⟨nofun⟩
  -- Read the data of the four blocks modulo the same `𝔪`.
  let 𝔪 : Modulus E := X.levelModulus 2
  have h_first : 𝔪.ideal ≤ (X.levelModulus 1 false).ideal := by
    simp [𝔪, AutomorphicForm.LevelPlaces.levelModulus, sq, Ideal.mul_le_left.trans]
  have h_untwisted : 𝔪.ideal ≤ (Y₁.levelModulus 2).ideal := by
    simp +instances [𝔪, AutomorphicForm.LevelPlaces.levelModulus,
      LevelPlaces.ofFamilyAndFinset, X, Y₁, lift, u, ↓prod_of_isEmpty, Ideal.mul_le_left.trans]
  let Ψ₀ (T : Matrix (Fin 12) Unit 𝔪.ResidueRing) : ℂ :=
    Pi.single (M := fun _ ↦ ℂ) x₀ 1 (T.map (Ideal.Quotient.factor h_first))
  let Ψ₂ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    Y₂.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor le_rfl)).map (levelResidueAt w)
  let Ψ₃ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    Y₃.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  let Ψ₁ (T : Matrix (Fin (2 * mainPair.z - 20)) Unit 𝔪.ResidueRing) : ℂ :=
    Y₁.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  -- The datum of the point form is the product of the data of the four blocks.
  have h_datum (T : Matrix (RankOneIndex mainPair.z) Unit 𝔪.ResidueRing) :
      pointFormDatum (O := X.descentPair)
          (stackWithBasisColumns X.toLevelPlaces Y₁.descentPair.incl x₀)
          (secondBlockBasisEmbedding mainPair.z)
          (fun i ↦ T.map (levelResidueAt i)) =
        Ψ₀ (T.submatrix (.inl ∘ .inl) id) *
          (Ψ₂ (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
            Ψ₃ (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
          Ψ₁ (T.submatrix .inr id) := by
    obtain ⟨T, rfl⟩ := mk_surjective.comp_left.comp_left T
    -- Both sides are the same product over the twist places under a condition, block by block.
    simp [Modulus.matrix_eq_iff_map_modulusResidue_eq X.isConjApart_chosenPlace.injective
      X.ideal_levelModulus_one_false, ← ext_iff, DescentPair.residueBlockDatum, pointFormDatum, X, Y₁, Y₂, Y₃, lift, u,
      𝔪, Ψ₀, Ψ₁, Ψ₂, Ψ₃, Pi.single_apply, stackWithBasisColumns, secondBlockBasisEmbedding,
      ClassField.CriticalPair.tamePart_eq_one, h_not_allowed, univ_eq_empty,
      forall_and, ← ite_and]
    congr! 1
    tauto
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.normalizedDescent_eq_inner_kernelForm 1]
  -- Specialize the descent formula to the same level before splitting its four blocks.
  have h_descent := normalizedDescent_pointForm (O := X.descentPair)
    (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (stackWithBasisColumns_injective X.toLevelPlaces Y₁.descentPair.incl x₀)
    (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c) (1, g)
  rw [h_descent, h_pol, ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← h_char, ← modKernel_factor h_first,
    kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero Y₂ h_deg₂ (𝔪 := 𝔪) le_rfl,
    kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero Y₃ h_deg₃ h_untwisted,
    kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero Y₁ h_deg₁ h_untwisted]
  -- Join the four kernels by the seesaw identity.
  simp_rw [← modKernelStdSpace_block (.refl _)]
  rw [Complex.conj_conj, map_smul, smul_eq_mul, modKernelBilin_apply]
  congr! 3
  · simp [DescentPair.charW]
  · exact h_datum _
  · simp only [map_one, mul_one, rename_rename]
    rfl

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Summing the four-block point forms against a flat lift gives an integral
test form. The common chosen places also identify the level of the period
sum in the last block. -/
theorem _root_.ThetaLift.isTestForm_flatPairLiftClassSum_pointForm
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (ϑ : ClassField.TameChar E levelModulus) (chosen : I → FinPlace E)
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (h_apart₀ : let u : ClassField.TameChar E levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace E)))
    (h_chosen : ∀ i, mainPair.tamePart (chosen i) * ϑ.tamePart (chosen i) ≠ 1)
    (h_twistNontrivial : ∀ i : ϑ.Q, ϑ.tamePart i ≠ 1)
    (h_large : 45 < 2 * mainPair.z) {p : ℕ} [Fact p.Prime]
    (groupOrder den : ℕ) (vacuum : ℂ) :
    let u : ClassField.TameChar E levelModulus := .one
    let L := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q h_apart
    let L₀ := LevelPlaces.ofFamilyAndFinset chosen u.Q h_apart₀
    let X := ClassField.CriticalPair.lValueData h_main ϑ L
      (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ϑ L h_allowed
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩))
    let Y := ClassField.CriticalPair.lValueData hq.hasLiftRank u L₀
      (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset u L₀ h_allowed
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩))
    ∀ (_h_order : ∀ g, Nat.card (classAut stdRatPoints Y.descentPair.levelGroup g) ∣ groupOrder)
      (_h_lift : ∀ v : PadicPlace p, (den : ℂ) • (vacuum • Y.pairLift) ∈ LevelForm.IntegralForm v)
      (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (c : WeylIndex (RankOneIndex mainPair.z) X.descentPair.columnCount → ℤ),
      (∀ {R : Type} [Field R] [CharZero R] {g : NumberField.InfinitePlace E → GL (RankOneIndex mainPair.z) R},
        (∀ (τ : NumberField.InfinitePlace E) (a : Fin 12) (b : RankOneIndex mainPair.z),
          (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
        weylRep X.descentPair.columnCount X.descentPair.detExp g *ᵥ ((↑) ∘ c) = (↑) ∘ c) →
      ∀ h₂ h₃ : Gf E (Fin 4),
        let F (h₁ : Gf E (Fin (2 * mainPair.z - 20))) :=
          fourBlockPointForm X.descentPair Y.descentPair.incl
            (secondBlockBasisEmbedding mainPair.z) x₀ c h₁ h₂ h₃
        X.descentPair.IsTestForm p
          (groupOrder • stdClassSum Y.descentPair.levelGroup (fun h₁ ↦
            ((den : ℂ) * gramForm 1 ((den : ℂ) • (vacuum • Y.pairLift) h₁)) • F h₁)) := by
  classical
  intro u L L₀ X Y h_order h_lift x₀ c h_fix h₂ h₃ F
  have h_twist_univ : (Finset.univ : Finset L₀.TwistIndex) = ∅ := by
    let _ : IsEmpty L₀.TwistIndex := ⟨nofun⟩
    exact Finset.univ_eq_empty
  have h_empty : Y.rowLength = 0 := funext fun τ ↦ by simp [Y, hq.1 τ]
  have h_not_allowed (i : X.TwistIndex) : X.twistPlace i ∉ allowed := by
    intro hi
    obtain ⟨j, hj⟩ := h_allowed hi
    have h_eq : Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inl j) =
        Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inr i) := hj
    exact Sum.inl_ne_inr (h_apart.injective h_eq)
  have h_twist (i : X.TwistIndex) : X.tamePart (X.twistPlace i) ≠ 1 := by
    let w : FinPlace E := Subtype.val (p := fun w ↦ w ∈ ϑ.Q) i
    have h_tame : mainPair.tamePart w = 1 := mainPair.tamePart_eq_one _ (h_not_allowed i)
    have h_eq : X.tamePart (X.twistPlace i) = mainPair.tamePart w * ϑ.tamePart w := rfl
    rw [h_eq, h_tame, one_mul]
    exact h_twistNontrivial i
  have h_inj (i : X.ChosenIndex) :
      (stackWithBasisColumns X.toLevelPlaces Y.descentPair.incl x₀ i).mulVec.Injective :=
    stackWithBasisColumns_injective X.toLevelPlaces Y.descentPair.incl x₀ i
  let e : Unit ↪ RankOneIndex mainPair.z := secondBlockBasisEmbedding mainPair.z
  -- `F` is integral: the point is `1` on the first block, so it fixes the integral vector `c`.
  have h_int (v : PadicPlace p) (h₁ : Gf E (Fin (2 * mainPair.z - 20))) :
      F h₁ ∈ LevelForm.IntegralForm v := by
    refine pointForm_mem_integralForm v ?_
    -- the coefficients are rational integers, and the point fixes them
    have h_cast : v.ιₚ ∘ Int.cast ∘ c = Int.cast ∘ c := funext fun i ↦ map_intCast v.ιₚ (c i)
    erw [weylGauge, h_cast, h_fix]
    · simp [pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
    · simp [← map_inv, U.sum, Matrix.one_apply]
  refine ⟨?_, fun w hw hS y hy ↦ inner_eq_zero_symm.1 ?_⟩
  · intro v
    let _ : PadicPlace p := v
    simpa only [Nat.cast_one, one_pow, div_one] using flatPairLiftClassSum_mem
      (Y := Y) (vacuum • Y.pairLift) groupOrder den 1 h_empty
      (Nat.coprime_one_right p) h_order (h_lift v) (h_int v)
  -- Pair the sum with a `y` in the image of the idempotent that the Hecke polynomial and the
  -- descent kill.
  -- Expanding `normalizedPairLift` over `U(1)` gives a sum of periods, and these vanish.
  obtain ⟨⟨⟨y₀, h_good⟩, h_hecke⟩, h_theta⟩ := hy
  have h_period (g : Gf E Unit) :
      stdClassSum Y.descentPair.levelGroup (fun x ↦
        starRingEnd ℂ (gramForm 1 (evalForm x (Y.kernelForm g))) *
          innerSLFlip ℂ y (F x)) = 0 := by
    refine stdClassSum_period_eq_zero X.fitsParams_descentPair h_twist
        (fun i v hv ↦ ?_) h_theta
      h_hecke (by simpa using by omega) (.refl _) h_inj
      (.toSpanSingleton _ _ ((↑) ∘ c) ∘ₛₗ (gramForm (κ := Y.descentPair.columnCount)).flip 1)
      (fun g g' ζ hg ↦ ?_) (b := Y.descentPair.charV) (𝔪 := Y.levelModulus 2) ?_ (e' := e)
      (Ψ := fun T ↦ Y.descentPair.residueBlockDatum fun i ↦ T.map (Rows.levelResidueAt i))
        (g := (1, g))
      (h₁ := U.blockSumOne (1, U.blockSumOne (h₂, h₃))) (one_mem _) (fun x ↦ ?_) rfl fun k hk ↦ ?_
    · -- `y` is killed by the hyperplane sums, since a main pair is ramified at the chosen places
      exact hyperplaneSum_apply_eq_zero_of_rank_one h_chosen ⟨y₀, h_good⟩ i v hv
    · -- equivariance: `g` fixes `c`, and `g'` acts trivially in weight zero
      suffices h_triv : gramForm ζ 1 = gramForm (conjWeylRep Y.descentPair.columnCount 0 g' ζ) 1 by
        simp [conjWeylRep, X, h_fix, hg, Matrix.one_apply, h_triv]
      simp [conjWeylRep, weylRep, schur_eq_one, h_empty]
    · simp [places_levelModulus, X, Y, L, L₀, u, LevelPlaces.ofFamilyAndFinset]
    · -- in weight zero every coordinate of `kernelForm` is the same theta constant
      simp [kernelForm_of_rowLength_eq_zero, kernelVector, nablaBasis_eq_one, h_empty,
        gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum, ← mul_sum,
        ← sum_mul, DescentPair.charW]
      have h_block (a : Gf E (Fin 12 ⊕ Fin 4 ⊕ Fin 4)) :
          U.blockSumOne (a, x) = U.block (.refl _) (a, x) := rfl
      unfold F fourBlockPointForm
      rw [h_block]
      ring
    · -- an element of the level fixes the unit column at the chosen places, hence both data
      have h_col (i : Y.descentPair.ChosenIndex) :
          (stdLevel.reduceFamily Y.descentPair.placeAt k (.inl i)).1 * inclMatrix _
            Y.descentPair.incl =
            inclMatrix _ Y.descentPair.incl :=
        mem_stabilizer_col_iff.1 ((mem_levelOf.1 hk).2 (.inl i) ⟨⟩)
      refine ⟨?_, by simpa using block_mem_stdLevel _ 1 k, fun i ↦ ?_⟩
      · simp [Y, DescentPair.residueBlockDatum, ↓Matrix.map_mul, ↓reductionGL_map_modulusResidue,
          inv_mul_eq_iff_eq_mul_of_invertible, h_twist_univ, -Sum.elim_inl]
        intro T
        congr! 3
        exact h_col _
      · simp
        erw [map_stdLevel_block _ _ 1 k, fromBlocks_mul_fromRows]
        simpa +instances [stackWithBasisColumns, fromRows_ext_iff] using! h_col i
  -- Pull out the scalars and exchange the two class sums; the inner sums are the periods.
  simp [apply_eq_evalForm, LValueData.pairLift, map_classSum, mul_assoc,
    ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]
  simp only [h_period]
  simp [classSum]

/-- Sum the point form against the three auxiliary lifts. -/
noncomputable def monomialKernelTestForm (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    (hMainPair : mainPair.IsMainPair j) (ϑ : (ClassField.Twist D.E (D.M * D.N)))
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ) :
    (lValueData hMainPair.hasLiftRank ϑ).descentPair.FormV :=
  let X := lValueData hMainPair.hasLiftRank ϑ
  let c := integralWeylCoefficients X (.trans .inl .inl) α
  normalizedPairLiftClassSum hq₂ ϑ fun h₂ ↦ normalizedPairLiftClassSum hq₃ .one fun h₃ ↦
    normalizedPairLiftClassSum hq .one fun h₁ ↦
      fourBlockPointForm X.descentPair (lValueData hq.hasLiftRank .one).descentPair.incl
        (secondBlockBasisEmbedding mainPair.z) x₀ c h₁ h₂ h₃

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces Rows in
/-- Pair the monomial point form averaged against the three empty-row lifts with the
kernel of the main pair. The common chosen places give the four-block pairing, and
the three class sums turn its last three factors into normalized squared norms. -/
theorem _root_.ThetaLift.monomialPointClassSum_inner_of_common_chosenPlaces
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar E levelModulus) (chosen : I → FinPlace E)
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (h_apart₀ : let u : ClassField.TameChar E levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace E)))
    (groupOrder den₁ den₂ den₃ : ℕ) (vacuum : ℂ) :
    let u : ClassField.TameChar E levelModulus := .one
    let lift {n : Type} [Fintype n] (p : ClassField.CriticalPair E allowed pointUpper weightUpper)
        (H : p.HasLiftRank n) (ψ : ClassField.TameChar E levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace E))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed
          (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩))
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (α : NumberField.InfinitePlace E × Fin 12 × Unit →₀ ℕ)
      (_hα : ∀ τ, ∑ i : Fin 12, α (τ, i, ()) = X.rowLength τ) {χ : AutChar E},
      χ * (Y₂.descentPair.charV * Y₃.descentPair.charV) * Y₁.descentPair.charV = X.descentPair.charV →
      ∀ g : Gf E Unit,
      let c := integralWeylCoefficients X (.trans .inl .inl) α
      let F := fourBlockPointForm X.descentPair Y₁.descentPair.incl
        (secondBlockBasisEmbedding mainPair.z) x₀ c
      let φ₁ := vacuum ^ (2 * mainPair.z - 20) • Y₁.pairLift
      let φ₂ := vacuum ^ 4 • Y₂.pairLift
      let φ₃ := vacuum ^ 4 • Y₃.pairLift
      let weighted {m : ℕ} (Y : LValueData E (Fin m)) (form : Y.descentPair.FormV)
          (den modulusNorm : ℕ) (f : Gf E (Fin m) → X.descentPair.FormV) :=
        groupOrder • stdClassSum Y.descentPair.levelGroup (fun h ↦
          (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • form h)) • f h)
      let part {m : ℕ} (Y : LValueData E (Fin m)) (form : Y.descentPair.FormV)
          (den modulusNorm : ℕ) : ℂ :=
        ((groupOrder * den ^ 2 : ℕ) : ℂ) * ((‖form‖ : ℂ) ^ 2 / modulusNorm ^ (m - 1))
      let scale {m : ℕ} (Y : LValueData E (Fin m)) : ℂ := stdClassSum Y.chosenLevel 1 * vacuum ^ m
      let B :=
        (∏ τ, (X.rowLength τ)! : ℕ) / α.prod (fun _ k ↦ (k ! : ℂ)) *
          modKernel (stdSpace E Unit) (stdSpace E (Fin 12)) 1 χ (X.levelModulus 1 false)
            (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)
      let Ξ := weighted Y₂ φ₂ den₂ ϑ.normQ (fun h₂ ↦
        weighted Y₃ φ₃ den₃ u.normQ (fun h₃ ↦ weighted Y₁ φ₁ den₁ u.normQ (fun h₁ ↦ F h₁ h₂ h₃)))
      ((scale Y₂ * (scale Y₃ * scale Y₁)) • innerSLFlip ℂ (X.kernelForm g)) Ξ =
        B * part Y₂ φ₂ den₂ ϑ.normQ * part Y₃ φ₃ den₃ u.normQ * part Y₁ φ₁ den₁ u.normQ := by
  intro u lift X Y₁ Y₂ Y₃ x₀ α hα χ h_char g c F φ₁ φ₂ φ₃ weighted part scale B Ξ
  have h_pol := (integralWeylCoefficients_spec X (.trans .inl .inl) hα).1
  exact smul_apply_three_pairLiftClassSums Y₁ Y₂ Y₃ φ₁ φ₂ φ₃
    groupOrder den₁ den₂ den₃ u.normQ ϑ.normQ u.normQ vacuum rfl rfl rfl g
    F (innerSLFlip ℂ (X.kernelForm g)) B (by
      intro h₁ h₂ h₃ i₁ i₂ i₃
      simpa only [B, F, fourBlockPointForm, mul_assoc] using!
        ThetaLift.inner_pointForm_kernelForm_of_common_chosenPlaces h_main hq₁ hq₂ hq₃
          ϑ chosen h_allowed h_apart h_apart₀
          (α := α) (χ := χ) x₀ c h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃)

open NumberField in
/-- For an empty row, the derivative normalization drops out of the integral lift.
The remaining scale is the vacuum scale raised to the rank of the lift. -/
theorem _root_.ClassField.CriticalPair.liftDenominator_smul_flatPairLiftAtLevel_mem_integralForm
    {P : Parameters} {s m levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {allowed : Set (FinPlace (P.E s))}
    {pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasEmptyRow (Fin m)) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (places : LevelPlaces (P.E s))
    (h_unram : ∀ w ∉ places.places, pair.tamePart w * ϑ.tamePart w = 1)
    (scaleGenerator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0)
    (h_mod : ((ϑ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ (places.levelModulus 1).ideal)
    {p : ℕ} [Fact p.Prime] (v : PadicPlace p) (hp : p.Coprime ϑ.normQ)
    (h_source : ∀ g : Gf (P.E s) Unit,
      classAut stdRatPoints (ClassField.CriticalPair.lValueData H.hasLiftRank ϑ places h_unram).chosenLevel g = ⊥) :
    (pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d : ℂ) •
      ((P.vacuumScale s ^ m) • (ClassField.CriticalPair.lValueData H.hasLiftRank ϑ places h_unram).pairLift) ∈
        LevelPlaces.LevelForm.IntegralForm v := by
  let _ : PadicPlace p := v
  have h_flat : pair.rowLengthSum = 0 := by
    simp [ClassField.CriticalPair.rowLengthSum, H.1]
  have h_int := ClassField.CriticalPair.liftDenominator_smul_normalizedPairLiftAtLevel_mem_integralForm
    H.hasLiftRank ϑ places h_unram (scaleGenerator : ℂ) M hM h_mod v hp
    (norm_padic_star_le_one_of_isIntegral (a := (scaleGenerator : ℂ)) scaleGenerator.prop.algebraMap) h_source
  simpa only [ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, h_flat,
    Fintype.card_fin, pow_zero, mul_one] using h_int

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal Ideal.Quotient Selmer Nat LevelPlaces Rows NumberField in
/-- The monomial point form weighted by the three empty-row lifts is an integral test
form. A subfamily of chosen places gives the rank bound for the class stabilizers,
and the level divisibility and integral normalization give the weights at each prime. -/
theorem _root_.ThetaLift.monomialPointClassSum_isTestForm_of_common_chosenPlaces
    {P : Parameters} {s : ℕ} {I J : Type} [Fintype I] [Fintype J]
    [Nontrivial (NumberField.InfinitePlace (P.E s))]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (chosen : I → FinPlace (P.E s))
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace (P.E s))))
    (h_apart₀ : let u : ClassField.TameChar (P.E s) levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace (P.E s))))
    (h_chosen : ∀ i, mainPair.tamePart (chosen i) * ϑ.tamePart (chosen i) ≠ 1)
    (h_twistNontrivial : ∀ i : ϑ.Q, ϑ.tamePart i ≠ 1)
    (h_large : 45 < 2 * mainPair.z) (subfamily : J → I)
    (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : Fintype.card J = Core.numInfPlaces (P.E s)) {residueCard rank ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_size : (2 * rank) ^ 2 < residueCard) (h_ambient : rank ≤ ambientRank)
    (h_last : 2 * mainPair.z - 20 ≤ rank) (h_four : 4 ≤ rank)
    (scaleGenerator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0)
    (h_M_mem : (↑M : 𝓞 (P.E s)) ∈ ∏ i, (chosen i).asIdeal)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    let u : ClassField.TameChar (P.E s) levelModulus := .one
    let lift {n : Type} [Fintype n]
        (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (H : pair.HasLiftRank n) (ψ : ClassField.TameChar (P.E s) levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s)))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed
          (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩))
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    let groupOrder := NumberFields.residueLinearGroupOrder chosen ambientRank
    let den₁ := q₁.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
    let den₂ := q₂.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
    let den₃ := q₃.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
    let φ₁ := P.vacuumScale s ^ (2 * mainPair.z - 20) • Y₁.pairLift
    let φ₂ := P.vacuumScale s ^ 4 • Y₂.pairLift
    let φ₃ := P.vacuumScale s ^ 4 • Y₃.pairLift
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (α : NumberField.InfinitePlace (P.E s) × Fin 12 × Unit →₀ ℕ)
      (_hα : ∀ τ, ∑ i : Fin 12, α (τ, i, ()) = X.rowLength τ),
      let c := integralWeylCoefficients X (.trans .inl .inl) α
      let F := fourBlockPointForm X.descentPair Y₁.descentPair.incl
        (secondBlockBasisEmbedding mainPair.z) x₀ c
      let weighted {m : ℕ} (Y : LValueData (P.E s) (Fin m)) (form : Y.descentPair.FormV)
          (den modulusNorm : ℕ) (f : Gf (P.E s) (Fin m) → X.descentPair.FormV) :=
        groupOrder • stdClassSum Y.descentPair.levelGroup (fun h ↦
          (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • form h)) • f h)
      X.descentPair.IsTestForm p
        (weighted Y₂ φ₂ den₂ ϑ.normQ (fun h₂ ↦
          weighted Y₃ φ₃ den₃ u.normQ (fun h₃ ↦ weighted Y₁ φ₁ den₁ u.normQ (fun h₁ ↦ F h₁ h₂ h₃)))) := by
  classical
  intro u lift X Y₁ Y₂ Y₃ groupOrder den₁ den₂ den₃ φ₁ φ₂ φ₃ x₀ α hα c F weighted
  obtain ⟨_, h_fix⟩ := integralWeylCoefficients_spec X (.trans .inl .inl) hα
  have h_unit : u.normQ = 1 := by simp [u, ClassField.TameChar.normQ]
  have hp₀ : p.Coprime u.normQ := h_unit.symm ▸ Nat.coprime_one_right p
  have h_free {n : Type} [Fintype n] [DecidableEq n] (hn : Fintype.card n ≤ rank)
      (g : Gf (P.E s) n) :
      classAut stdRatPoints (levelOf (n := n) chosen ⊥) g = ⊥ := by
    refine AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard h_inj h_card h_q
      ((by gcongr : (2 * Fintype.card n) ^ 2 ≤ (2 * rank) ^ 2).trans_lt h_size) ?_ g
    intro k hk
    obtain ⟨h_int, h_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨h_int, Subgroup.mem_bot.2
      (funext fun i ↦ congrFun (Subgroup.mem_bot.1 h_red) (subfamily i))⟩
  have h_order {n : Type} [Fintype n] [DecidableEq n] (hn : Fintype.card n ≤ rank)
      {K : Subgroup (Gf (P.E s) n)} (hK : K ≤ stdLevel (P.E s) n) (g : Gf (P.E s) n) :
      Nat.card (classAut stdRatPoints K g) ∣ groupOrder :=
    (AutomorphicForm.card_classAut_dvd_card_reduceFamily_of_free chosen hK g (h_free hn g)).trans
      (NumberFields.card_GL_dvd_residueLinearGroupOrder chosen (hn.trans h_ambient))
  have h_unit_rank : Fintype.card Unit ≤ rank := by
    rw [Fintype.card_unit]
    omega
  have h_source (g : Gf (P.E s) Unit) : classAut stdRatPoints (levelOf (n := Unit) chosen ⊥) g = ⊥ :=
    h_free h_unit_rank g
  have h_mod (ψ : ClassField.TameChar (P.E s) levelModulus)
      (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s)))) :
      ((ψ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ ((LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep).levelModulus 1).ideal := by
    simp only [ClassField.TameChar.normQ, ClassField.TameChar.normQ_eq_prod_places, Nat.cast_mul, Nat.cast_prod]
    exact Ideal.mul_mem_mul_rev (by simpa only [pow_one] using! h_M_mem)
      (prod_mem_prod fun w _ ↦ absNorm_mem w.1.1)
  have h_lift {m : ℕ} {pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
      (H : pair.HasEmptyRow (Fin m)) (ψ : ClassField.TameChar (P.E s) levelModulus)
      (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s))))
      (hprime : p.Coprime ψ.normQ) (v : PadicPlace p) :
      (pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d : ℂ) •
        ((P.vacuumScale s ^ m) • (lift pair H.hasLiftRank ψ h_sep).pairLift) ∈
        LevelPlaces.LevelForm.IntegralForm v :=
    ClassField.CriticalPair.liftDenominator_smul_flatPairLiftAtLevel_mem_integralForm
      H ψ (LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep) _ scaleGenerator M hM (h_mod ψ h_sep) v hprime h_source
  have h_last_rank : Fintype.card (Fin (2 * mainPair.z - 20)) ≤ rank := by simpa using h_last
  have h_four_rank : Fintype.card (Fin 4) ≤ rank := by simpa using h_four
  refine flatPairLiftClassSum_isTestForm φ₂ groupOrder den₂ ϑ.normQ
    (funext fun τ ↦ by simp [Y₂, lift, hq₂.1 τ]) hp
    (h_order h_four_rank levelOf_le_stdLevel) (h_lift hq₂ ϑ h_apart hp) fun h₂ ↦ ?_
  refine flatPairLiftClassSum_isTestForm φ₃ groupOrder den₃ u.normQ
    (funext fun τ ↦ by simp [Y₃, lift, hq₃.1 τ]) hp₀
    (h_order h_four_rank levelOf_le_stdLevel) (h_lift hq₃ u h_apart₀ hp₀) fun h₃ ↦ ?_
  simp only [weighted, h_unit, Nat.cast_one, one_pow, div_one]
  exact ThetaLift.isTestForm_flatPairLiftClassSum_pointForm h_main hq₁ ϑ chosen
    h_allowed h_apart h_apart₀ h_chosen h_twistNontrivial
    h_large (p := p) groupOrder den₁ (P.vacuumScale s ^ (2 * mainPair.z - 20))
    (h_order h_last_rank levelOf_le_stdLevel) (h_lift hq₁ u h_apart₀ hp₀) x₀ c h_fix h₂ h₃

end Seesaw

/-- The theta kernel `modKernel` of the datum given by a function `Ψ` modulo `𝔪` and a polynomial
`Q`, with the characters `a` and `b` that twist the action, is multiplied at `(g, h)` by
`ψ (det g)` when `b`, the character of the first group, is divided by `ψ`. -/
lemma modKernel_div_apply {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {s : r → ℤˣ} {s' : n → ℤˣ} (S : Space E r s)
    (T : Space E n s') (a b ψ : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n r 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a (b / ψ) 𝔪 Ψ Q g h = ψ.val g.det * modKernel S T a b 𝔪 Ψ Q g h := by
  simpa [div_eq_mul_inv] using modKernel_twist S T a b 𝔪 1 ψ⁻¹ Ψ Q g h

/-- For an embedding `ι` of `ℂ` in a normed field and `ρ ≠ 0`, the bound
`‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is the bound `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
lemma norm_map_mul_le_iff_le_div {F : Type*} [NormedField F] (ι : ℂ →+* F) {V y ρ : ℂ} {a : ℝ}
    (hρ : ρ ≠ 0) : ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

/-- The principal `N`-th root of the product of the two untwisted integral algebraic parts for
each tame character, with `N` the number of those characters. The former name `algebraicPartMean`
referred to this multiplicative mean. -/
noncomputable def integralAlgebraicPartGeometricMean {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) : ℂ :=
  (∏ χ : tameChars D.finite_isChosen.toFinset,
          (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
            (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one) ^ ((card (tameChars D.finite_isChosen.toFinset) : ℂ)⁻¹)

/-- The geometric mean of pairwise products of two nonzero families on a finite
group is nonzero, recovers the product by taking a power, and has a conjugate
norm bounded by the product of the two family bounds. -/
theorem _root_.ThetaLift.finiteProductGeometricMean_spec {G : Type*} [Group G] [Fintype G]
    (f g : G → ℂ) {B₁ B₂ : ℝ}
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hf_bound : ∀ (σ : ℂ ≃+* ℂ) i, ‖σ (f i)‖ ≤ B₁)
    (hg_bound : ∀ (σ : ℂ ≃+* ℂ) i, ‖σ (g i)‖ ≤ B₂) :
    let L := (∏ i : G, f i * g i) ^ ((card G : ℂ)⁻¹)
    L ≠ 0 ∧ L ^ card G = (∏ i : G, f i * g i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ L‖ ≤ B₁ * B₂ := by
  let L := (∏ i : G, f i * g i) ^ ((card G : ℂ)⁻¹)
  have h_pow : L ^ card G = ∏ i : G, f i * g i := Complex.cpow_nat_inv_pow _ card_ne_zero
  have h_pow_ne : L ^ card G ≠ 0 := by
    rw [h_pow]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero (hf i) (hg i)
  refine ⟨ne_zero_pow card_ne_zero h_pow_ne, h_pow, fun σ ↦ ?_⟩
  obtain ⟨i, j, -, h_norm⟩ := exists_mul_eq_le_map_mul_of_pow_eq_prod
    (nnnormHom.toMonoidHom.comp σ.toMonoidHom) h_pow 1
  calc
    ‖σ L‖ ≤ ‖σ (f i * g j)‖ := NNReal.coe_le_coe.2 h_norm
    _ = ‖σ (f i)‖ * ‖σ (g j)‖ := by rw [map_mul, norm_mul]
    _ ≤ B₁ * B₂ :=
      mul_le_mul (hf_bound σ i) (hg_bound σ j) (norm_nonneg _)
        ((norm_nonneg _).trans (hf_bound σ 1))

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
  obtain ⟨z, ψ, h_avg⟩ := exists_norm_le_norm_twisted_classSum Y.chosenPlace S h_chosen ι s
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

/-- The test coefficient combines the vacuum and the central block value
with the geometric mean of the values in the other two blocks. The same
mean gives an archimedean bound and the power identity for local selection. -/
private theorem testCoefficientGeometricMean_spec {G : Type} [Group G] [Fintype G]
    (part₁ part₃ : G → ℂ) (t L₂ : ℂ) (ht : t ≠ 0) (h₂ : L₂ ≠ 0)
    (h₁ : ∀ χ, part₁ χ ≠ 0) (h₃ : ∀ χ, part₃ χ ≠ 0)
    {A B C₁ C₃ : ℝ}
    (h_t : ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp A)
    (h₂_bound : ∀ σ : ℂ ≃+* ℂ, ‖σ L₂‖ ≤ exp B)
    (h₁_bound : ∀ (σ : ℂ ≃+* ℂ) χ, ‖σ (part₁ χ)‖ ≤ exp C₁)
    (h₃_bound : ∀ (σ : ℂ ≃+* ℂ) χ, ‖σ (part₃ χ)‖ ≤ exp C₃) :
    let L := (∏ χ, part₃ χ * part₁ χ) ^ ((card G : ℂ)⁻¹)
    t * L₂ * L ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (t * L₂ * L)‖ ≤ exp (A + B + C₁ + C₃)) ∧
      L ^ card G = ∏ χ, part₃ χ * part₁ χ := by
  intro L
  obtain ⟨hL_ne, hL_pow, hL_bound⟩ :=
    ThetaLift.finiteProductGeometricMean_spec part₃ part₁ h₃ h₁ h₃_bound h₁_bound
  refine ⟨mul_ne_zero (mul_ne_zero ht h₂) hL_ne, fun σ ↦ ?_, hL_pow⟩
  calc
    ‖σ (t * L₂ * L)‖ = ‖σ t‖ * ‖σ L₂‖ * ‖σ L‖ := by simp only [map_mul, norm_mul]
    _ ≤ exp A * exp B * (exp C₃ * exp C₁) := by
      gcongr
      exacts [h_t σ, h₂_bound σ, hL_bound σ]
    _ = exp (A + B + C₁ + C₃) := by
      simp only [← exp_add]
      ring_nf

/-! ## Standard data -/

section Seesaw

variable {mainPair q q₂ q₃ : D.CriticalPair}

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces NumberField in
/-- Seesaw factorisation. Let `p` be a prime with a chosen embedding `ℂ → ℂ_p`. Let `mainPair` be a main
pair for `j` with point `z = mainPair.z`, and let `X` be the lift data of `mainPair` at the twist `ϑ`, with `p`
prime to `ϑ.normQ`. Let `q₂`, `q₃`, `q` have empty row on blocks of sizes `4`, `4` and `2 z - 20`:
`q₂` is taken at `ϑ`, the other two at the trivial character. Let the monomial `α` have degree
`X.rowLength τ` at each infinite place `τ`, and let `χ` and the characters of the three blocks
multiply to that of `X`. The test form `Ξ = monomialKernelTestForm … α` is the class sum of
the point form weighted successively by the lifts of `q₂`, `q₃` and `q`. Its inner product with
the theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, times
`N ^ 3 * vacuumScale ^ (2 z - 20 + 8)`, is `∏ (X.rowLength τ)! / α!` times the three numbers
`integralAlgebraicPart` and the theta kernel `modKernel` of `χ`, the indicator of `x₀` and `α`. Here
`integralAlgebraicPart` is `chosenGroupOrder * denomBound ^ 2 * ‖φ‖² / N(Q) ^ (2 z' - 1)` for the
normalised lift `φ` of a pair with point `z'` at a twist of norm `N(Q)`, `N` is the class sum of `1`
over `X.chosenLevel`, `vacuumScale` scales the vacuum vector of the Weil representation of rank one
to integral values, and `x₀` is read modulo `X.levelModulus 1 false`, the product of the chosen
places. The coefficient vector of the point form is `integralWeylCoefficients` for `α`. -/
theorem monomialKernelTestForm_spec {p : ℕ} [Fact p.Prime]
    (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20))) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E} [PadicPlace p]
    (hMainPair : mainPair.IsMainPair j) (ϑ : (ClassField.Twist D.E (D.M * D.N))) (hp : p.Coprime ϑ.normQ)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace D.E,
      ∑ i : Fin 12, α (τ, i, ()) = (lValueData hMainPair.hasLiftRank ϑ).rowLength τ)
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hMainPair.hasLiftRank ϑ).descentPair.charV) :
    let X : LValueData D.E (RankOneIndex mainPair.z) := lValueData hMainPair.hasLiftRank ϑ
    let u : (ClassField.TameChar D.E (D.M * D.N)) := ClassField.TameChar.one
    let Ξ := monomialKernelTestForm hq hq₂ hq₃ hMainPair ϑ x₀ α
    -- the pairing with the kernel of `X` is a product over the four blocks
    (∀ g : Gf D.E Unit,
      inner ℂ Ξ (X.kernelForm g) *
          (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.towerExp ^ (2 * mainPair.z - 20 + 8)) =
        (∏ τ : NumberField.InfinitePlace D.E, (X.rowLength τ)! : ℕ) /
          α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * q.integralAlgebraicPart hq.hasLiftRank u *
          q₃.integralAlgebraicPart hq₃.hasLiftRank u *
          q₂.integralAlgebraicPart hq₂.hasLiftRank ϑ *
          modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
            (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧
    -- `Ξ` is an integral test form
    X.descentPair.IsTestForm p Ξ := by
  classical
  -- The form is the class sum, against the lifts of the last three blocks, of a point form `F`
  -- whose vector `c` reads the coefficient of the monomial `α` in the first block.
  intro X u
  have h_norm {m : ℕ} {q : D.CriticalPair} (H : q.HasEmptyRow (Fin m))
      (ψ : ClassField.TameChar D.E (D.M * D.N)) :
      normalizedPairLift H.hasLiftRank ψ = (P.vacuumScale D.towerExp ^ m) •
        (lValueData H.hasLiftRank ψ).pairLift := by
    simp [normalizedPairLift, H.1]
  have h_norm₁ := h_norm hq ClassField.TameChar.one
  have h_norm₂ := h_norm hq₂ ϑ.toTameChar
  have h_norm₃ := h_norm hq₃ ClassField.TameChar.one
  have h_unit : (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).normQ = 1 := by
    simp [ClassField.TameChar.normQ]
  constructor
  · intro g
    have h_three := ThetaLift.monomialPointClassSum_inner_of_common_chosenPlaces
      hMainPair.hasLiftRank hq hq₂ hq₃ ϑ.toTameChar
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.range_chosenPlace.symm.subset
      (D.levelPlaces ϑ.toTameChar).apart (D.levelPlaces ClassField.TameChar.one).apart
      D.chosenGroupOrder (q.liftDenominator D.M D.f P.d) (q₂.liftDenominator D.M D.f P.d)
      (q₃.liftDenominator D.M D.f P.d) (P.vacuumScale D.towerExp)
      x₀ α hα (χ := χ) h_char g
    dsimp only at h_three
    convert h_three using 1
    · simp [monomialKernelTestForm, normalizedPairLiftClassSum, chosenGroupOrder, h_unit,
        h_norm₁, h_norm₂, h_norm₃, lValueData, levelPlaces,
        _root_.smul_apply, innerSLFlip_apply_apply, pow_add, -classSum_mul]
      ring!
    · simp only [u, integralAlgebraicPart, algPart, Fintype.card_fin, denomBound,
        ClassField.CriticalPair.liftDenominator, h_norm₁, h_norm₂, h_norm₃, lValueData, levelPlaces,
        h_unit, Nat.cast_one, one_pow, div_one]
      ring!
  · let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
    obtain ⟨hj_pos, hj_le⟩ : 1 ≤ j ∧ j ≤ D.m := hMainPair.j_mem
    have h_ramified := ClassField.CriticalPair.IsMainPair.isRamified hMainPair
      (NumberFields.residueChar_zpow_ne_one_iff D.chiMLocal D.IsChosen
        (fun hw ↦ FinPlace.orderOf_residueCharOnDivisors hw)
        (fun _ ↦ D.chiMLocal_eq_one_of_not_isChosen)
        (Parameters.q₁_mul_d_dvd_q₂ (P := P) (s := D.towerExp))
        (D.nat_lt_of_hasLogBound : 8 * D.m < P.q₁ D.towerExp * P.d)
        j (by omega) (by omega))
    have h_chosen (i : (k : Fin 2) × D.ChosenPlace k) :
        mainPair.tamePart (chosen i) * ϑ.tamePart (chosen i) ≠ 1 := by
      have h_tame : ϑ.tamePart (chosen i) = 1 :=
        (D.levelPlaces ϑ.toTameChar).tamePart_eq_one_of_mem_range_chosenPlace
          ϑ.toTameChar Subtype.range_coe (Set.mem_range_self i)
      rw [h_tame, mul_one]
      exact (h_ramified _).2 i.2.2.1
    have h_large : 45 < 2 * mainPair.z := by
      have hz_gt := hMainPair.z_mem.1
      have hm := D.ten_thousand_le_m
      omega
    have h_last : 2 * mainPair.z - 20 ≤ 2 * D.n D.m := by
      simpa only [Fintype.card_fin] using
        (hq.hasLiftRank.1.trans_le D.nat_le_of_hasLogBound :
          Fintype.card (Fin (2 * mainPair.z - 20)) ≤ 2 * D.n D.m)
    have h_four : 4 ≤ 2 * D.n D.m := by
      simpa only [Fintype.card_fin] using
        (hq₂.hasLiftRank.1.trans_le D.nat_le_of_hasLogBound :
          Fintype.card (Fin 4) ≤ 2 * D.n D.m)
    have h_size : (2 * (2 * D.n D.m)) ^ 2 < D.levelPrime 0 := by
      calc
        _ ≤ (2 * (4 * D.n D.m)) ^ 2 := by
          gcongr
          omega
        _ < _ := D.nat_lt_of_hasLogBound
    have h_M_mem : (D.M : 𝓞 D.E) ∈ ∏ i, (chosen i).asIdeal := by
      rw [← NumberFields.span_singleton_eq_prod_asIdeal chosen D.piM_ne_zero D.range_chosenPlace
        D.isConjApart_chosenPlace.injective D.intValuation_piM, Ideal.mem_span_singleton]
      exact Dvd.intro _ D.piM_mul_star
    have h_test := ThetaLift.monomialPointClassSum_isTestForm_of_common_chosenPlaces
      (P := P) (s := D.towerExp) hMainPair.hasLiftRank hq hq₂ hq₃ ϑ.toTameChar chosen
      D.range_chosenPlace.symm.subset
      (D.levelPlaces ϑ.toTameChar).apart (D.levelPlaces ClassField.TameChar.one).apart
      h_chosen (fun i ↦ ϑ.tamePart_ne_one _ i.2) h_large
      (fun w : D.ChosenPlace 0 ↦ ⟨0, w⟩) Subtype.val_injective (D.card_chosenPlace 0)
      (residueCard := D.levelPrime 0) (rank := 2 * D.n D.m) (ambientRank := D.r * D.t)
      (fun w ↦ D.q_eq_levelPrime w.property.right) h_size D.nat_le_of_hasLogBound h_last h_four
      D.piMBar D.M (NeZero.ne D.M) h_M_mem hp x₀ α hα
    dsimp only at h_test
    simpa only [monomialKernelTestForm, normalizedPairLiftClassSum, h_norm₁, h_norm₂, h_norm₃,
      lValueData, levelPlaces] using! h_test


end Seesaw

/-- At the supplied point `y`, the test-form coefficient is the product of the sharpness
vacuum scale, the untwisted empty-row block value, and the character mean of the last two blocks. -/
noncomputable def mainPairTestCoefficient {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y : Fin 12 × Unit → 𝔸f D.E) : ℂ :=
  letI : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  have h_bound : (D.t : ℝ) ≤ 4 * D.b := D.le_of_hasLogBound
  have h_last := hMainPair.lastBlockRank_bounds (by have := D.ten_thousand_le_m; omega)
    (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  have h_four : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  testFormMultiplier P D.towerExp D.M D.lossFactorCount (fun τ ↦ mainPair.negWeight τ - mainPair.z)
    y (q₂.integralAlgebraicPart hq₂.hasLiftRank .one)
    (integralAlgebraicPartGeometricMean
      (fun χ ↦ (emptyRowPairAtLastBlock_spec D.finite_isChosen h_bound h_last.1 h_last.2 χ).2)
      (fun χ ↦ (emptyRowPair_spec D.finite_isChosen h_bound (Fin 4)
        (by simp) h_four (by simp) χ).2))

/-- If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero,
has the stated bound at infinity, and bounds a test-form pairing at each prime and twist
of coprime modulus. The coefficient is the product of the vacuum scale at `y`, the untwisted
value of the second block, and the geometric mean of the values of the third and fourth
blocks over the tame characters. The test form uses the weighted derivative in the first block
and the empty-row pair lifts in the other three blocks. Local sharpness and the character sum
give the bound on its pairing. -/
theorem mainPairTestCoefficient_spec {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : Parameters.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y) ≠ 0) :
    let c₀ := mainPairTestCoefficient hMainPair hq₂ y
    c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (ϑ : (ClassField.Twist D.E (D.M * D.N))), p.Coprime ϑ.normQ →
        ∃ Ξ : (lValueData hMainPair.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hMainPair.hasLiftRank ϑ).descentPair.IsTestForm p Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * (p : ℝ) ^ (-(ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight)) ≤
            ‖ιₚ (inner ℂ Ξ (CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ))‖ := by
  -- Split the `2 z` indices of `mainPair` into blocks of sizes 12 (the derivative), 4 (the twist), 4 and
  -- `2 z - 20` (the two factors of a character `ψ` of the classes of `U(1)`). A test form built on
  -- these blocks pairs with `normalizedPairLift` to a sum of derivatives on the first block, weighted by
  -- `ψ`, times values of pairs with empty row on the other three. `c₀` is the product of the
  -- factor `t` of `sharpnessVacuumScale`, the untwisted value `L_twist`
  -- of the second block and the geometric mean `L` of the values of the last two blocks.
  let : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound)
  have h_bound : (D.t : ℝ) ≤ 4 * D.b := D.le_of_hasLogBound
  have h_last := hMainPair.lastBlockRank_bounds (by have := D.ten_thousand_le_m; omega)
    (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  have h_four : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  let q₁ := emptyRowPairAtLastBlock D.finite_isChosen h_bound mainPair.z h_last.1 h_last.2
  let q₃ := emptyRowPair D.finite_isChosen h_bound (Fin 4) (by simp) h_four
  have h₁ := emptyRowPairAtLastBlock_spec D.finite_isChosen h_bound h_last.1 h_last.2
  have h₃ := emptyRowPair_spec D.finite_isChosen h_bound (Fin 4) (by simp) h_four (by simp)
  have hχ₁ χ : rankTwist (q₁ χ).character (Fin (2 * mainPair.z - 20)) = χ.val.1 ∧ (q₁ χ).tamePart = χ.val.2 :=
    (h₁ χ).1
  have hq₁ (χ) : (q₁ χ).HasEmptyRow (Fin (2 * mainPair.z - 20)) := (h₁ χ).2
  have hχ₃ χ : rankTwist (q₃ χ).character (Fin 4) = χ.val.1 ∧ (q₃ χ).tamePart = χ.val.2 := (h₃ χ).1
  have hq₃ (χ) : (q₃ χ).HasEmptyRow (Fin 4) := (h₃ χ).2
  let degree := fun τ ↦ mainPair.negWeight τ - mainPair.z
  let t := sharpnessVacuumScale P D.towerExp D.M D.lossFactorCount degree y
  have h_degree (τ : D.Φ) : (degree τ : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by
    have h_lower : D.weight τ + D.t ≤ D.liftWeight j τ := by
      rw [D.liftWeight_eq j τ]
      have := D.k_add_t_add_one_le_halfGap
      omega
    exact ClassField.CriticalPair.IsMainPair.rowLength_mem_Icc hMainPair τ h_lower
      (D.liftWeight_le_weight_add (by linarith [hMainPair.j_mem.2]) τ)
  obtain ⟨ht_ne : t ≠ 0, ht, h_depth⟩ := D.sharpnessVacuumScale_spec degree
    (fun τ ↦ Set.mem_Icc.1 (h_degree τ)) y hy
  let L := integralAlgebraicPartGeometricMean hq₁ hq₃
  let L_twist : ℂ := q₂.integralAlgebraicPart hq₂.2 .one
  obtain ⟨hc_ne, hc_bound, hL_pow⟩ := testCoefficientGeometricMean_spec
    (fun ψ ↦ New.Data.CriticalPair.integralAlgebraicPart (D := D) (p := q₁ ψ) (hq₁ ψ).2 .one)
    (fun ψ ↦ New.Data.CriticalPair.integralAlgebraicPart (D := D) (p := q₃ ψ) (hq₃ ψ).2 .one)
    t L_twist ht_ne (by simp [L_twist]) (fun _ ↦ by simp) (fun _ ↦ by simp) ht
    (norm_map_integralAlgebraicPart_le hq₂)
    (fun σ ψ ↦ norm_map_integralAlgebraicPart_le (hq₁ ψ) σ)
    (fun σ ψ ↦ norm_map_integralAlgebraicPart_le (hq₃ ψ) σ)
  have hc₀ : mainPairTestCoefficient hMainPair hq₂ y = t * L_twist * L := rfl
  dsimp only
  rw [hc₀]
  refine ⟨hc_ne, fun σ ↦ (hc_bound σ).trans_eq (congrArg exp (by ring)), ?_⟩
  intro p _ _ ϑ hp
  -- On the first block `h_depth` supplies a residue indicator and a Taylor monomial.
  let χ₀ : AutChar D.E :=
    (lValueData hMainPair.hasLiftRank ϑ).descentPair.charV / (lValueData hq₂.2 ϑ).descentPair.charV
  have h_modulus : ((D.levelPlaces ϑ).levelModulus 1 false).ideal = Ideal.span {D.piM} := by
    simpa only [pow_one] using!
      levelModulus_ideal_eq_span_pow_of_chosenFamily (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
        ϑ.Q (D.levelPlaces ϑ).apart 1 D.piM_ne_zero D.range_chosenPlace D.intValuation_piM
  obtain ⟨α, x₀, hα, h_coeff⟩ :=
    h_depth ((D.levelPlaces ϑ).levelModulus 1 false) h_modulus p
  let X := lValueData hMainPair.hasLiftRank ϑ
  let V : ℂ := P.vacuumScale D.towerExp
  let J : ℂ := (starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ (∑ τ, degree τ)
  have h_lift : CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ =
      (V ^ 12 * V ^ (2 * mainPair.z - 20 + 8) * J) • X.pairLift := by
    have h_card : card (RankOneIndex mainPair.z) = 12 + (2 * mainPair.z - 20 + 8) := by
      simp only [card_sum, Fintype.card_fin]
      ring
    rw [CriticalPair.normalizedPairLift, h_card, pow_add]
    rfl
  rw [h_lift]
  refine exists_testForm_norm_ge_of_taylorCoeff ιₚ X D.finite_isChosen.toFinset
    (fun i ↦ D.finite_isChosen.mem_toFinset.2 i.2.2.1) h_free
    (fun ψ ↦ New.Data.CriticalPair.integralAlgebraicPart (D := D) (p := q₁ ψ) (hq₁ ψ).2 .one)
    (fun ψ ↦ New.Data.CriticalPair.integralAlgebraicPart (D := D) (p := q₃ ψ) (hq₃ ψ).2 .one) L hL_pow
    ((D.levelPlaces ϑ).levelModulus 1 false) χ₀ degree α x₀ hα
    (V ^ 12) (V ^ (2 * mainPair.z - 20 + 8)) (starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp)
    t L_twist (q₂.integralAlgebraicPart hq₂.2 ϑ)
    (q₂.ratio ϑ) ht_ne (ratio_eq_integralAlgebraicPart_div hq₂.2 ϑ)
    (ClassField.CriticalPair.ratio_ne_zero q₂ ϑ.toTameChar D.finite_isChosen 1)
    h_coeff ?_
  intro ψ₁ ψ₃
  let ψ := ψ₃ * ψ₁
  let Ξ := monomialKernelTestForm (hq₁ ψ₁) hq₂ (hq₃ ψ₃) hMainPair ϑ x₀ α
  obtain ⟨h_pair, h_test⟩ := monomialKernelTestForm_spec (hq₁ ψ₁) hq₂ (hq₃ ψ₃)
    (χ := χ₀ / ψ.1.1) hMainPair ϑ hp x₀ hα
    (by simp [χ₀, DescentPair.charV, ψ, hχ₁, hχ₃, div_div, mul_assoc])
  refine ⟨Ξ, h_test, fun g ↦ ?_⟩
  rw [h_pair, modKernel_div_apply, mul_assoc (_ / _),
    mul_comm (integralAlgebraicPart (hq₁ ψ₁).2 _)]
  rfl


end New.Data

end
