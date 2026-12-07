module

public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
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

/-! # Integral class sums weighted by flat lifts -/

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

namespace ThetaLift

/-- The point form with vector `v`, supported on one class next to the point `h`, is integral at
`j : ℂ → ℂ_p`, for a prime `p`, if `v` has gauge at most one at `h`. The gauge `weylGauge` is the
largest `p`-adic norm of a coordinate of `h⁻¹ v`, in the representation of weight `O.columnCount`
twisted by the determinant powers `O.detExp`, with coordinates indexed by
`WeylIndex n O.columnCount`. -/
private theorem pointForm_mem_integralForm {p : ℕ} [Fact p.Prime] {E r n : Type} [Field E] [CMType E]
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
  refine (weylGauge_deltaForm_le (χ := O.levelChar) (κ := O.columnCount) (e := O.detExp)
    (x := h * (k : Gf E n)) (v := v) (g := g) LevelPlaces.isOfFinOrder_level_char).trans ?_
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

/-- The squared norm of the pair lift is the class sum of its pairing with the theta kernel.
The pairing is constant on the rank-one group by central invariance. -/
private theorem pairLift_norm_sq_eq_const_classSum
    {m : ℕ} {E : Type} [Field E] [CMType E] [WeilData E] (Y : LValueData E (Fin m)) (g : Gf E Unit) :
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
  rw [h_pair h j, apply_eq_evalForm]
  ring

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

end ThetaLift

end
