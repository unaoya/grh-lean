module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.Weil.DualPair.KernelLaws

/-!
# Branching pairings of algebraic forms and their lifts

The equivalence `σ : n false ⊕ Unit ≃ n true` compares two spaces differing by a line.
For each `S ∈ support` the branching form pairs `terminal S false` at `g` with
`terminal S true` at `point g`. Its class integral contributes with weight `Ψ S`.

For `point h = U.block σ (h, u)` at finite points `h`, the analytic period sum has factor
`C g * scale false * scale true / stdLevelIndex K`. A separate comparison identifies the
analytic lift and the algebraic vacuum lift on standard spaces.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace ThetaLift

/-- For each `S ∈ support`, pair `terminal S false` at `g` with
`terminal S true` at `point g` using `branchingPairingBilin σ`.
Take the class integral at level `K` and sum the results with weights `Ψ S`. -/
def branchingClassPeriod {E α : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n false → ℤ}
    (support : Finset α) (Ψ : α → ℂ) (K : Subgroup (Gf E (n false)))
    (σ : n false ⊕ Unit ≃ n true) (hl : IsHCParam (κ false) (e false) (-l))
    (point : Gf E (n false) → Gf E (n true))
    (terminal : α → (z : Bool) → AlgForm (n z) (κ z) (e z)) : ℂ :=
  ∑ S ∈ support, Ψ S * classIntegral stdRatPoints K fun g ↦
    branchingPairingBilin σ (κ true) (e true) hl ((terminal S false).val g)
      ((terminal S true).val (point g))

end ThetaLift

namespace AutomorphicForm.IsBranchingPairing

open Matrix Finset MeasureTheory

/-- The sum of the analytic periods with weights `Ψ S` is the branching
class period with `point h = U.block σ (h, u)`, multiplied by
`C g * scale false * scale true / stdLevelIndex K`. -/
lemma sum_integral_eq_mul_branchingClassPeriod
    {E X : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {s : ∀ z, n z → ℤˣ} {r : Unit → ℤˣ} {σ : n false ⊕ Unit ≃ n true}
    {hσ : (s false ⊕ᵥ r) ∘ σ.symm = s true}
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n false → ℤ}
    {l' : NumberField.InfinitePlace E → n true → ℤ}
    (hl : IsHCParam (κ false) (e false) (-l))
    {C : GInf E (s true) → ℂ}
    (hB : IsBranchingPairing hσ (e true) (e false) l l'
      (branchingPairingMatrix σ (κ true) (e true) hl) C)
    (V : Space E (n false) (s false)) [V.IsStd]
    (K : Subgroup (Gf E (n false))) [IsLevel K]
    (g : GInf E (s true)) (u : Gf E Unit)
    (support : Finset X) (Ψ : X → ℂ)
    (terminal : X → (z : Bool) → AlgForm (n z) (κ z) (e z))
    (f : (z : Bool) → X → G E (s z) → ℂ) (scale : Bool → ℂ)
    (h_left : ∀ S ∈ support, f false S = ofAlgForm (-l) (s false) (scale false • terminal S false))
    (h_right : ∀ S ∈ support, f true S = ofAlgForm l' (s true) (scale true • terminal S true)) :
    (∑ S ∈ support, Ψ S * ∫ x : G E (s false), f false S x *
      f true S (G.reindex σ hσ (G.sum (x, 1, u)) * (g, 1)) ∂V.quotMeasure) =
      (C g * scale false * scale true / stdLevelIndex K) *
        ThetaLift.branchingClassPeriod (n := n) (κ := κ) (e := e) support Ψ K σ hl (fun h ↦ U.block σ (h, u)) terminal := by
  unfold ThetaLift.branchingClassPeriod
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [h_left S hS, h_right S hS, hB.integral_eq g V _ _ u K]
  simp [branchingPairingBilin, Matrix.mulVec_smul]
  ring

end AutomorphicForm.IsBranchingPairing

namespace ThetaLift

open NumberField Space Matrix Fintype

/-- On standard spaces `V` and `W`, the analytic lift with joint-harmonic residue
datum `Ψ` agrees with the algebraic lift at its vacuum datum. The comparison
factor is `harmonicThetaLiftCoeff κ ea eb l l' c / stdLevelIndex K`. -/
private lemma lift_modDatum_ofAlgForm_eq_smul_of_isStd
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    (hV : V.IsStd) (hW : W.IsStd)
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ} {ea eb ec : InfinitePlace E → ℤ}
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l') (hw : IsLiftWeight n n' κ eb ec)
    {c : ℂ} (hc : c ≠ 0) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (K : Subgroup (Gf E n)) [IsLevel K] (𝔪 : Modulus E)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (φ : AlgForm n κ ec) :
    Space.lift (pairThetaKer V W a b)
        (modDatum V W 𝔪 Ψ
          (Fock.polyVector (realSigns E (homSigns s t)) (jointHarmonic ea eb l l' s t)))
        (ofAlgForm l s φ) =
      (harmonicThetaLiftCoeff κ ea eb l l' c / stdLevelIndex K) •
        ofAlgForm l' t ((thetaKernel hw c ha hb K).lift
          (vacuumDatum (stdSpace E n) (stdSpace E n') 𝔪 Ψ) φ) := by
  refine hV.std_induction ?_
  refine hW.std_induction ?_
  exact lift_ofAlgForm_eq_smul hl hl' hw hc ha hb K
    (vacuumDatum (stdSpace E n) (stdSpace E n') 𝔪 Ψ) φ

end ThetaLift

end
