module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import AutomorphicTheory.ThetaLift.Chains.TranslationVanishing
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Weil.Periods.Unfolding
public import AutomorphicTheory.ThetaLift.Weil.Periods.TransposedLift
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselOrbitBounds
public import AutomorphicTheory.ThetaLift.EdgePairs.ZeroTermLatticeMaps
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLatticeBounds
public import AutomorphicTheory.ThetaLift.EdgePairs.CompositeThetaIntegral
public import AutomorphicTheory.ThetaLift.EdgePairs.BesselConstantTerms
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluationCoordinates

public import AutomorphicTheory.ThetaLift.Weil.Periods.IntegratedBesselCoefficients

/-!
# Local support bounds for the unfolding of the chain of lifts

At a nonzero unfolded value the finite adelic point satisfies the bounds from the
graded lattices. This uses the behaviour at the level prime and the coefficient
formula after each pair of unfolding steps.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace AutomorphicForm.IsSplitLevel

/-- At a level place, neither it nor its conjugate is among the smaller chosen places
or the support of the twist. -/
lemma notMem_conjClosure_chosen_twist {E I : Type} [Field E] [CMType E]
    {S : Finset (FinPlace E)} {N m : ℕ} [Fact N.Prime] (hS : IsSplitLevel S N)
    {w : FinPlace E} (hw : w ∈ S) (chosen : I → FinPlace E) (ϑ : ClassField.TameChar E m)
    (h_bound : ∀ u ∈ Set.range chosen, u.q < N) (h_div : N ∣ m) :
    w ∉ (Set.range (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace E))).conjClosure := by
  have h_w := hS.natCast_level_mem w hw
  have h_star := (hS.natCast_mem_iff (star w)).2 (.inr (by simpa only [star_star] using hw))
  obtain ⟨h_chosen, h_chosen_star⟩ :=
    FinPlace.not_mem_and_star_not_mem_of_q_eq (hS.q_eq w hw) h_bound
  have h_both : (w ∉ Set.range chosen ∧ w ∉ ϑ.Q) ∧ star w ∉ Set.range chosen ∧ star w ∉ ϑ.Q :=
    ⟨⟨h_chosen, ϑ.notMem_Q_of_natCast_mem h_div h_w⟩, h_chosen_star,
      ϑ.notMem_Q_of_natCast_mem h_div h_star⟩
  simpa using h_both

end AutomorphicForm.IsSplitLevel

namespace ThetaLift.Seesaw

open UnitaryGroups.Space NumberField

open scoped NumberField in
open TensorProduct in
/-- A paired chain invariant under diagonal scalar translation kills a form with
zero cyclic scalar sum if the target translation fixes one of the pairs. -/
theorem doubleLiftChain_eq_zero_of_centralRep_sum_eq_zero
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))} [∀ i, IsLevel (K i)]
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))
    (z : unitary (𝔸f E))
    (hz : ∀ i, (k i).ω (scalarFin (n i) z, scalarFin (n (i + 1)) z) = 1)
    {τ : ∀ i, S (2 * i) ⊗[ℂ] S (2 * i + 1)} {i p : ℕ} (hi : i < p)
    (h_fix : TensorProduct.map LinearMap.id
      ((k (2 * i + 1)).ω (1, scalarFin (n (2 * i + 1 + 1)) z)) (τ i) = τ i)
    {J : Subgroup (Gf E (n 0))} {χ : J →* ℂ} {r : ℕ}
    (φ : levelSpace (algFormRep κ (e 0)) J χ) (hr : (r : ℂ) ≠ 0)
    (h_period : (algFormCentralRep (κ := κ) (e := e 0) (J := J) (χ := χ) z) ^ r = 1)
    (h_sum : (∑ l ∈ Finset.range r, (algFormCentralRep z) ^ l) φ = 0) :
    doubleLiftChain k τ p φ.val = 0 := by
  let ψ := orbitPrimitive (algFormCentralRep z) r φ
  rw [coe_orbitPrimitive_algFormCentralRep z r φ hr h_period h_sum]
  exact ThetaLift.doubleLiftChain_sub_translate_eq_zero k hz hi h_fix ψ.val

open Function in
/-- After replacing the next outer point, the next Bessel function is the
unfolded function from the original earlier points evaluated at the translated argument. -/
private theorem unfoldBesselChainFromForm_update_succ
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {m : ℕ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (m - j))
    (α : ℕ → AutChar E) (datum : ∀ j, 𝒮 ((V j).hom (V (j + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e)
    (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j))
    (j : ℕ) (hj : j + 1 ≤ m) (x : G E (ε (j + 1)))
    (r : (Y (j + 1) hj).besselGroup) :
    unfoldBesselChainFromForm Y α datum t φ
        (fun i ↦ (update ξ (j + 1) x.1 i, update y (j + 1) x.2 i)) (j + 1) hj r =
      unfoldBesselStageFromForm Y α datum t φ (fun i ↦ (ξ i, y i)) j (Nat.le_of_succ_le hj)
        (Y (j + 1) hj) (r.val * x) := by
  rw [unfoldBesselChainFromForm_succ, unfoldBesselStageFromForm_update Y α datum t φ ξ y
    x.1 x.2 j (Nat.le_of_succ_le hj) j.lt_succ_self (Y (j + 1) hj)]
  simp

open Function MeasureTheory in
/-- Updating the next outer point sends the integral against a normalized
transposed lift to the next Bessel period, with the original unfolding
evaluated at the translated argument on the left. -/
theorem integral_unfoldBesselStageFromForm_mul_transposedFormLift
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {m : ℕ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e₀ : NumberField.InfinitePlace E → ℤ}
    (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (m - j))
    (α : ℕ → AutChar E) (datum : ∀ j, 𝒮 ((V j).hom (V (j + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e₀)
    (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j))
    (j : ℕ) (hj : j + 1 ≤ m) (x : G E (ε (j + 1)))
    (J : Subgroup (Gf E (I (j + 1)))) {X' : Type} [Fintype X'] [DecidableEq X']
    (Y' : Grading (V (j + 1 + 1)) N X' (m - (j + 1) - 1))
    {e₁ : GInf E (ε (j + 1)) → ℂ} {e₂ : GInf E (ε (j + 1 + 1)) → ℂ}
    (z : (V (j + 1 + 1)).Form e₂)
    (hW : (Y (j + 1) hj).IsEquivariant (unfoldBesselChainFromForm Y α datum t φ
      (fun i ↦ (update ξ (j + 1) x.1 i, update y (j + 1) x.2 i)) (j + 1) hj))
    (hArrow : IsArrow (pairThetaKer (V (j + 1)) (V (j + 1 + 1))
      (rankTwist (α (j + 1)) (I (j + 1))) (rankTwist (α (j + 1)) (I (j + 1 + 1)))).swap
      e₂ e₁ (datum (j + 1))) :
    let z' := ((stdLevelIndex J : ℂ) • formLift (pairThetaKer (V (j + 1)) (V (j + 1 + 1))
        (rankTwist (α (j + 1)) (I (j + 1))) (rankTwist (α (j + 1)) (I (j + 1 + 1)))).swap
        e₂ e₁ (datum (j + 1))) z
    ∫ r : (Y (j + 1) hj).besselGroup,
      unfoldBesselStageFromForm Y α datum t φ (fun i ↦ (ξ i, y i)) j (Nat.le_of_succ_le hj)
        (Y (j + 1) hj) (r.val * x) * z' (r.val * x) ∂(Y (j + 1) hj).besselMeasure =
      stdLevelIndex J * ∫ h : G E (ε (j + 1 + 1)),
        unfoldBesselStageFromForm Y α datum t φ
          (fun i ↦ (update ξ (j + 1) x.1 i, update y (j + 1) x.2 i)) (j + 1) hj Y' h *
          z h ∂Y'.ratBessel.quotMeasure := by
  let g' (i : ℕ) := (update ξ (j + 1) x.1 i, update y (j + 1) x.2 i)
  refine Eq.trans ?_ (Grading.integral_mul_transposedFormLift (Y := Y (j + 1) hj) Y'
    (rankTwist (α (j + 1))) (datum (j + 1)) J (g' (j + 1)) hW z hArrow)
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  simp only [g', unfoldBesselChainFromForm_update_succ, update_self, Prod.eta]

/-- At the next stage with an odd string, vanishing on the definite block gives
vanishing on the translated Bessel orbit. Earlier stages only use the points through
stage `j`. -/
lemma unfoldBesselStageFromForm_eq_zero_of_inclX
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {m : ℕ}
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (m - j))
    (α : ℕ → AutChar E) (datum : ∀ j, 𝒮 ((V j).hom (V (j + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e)
    (g g' : ∀ j, G E (ε j)) (j : ℕ) (hj : j + 1 ≤ m)
    (h_agree : ∀ i ≤ j, g i = g' i) (hOdd : Odd m) (h_odd' : Odd (m - (j + 1)))
    (hConst : ∀ i (hi : i + 1 ≤ m),
      (Y (i + 1) hi).genericConst = (Y i (Nat.le_of_succ_le hi)).genericConst)
    (h_zero : ∀ a : G E (1 : X (j + 1) → ℤˣ),
      unfoldBesselStageFromForm Y α datum t φ g' j (Nat.le_of_succ_le hj) (Y (j + 1) hj)
        ((Y (j + 1) hj).inclX a * g' (j + 1)) = 0)
    (r : (Y (j + 1) hj).besselGroup) :
    unfoldBesselStageFromForm Y α datum t φ g j (Nat.le_of_succ_le hj) (Y (j + 1) hj)
      (r.val * g' (j + 1)) = 0 := by
  rw [unfoldBesselStageFromForm_eq_of_eqOn Y α datum t φ j (Nat.le_of_succ_le hj)
    (Y (j + 1) hj) h_agree, ← unfoldBesselChainFromForm_succ Y α datum t φ g' j hj r]
  have h_equiv := isEquivariant_unfoldBesselChainFromForm Y α datum t φ g' hOdd hConst (j + 1) hj
  have h_all := h_equiv.eq_zero_of_inclX h_odd' fun a ↦ by
    rw [unfoldBesselChainFromForm_succ]
    exact h_zero a
  exact congrFun h_all r

end ThetaLift.Seesaw

namespace UnitaryGroups.Grading

open scoped Pointwise
open AutomorphicForm.Seesaw

/-- The shift of the projected lattice supplies the lower bound at the next stage.
If the lattice cannot split at a level place when the next string is odd, this also
forces the upper bound. -/
lemma hasLatticeBounds_of_shift_and_not_splits
    {E X X' I I' : Type} [Field E] [CMType E]
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {ε : I → ℤˣ} {ε' : I' → ℤˣ} {V : Space E I ε} {V' : Space E I' ε'}
    {N : E} {s k : ℕ} {Y : Grading V N X s} {Y' : Grading V' N (X' ⊕ Unit) (s - 1)}
    {a π q : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {S : Finset (FinPlace E)}
    {x : Gf E I} {x' : Gf E I'}
    (hL : Y'.SpansLattice a π u) (hπ : IsSplitSquarefree S N π)
    (hq : ∀ w : FinPlace E, w ∈ S ∨ star w ∈ S → Valued.v (q.val w) = 1)
    {shift : (𝔸f E)ˣ}
    (h_shift_one : (Y.latticePlus 1).map ((Y.stringMapFin Y').restrictScalars (Ô E)) =
      shift.val • Y'.latticeMinus 1)
    (h_upper : q.val ^ k • Y.latticeMinus x ≤ Y.latticeMinus 1)
    (h_shift : (star q / shift).val •
      (Y.latticePlus x).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤ Y'.latticeMinus x')
    (h_not_splits : Odd (s - 1) → ∀ w ∈ S, ¬Y'.LatticeSplitsAt w x') :
    Y'.HasLatticeBounds q.val (k + 1) x' := by
  have h_lower := smul_latticeMinus_le_of_map_latticePlus h_shift_one h_upper h_shift
  obtain h_bounds | ⟨hs, w, hw, h_split⟩ := hL.hasLatticeBounds_or_latticeSplitsAt hπ hq h_lower
  · exact h_bounds
  · exact (h_not_splits hs w hw h_split).elim

end UnitaryGroups.Grading

end
