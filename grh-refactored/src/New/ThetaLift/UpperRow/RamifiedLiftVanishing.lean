module

public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import New.AutomorphicForm.SourceForms.ScalingPrimitives
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.ThetaLift.UpperRow.ColumnLiftData

/-!
# Vanishing of lifts on ramified source forms

When the data are fixed by the indicated local scaling, the chain of lifts
annihilates the ramified source forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace ThetaLift

open scoped NumberField
open NumberField TensorProduct

section Unramified

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- A rank twist is unramified above a divisor of the twist modulus if the level character
is trivial at the place and its conjugate. -/
lemma charUnramifiedAt_rankTwist_of_natCast_mem {N levelModulus j : ℕ}
    (ϑ : TameChar E levelModulus) {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ν : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
    (hν : ν.HasWeight e (liftTamePart ω ϑ j)) (n : Type*) [Fintype n]
    {w : FinPlace E} (hN : N ∣ levelModulus) (hw : (N : 𝓞 E) ∈ w.asIdeal)
    (hω : ω w = 1) (hω_star : ω (star w) = 1) :
    CharUnramifiedAt (rankTwist ν n).baseChange.finPart w := by
  have hw_star : (N : 𝓞 E) ∈ (star w).asIdeal := by simpa [mem_star_place] using hw
  exact hν.hasWeight_rankTwist.charUnramifiedAt
    (liftTamePart_eq_one ω ϑ j hω (ϑ.notMem_Q_of_natCast_mem hN hw))
    (liftTamePart_eq_one ω ϑ j hω_star (ϑ.notMem_Q_of_natCast_mem hN hw_star))

/-- At a split place, the pair of equal scalar matrices acts trivially on the finite Weil
representation if both scalars lie in the local maximal compacts and both characters are
unramified there. -/
lemma Seesaw.pairWeilFinite_diagonal_scalarFin_eq_one
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {a b : AutChar E} {w : FinPlace E} (hw : w.IsSplit)
    (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hb : CharUnramifiedAt b.baseChange.finPart w)
    {z : unitary (𝔸f E)} (hz : scalarFin n z ∈ maxCompactAt n w)
    (hz' : scalarFin n' z ∈ maxCompactAt n' w) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (scalarFin n z, scalarFin n' z) = 1 := by
  simp [Seesaw.pairWeilFinite_scalarFin, Prod.mk_one_one, ha.det_maxCompactAt_eq_one hw hz',
    hb.det_maxCompactAt_eq_one hw hz]

end Unramified

section Chains

open MatrixAlgebra.TensorChain

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n S : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
  {K : (i : ℕ) → Subgroup (Gf E (n i))} [∀ i, IsLevel (K i)]
  (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))
  {z : ∀ i, Gf E (n i)}

/-- If simultaneous translation acts trivially on each kernel and the target translation
on factor `j` fixes the tensor, the composite lift kills the difference between a form
and its source translate. -/
theorem _root_.MatrixAlgebra.TensorChain.lift_sub_translate_eq_zero
    (hz : ∀ i, (k i).ω (z i, z (i + 1)) = 1) {m j : ℕ} (hj : j < m)
    (t : TensorChain S m)
    (h_fix : TensorChain.map (fun i ↦ if i = j then (k i).ω (1, z (i + 1)) else 1) m t = t)
    (ψ : AlgForm (n 0) κ (e 0)) :
    lift (fun i ↦ (k i).lift) (ψ - algFormRep κ (e 0) (z 0) ψ) m t = 0 := by
  rw [TensorChain.lift_sub, TensorChain.lift_algFormRep_of_map_eq k hz hj h_fix, sub_self]

/-- A chain of paired lifts kills the difference between a form and its source translate
if simultaneous translation acts trivially on every kernel and the target translation
in the second factor of pair `i` fixes that pair. -/
theorem doubleLiftChain_sub_translate_eq_zero
    (hz : ∀ i, (k i).ω (z i, z (i + 1)) = 1)
    {τ : ∀ i, S (2 * i) ⊗[ℂ] S (2 * i + 1)} {i p : ℕ} (hi : i < p)
    (h_fix : TensorProduct.map LinearMap.id ((k (2 * i + 1)).ω (1, z (2 * i + 1 + 1)))
      (τ i) = τ i)
    (ψ : AlgForm (n 0) κ (e 0)) :
    doubleLiftChain k τ p (ψ - algFormRep κ (e 0) (z 0) ψ) = 0 := by
  have h_regrouped : TensorChain.map (fun l ↦ if l = 2 * i + 1 then
        (k l).ω (1, z (l + 1)) else 1) (2 * p) (ofPairs τ p) = ofPairs τ p := by
    rw [map_ofPairs]
    congr! with l
    obtain rfl | h_ne := eq_or_ne l i
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      exact h_fix
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), TensorProduct.map_one,
        Module.End.one_apply]
  rw [doubleLiftChain, ← lift_ofPairs]
  exact lift_sub_translate_eq_zero k hz (by omega) _ h_regrouped ψ

end Chains

end ThetaLift
