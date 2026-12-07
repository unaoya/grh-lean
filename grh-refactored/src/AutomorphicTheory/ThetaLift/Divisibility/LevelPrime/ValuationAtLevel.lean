module

import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeLiftValuation
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import AutomorphicTheory.ThetaLift.UpperRow.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport

/-!
# Divisibility of the composite lift at the level prime
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Selmer

open Exchange

namespace AutomorphicForm

open NumberField Matrix GeneralLinearGroup IsSplitLevel

open scoped Classical in
/-- For an integral generator whose product with its conjugate is the split prime
`N`, the norm under a weight embedding is the norm of `N` at a place dividing
the generator and one elsewhere. -/
lemma norm_weightEmbedding_of_mul_star_eq_prime
    {P : Parameters} {s N p : ℕ} [Fact N.Prime] [Fact p.Prime] [PadicPlace p]
    {π : 𝓞 (P.E s)} (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (hπ : π * star π = N)
    (τ : P.Φ s) :
    ‖weightEmbedding ιₚ τ (π : P.E s)‖ =
      if π ∈ (star (inducedPlace τ)).asIdeal then ‖(N : ℂ_[p])‖ else 1 := by
  classical
  have h_ne : π ≠ 0 := left_ne_zero_of_mul (hπ.trans_ne (NeZero.natCast_ne _ _))
  have h_v :
      NormedField.valuation.comap (weightEmbedding ιₚ τ) π =
        NormedField.valuation.comap (weightEmbedding ιₚ τ)
          (if star (inducedPlace τ) ∈ placesDividingLevelGenerator π h_ne then (N : P.E s) else 1) := by
    rw [(isEquiv_placeOfEmb (weightEmbedding ιₚ τ)).eq_iff]
    split
    · rename_i hw
      have hN := (isSplitLevel_placesDividingLevelGenerator h_mod hπ).v_natCast _ hw
      simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
        v_algebraMap_eq_intValuation,
        Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod hπ]
      exact hN.symm
    · simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
        v_algebraMap_eq_intValuation]
  simpa [apply_ite] using congrArg NNReal.toReal h_v

/-- A branching map controls the gauge of a normalized restriction at a diagonal
base point whose last entries have the norms of the generator. -/
theorem GaugeLe.of_branchingMap_at_diagonal
    {E n r : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {κ κ' γ : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {bound branchingBound : ℝ} {d : Gf E (r ⊕ Unit)}
    {φ : AlgForm (r ⊕ Unit) κ e} {ψ : AlgForm n κ' e'}
    (number : n ≃ r) {br : Matrix (WeylIndex n κ') (WeylIndex (r ⊕ Unit) κ) ℤ}
    (h_branch : SchurModule.IsBranchingMap (fun _ ↦ number.sumCongr (.refl Unit))
      κ κ' γ e e' br branchingBound) (π : E) {u : InfinitePlace E → ℂ_[p]ˣ}
    (h_diag : ∀ τ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : r ⊕ Unit ↦ if i.isLeft then 1 else u τ)
    (h_norm : ∀ τ, ‖weightEmbedding ιₚ τ π‖ = ‖(u τ : ℂ_[p])‖) :
    let exponent := SchurModule.branchingScalarExponent (rankAt fun _ : InfinitePlace E ↦ r ⊕ Unit) γ e
    let incl := (U.block (R := 𝔸f E) (number.sumCongr (.refl Unit))).comp
      (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f E))))
    let a : ℂ := ∏ τ, NumberFields.Φ τ (star π) ^ (-exponent τ)
    (∀ g, ψ.val g = a • (br.map (↑) *ᵥ φ.val (incl g))) →
    GaugeLe d bound φ → GaugeLe 1 bound ψ := by
  intro exponent incl a h_eval hφ
  exact GaugeLe.of_diagonal_block_restriction number br π exponent h_diag h_norm
    (h_branch.mul_weylRep ℂ_[p]) h_eval hφ

end AutomorphicForm

namespace ThetaLift

open Finset Real

open IsSplitLevel in
/-- Local lift laws transport a pure tensor of glued pairs to the direct chain
on the corresponding power of the Up operator applied to a scalar difference vector. -/
lemma pairedTensorLift_pure_eq_smul_directChain
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I S : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (I j ⊕ Unit))} [∀ j, IsLevel (K j)]
    (ker : ∀ j, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j) (S j))
    {places : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [IsSplitLevel places N]
    (ρ : ∀ j, Representation ℂ (GL (I j ⊕ Unit) (LocProd places)) (AlgForm (I j ⊕ Unit) κ (e j)))
    (L : ∀ j, (Matrix (I (j + 1) ⊕ Unit) (I j ⊕ Unit) (LocProd places) → ℂ) →ₗ[ℂ]
      AlgForm (I j ⊕ Unit) κ (e j) →ₗ[ℂ] AlgForm (I (j + 1) ⊕ Unit) κ (e (j + 1)))
    (v : ∀ i, TensorProduct ℂ (S (2 * i)) (S (2 * i + 1))) (direct : ∀ j, S j)
    (factor commutation : ℕ → ℂ) (pairs : ℕ) {φ : AlgForm (I 0 ⊕ Unit) κ (e 0)} :
    let action (j : ℕ) := Rep.of (ρ j)
    (∀ j, LiftLaw (action j) (action (j + 1)) (L j) (commutation j)) →
    (∀ i, TensorChain.liftInPairs (fun j ↦ (ker j).lift) i (v i) = gluedLift action L factor i) →
    (∀ j, (ker j).lift (direct j) = L j directDatum) →
    φ ∈ scalarDifferenceVectors (action 0) →
    pairedTensorLift ker pairs φ (TensorChain.pure v pairs) =
      gluedDoubleLiftChainFactor places N (fun j ↦ I j ⊕ Unit) factor commutation pairs •
        chain ker direct (2 * pairs) ((upOperator (action 0) ^ pairs) φ) := by
  intro action h_law h_glue h_direct hφ
  have h_pure :
      pairedTensorLift ker pairs φ (TensorChain.pure v pairs) = doubleLiftChain ker v pairs φ :=
    TensorChain.lift_pure ..
  rw [h_pure, doubleLiftChain, funext h_glue, chain, funext h_direct]
  exact compUpTo_gluedLift_eq_smul action h_law hφ pairs

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ}
  {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
  (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- Transfer a paired tensor sum to a chain with commuting changes of datum, then bound
its terminal gauge using the scalar and the bounds for individual lifts. -/
lemma gaugeLe_pairedTensorLift_sum_of_commuting {X : Type*} {m pairs : ℕ}
    (h_length : m = 2 * pairs) (Ψ : X →₀ ℂ)
    (z : X → TensorChain (fun i ↦ TensorProduct ℂ (S (2 * i)) (S (2 * i + 1))) pairs)
    (datum : X → ∀ j, S j) (op : ∀ j, Module.End ℂ (S j))
    (d : ∀ j, Gf E (n j)) {φ ψ : AlgForm (n 0) κ (e 0)}
    {c : ℂ} {cLoss : ℝ} {r : ℕ → ℝ}
    (h_term : ∀ x ∈ Ψ.support,
      pairedTensorLift k pairs φ (z x) = c • chain k (fun j ↦ op j (datum x j)) (2 * pairs) ψ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    (h_inv : IsJointlyInvariant k m Ψ.support (fun x ↦ Ψ x • LinearMap.id) datum)
    (h_comm : ∀ j, ∀ x ∈ Ψ.support, ∀ (a : K j) (b : K (j + 1)),
      (k j).ω (a, b) (op j (datum x j)) = op j ((k j).ω (a, b) (datum x j)))
    (h_int : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1)
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < m,
      op j (datum x j) ∈ (k j).raises (d j) (d (j + 1)) (p ^ r j))
    (h_level : ψ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hψ : GaugeLe (d 0) 1 ψ) (h_c : ‖ιₚ c‖ ≤ (p : ℝ) ^ cLoss) :
    GaugeLe (κ := κ) (e := e m) (d m) ((p : ℝ) ^ (cLoss + ∑ j ∈ range m, r j))
      (LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(AlgForm (E := E) (n j) κ (e j))) h_length.symm
        (pairedTensorLift k pairs φ (Ψ.sum fun x a ↦ a • z x))) := by
  subst m
  let transferred (x : X) (j : ℕ) := op j (datum x j)
  have h_sum : pairedTensorLift k pairs φ (Ψ.sum fun x a ↦ a • z x) =
      c • weightedChainSum k Ψ transferred (2 * pairs) ψ := by
    simp +contextual only [weightedChainSum, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term, transferred]
  have h_direct := gaugeLe_weightedChainSum k h_free
    (h_inv.map_commuting k op h_comm) h_int d h_raise h_level hψ
  rw [h_sum]
  intro g
  refine ((h_direct.smul c) g).trans ?_
  rw [rpow_add (Nat.cast_pos.2 hp.1.pos)]
  exact mul_le_mul_of_nonneg_right h_c (by positivity)

end ThetaLift

end
