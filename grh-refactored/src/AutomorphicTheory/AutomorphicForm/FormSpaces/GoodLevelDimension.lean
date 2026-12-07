module

public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalLevelTrace
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalForms
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import Representations.FiniteGL.BadTypeCoefficients
public import AutomorphicTheory.AutomorphicForm.General.FreeLevelCoordinates
public import Foundations.LinearAlgebra.CommutingProjections
public import NumberTheory.CyclotomicTower.Setting.Parameters.SplitPrimeProductNorm
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import AutomorphicTheory.Weil.YoungDiagram.Grids.TargetParameter

/-!
# Positive dimension of the good level

At the definite space the trace of each complementary projector is computed
from its coefficient at the identity. The sum of the two dimensions discarded
is smaller than the principal-level dimension.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open AutomorphicForm

open ThetaLift

open Exchange

open Exchange

open FiniteGL

noncomputable section

namespace Representation

open Finset LinearMap Module

/-- When nonidentity elements in each factor have trace zero, the coefficients at the
identity bound the dimensions discarded by the two commuting projectors. -/
private lemma le_finrank_range_piTensorElem
    {G : Fin 2 → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (∀ i, G i) W) (good : ∀ i, MonoidAlgebra ℂ (G i))
    (h_idem : ∀ i, IsIdempotentElem (good i))
    (h_trace : ∀ i (g : G i), g ≠ 1 →
      LinearMap.trace ℂ W (ρ.comp (MonoidHom.mulSingle G i) g) = 0)
    (loss : Fin 2 → ℝ) (h_coeff : ∀ i, ((1 - good i).coeff 1).re ≤ loss i)
    : (1 - loss 0 - loss 1) * finrank ℂ W ≤
        (finrank ℂ (ρ.asAlgebraHom (piTensorElem good)).range : ℝ) := by
  classical
  let : ∀ i, Fintype (G i) := fun i ↦ Fintype.ofFinite (G i)
  let factorRep (i : Fin 2) : Representation ℂ (G i) W := ρ.comp (MonoidHom.mulSingle G i)
  let proj (i : Fin 2) : End ℂ W := (factorRep i).asAlgebraHom (good i)
  have h_trace_bad (i : Fin 2) :
      LinearMap.trace ℂ W (1 - proj i) = (1 - good i).coeff 1 * finrank ℂ W := by
    simp only [proj]
    rw [← map_one (factorRep i).asAlgebraHom, ← map_sub, asAlgebraHom_eq_sum, map_sum,
      Fintype.sum_eq_single (1 : G i)]
    · simp [LinearMap.trace_one]
    · intro g hg
      have h_zero : LinearMap.trace ℂ W (factorRep i g) = 0 := h_trace i g hg
      simp [h_zero]
  have h_loss (i : Fin 2) :
      (LinearMap.trace ℂ W (1 - proj i)).re ≤ (loss i) * finrank ℂ W := by
    rw [h_trace_bad]
    simpa [Complex.mul_re] using mul_le_mul_of_nonneg_right (h_coeff i)
      (Nat.cast_nonneg (α := ℝ) (finrank ℂ W))
  have h_factors (i : Fin 2) :
      ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (good i))) = proj i :=
    asAlgebraHom_piTensorElem_mulSingle i (good i)
  have h_split : good = Pi.mulSingle 0 (good 0) * Pi.mulSingle 1 (good 1) := by
    ext i : 1
    fin_cases i <;> simp
  have h_good : ρ.asAlgebraHom (piTensorElem good) = proj 0 * proj 1 := by
    rw [h_split, map_mul, map_mul, h_factors, h_factors]
  have h_comm : Commute (proj 0) (proj 1) := by
    let first : ∀ i, MonoidAlgebra ℂ (G i) := Pi.mulSingle 0 (good 0)
    let second : ∀ i, MonoidAlgebra ℂ (G i) := Pi.mulSingle 1 (good 1)
    have h_raw : Commute first second := by
      unfold Commute SemiconjBy
      funext i
      fin_cases i <;> simp [first, second]
    rw [← h_factors 0, ← h_factors 1]
    exact (h_raw.map piTensorElem).map ρ.asAlgebraHom
  have h_proj (i : Fin 2) : IsIdempotentElem (proj i) :=
    (h_idem i).map (factorRep i).asAlgebraHom
  have h_loss_dim (i : Fin 2) :
      (finrank ℂ (1 - proj i).range : ℝ) ≤ (loss i) * finrank ℂ W := by
    simpa only [(h_proj i).one_sub.isProj_range.trace, Complex.natCast_re] using h_loss i
  rw [h_good]
  exact le_finrank_range_mul_of_commuting_projections proj h_proj h_comm loss h_loss_dim

end Representation

namespace AutomorphicForm

open Finset Fintype LinearMap Module Representation Gf Subgroup

/-- The bound for the fraction discarded by a good-tuple projector at a
prime of size `q`, with rank `r`, avoidance modulus `q₂`, and `f` infinite places. -/
def goodTupleDiscardedFraction (f r q₂ q : ℕ) : ℝ :=
  f * ((1 + q₂ + 2 * r : ℝ) / q) +
    Real.exp (-((f : ℝ) / (2 * r * (2 * (r * Real.log q) + 1))))

open scoped Classical in
/-- At the definite row stage, the principal space has positive dimension and the two
projectors retain at least the fraction `1 - loss 0 - loss 1` of that dimension. -/
private lemma finrank_goodTupleFamilies_rowStage_bounds
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {a : NumberField.RingOfIntegers (P.E s)} (p : Fin 2 → ℕ)
    (h_splitNorm : P.IsSplitPrimeProductNorm s p a)
    (h_levelRank : ∀ i, (2 * Fintype.card n) ^ 2 < p i)
    {r k t B j : ℕ} (number : n ≃ Fin r) (weight : P.Φ s → ℕ)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ B) (h_r : Odd r) (h_t : Odd t)
    (h_weight : ∀ v, 2 * (2 * B) ≤ liftWeightAt (weight v) B 1)
    (h_lift : ∀ v, 2 * B ≤ liftWeightAt (weight v) B j)
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (V : Space (P.E s) n (signsWAt number k j)) (h_std : V.IsStd)
    (q₂ : ℕ) [NeZero q₂] (h_rank : 1 < Fintype.card n)
    (h_loss : goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 0) +
      goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 1) < 1) :
    letI : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
    let w := FinPlace.ofAbovePrimeDividing a p
    let l := fun v ↦ paramWAt number (targetParameterAt k (weight v) B)
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun i (u : FinPlace.AbovePrimeDividing a (p i)) ↦ Polynomial (ResField u.val)).symm.toEmbedding
    letI : IsConjApart w := CyclotomicTower.Parameters.isConjApart_ofAbovePrimeDividing h_splitNorm.modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime
        (by simpa only [Fin.prod_univ_two] using h_splitNorm.mul_star)
        h_splitNorm.prime h_splitNorm.injective) h_splitNorm.injective
    let rep := levelRep (w := w) (H := ⊥) (V.formRep (typeKernel l (signsWAt number k j)))
      1 (MonoidHom.id _) (by simp)
    (1 - goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 0) -
      goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 1)) *
        (finrank ℂ (V.levelFormSubmodule (typeKernel l (signsWAt number k j)) (levelOf w ⊥) 1) : ℝ) ≤
          (finrank ℂ (rep.asAlgebraHom (∑ c ∈ S, tupleIdem n c)).range : ℝ) ∧
    0 < finrank ℂ (V.levelFormSubmodule (typeKernel l (signsWAt number k j)) (levelOf w ⊥) 1) := by
  intro w l S rep
  let : V.IsStd := h_std
  let : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_one.trans h_rank)
  have h_norm := NumberFields.mul_star_eq_prime_mul_coprime
    (by simpa only [Fin.prod_univ_two] using h_splitNorm.mul_star) h_splitNorm.prime h_splitNorm.injective
  let : IsConjApart w := CyclotomicTower.Parameters.isConjApart_ofAbovePrimeDividing
    h_splitNorm.modEq_one h_norm h_splitNorm.injective
  have h_gap : ∀ v, (toHCParam (signsWAt number k j) (l v)).HasGap (2 * B) :=
    fun v ↦ hasGap_paramWAt (t := t) (weight := weight v)
      number h_k h_sizes h_r h_t (h_weight v) j (h_lift v)
  have h_regular := Exchange.weightsOfRegularParameter_spec h_gap
  let K : Subgroup (Gf (P.E s) n) := levelOf w ⊥
  let W := ↥(V.levelFormSubmodule (typeKernel l (signsWAt number k j)) K 1)
  let : Module.Finite ℂ W :=
    finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨K, isOpen_levelOf⟩ h_size h_gap
  have h_free (x : Gf (P.E s) n) : classAut stdRatPoints K x = ⊥ :=
    classAut_eq_bot_of_le_levelOf_twoPrimeDivisors p 0 (h_splitNorm.modEq_one 0) (h_norm 0) (h_levelRank 0) le_rfl x
  have h_freeAt (i : Fin 2) (x : Gf (P.E s) n) :
      classAut stdRatPoints (levelOf (n := n)
        (Subtype.val : FinPlace.AbovePrimeDividing a (p i) → FinPlace (P.E s)) ⊥) x = ⊥ :=
    classAut_eq_bot_of_le_levelOf_abovePrimeDividing (h_splitNorm.modEq_one i) (h_norm i) (h_levelRank i) le_rfl x
  let primeGroup (i : Fin 2) := ∀ u : FinPlace.AbovePrimeDividing a (p i), GL n (ResField u.val)
  let levelEquiv : (∀ u, GL n (ResField (w u))) ≃* (∀ i, primeGroup i) :=
    { toEquiv := Equiv.piCurry fun i (u : FinPlace.AbovePrimeDividing a (p i)) ↦ GL n (ResField u.val)
      map_mul' := fun _ _ ↦ rfl }
  let : Fintype (∀ u : (Σ i : Fin 2, FinPlace.AbovePrimeDividing a (p i)), GL n (ResField (w u))) :=
    Fintype.ofFinite _
  let : ∀ i, Fintype (primeGroup i) := fun _ ↦ Fintype.ofFinite _
  let ρ : Representation ℂ (∀ i, primeGroup i) W := rep.comp levelEquiv.symm.toMonoidHom
  let primeRep (i : Fin 2) : Representation ℂ (primeGroup i) W := ρ.comp (MonoidHom.mulSingle primeGroup i)
  let good (i : Fin 2) : MonoidAlgebra ℂ (primeGroup i) :=
    ∑ c ∈ goodTuples q₂ (Fintype.card n),
      tupleIdem (k := fun u : FinPlace.AbovePrimeDividing a (p i) ↦ ResField u.val) n c
  let f := Core.numInfPlaces (P.E s)
  let r := Fintype.card n
  let loss (i : Fin 2) := goodTupleDiscardedFraction f r q₂ (p i)
  have h_residueRank (i : Fin 2) : r < p i := calc
    _ ≤ 2 * r := by omega
    _ ≤ (2 * r) ^ 2 := Nat.le_self_pow (by decide) _
    _ < _ := h_levelRank i
  have h_loss_nonneg (i : Fin 2) : 0 ≤ loss i := by
    unfold loss goodTupleDiscardedFraction
    positivity
  have h_loss_lt (i : Fin 2) : loss i < 1 := by
    have h_total : loss 0 + loss 1 < 1 := h_loss
    fin_cases i
    · exact (le_add_of_nonneg_right (h_loss_nonneg 1)).trans_lt h_total
    · exact (le_add_of_nonneg_left (h_loss_nonneg 0)).trans_lt h_total
  have hf : (1 : ℝ) ≤ f := by
    have hf_pos : 0 < f := Fintype.card_pos
    exact_mod_cast hf_pos
  have h_coeff (i : Fin 2) : ((1 - good i).coeff 1).re ≤ loss i := by
    let ratio : ℝ := (1 + q₂ + 2 * r : ℝ) / p i
    let decayScale : ℝ := 2 * r * (2 * (r * Real.log (p i)) + 1)
    have h_ratio_nonneg : 0 ≤ ratio := by positivity
    have h_log : 0 ≤ Real.log (p i) := Real.log_nonneg (by exact_mod_cast (h_splitNorm.prime i).one_le)
    have hr : 0 < (r : ℝ) := by exact_mod_cast zero_lt_one.trans h_rank
    have h_scale : 0 < decayScale := by
      dsimp only [decayScale]
      positivity
    have h_ratio : ratio ≤ 1 := calc
      ratio ≤ f * ratio := le_mul_of_one_le_left h_ratio_nonneg hf
      _ ≤ loss i := le_add_of_nonneg_right (Real.exp_pos _).le
      _ ≤ 1 := (h_loss_lt i).le
    have h_decay : decayScale * ((f : ℝ) / decayScale) ≤ f := by
      rw [mul_div_cancel₀ _ h_scale.ne']
    have h_card (u : FinPlace.AbovePrimeDividing a (p i)) : Nat.card (ResField u.val) = p i := by
      rw [card_ResField, CyclotomicTower.Parameters.q_eq_of_modEq_one (h_splitNorm.modEq_one i) u.property.2]
    exact re_coeff_one_sub_sum_tupleIdem_le ratio ((f : ℝ) / decayScale) h_card rfl
      (CyclotomicTower.Parameters.card_abovePrimeDividing (h_splitNorm.modEq_one i) (h_norm i))
      h_rank (h_residueRank i) h_ratio le_rfl h_decay
  have h_trace (i : Fin 2) (g : primeGroup i) (hg : g ≠ 1) :
      trace ℂ W (primeRep i g) = 0 := by
    let b : Fin 2 := i.rev
    have hbi : b ≠ i := by fin_cases i <;> decide
    have h_ne : levelEquiv.symm (Pi.mulSingle i g) ≠ 1 := by
      intro h
      apply hg
      have h' := congrArg (fun u ↦ levelEquiv u i) h
      simpa using h'
    have h_trivial (u : FinPlace.AbovePrimeDividing a (p b)) :
        levelEquiv.symm (Pi.mulSingle i g) ⟨b, u⟩ = 1 := by
      calc
        _ = (Pi.mulSingle i g : ∀ i, primeGroup i) b u := rfl
        _ = 1 := by rw [Pi.mulSingle_eq_of_ne hbi]; rfl
    exact trace_levelRep_eq_zero_of_eq_one_at_placeFamily w V h_regular h_free b
      (h_freeAt b) _ h_ne h_trivial
  have h_proj :
      ρ.asAlgebraHom (piTensorElem good) = rep.asAlgebraHom (∑ c ∈ S, tupleIdem n c) := by
    have h_coeff_eq (u : ∀ i, primeGroup i) :
        (piTensorElem good).coeff u = (∑ c ∈ S, tupleIdem n c).coeff (levelEquiv.symm u) := by
      simp [good, S, tupleIdem, prod_univ_sum, Fintype.prod_sigma, levelEquiv, Sigma.uncurry]
      rfl
    simp_rw [asAlgebraHom_eq_sum]
    refine Fintype.sum_equiv levelEquiv.symm.toEquiv _ _ fun u ↦ ?_
    rw [h_coeff_eq]
    rfl
  have h_idem (i : Fin 2) : IsIdempotentElem (good i) :=
    (isCentralProj_sum_tupleIdem : IsCentralProj (good i)).isIdempotentElem
  have h_dim : 0 < finrank ℂ W := by
    rw [← (Space.algFormEquiv V h_regular K).finrank_eq]
    exact finrank_levelSpace_smoothFormRep_pos
      (e := (stdSpace (P.E s) n).embFin)
      (ρ := (stdSpace (P.E s) n).weightRep
        (Exchange.regularParameterColumns l) (Exchange.regularParameterDetExp l))
      (χ := 1) h_free (finrank_pos_iff.2 inferInstance)
  refine ⟨?_, h_dim⟩
  rw [← h_proj]
  exact Representation.le_finrank_range_piTensorElem ρ good h_idem h_trace loss h_coeff

section RowStageDimension

variable {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {a : NumberField.RingOfIntegers (P.E s)} (p : Fin 2 → ℕ) [∀ i, Fact (p i).Prime]
  {r k B j : ℕ} (number : n ≃ Fin r) (weight : P.Φ s → ℕ) (q₂ : ℕ)

variable [IsConjApart (FinPlace.ofAbovePrimeDividing (E := P.E s) a p)]

local notation "rowParameter(" num "," dim "," wt "," gap ")" =>
  (fun v ↦ paramWAt num (targetParameterAt dim (wt v) gap))

local notation "rowTuples(" gen "," primes "," avoid "," rank ")" =>
  Finset.map (Equiv.toEmbedding (Equiv.symm
    (Equiv.piCurry fun i (u : FinPlace.AbovePrimeDividing gen (primes i)) ↦
      Polynomial (ResField (Subtype.val u)))))
    (Fintype.piFinset fun _ ↦ goodTuples avoid (Fintype.card rank))

open scoped Classical in
/-- At the definite row stage, the two good-tuple projectors retain at least the fraction
`1 - loss 0 - loss 1` of the principal-level dimension, where `loss i` is
`goodTupleDiscardedFraction` for the prime `p i`. -/
lemma le_finrank_goodTupleFamilies_rowStage
    (h_splitNorm : P.IsSplitPrimeProductNorm s p a)
    (h_levelRank : ∀ i, (2 * Fintype.card n) ^ 2 < p i)
    {t : ℕ} (h_k : 0 < k) (h_sizes : k + t + 1 ≤ B) (h_r : Odd r) (h_t : Odd t)
    (h_weight : ∀ v, 2 * (2 * B) ≤ liftWeightAt (weight v) B 1)
    (h_lift : ∀ v, 2 * B ≤ liftWeightAt (weight v) B j)
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (V : Space (P.E s) n (signsWAt number k j)) (h_std : V.IsStd)
    [NeZero q₂] (h_rank : 1 < Fintype.card n)
    (h_loss : goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 0) +
      goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 1) < 1) :
    (1 - goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 0) -
      goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 1)) *
        (finrank ℂ (V.levelFormSubmodule (typeKernel (rowParameter(number, k, weight, B)) (signsWAt number k j))
          (levelOf (FinPlace.ofAbovePrimeDividing (E := P.E s) a p) ⊥) 1) : ℝ) ≤
      (finrank ℂ ((levelRep (n := n) (E := P.E s) (w := FinPlace.ofAbovePrimeDividing (E := P.E s) a p) (H := ⊥)
        (V.formRep (typeKernel (rowParameter(number, k, weight, B)) (signsWAt number k j))) 1
        (MonoidHom.id (residueLinearGroup n (FinPlace.ofAbovePrimeDividing (E := P.E s) a p))) (by simp)
        ).asAlgebraHom (∑ c ∈ rowTuples(a, p, q₂, n), tupleIdem n c)).range : ℝ) :=
  (finrank_goodTupleFamilies_rowStage_bounds p h_splitNorm h_levelRank number weight
    h_k h_sizes h_r h_t h_weight h_lift h_size V h_std q₂ h_rank h_loss).1

end RowStageDimension

open scoped Classical in
/-- The dimension of the initial good forms is nonzero by comparison with
the positive-dimensional good forms at a definite row stage. -/
lemma finrank_goodTupleFamilies_grid_ne_zero
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    [HasPrimitiveRoot5040 (P.E s)]
    {a : NumberField.RingOfIntegers (P.E s)} (p : Fin 2 → ℕ)
    (h_splitNorm : P.IsSplitPrimeProductNorm s p a)
    (h_levelRank : ∀ i, (2 * Fintype.card n) ^ 2 < p i)
    {r k t B j : ℕ} (number : n ≃ Fin r) (weight : P.Φ s → ℕ)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ B) (h_r : Odd r) (h_t : Odd t)
    (h_weight : ∀ v, 2 * (2 * B) ≤ liftWeightAt (weight v) B 1)
    (h_lift : ∀ v, 2 * B ≤ liftWeightAt (weight v) B j)
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_even : Even (Core.numInfPlaces (P.E s)))
    (h_large : gapThreshold n (10 * Fintype.card n ^ 5) ≤ 2 * B)
    (V₀ : Space (P.E s) n (gridSignsAt number k t 0 false 0 0))
    (V : Space (P.E s) n (signsWAt number k j)) (h_std : V.IsStd)
    (q₂ : ℕ) [NeZero q₂] (h_rank : 1 < Fintype.card n)
    (h_loss : goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 0) +
      goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 1) < 1) :
    letI : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
    let w := FinPlace.ofAbovePrimeDividing a p
    let l := fun v ↦ paramWAt number (targetParameterAt k (weight v) B)
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun i (u : FinPlace.AbovePrimeDividing a (p i)) ↦ Polynomial (ResField u.val)).symm.toEmbedding
    letI : IsConjApart w := CyclotomicTower.Parameters.isConjApart_ofAbovePrimeDividing h_splitNorm.modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime
        (by simpa only [Fin.prod_univ_two] using h_splitNorm.mul_star)
        h_splitNorm.prime h_splitNorm.injective) h_splitNorm.injective
    let rep := levelRep (w := w) (H := ⊥) (V₀.formRep (typeKernel l (gridSignsAt number k t 0 false 0 0)))
      1 (MonoidHom.id _) (by simp)
    finrank ℂ (rep.asAlgebraHom (∑ c ∈ S, tupleIdem n c)).range ≠ 0 := by
  intro w l S rep
  let : ∀ i, Fact (p i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
  let : IsConjApart w := CyclotomicTower.Parameters.isConjApart_ofAbovePrimeDividing h_splitNorm.modEq_one
    (NumberFields.mul_star_eq_prime_mul_coprime
      (by simpa only [Fin.prod_univ_two] using h_splitNorm.mul_star)
      h_splitNorm.prime h_splitNorm.injective) h_splitNorm.injective
  have h_eq := finrank_goodTupleFamilies_grid_eq_rowStage (w := w) h_even h_rank number weight
    h_k h_sizes h_r h_t h_weight h_lift h_size h_large V₀ V q₂ (0 : Fin 2)
  obtain ⟨h_bound, h_principal⟩ := finrank_goodTupleFamilies_rowStage_bounds (a := a) p h_splitNorm
    h_levelRank number weight h_k h_sizes h_r h_t h_weight h_lift h_size
    V h_std q₂ h_rank h_loss
  have h_fraction : 0 < 1 - goodTupleDiscardedFraction (Core.numInfPlaces (P.E s))
      (Fintype.card n) q₂ (p 0) -
      goodTupleDiscardedFraction (Core.numInfPlaces (P.E s)) (Fintype.card n) q₂ (p 1) := by
    linarith only [h_loss]
  exact h_eq.trans_ne (Nat.cast_pos.1 ((mul_pos h_fraction (Nat.cast_pos.2 h_principal)).trans_le h_bound)).ne'

end AutomorphicForm

end
