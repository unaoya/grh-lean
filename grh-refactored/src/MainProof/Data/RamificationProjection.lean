module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal

public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection

/-!
# The ramified subspace of source forms

The central scalar actions at the primes of the level define the ramifying operator. The complementary cyclic averages give an idempotent projection onto the ramified subspace.

| Notation | Meaning |
|---|---|
| `a` | Generator of the last-row congruence ideal |
| `N` | Rational prime below the places of this congruence |
| `w` | Place dividing `a` |
| `x` | Local unit at `w` |
| `J` | Ambient level for the last-row congruence |
| `K` | Level used in the relative index |
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AutomorphicForm

open NumberField Matrix Valued

open scoped Classical in
/-- At a divisor of a generator of split prime norm, the least natural residue
of full multiplicative order is a nonzero representative below that prime. -/
private lemma find_natCast_orderOf_eq_natCard_units_at_splitDivisor
    {P : CyclotomicTower.Parameters} {s N : ℕ} [hN : Fact N.Prime]
    {a : NumberField.RingOfIntegers (P.E s)} {w : FinPlace (P.E s)}
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N)
    (hw : a ∈ w.asIdeal) :
    letI : Fintype (ResField w) := Fintype.ofFinite _
    let h_card : Fintype.card (ResField w) = N := by
      rw [Fintype.card_eq_nat_card, card_ResField, P.q_eq_of_modEq_one h_mod]
      simpa only [h_norm] using w.asIdeal.mul_mem_right (star a) hw
    let z := leastFullOrderResidue w N hN.out h_card
    z < N ∧ (z : ResField w) ≠ 0 ∧ orderOf (z : ResField w) = Nat.card (ResField w)ˣ := by
  intro h_card z
  let : Fintype (ResField w) := Fintype.ofFinite _
  exact Nat.find_spec (AdmissibleData.exists_natCast_orderOf_eq_natCard_units hN.out h_card)

/-- Integral points supported over a split prime larger than both primes in the
norm of the chosen generator reduce to the identity at its divisors. -/
private lemma inf_supportedOn_le_levelOf_twoPrimeDivisors
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {a : 𝓞 (P.E s)} {N : ℕ} [Fact N.Prime]
    (p : Fin 2 → ℕ) [∀ i, Fact (p i).Prime]
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d])
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_lt : ∀ i, p i < N)
    (h_norm : a * star a = (p 0 * p 1 : ℕ))
    {S : Set (FinPlace (P.E s))}
    (h_above : ∀ w ∈ S, (N : 𝓞 (P.E s)) ∈ w.asIdeal) :
    stdLevel (P.E s) n ⊓ Gf.supportedOn n S ≤
      levelOf (n := n) (FinPlace.ofAbovePrimeDividing a p) ⊥ := by
  have h_support (u : FinPlace (P.E s)) (hu : a ∈ u.asIdeal) :
      ∃ i, (p i : 𝓞 (P.E s)) ∈ u.asIdeal := by
    have h_mem : u ∈ Set.range (FinPlace.ofAbovePrimeDividing a p) := by
      rw [FinPlace.range_ofAbovePrimeDividing h_norm]
      exact hu
    obtain ⟨⟨i, v, _, hv⟩, rfl⟩ := h_mem
    exact ⟨i, hv⟩
  have h_free (w : FinPlace (P.E s)) (hw : w ∈ S) : a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal :=
    CyclotomicTower.Parameters.not_mem_and_star_not_mem_of_mem_splitPrime
      (S := {u | a ∈ u.asIdeal}) p h_mod h_split h_lt h_support (h_above w hw)
  exact (inf_supportedOn_le_principalLevel h_free).trans
    (principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing a p)
      (fun ⟨_, _, h, _⟩ ↦ h) dvd_rfl)

end AutomorphicForm

/-! ## Standard data -/

section

open NumberField Matrix Finset Fintype Submodule Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

namespace AdmissibleData

open Representation Module Valued Subgroup

/-- Let `S` be a set of places above `N`, and take the finite adelic unitary group of the space
`X_j` of stage `j`. An integral element (`stdLevel`) with component `1` off `S` and its conjugates
lies in the principal congruence subgroup `D.chosenLevel`. -/
lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : AdmissibleData P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel :=
  AutomorphicForm.inf_supportedOn_le_levelOf_twoPrimeDivisors D.levelPrime
    (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
    D.levelPrime_modEq_one (fun _ ↦ D.nat_lt_of_hasLogBound) D.piM_mul_star hS

open scoped Classical in
/-- The least natural representative modulo `D.N` with full multiplicative order at `w`. -/
noncomputable abbrev scalingResidue {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) : ℕ :=
  leastFullOrderResidue w.val D.N D.N_prime (by
    rw [Fintype.card_eq_nat_card, card_ResField]
    exact (isSplitLevel_placesDividingLevelGenerator
      (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
      D.piN_mul_star).q_eq w w.property)

open scoped Classical in
/-- The fixed residue is less than `D.N`, is nonzero at `w`, and generates the residue-field
unit group. -/
lemma scalingResidue_spec {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    D.scalingResidue w < D.N ∧ (D.scalingResidue w : ResField w.val) ≠ 0 ∧
      orderOf (D.scalingResidue w : ResField w.val) = Nat.card (ResField w.val)ˣ := by
  exact AutomorphicForm.find_natCast_orderOf_eq_natCard_units_at_splitDivisor
    (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
    D.piN_mul_star (mem_placesDividingLevelGenerator.1 w.property)

/-- The norm-one idele from the local unit given by the least residue of full order at `w`.
Its values off `w` and its conjugate are one. -/
def scalingGenerator {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  divStar (locIdele w (localUnitOfNatResidueNeZero w.val (D.scalingResidue w)
    (D.scalingResidue_spec w).2.1))

/-- The scalar matrix of the chosen scaling `z_w = D.scalingGenerator w` lies in the maximal compact
subgroup at `w`. -/
private lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w :=
  AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := ι) w.val
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)

/-- The scalar matrix, of size `D.X j`, of the chosen scaling `z_w = D.scalingGenerator w` lies in
the principal congruence subgroup `D.chosenLevel`. -/
lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : AdmissibleData P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel := by
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  exact D.inf_supportedOn_le_chosenLevel (by simp [h_split.natCast_level_mem])
    (D.scalarFin_scalingGenerator_mem_maxCompactAt w _)

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation
by scalar matrices. -/
def centralRep {P : Parameters} (D : AdmissibleData P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

/-- The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first
`N - 1` powers of the central action of `D.scalingGenerator w`. The factors commute because
they are images of elements of the commutative group algebra. -/
def ramifiedSourceProjection {P : Parameters} (D : AdmissibleData P) : Module.End ℂ D.SourceForm :=
  cyclicAverageComplementProduct D.centralRep.asAlgebraHom
    (fun w : D.piNPlaces ↦ MonoidAlgebra.of ℂ _ (D.scalingGenerator w))
    (fun _ ↦ D.N - 1)

/-- The product `∏ w, (1 - q_w)` projects onto the common kernel of the cyclic sums. -/
private lemma ramifiedSourceProjection_isProj {P : Parameters} (D : AdmissibleData P) :
    LinearMap.IsProj (⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
      D.centralRep (D.scalingGenerator w) ^ i)) D.ramifiedSourceProjection := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact AutomorphicForm.isProj_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele
    (I := D.InitIndex 0) (J := D.chosenLevel)
    (κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
    (e := D.lastEntry 0)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    D.N_prime.one_lt levelOf_le_stdLevel
    (fun w ↦ localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (fun w ↦ D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- The projection `q = D.ramifiedSourceProjection` satisfies `q * q = q`. -/
private lemma ramifiedSourceProjection_isIdempotentElem {P : Parameters} (D : AdmissibleData P) :
    IsIdempotentElem D.ramifiedSourceProjection :=
  (ramifiedSourceProjection_isProj D).isIdempotentElem

/-- The ramified source forms, cut out in the level `D.levelX 0` by the projection
`∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. -/
def RamifiedSourceForm {P : Parameters} (D : AdmissibleData P) : Submodule ℂ D.SourceForm :=
  projectedLevelSpace (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0)) (D.levelX 0) 1
    D.ramifiedSourceProjection (by exact ramifiedSourceProjection_isIdempotentElem D)

/-- The ramified source forms are exactly the vectors killed by every cyclic sum at `w ∣ π`. -/
lemma ramifiedSourceForm_eq_iInf_ker {P : Parameters} (D : AdmissibleData P) :
    D.RamifiedSourceForm =
      ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
        D.centralRep (D.scalingGenerator w) ^ i) :=
  (ramifiedSourceProjection_isProj D).range

end AdmissibleData

end

end
