module

public import MainProof.Data.PrimeLosses
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaLift.UpperRow.HeckeTransfer
public import MainProof.Data.CompositeLift
public import MainProof.Data.Defs
public import MainProof.Data.LiftCharacters
public import MainProof.Data.LiftRanks
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters

/-!
## Relation to the literature

Source: undetermined.

# Hecke transfer for the exceptional-prime bound

A place in a conjugate-disjoint image of the a-places determines the
coefficients for transferring scaled Hecke operators through the lift chain.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open PoincareMap

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P} {ϑ : ClassField.TameChar D.E (D.M * D.N)}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-! ## Hecke transfer along the chain of lifts -/

open scoped Classical in
/-- At a marked place, the lift weights balance between the embeddings inducing
the place and the embeddings inducing its conjugate. -/
private lemma liftWeight_balance_of_mem_image {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (h_geometry : NumberFields.IsConjugateDisjointImage Λ D.aPlaces (inducedPlace (p := p)))
    (h_exc : D.IsExceptional p) {l : FinPlace D.E} (hl : l ∈ Λ)
    (e : ℕ) :
    ∑ τ : D.Φ, ((if placeOfEmb (ιₚ.comp (Φ τ)) = l then ((-D.liftWeight e τ : ℤ) : ℝ) else 0) -
      (if star (placeOfEmb (ιₚ.comp (Φ τ))) = l then ((-D.liftWeight e τ : ℤ) : ℝ) else 0)) = 0 := by
  classical
  have h_split := FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)
  let contribution (c : ℕ) (w : FinPlace D.E) : ℝ := if w = l then -(c : ℝ) else 0
  have h_sum :=
    CyclotomicTower.Parameters.sum_weighted_inducedPlace_eq_sum_star_of_inert_of_subset_image
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)))
      h_exc.chiK_eq_neg_one h_exc.odd_o₀
      D.aPlaces (fun τ hτ ↦ by simpa [aPlaces] using hτ) h_geometry.subset_image
      (D.liftWeight e) (D.offWeight + e * D.gap + D.halfGap) D.bPlaces
      (fun τ hτ ↦ D.placeClass_of_mem_bPlaces τ hτ)
      (fun τ hτ ↦ by rw [D.liftWeight_eq, D.weight_eq_ite, ite_eq_right hτ]) contribution
  have h_balance :
      ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then contribution (D.liftWeight e τ) (inducedPlace τ) else 0) -
        (if star (inducedPlace τ) ∈ Λ then contribution (D.liftWeight e τ) (star (inducedPlace τ))
          else 0)) = 0 := by
    simp [sum_sub_distrib, ← sum_filter, h_sum]
  refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans h_balance
  by_cases h₁ : placeOfEmb (ιₚ.comp (Φ τ)) = l <;>
    by_cases h₂ : star (placeOfEmb (ιₚ.comp (Φ τ))) = l <;>
      simp [contribution, inducedPlace, h₁, h₂, hl, h_split]

open scoped Classical in
/-- An induced place above a coefficient prime below `D.x₁` avoids the level factors
when the coefficient prime is coprime to `ϑ.normQ`. -/
private lemma levelFactors_notMem_asIdeal (hQ : p.Coprime ϑ.normQ) (h_lt : (p : ℝ) < D.x₁)
    {l : FinPlace D.E} (h_induced : l ∈ D.aPlaces.image (inducedPlace (p := p))) :
    ↑ϑ.normQ ∉ l.asIdeal ∧ D.piM ∉ l.asIdeal ∧
    algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar ∉
      l.asIdeal ∧ ↑D.N ∉ l.asIdeal := by
  simpa using CyclotomicTower.Parameters.notMem_levelFactors_of_mem_image_of_lt
    (N := D.N) (prime := D.levelPrime) h_induced hQ D.piM_mul_star D.levelPrime_prime D.N_prime
    (fun i ↦ by exact_mod_cast h_lt.trans_le (D.le_of_hasLogBound : D.x₁ ≤ D.levelPrime i))
    (by exact_mod_cast h_lt.trans_le (D.le_of_hasLogBound : D.x₁ ≤ D.N))

open scoped Classical in
/-- Let `Λ` be a marked set of primes above a prime `p` coprime to the level of `ϑ`. At `l ∈ Λ` the
base change `x ↦ ν(x/x̄)` of the twist `ν = rankTwist` of the character of each lift of the chain,
by a power of the splitting character fixed by the rank, is unramified. -/
lemma charUnramifiedAt_rankTwist_of_inducedPlace (hQ : p.Coprime ϑ.normQ)
    (h_lt : (p : ℝ) < D.x₁) {l : FinPlace D.E} (hl_split : l.IsSplit)
    (h_induced : l ∈ D.aPlaces.image (inducedPlace (p := p))) (j k : ℕ) :
    CharUnramifiedAt (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ j) (D.X k)).baseChange.finPart l := by
  change star l ≠ l at hl_split
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := levelFactors_notMem_asIdeal hQ h_lt h_induced
  have h_notMem_Q : l ∉ ϑ.Q ∧ star l ∉ ϑ.Q :=
    not_or.1 fun h_mem ↦ h_level (ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ D.piM D.piM_mul_star h_mem).left
  -- The tame part is trivial at `l` and `star l`: they are neither chosen places nor in `ϑ.Q`.
  have h_char := ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap (ϑ.pow j) j
  apply h_char.hasWeight_rankTwist.charUnramifiedAt <;>
    simp_all [ThetaLift.liftTamePart, ϑ.tamePart_eq_one]

open scoped Classical in
/-- At a marked prime `l` above a prime coprime to the level of the twist, projection to the
vacuum fixes the lift data of an admissible translate. -/
lemma projOn_translateDatum_eq_self_of_inducedPlace (hQ : p.Coprime ϑ.normQ)
    (h_lt : (p : ℝ) < D.x₁) {l : FinPlace D.E} (hl_split : l.IsSplit)
    (h_induced : l ∈ D.aPlaces.image (inducedPlace (p := p)))
    {x : D.Translations}
    (hx : x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N) (star (D.piM : 𝔸f D.E)))
    (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by
  change star l ≠ l at hl_split
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := levelFactors_notMem_asIdeal hQ h_lt h_induced
  -- It suffices that `l` and `star l` avoid the level, and that neither is a chosen place.
  rw [translateDatum, ThetaLift.Seesaw.translatedScaledVacuum,
    UnitaryGroups.Space.heisenbergFinPart_apply_coe]
  refine P.projOn_finHeisenbergOp_intVacuum_of_integral (D.homX j)
    (Seesaw.mem_integralAfter_of_mem_weightedChainTranslations (s := D.towerExp) (I := D.X)
      D.piMBar (q := ϑ.normQ * D.N) (by simpa only [piM] using hx) ?_)
  simp_all [star_eq_iff_star_eq, FinPlace.Divides, l.isPrime.mul_mem_iff_mem_or_mem]

end AdmissibleData

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P} {ϑ : ClassField.TameChar D.E (D.M * D.N)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-! ## Standard data -/

variable {Ψ : D.Translations →₀ ℂ}

open scoped Classical in
/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, for the `p`-adic place `ιₚ : ℂ → ℂ_p`,
and let `l ∈ Λ`. For a character `ϑ` of `U(1)(𝔸)` of weight `0` with given tame part, let
`ν = D.chainChar ϑ e` be the character of lift `e` of the chain, the product of
`D.untwistedLiftChar e` and `ϑ ^ e`. The value of the base change `x ↦ ν(x/x̄)` at a uniformizer at
`l` is a `p`-adic unit, as the weights `D.liftWeight e τ` have the same sum over the places `τ` that
induce `l` and over those that induce `star l`. -/
private lemma norm_baseChange_atUniformizer_of_mem_image {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (h_geometry : NumberFields.IsConjugateDisjointImage Λ D.aPlaces (inducedPlace (p := p)))
    (h_exc : D.IsExceptional p) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (e : ℕ) :
    ‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by
  have h_valuation := CyclotomicTower.Parameters.valuation_natCast_eq_exp_neg_one_of_inert_of_mem_image
    (h_geometry.subset_image hl) h_exc.chiK_eq_neg_one
  exact ClassField.AutChar.HasWeight.norm_baseChange_atUniformizer_of_balanced
    (D.hasWeight_liftChar (ϑ := ϑ.pow e) (j := e)) l h_valuation (liftWeight_balance_of_mem_image h_geometry h_exc hl e)

open scoped Classical in
/-- Coefficient at a nonsplit prime. -/
noncomputable abbrev scaledLiftTransferCoeffAt {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (h_geometry : NumberFields.IsConjugateDisjointImage Λ D.aPlaces (inducedPlace (p := p)))
    (h_exc : D.IsExceptional p) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (e i j : ℕ) : embValRing :=
  let halfDegree := NumberFields.halfOrderOf (D.placeOfInt (-p))
  scaledHeckeTransferCoeff l halfDegree D.f (Nat.clog p D.m) D.t
    ((ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (e + 1)).integralLiftHeckePolynomial
      l (p ^ halfDegree) (D.n e) (D.t + 1)
      (by exact (norm_baseChange_atUniformizer_of_mem_image h_geometry h_exc hl ϑ (e + 1)).le)) i j

open scoped Classical in
/-- The normalized transfer coefficient at index `i` after `j + 1` stages. -/
noncomputable abbrev heckeTransferCoeffAt {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)}
    (h_geometry : NumberFields.IsConjugateDisjointImage Λ D.aPlaces (inducedPlace (p := p)))
    (h_exc : D.IsExceptional p) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j i : ℕ) : ℂ :=
  normalizedHeckeTransferCoeff ((j + 1) * (D.f * Nat.clog p D.m * D.t))
    (D.transferExponent p)
    (convolvedHeckeTransferCoeff (scaledLiftTransferCoeffAt h_geometry h_exc hl ϑ)
      (Nat.clog p D.m) (j + 1)) i

open scoped Classical in
/-- The marked-prime Hecke coefficients are integral and transfer the Hecke
action on vacuum translates supported in the weighted translations. -/
lemma heckeTransferCoeffAt_spec {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (h_lt : (p : ℝ) < D.x₁)
    {Λ : Finset (FinPlace D.E)}
    (h_geometry : NumberFields.IsConjugateDisjointImage Λ D.aPlaces (inducedPlace (p := p)))
    (h_exc : D.IsExceptional p)
    (l : FinPlace D.E) (hl : l ∈ Λ) (j : ℕ)
    (h_support : ∀ x ∈ Ψ.support, x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N)
      (star (D.piM : 𝔸f D.E))) :
    (j < D.m → ∀ i : ℕ, heckeTransferCoeffAt h_geometry h_exc hl ϑ j i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.liftColumnCounts (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ Nat.clog p D.m, heckeTransferCoeffAt h_geometry h_exc hl ϑ j i •
              heckeSplit (algFormRep D.liftColumnCounts (D.lastEntry (j + 1))) (FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)) i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.liftColumnCounts (D.lastEntry 0)) (FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl))
                (Nat.clog p D.m) φ) := by
  let c := convolvedHeckeTransferCoeff (scaledLiftTransferCoeffAt h_geometry h_exc hl ϑ) (Nat.clog p D.m) (j + 1)
  refine ⟨fun hj i ↦ ?_, fun x hx φ hφ ↦ ?_⟩
  · exact normalizedHeckeTransferCoeff_mem_embValRing
      (chainTransferExponent_le (Nat.succ_le_of_lt hj) (n := D.n D.m) le_add_self) c i
  · let halfDegree := NumberFields.halfOrderOf (D.placeOfInt (-p))
    have h_split := FinPlace.isSplit_of_mem_of_star_notMem hl (h_geometry.star_notMem l hl)
    obtain ⟨h_q, h_f⟩ := CyclotomicTower.Parameters.q_eq_sq_pow_half_order_of_inert
      (CyclotomicTower.Parameters.natCast_mem_asIdeal_of_mem_image_inducedPlace
        (h_geometry.subset_image hl))
      h_exc.chiK_eq_neg_one (D.m_even.two_dvd.trans h_exc.m_dvd_orderOf)
    have h_t : Nat.clog p D.m ≤ D.t :=
      D.nat_le_of_hasLogBound (A := D.ceilLogLifts p)
    have h_k : Nat.clog p D.m ≤ D.k :=
      D.nat_le_of_hasLogBound (A := D.ceilLogLifts p)
    have h_rank (i : ℕ) : Fintype.card (D.X (i + 1)) = Fintype.card (D.X i) + (D.t + 1) := by
      simpa only [card_X] using columnStageRank_succ D.k D.t i
    have h_even (i : ℕ) : Even (Fintype.card (D.X i)) := by grind [card_X, n_apply]
    have h_r (i : ℕ) : Nat.clog p D.m ≤ Fintype.card (D.X i) := by
      simpa only [card_X] using h_k.trans (le_columnStageRank D.k D.t i)
    let R (i : ℕ) :=
      (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (i + 1)).integralLiftHeckePolynomial
        l (p ^ halfDegree) (Fintype.card (D.X i)) (D.t + 1)
        (norm_baseChange_atUniformizer_of_mem_image h_geometry h_exc hl ϑ (i + 1)).le
    have h_coeff : scaledLiftTransferCoeffAt h_geometry h_exc hl ϑ = fun k i i' ↦
        scaledHeckeTransferCoeff l halfDegree D.f (Nat.clog p D.m) D.t (R k) i i' := by
      funext k i i'
      simp only [scaledLiftTransferCoeffAt, R, halfDegree, card_X]
    simpa only [heckeTransferCoeffAt, h_coeff, chain] using
      heckeSplit_transfer_compUpTo_normalized_of_vacuum
      (n := D.X) (weights := D.lastEntry)
      (D.liftKernel ϑ) (D.translateDatum x)
      (fun i ↦ ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (i + 1))
      h_split (D.transferExponent p) h_q h_f h_t h_rank h_even h_r
      (fun i ↦ liftKernel_ω ..)
      (fun i ↦ charUnramifiedAt_rankTwist_of_inducedPlace hQ h_lt h_split (h_geometry.subset_image hl) (i + 1) i)
      (fun i ↦ charUnramifiedAt_rankTwist_of_inducedPlace hQ h_lt h_split (h_geometry.subset_image hl) (i + 1) (i + 1))
      (fun i ↦ (norm_baseChange_atUniformizer_of_mem_image h_geometry h_exc hl ϑ (i + 1)).le)
      (fun i ↦ projOn_translateDatum_eq_self_of_inducedPlace hQ h_lt h_split
        (h_geometry.subset_image hl) (h_support x hx) i)
      hφ (j + 1)

end AdmissibleData

end
