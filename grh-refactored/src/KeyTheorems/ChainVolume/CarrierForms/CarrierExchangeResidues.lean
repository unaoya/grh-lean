module

public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.ChainVolume.CarrierForms.ExchangePairBounds
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.CarrierForms.DeterminantKernelEquivariance
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber

/-!
# Residue data for the carrier exchange

The carrier exchange uses a general linear group average of the trace
character, a row stabilizer datum, and a signed enumeration of the rows.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups ThetaLift Weil

@[expose] public section

open ChainVolume

open Rows ThetaLift.Rows

open Exchange

noncomputable section

namespace Exchange

open Matrix ThetaLift.Rows

variable {E R a n : Type} [Field E] [CMType E] [WeilData E] [CommRing R]
  [Fintype a] [DecidableEq a] [Fintype n] {M : Modulus E}

/-- `averagedTraceChar reduce Λ x = ∑ γ, traceChar Λ (x.map reduce * γ.val)`,
where `γ` runs over the general linear group of the reduced matrix's columns. -/
def averagedTraceChar (reduce : R →+* M.ResidueRing) (Λ : Matrix a n M.ResidueRing)
    (x : Matrix n a R) : ℂ :=
  ∑ γ : GL a M.ResidueRing, traceChar Λ (x.map reduce * γ.val)

end Exchange

namespace Exchange

open Matrix

/-- A row stabilizer restricts the square block to the prescribed identity
columns. The value on the remaining columns is the column datum times the
function of the other block. -/
def rowStabilizerProductDatum {R S r a c N : Type} [CommRing R] [DecidableEq R] [CommRing S]
    [Fintype r] [DecidableEq r] [Fintype N] [DecidableEq N]
    (χ : MulChar R ℂ) (reduce : R →+* S) (w : Matrix c N S) (e : r ↪ N)
    (F : Matrix N a R → ℂ) (x : Matrix N (a ⊕ N) R) : ℂ :=
  columnDatum χ reduce w e (x.toCols₂.submatrix id e) *
    if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0

/-- Reduce the residue characters of a stage of the lift to a character of the
prescribed modulus. -/
abbrev liftResidueChar {E : Type} [Field E] [CMType E] {level : ℕ}
    (M : Modulus E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : TameChar E level) (j : ℕ) : MulChar M.ResidueRing ℂ :=
  M.charOfTamePart (ThetaLift.liftTamePart ω ϑ j)

end Exchange

namespace Exchange

open Function Fintype Matrix Rows WeilData Sum

/-- In the signed enumeration, the original rows are indexed by their numbers.
The first negative rows are the negative padding, and the rest are original
rows beginning just after the positive rank. -/
private lemma signedBasisEquiv_coe_regroup {R : Type*} {r m j k : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m) :
    (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank :
        (Fin (positiveRankAt k j) ⊕ AddedIndex m j) ⊕ Fin m →
        CarrierIndex m ⊕ FirstFactorIndex R m j) =
      regroupEquiv R m j ∘ Sum.map (indexOfNumber number (hk.trans_le hkr) ∘ Fin.val) inr ⊕ᵥ
        inr ∘ inl ∘ paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)) := by
  funext x
  rcases x with (i | i) | i
  · have hi : (i : ℕ) ≤ r - 1 := by omega
    simp [signedBasisEquiv_apply_pos, indexOfNumber, indexOfCappedNumber, min_eq_left hi]
  · rfl
  · by_cases hi : (i : ℕ) < j
    · simp [signedBasisEquiv_apply_neg_of_lt _ hj h_rank i hi, paddedNegativeRow, hi]
      rfl
    · have hj' : j ≤ (i : ℕ) := Nat.le_of_not_gt hi
      have heq : positiveRankAt k j + ((i : ℕ) - j) = k + i - 1 := by
        unfold positiveRankAt
        omega
      have h_bound : k + i - 1 ≤ r - 1 := by
        unfold positiveRankAt at h_rank
        omega
      simp [signedBasisEquiv_apply_neg_of_le _ hj h_rank i hj', paddedNegativeRow, hi,
        indexOfNumber, indexOfCappedNumber, heq, min_eq_left h_bound]
      rfl

/-- Restrict the signed enumeration to its positive block and return to the
original grouping of the rows. -/
lemma regroupEquiv_symm_comp_signedBasisEquiv_comp_inl {R : Type*} {r m j k : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m) :
    (regroupEquiv R m j).symm ∘ signedBasisEquiv number m j (positiveRankAt k j) hj h_rank ∘ inl =
      (inl ∘ (indexOfNumber number (hk.trans_le hkr) ∘ Fin.val) ⊕ᵥ (inr ∘ inr)) := by
  funext a
  rcases a with i | u <;> simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank]

/-- The row with a positive column number is the unique positively signed row
with that number. -/
lemma signsWAt_eq_one_and_number_eq_iff_eq_indexOfNumber {R : Type*} {r m j k : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m)
    (a : R) (i : Fin (positiveRankAt k j)) :
    signsWAt number k j a = 1 ∧ (number a : ℕ) = i ↔
      a = indexOfNumber number (hk.trans_le hkr) i := by
  let pick := indexOfNumber number (hk.trans_le hkr) i
  have h_bound : (i : ℕ) ≤ r - 1 := by have := i.isLt; omega
  have h_pick : (number pick : ℕ) = i := by
    simp [pick, indexOfNumber, indexOfCappedNumber, min_eq_left h_bound]
  constructor
  · rintro ⟨_, h_number⟩
    exact number.injective (Fin.ext (h_number.trans h_pick.symm))
  · intro ha
    have h_sign : signsWAt number k j pick = 1 := by
      simp [signsWAt, h_pick, not_le_of_gt i.isLt]
    rw [ha]
    exact ⟨h_sign, h_pick⟩

/-- The signed enumeration sends the positive block to the positive signs and
the negative block to the negative signs, including the original rows and the
padding. -/
lemma padSigns_eq_blockSigns_signedBasisEquiv {R : Type} {r m j k : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m) :
    (1 : CarrierIndex m → ℤˣ) ⊕ᵥ ((padSigns m j (signsWAt number k j)) ⊕ᵥ (1 : FlatIndex m → ℤˣ)) =
      blockSigns (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank) := by
  rw [blockSigns, Equiv.eq_comp_symm]
  ext1 ((a | q) | b)
  · simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, signsWAt,
      indexOfNumber, indexOfCappedNumber, regroupEquiv]
    grind
  · rcases q with _ | _ | _ <;>
      simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, regroupEquiv]
  · simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, signsWAt, indexOfNumber,
      indexOfCappedNumber, paddedNegativeRow, apply_dite (padSigns m j (signsWAt number k j))]
    unfold positiveRankAt at h_rank
    have hb := b.isLt
    omega

end Exchange
