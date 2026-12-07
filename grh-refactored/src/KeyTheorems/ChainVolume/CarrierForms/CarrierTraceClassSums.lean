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
import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber
public import KeyTheorems.ChainVolume.CarrierForms.CarrierFormClassSums
import all KeyTheorems.ChainVolume.CarrierForms.CarrierFormClassSums
public import KeyTheorems.ChainVolume.CarrierForms.CarrierExchangeResidues
import all KeyTheorems.ChainVolume.CarrierForms.CarrierExchangeResidues

/-!
# The carrier trace period as a class sum

The third exchange compares the finite class sum with the trace period.
The scalar is controlled by the product of critical Hecke values.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups ThetaLift Weil

@[expose] public section

open ChainVolume

open Rows ThetaLift.Rows

open Exchange

noncomputable section

namespace Exchange

open WeilData NumberField

/-- The product of the three critical Hecke factors twisted by a character of the norm-one ideles. -/
noncomputable abbrev twistedThreePairHeckeProduct {E : Type} [Field E] [CMType E]
    {allowed : Set (FinPlace E)} {t : ℕ} {bound : ℝ}
    (pairs : Option ℤˣ → ClassField.CriticalPair E allowed t bound)
    (Q : Set (FinPlace E)) (χ : AutChar E) : ℂ :=
  ∏ i : Option ℤˣ, (lValueProd (allowed ∪ Q)
    ((pairs i).character * χ ^ ((i.getD 1 : ℤˣ) : ℤ))⁻¹ (pairs i).z : ℝ)

/-- `lValueProd S ν e ≠ 0` when `S` is finite and `ν` has a nonzero weight. -/
theorem lValueProd_ne_zero_of_hasWeight {E : Type} [Field E] [CMType E]
    {S : Set (FinPlace E)} (hS : S.Finite) {ν : AutChar E}
    {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h : ν.HasWeight e ψ) (he : e ≠ 0) (z : ℕ) : lValueProd S ν z ≠ 0 := by
  unfold lValueProd
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 ?_)) ?_
  · exact finprod_mem_induction (fun n : ℕ ↦ n ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
      fun w _ ↦ (Nat.zero_lt_of_lt w.one_lt_q).ne'
  · refine Finset.prod_ne_zero_iff.2 fun s hs ↦ pow_ne_zero _ (norm_ne_zero_iff.2 ?_)
    have : ν.HasWeight e ψ := h
    exact AutChar.HasWeight.L_ne_zero hS he (by exact_mod_cast (Finset.mem_Icc.1 hs).1)

/-- The three factors are nonzero when the twist has weight zero and the omitted places are finite. -/
theorem twistedThreePairHeckeProduct_ne_zero {E : Type} [Field E] [CMType E]
    {allowed : Set (FinPlace E)} {t : ℕ} {bound : ℝ}
    (pairs : Option ℤˣ → ClassField.CriticalPair E allowed t bound)
    (Q : Set (FinPlace E)) (hQ : (allowed ∪ Q).Finite) {χ : AutChar E}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : χ.HasWeight 0 ψ)
    [Nonempty (InfinitePlace E)] :
    twistedThreePairHeckeProduct pairs Q χ ≠ 0 := by
  unfold twistedThreePairHeckeProduct
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ Complex.ofReal_ne_zero.2 ?_
  have h := ((pairs i).hasWeight.mul (hχ.zpow ((i.getD 1 : ℤˣ) : ℤ))).inv
  refine lValueProd_ne_zero_of_hasWeight hQ h ?_ _
  intro h0
  obtain ⟨v⟩ := ‹Nonempty (InfinitePlace E)›
  have h1 := congrFun h0 v
  have hz := (pairs i).le_negWeight v
  have hz1 := (pairs i).z_mem.1
  simp at h1
  omega

end Exchange

namespace ThetaLift.Rows

open NumberField (RingOfIntegers)

/-- A unit generates the whole integer ring, so its principal level is the full standard level. -/
private lemma _root_.UnitaryGroups.principalLevel_eq_stdLevel_of_isUnit
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {a : NumberField.RingOfIntegers E} (ha : IsUnit a) :
    principalLevel n a = stdLevel E n := by
  refine le_antisymm principalLevel_le_stdLevel fun k hk ↦ ?_
  have h_ideal : (unitModulus E).ideal = Ideal.span {a} := by
    simp [Ideal.span_singleton_eq_top.2 ha]
  exact ((unitModulus E).mem_principalLevel_iff h_ideal ⟨k, hk⟩).2 (by subsingleton)

end ThetaLift.Rows

namespace Exchange

open Additive WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}

/-- Multiplying the first-factor lift character by the carrier rank power of the
splitting character gives the twisted level character times the carrier character. -/
lemma firstFactorLiftChar_mul_upsilonU1_pow (base levelChar : AutChar E)
    (ϑ : TameChar E level) (m t k gap j : ℕ) :
    firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ j) t k j * upsilonU1 ^ m =
      levelChar.twistedPower j ϑ * carrierChar base m t k gap j := by
  apply_fun ofMul
  simp [firstFactorChar_eq, ThetaLift.liftChar_eq, ClassField.AutChar.twistedPower, carrierChar,
    ThetaLift.untwistedLiftChar_eq]
  match_scalars <;> grind

/-- The quotient in the unsigned carrier exchange is the inverse of the twisted
lift character shifted to the main evaluation point. The dimensions ensure that
the splitting-character exponents agree. -/
private lemma carrierChar_inv_div_twistedPower_mul_upsilonU1_pow (base levelChar : AutChar E)
    (ϑ : TameChar E level) (m t k gap j : ℕ)
    (hm : Even m) (ht : Odd t) (hsize : 11 * m + 1 ≤ t) :
    (carrierChar base m t k gap j)⁻¹ / levelChar.twistedPower j ϑ *
        upsilonU1 ^ (2 * m + m + mainPairPoint m k) =
      ϑ.toAutChar⁻¹ / (ThetaLift.untwistedLiftChar base levelChar gap j *
        upsilonU1 ^ (j + (t - 11 * m - 1) / 2)) := by
  apply_fun ofMul
  simp [ClassField.AutChar.twistedPower, carrierChar, ThetaLift.untwistedLiftChar_eq]
  match_scalars <;>
    obtain ⟨u, hu⟩ := hm <;>
    obtain ⟨v, hv⟩ := ht <;>
    simp only [mainPairPoint, firstFactorCharExp_eq]; omega

end Exchange

namespace Exchange

open Matrix ThetaLift.Rows

variable {E R a n : Type} [Field E] [CMType E] [WeilData E] [CommRing R]
  [Fintype a] [DecidableEq a] [Fintype n] {M : Modulus E}

/-- Right multiplication by an invertible matrix permutes the summands of the
averaged trace character. -/
private lemma averagedTraceChar_mul_right (reduce : R →+* M.ResidueRing)
    (Λ : Matrix a n M.ResidueRing) (x : Matrix n a R) (γ : GL a R) :
    averagedTraceChar reduce Λ (x * γ.val) = averagedTraceChar reduce Λ x := by
  unfold averagedTraceChar
  refine Finset.sum_equiv (.mulLeft (γ.map reduce)) (by simp) ?_
  intro δ _
  rw [Matrix.map_mul (f := reduce)]
  simp [Matrix.mul_assoc]

/-- A matrix fixing the rows of the trace datum after reduction leaves the
averaged trace character invariant under left multiplication. -/
private lemma averagedTraceChar_mul_left_of_fixed (reduce : R →+* M.ResidueRing)
    (Λ : Matrix a n M.ResidueRing) (x : Matrix n a R) (A : Matrix n n R)
    (h_fixed : Λ * A.map reduce = Λ) :
    averagedTraceChar reduce Λ (A * x) = averagedTraceChar reduce Λ x := by
  simp [averagedTraceChar, traceChar, Matrix.map_mul (f := reduce),
    Matrix.mul_assoc, trace_mul_comm (A.map reduce), h_fixed]

end Exchange

namespace Exchange

open Matrix

/-- The regrouping leaves the original signs on the first summand, then places the
negative and positive padding in their respective blocks. -/
private lemma regroupEquiv_preserves_padSigns {n : Type} (m j : ℕ) (s : n → ℤˣ) :
    ((1 : CarrierIndex m → ℤˣ) ⊕ᵥ (padSigns m j s ⊕ᵥ (1 : FlatIndex m → ℤˣ))) ∘
        regroupEquiv n m j =
      s ⊕ᵥ ((-1 : Fin j → ℤˣ) ⊕ᵥ (1 : AddedIndex m j → ℤˣ)) := by
  ext1 (_ | _ | _ | _ | _) <;> rfl

/-- Regrouping the carrier, padded space and definite block gives the three
spaces of the factorized kernel. -/
private lemma reindex_carrierPadSpace_eq
    {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (m j : ℕ) :
    ((stdSpace E (CarrierIndex m)).sum ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m)))).reindex
        (regroupEquiv n m j).symm (regroupEquiv_preserves_padSigns m j s) =
      V.sum ((stdSpace E (Fin j)).neg.sum (stdSpace E (AddedIndex m j))) := by
  ext1
  simp [GeneralLinearGroup.ext_iff, Space.reindex, Space.sum, regroupEquiv, Matrix.one_apply]

/-- Regrouping the product point orders the factors as the original point,
the identity on the negative padding, and the added definite point. -/
private lemma reindex_carrierPadPoint_eq
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (m j : ℕ) (g : G E s)
    (h' : Gf E (CarrierIndex m)) (rowRep : Gf E (FlatIndex m)) :
    G.reindex (regroupEquiv n m j).symm (regroupEquiv_preserves_padSigns m j s)
        (G.sum ((1, h'), G.sum (G.sum (g, 1), (1, rowRep)))) =
      G.sum (g, G.sum ((1 : G E (-1 : Fin j → ℤˣ)),
        ((1, U.blockSumOne (1, U.blockSumOne (rowRep, h'))) : G E (1 : AddedIndex m j → ℤˣ)))) := by
  apply G.ext_adeleMatrix
  simp [← ext_iff, Prod.ext_iff, funext_iff, MatrixAlgebra.U.sum, regroupEquiv, Matrix.one_apply]
  aesop (add simp regroupEquiv)

open Fintype Finset in
/-- Under the regrouping, the datum cut out by the fixed columns is the product of the
row datum, the negative padding point mass, and the added-space trace datum. -/
private lemma rowStabilizerProductDatum_regroup_eq
    {E n c : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (𝔪 𝔫 : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔫.ResidueRing)
    (χ : MulChar 𝔪.ResidueRing ℂ)
    (w : Matrix c (FirstFactorIndex n m j) 𝔫.ResidueRing)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔫.ResidueRing)
    (x : Matrix (FirstFactorIndex n m j) (n ⊕ Fin j ⊕ AddedIndex m j) 𝔪.ResidueRing) :
    rowStabilizerProductDatum χ reduce w (.trans .inl .inl) (averagedTraceChar reduce Λ)
        (x.submatrix id (regroupEquiv n m j).symm) =
      columnDatum χ reduce w (.trans .inl .inl) x.toCols₁ *
        if x.toCols₂.toCols₁ = inclMatrix 𝔪.ResidueRing (Sum.inl ∘ Sum.inr ∘ Sum.inl) then
          addedDatum (n := n) m j 𝔪 𝔫 reduce Λ x.toCols₂.toCols₂
        else 0 := by
  classical
  let e : n ↪ FirstFactorIndex n m j := .trans .inl .inl
  let y := x.submatrix id (regroupEquiv n m j).symm
  have h_cols : FixesColsOff e y.toCols₂ ↔
      x.toCols₂.toCols₁ = inclMatrix 𝔪.ResidueRing (Sum.inl ∘ Sum.inr ∘ Sum.inl) ∧
      x.toCols₂.toCols₂.submatrix id (Sum.map id Sum.inl) =
        inclMatrix 𝔪.ResidueRing (.map (Sum.inr ∘ Sum.inr) id) := by
    simp [e, y, ← ext_iff, Matrix.mul_apply, forall_and, Matrix.one_apply, regroupEquiv, -sum_sum_type]
    tauto
  by_cases hf : FixesColsOff e y.toCols₂
  · obtain ⟨h_negative, h_added⟩ := h_cols.1 hf
    have h_rows : y.toCols₂.submatrix id e = x.toCols₁ := by
      ext a b
      rfl
    have h_carrier : y.toCols₁ = x.toCols₂.toCols₂.toCols₂.toCols₂ := by
      ext a b
      rfl
    rw [rowStabilizerProductDatum, ite_eq_left hf, h_rows, h_carrier, ite_eq_left h_negative]
    simp [addedDatum, averagedTraceChar, h_added]
    exact Or.inl rfl
  · rw [rowStabilizerProductDatum, ite_eq_right hf, mul_zero]
    simp [addedDatum, ← ite_and, mt h_cols.2 hf]

end Exchange

namespace Exchange

open Function Fintype Matrix Rows WeilData Sum

/-- The signed block polynomial for the chosen rows splits into the padded minors
and the determinants from the class representative. The signed enumeration
locates the negative minor and the unit rows for the positive minors. -/
private lemma signedBlockDeterminantPoly_constantRows {E R : Type} [Field E] [CMType E]
    [Fintype R] {r m j k extra : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m)
    (columnCount : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) :
    signedBlockDeterminantPoly (.refl (Fin (2 * m) ⊕ Fin m))
        (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank)
        (Exchange.constantRows m j (positiveRankAt k j) columnCount rows Y) =
      renameRowsCols inr id (carrierTracePolynomial
        (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
          (fun h : Fin (positiveRankAt k j) ↦
            paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
          (fun τ ↦ card (Exchange.DetIndex (fun h : Fin (positiveRankAt k j) ↦ columnCount τ h) extra) +
            card (FirstFactorIndex R m j) + m)
          (fun τ h ↦ columnCount τ h))
        (carrierClassMinorProduct (m := m) rows Y)) := by
  simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, signedBlockDeterminantPoly,
    carrierTracePolynomial, carrierClassMinorProduct, pairedDetProd, variableMinor,
    ← mul_assoc, paddedMinorProd, prod_sigma, AlgHom.map_det, Matrix.map,
    ← Finset.prod_mul_distrib, paddedNegativeRow, Exchange.constantRows, regroupEquiv]
  congr! 4
  · simp only [positiveRankAt] at h_rank ⊢
    omega
  · rw [← Fin.prod_const]
    congr!
    aesop (add simp [Matrix.mul_apply, inclMatrix, constantRowUnitColumn, paddedPositiveRow,
      Matrix.one_apply])
  · simp [← ext_iff, Matrix.mul_apply]

end Exchange

namespace Exchange

/-- The carrier character has trivial tame part. Its product with a tame
weight-zero character therefore has the same residue character. The determinant
count relation expresses the resulting weight as the chain length minus that
count. -/
lemma isTameFor_mul_carrierChar_of_detCount {E : Type} [Field E] [CMType E] [WeilData E]
    {M : Modulus E} {base α : AutChar E} {χ : MulChar M.ResidueRing ℂ}
    {w₀ w count : NumberField.InfinitePlace E → ℕ} (m t k gap j : ℕ)
    (h_tame : IsTameFor M α 0 χ)
    (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    (h_lift : ∀ τ, w τ = w₀ τ + j * gap)
    (h_count : ∀ τ, count τ + firstFactorCharExp t k j = w τ) :
    IsTameFor M (α * carrierChar base m t k gap j) (fun τ ↦ (m : ℤ) - count τ) χ := by
  have h_weight : (fun τ : NumberField.InfinitePlace E ↦ (m : ℤ) - count τ) =
      0 + fun τ : NumberField.InfinitePlace E ↦ ↑(m + firstFactorCharExp t k j) - (w τ : ℤ) := by
    funext τ
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Nat.cast_add]
    have h := h_count τ
    omega
  rw [h_weight]
  exact h_tame.mul (carrierChar_hasWeight m t k gap j h_base h_lift)

end Exchange

namespace Exchange

open WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}

/-- Write the inverse of the twisted level character times the splitting power
as the inverse twist divided by the positive-sign pair's character. -/
private lemma twistedPower_inv_mul_upsilonU1_pow (χ : AutChar E) (ϑ : TameChar E level) (j n : ℕ) :
    (χ.twistedPower j ϑ)⁻¹ * upsilonU1 ^ n = ϑ.toAutChar⁻¹ / ((upsilonU1 ^ n)⁻¹ * χ ^ j) := by
  rw [ClassField.AutChar.twistedPower, div_eq_mul_inv ϑ.toAutChar⁻¹, _root_.mul_inv_rev,
    _root_.mul_inv_rev, inv_inv, mul_assoc]

/-- Write the twisted level character times the splitting power as the twist
divided by the negative-sign pair's character. -/
private lemma twistedPower_mul_upsilonU1_pow (χ : AutChar E) (ϑ : TameChar E level) (j n : ℕ) :
    χ.twistedPower j ϑ * upsilonU1 ^ n = ϑ.toAutChar / ((upsilonU1 ^ n)⁻¹ / χ ^ j) := by
  rw [ClassField.AutChar.twistedPower, div_eq_mul_inv ϑ.toAutChar, inv_div,
    div_inv_eq_mul, mul_left_comm, mul_assoc]

/-- The Hecke values of the three twisted pairs are the factors in the norms of
the three exchange coefficients. -/
private lemma prod_lValueProd_exchangeCharacters
    (S : Set (FinPlace E)) (base levelChar : AutChar E) (ϑ : TameChar E level)
    (m t k gap j : ℕ) (hm : Even m) (ht : Odd t) (h_size : 11 * m + 1 ≤ t) :
    let ν (i : Option ℤˣ) := i.elim
      (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
      (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j))
    let z (i : Option ℤˣ) := i.elim (mainPairPoint m k) (signPoint m)
    (∏ i : Option ℤˣ, (lValueProd S
      (ν i * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (z i) : ℂ)) =
      (lValueProd S
        ((levelChar.twistedPower j ϑ * carrierChar base m t k gap j)⁻¹ *
          upsilonU1 ^ (Fintype.card (CarrierIndex m) + mainPairPoint m k))
        (mainPairPoint m k) : ℂ) *
      ((lValueProd S ((levelChar.twistedPower j ϑ)⁻¹ * upsilonU1 ^ m) m : ℂ) *
        (lValueProd S (levelChar.twistedPower j ϑ * upsilonU1 ^ (m / 2)) (m / 2) : ℂ)) := by
  have h_main :
      (levelChar.twistedPower j ϑ * carrierChar base m t k gap j)⁻¹ *
          upsilonU1 ^ (Fintype.card (CarrierIndex m) + mainPairPoint m k) =
        (ThetaLift.untwistedLiftChar base levelChar gap j *
          upsilonU1 ^ (j + (t - 11 * m - 1) / 2) * ϑ.toAutChar)⁻¹ := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, _root_.mul_inv_rev,
      ← div_eq_mul_inv, carrierChar_inv_div_twistedPower_mul_upsilonU1_pow base levelChar ϑ m t k gap j hm ht h_size]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  dsimp only
  rw [h_main, twistedPower_inv_mul_upsilonU1_pow, twistedPower_mul_upsilonU1_pow]
  simp [Fintype.prod_option, UnitsInt.univ, signPoint, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]

/-- The third exchange combines its reciprocal scale with the carrier scale
and divides by the number of residue general linear group elements. -/
def thirdExchangeFactor (N : ℕ) (κ ζ c₁₂ : ℂ) : ℂ :=
  κ / ζ * (c₁₂ / N)

private lemma thirdExchangeFactor_eq (N : ℕ) (κ ζ c₁₂ : ℂ) :
    thirdExchangeFactor N κ ζ c₁₂ = κ / ζ * (c₁₂ / N) := rfl

/-- The squared norm of the third exchange factor is the reciprocal of the
product of the Hecke values of the three exchanged pairs, up to the indicated constant. -/
private lemma norm_thirdExchangeFactor_sq
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (S : Set (FinPlace E)) (base levelChar : AutChar E) (ϑ : TameChar E level)
    (m t k gap j : ℕ) (hm : Even m) (ht : Odd t) (h_rank : 11 * m + 1 ≤ t)
    (N : ℕ) (κ ζ c₁₂ : ℂ) (K C : ℝ)
    (h_carrier : ‖c₁₂‖ ^ 2 = C /
      (lValueProd S ((levelChar.twistedPower j ϑ)⁻¹ * upsilonU1 ^ m) m *
        lValueProd S (levelChar.twistedPower j ϑ * upsilonU1 ^ (m / 2)) (m / 2)))
    (h_exchange : ‖ζ‖ ^ 2 = K * lValueProd S
      ((levelChar.twistedPower j ϑ * carrierChar base m t k gap j)⁻¹ *
        upsilonU1 ^ (Fintype.card (CarrierIndex m) + mainPairPoint m k)) (mainPairPoint m k)) :
    let ν (i : Option ℤˣ) := i.elim
      (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
      (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j))
    let z (i : Option ℤˣ) := i.elim (mainPairPoint m k) (signPoint m)
    (‖thirdExchangeFactor N κ ζ c₁₂‖ : ℂ) ^ 2 =
      ((‖κ‖ ^ 2 / K : ℝ) : ℂ) * ((C : ℂ) / N ^ 2) /
        ∏ i : Option ℤˣ, (lValueProd S (ν i * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (z i) : ℂ) := by
  dsimp only
  rw [prod_lValueProd_exchangeCharacters S base levelChar ϑ m t k gap j hm ht h_rank]
  simp [thirdExchangeFactor_eq, mul_pow, ← Complex.ofReal_pow,
    h_carrier, h_exchange, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end Exchange

namespace Exchange

open NumberField Matrix Ideal.Quotient Space ThetaLift.Rows

/-- Dividing the exchange coefficient by the number of right translates removes the
trace average and gives the integral with the original trace character. -/
private lemma div_card_mul_stdClassSum_eq_integral_traceChar
    {E n b : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 𝔪' : Modulus E}
    (V : Space E b t) (W : Space E n s) {a β γ : AutChar E}
    (h_nonempty : Nonempty 𝔪'.places) (h_le : 𝔪'.ideal ≤ 𝔪.ideal)
    {weight : InfinitePlace E → ℤ} (hγ : γ.HasWeight weight 1)
    {χ : MulChar 𝔪'.ResidueRing ℂ} {coef : Gf E b → ℂ} {F : G E t → ℂ}
    (h_rapid : F ∈ rapidOfLevel V 1)
    {c₀ : ℂ} (h_carrier : ∀ x : G E t, c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦
      coef h' * modKernelStdSpace V a β 𝔪' (fun y : Matrix b b 𝔪'.ResidueRing ↦ χ y.det) 1 x h') = F x)
    (Λ : Matrix b n 𝔪.ResidueRing)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪'.ResidueRing → ℂ) → Gf E b → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪'.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪'.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ → ∀ h' : Gf E b,
      c * stdClassSum (stdLevel E n) (K Φ h') =
        ∫ x : G E t, modKernel V ((stdSpace E b).sum W) a (β * γ) 𝔪' Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V.quotMeasure) :
    c * (c₀ / Fintype.card (GL b 𝔪.ResidueRing)) *
        stdClassSum (stdLevel E b) (fun h' ↦ coef h' * stdClassSum (stdLevel E n) (K
          (fun x ↦ χ x.toCols₂.det *
            averagedTraceChar (factor h_le) Λ (x.toCols₂⁻¹ * x.toCols₁)) h')) =
      ∫ x : G E t, F x * modKernel V W a γ 𝔪 (traceChar Λ) P x g ∂V.quotMeasure := by
  have h_sum := mul_stdClassSum_eq_integral_mul_modKernel V W h_nonempty h_carrier
    (averagedTraceChar_mul_right (factor h_le) Λ) h_exchange
  rw [mem_rapidOfLevel_iff, UnitaryGroups.principalLevel_eq_stdLevel_of_isUnit isUnit_one] at h_rapid
  obtain ⟨h_decay, h_level⟩ := h_rapid
  have h_integral := integral_mul_modKernel_sum_translates V W (a := a)
    hγ h_decay h_level h_le (traceChar Λ) P g
  have h_card : (Fintype.card (GL b 𝔪.ResidueRing) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← mul_div_assoc, div_mul_eq_mul_div, h_sum.trans h_integral, mul_div_cancel_left₀ _ h_card]

open Fock in
/-- Averaging the trace character of a linear combination of the rows preserves
invariance under their stabilizer, so the class sum can be taken at that level. -/
private lemma stdClassSum_rowStabilizer_averagedTraceChar_eq
    {E n b r c : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    [Fintype c] {𝔪 𝔫 : Modulus E} {ε : n ⊕ b → ℤˣ} {α β : AutChar E} {γ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × (n ⊕ b)) ℂ} {g : G E ε} {W : Space E (n ⊕ b) ε}
    (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := ε) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns ε 1)) P) = polyVector (realSigns E (homSigns ε 1)) P)
    (reduce : 𝔪.ResidueRing →+* 𝔫.ResidueRing) (w : Matrix c b 𝔫.ResidueRing) (e : r ↪ b)
    {Λ : Matrix n b 𝔫.ResidueRing} {u : Matrix n c 𝔫.ResidueRing} (hΛ : u * w = Λ) :
    stdClassSum (𝔪.levelOfSubgroup (rowStabilizer reduce w e))
      (modKernelStdSpace W α β 𝔪
        (rowStabilizerProductDatum χ reduce w e (averagedTraceChar reduce Λ)) P g) =
    stdClassSum (stdLevel E b) (modKernelStdSpace W α β 𝔪
      (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * averagedTraceChar reduce Λ (x.toCols₂⁻¹ * x.toCols₁)) P g) := by
  refine stdClassSum_rowStabilizer_eq hα hP reduce w e fun A hA y ↦ ?_
  refine averagedTraceChar_mul_left_of_fixed reduce Λ y A.val ?_
  rw [← hΛ, Matrix.mul_assoc, hA.2]

/-- The third exchange kernel on the carrier, the padded original space and the
last definite summand, evaluated at the indicated block point. -/
def thirdExchangeKernel
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (m j : ℕ) (a b : AutChar E)
    (𝔪 : Modulus E)
    (Ψ : Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ)
    (p : MvPolynomial (NumberField.InfinitePlace E × FirstFactorIndex n m j ×
      (CarrierIndex m ⊕ FirstFactorIndex n m j)) ℂ)
    (g : G E s) (rowRep : Gf E (FlatIndex m))
    (h' : Gf E (CarrierIndex m)) (h : Gf E (FirstFactorIndex n m j)) : ℂ :=
  modKernelStdSpace ((stdSpace E (CarrierIndex m)).sum
    ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m)))) a b 𝔪 Ψ p
    (.sum ((1, h'), G.sum (G.sum (g, 1), (1, rowRep)))) h

/-- The carrier-weighted double class sum with the averaged trace datum. -/
def thirdExchangeLeftSide
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (χ : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
    (ψ : MulChar 𝔪.ResidueRing ℂ)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (K : (Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ) →
      Gf E (CarrierIndex m) → Gf E (FirstFactorIndex n m j) → ℂ) : ℂ :=
  stdClassSum (stdLevel E (CarrierIndex m)) fun h' ↦ ThetaLift.Rows.carrierCoeff m χ h' *
    stdClassSum (stdLevel E (FirstFactorIndex n m j))
      (K (fun x ↦ ψ x.toCols₂.det *
        averagedTraceChar reduce Λ (x.toCols₂⁻¹ * x.toCols₁)) h')

/-- After changing the level at each carrier point, interchange the class sums
and evaluate the carrier sum on the product datum. -/
private lemma thirdExchangeLeftSide_eq_stdClassSum_of_productDatum
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (χ : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
    (ψ : MulChar 𝔪.ResidueRing ℂ)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (K : (Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ) →
      Gf E (CarrierIndex m) → Gf E (FirstFactorIndex n m j) → ℂ)
    (J : Subgroup (Gf E (FirstFactorIndex n m j)))
    [HasFiniteType (stdRatPoints (E := E) (n := FirstFactorIndex n m j)) J]
    (datum : Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ)
    (F : Gf E (FirstFactorIndex n m j) → ℂ)
    (h_row : ∀ h', stdClassSum (stdLevel E (FirstFactorIndex n m j))
      (K (fun x ↦ ψ x.toCols₂.det * averagedTraceChar reduce Λ (x.toCols₂⁻¹ * x.toCols₁)) h') =
        stdClassSum J (K datum h'))
    (h_product : ∀ h, stdClassSum (stdLevel E (CarrierIndex m)) (fun h' ↦
      ThetaLift.Rows.carrierCoeff m χ h' * K datum h' h) = F h) :
    thirdExchangeLeftSide m j χ 𝔪 𝔪₀ reduce ψ Λ K = stdClassSum J F := by
  unfold thirdExchangeLeftSide
  refine (congrArg (stdClassSum (stdLevel E (CarrierIndex m)))
    (funext fun h' ↦ congrArg (ThetaLift.Rows.carrierCoeff m χ h' * ·) (h_row h'))).trans ?_
  simp_rw [mul_classSum, classSum_comm (G := Gf E (CarrierIndex m)), h_product]

/-- A level modulus has precisely the places chosen for the level and the twist. -/
private lemma levelModulus_places_eq_union
    {E : Type} [Field E] [CMType E] {level : ℕ} (ϑ : Twist E level)
    (S : LevelPlaces E) {allowed : Set (FinPlace E)}
    (h_chosen : Set.range S.chosenPlace = allowed)
    (h_twist : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E))) (e : ℕ) [NeZero e] :
    (S.levelModulus e).places = allowed ∪ (ϑ.Q : Set (FinPlace E)) := by
  rw [Rows.places_levelModulus, ← h_chosen, ← h_twist]
  ext x
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩

/-- The chosen places and the twist places are disjoint by injectivity of the level family. -/
private lemma levelPlaces_chosen_disjoint_twist
    {E : Type} [Field E] [CMType E] {level : ℕ} (ϑ : Twist E level)
    (S : LevelPlaces E) {allowed : Set (FinPlace E)}
    (h_chosen : Set.range S.chosenPlace = allowed)
    (h_twist : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E))) :
    Disjoint allowed (ϑ.Q : Set (FinPlace E)) := by
  rw [← h_chosen, ← h_twist]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨i, rfl⟩ ⟨i', hi'⟩
  have h_eq : S.placeAt (.inr i') = S.placeAt (.inl i) := hi'
  exact Sum.inl_ne_inr (S.apart.injective h_eq).symm

/-- The chosen places and the twist support are disjoint in a level family.
They give the full tame support of the twisted power. -/
lemma isTameFor_twistedPower_levelModulus
    {E : Type} [Field E] [CMType E] {level : ℕ}
    {χ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {allowed : Set (FinPlace E)} (j : ℕ) (ϑ : Twist E level)
    (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (h_chosen : Set.range S.chosenPlace = allowed)
    (h_twist : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E)))
    (e : ℕ) [NeZero e] (hχ : χ.HasWeight 0 ψ)
    (h_support : ∀ w, (ψ ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed) :
    IsTameFor (S.levelModulus e) (χ.twistedPower j ϑ.toTameChar) 0
      ((S.levelModulus e).charOfTamePart (ThetaLift.liftTamePart ψ ϑ.toTameChar j)) := by
  exact isTameFor_twistedPower j ϑ (S.levelModulus e) hχ
    (levelModulus_places_eq_union ϑ S h_chosen h_twist e)
    (S.nonempty_levelModulus_places e true) h_support
    (levelPlaces_chosen_disjoint_twist ϑ S h_chosen h_twist)

open Fintype WeilData in
/-- Regroup the carrier and the two padded blocks, then sum over the carrier.
The products in the datum and in the Weyl expansion are the corresponding factors of the kernel. -/
private lemma stdClassSum_thirdExchangeKernel_productDatum_of_renaming
    {E n a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : Space E n s) (m j : ℕ) (ν χ : AutChar E)
    (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing) (ψ : MulChar 𝔪.ResidueRing ℂ)
    (w : Matrix a (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (rowRep : Gf E (FlatIndex m))
    (κ : InfinitePlace E → ℕ → ℕ) (number : n → ℕ)
    (ζ : WeylIndexFamily (fun _ : InfinitePlace E ↦ FirstFactorIndex n m j) κ →
      MvPolynomial (InfinitePlace E × FirstFactorIndex n m j × AddedIndex m j) ℂ)
    (P : MvPolynomial (InfinitePlace E × FirstFactorIndex n m j ×
      (CarrierIndex m ⊕ FirstFactorIndex n m j)) ℂ)
    (h_neg : negCount s + j = m)
    (h_poly : renameRowsCols id (regroupEquiv n m j).symm P =
      ∑ l : WeylIndexFamily (fun _ : InfinitePlace E ↦ FirstFactorIndex n m j) κ,
        renameRowsCols id Sum.inl (letterPoly s number 1 κ (Pi.single l 1)) *
          renameRowsCols id (Sum.inr ∘ Sum.inr) (ζ l))
    (g : G E s) (h : Gf E (FirstFactorIndex n m j)) :
    stdClassSum (stdLevel E (CarrierIndex m)) (fun h' ↦ ThetaLift.Rows.carrierCoeff m χ h' *
      thirdExchangeKernel V m j (ν * upsilonU1 ^ m) ν 𝔪
        (rowStabilizerProductDatum ψ reduce w (.trans .inl .inl) (averagedTraceChar reduce Λ)) P g rowRep h' h) =
      modKernelStdSpace V (upsilonU1 ^ negCount s) ν 𝔪 (columnDatum ψ reduce w (.trans .inl .inl))
        (letterPoly s number 1 κ (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep ζ h)) g h := by
  rw [pi_eq_sum_univ' (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep ζ h),
    modKernelStdSpace, ← modKernelBilin_apply]
  simp [thirdExchangeKernel, leftSideSeries, modKernelStdSpace, mul_classSum,
    ← classSum_sum, mul_left_comm (modKernel ..), mul_assoc, -mul_ite, ← Finset.mul_sum,
    mul_comm (modKernel (.sum ..) ..), ← modKernel_sum_left, Pi.single_apply]
  congr! with h'
  have h_sign := regroupEquiv_preserves_padSigns m j s
  refine (modKernel_reindex (regroupEquiv n m j).symm h_sign (.refl _) rfl _ _ _ _).symm.trans ?_
  simp only [← modKernelBilin_apply, ← map_sum]
  simp only [modKernelBilin_apply]
  congr! 1
  · exact reindex_carrierPadSpace_eq V m j
  · rw [← h_neg, pow_add]
    ac_rfl
  · exact funext fun x ↦ rowStabilizerProductDatum_regroup_eq m j 𝔪 𝔪₀ reduce ψ w Λ x
  · exact reindex_carrierPadPoint_eq m j g h' rowRep

open Fintype Fock NumberField Rows WeilData in
/-- The carrier-weighted third exchange is a class sum of the letter-polynomial
kernel at the level fixing the rows. The stacked determinants give both the
invariance needed for the change of level and the Weyl expansion of the kernel. -/
theorem thirdExchangeLeftSide_eq_classSum_of_targetParameter
    {E n c l : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype c] [Fintype l]
    {s : n → ℤˣ} (V : Space E n s) {m j k t halfGap : ℕ}
    (χ ν : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
    (ψ : MulChar 𝔪.ResidueRing ℂ)
    (w : Matrix c (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    {u : Matrix (CarrierIndex m) c 𝔪₀.ResidueRing} (hΛ : u * w = Λ)
    (rowRep : Gf E (FlatIndex m))
    (weight : InfinitePlace E → ℕ)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (σ : (Fin (positiveRankAt k j) ⊕ AddedIndex m j) ⊕ l ≃ CarrierIndex m ⊕ FirstFactorIndex n m j)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card (FirstFactorIndex n m j))
    (h_neg : negCount s + j = m)
    (h_sign : (1 : CarrierIndex m → ℤˣ) ⊕ᵥ (padSigns m j s ⊕ᵥ (1 : FlatIndex m → ℤˣ)) =
      blockSigns σ)
    (number : n → ℕ) (pick : Fin (positiveRankAt k j) → n)
    (h_number : ∀ (q : Fin (positiveRankAt k j)) a, s a = 1 ∧ number a = q ↔ a = pick q)
    (h_rename : (regroupEquiv n m j).symm ∘ σ ∘ Sum.inl = (Sum.inl ∘ pick ⊕ᵥ (Sum.inr ∘ Sum.inr)))
    (g : G E s) :
    let cols (τ : InfinitePlace E) :=
      SchurModule.positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
        ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)
    let p := positiveRankAt k j
    let M := constantRows m j p cols rows Y
    let P := renameRowsCols id (σ ∘ Sum.inl) (stackedDetProd order M)
    let K := fun Ψ ↦ thirdExchangeKernel V m j (ν * upsilonU1 ^ m) ν 𝔪 Ψ P g rowRep
    let ζ := stackedDetProdCoords cols order M
    IsTameFor 𝔪 (ν * upsilonU1 ^ m)
      (fun τ ↦ (card l : ℤ) - card (DetIndex (fun i : Fin p ↦ cols τ i) (halfGap - (t + 1) / 2))) ψ →
    thirdExchangeLeftSide m j χ 𝔪 𝔪₀ reduce ψ Λ K =
      stdClassSum (𝔪.levelOfSubgroup (rowStabilizer reduce w (.trans .inl .inl)))
        (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount s) ν 𝔪
          (columnDatum ψ reduce w (.trans .inl .inl))
          (letterPoly s number 1 cols (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep ζ h)) g h) := by
  classical
  intro cols p M P K ζ h_tame
  have h_poly :
      renameRowsCols id (regroupEquiv n m j).symm P =
        ∑ i : WeylIndexFamily (fun _ : InfinitePlace E ↦ FirstFactorIndex n m j) cols,
          renameRowsCols id Sum.inl (letterPoly s number 1 cols (Pi.single i 1)) *
            renameRowsCols id (Sum.inr ∘ Sum.inr) (ζ i) := by
    simpa [P, Prod.map_comp_map, ← Function.comp_assoc, h_rename] using
      renameRowsCols_stackedDetProd_eq_sum_of_targetParameter weight rows Y order hk hj ht h_step
        h_rank s number pick h_number Sum.inl (Sum.inr ∘ Sum.inr)
  refine thirdExchangeLeftSide_eq_stdClassSum_of_productDatum m j χ 𝔪 𝔪₀ reduce ψ Λ K _
    (rowStabilizerProductDatum ψ reduce w (.trans .inl .inl) (averagedTraceChar reduce Λ))
    _ ?_ ?_
  · intro h'
    refine (stdClassSum_rowStabilizer_averagedTraceChar_eq h_tame ?_ reduce w _ hΛ).symm
    rw [h_sign]
    simpa [P] using! realPairWeil_stackedDetProd σ order rfl M 1
  · intro h
    exact stdClassSum_thirdExchangeKernel_productDatum_of_renaming V m j ν χ 𝔪 𝔪₀ reduce ψ w Λ
      rowRep cols number ζ P h_neg h_poly g h

open Fintype Rows WeilData Sum MeasureTheory in
/-- The three exchanges give a coefficient for each twist and express the
weighted third class sum as the carrier integral for every matrix and row datum. -/
lemma exists_mul_thirdExchangeLeftSide_eq_carrierTracePeriod
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap extra : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m)
    (hm : Even m) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (h_card : card (FirstFactorIndex R m j) = card (CarrierIndex m) + 2 * mainPairPoint m k)
    (h_large : 2 * card (Fin m) + 2 ≤ card (CarrierIndex m ⊕ FirstFactorIndex R m j))
    (cols : InfinitePlace E → ℕ → ℕ) (w₀ : InfinitePlace E → ℕ)
    (h_count : ∀ τ, card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra) +
      firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)}
    (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal) :
    ∃ (C : ℂ) (c : Twist E level → ℂ), ∀ ϑ,
      (‖c ϑ‖ : ℂ) ^ 2 = C / (∏ i : Option ℤˣ,
        (lValueProd ((S ϑ).levelModulus 2).places
          (i.elim
            (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
            (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j)) *
            ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (i.elim (mainPairPoint m k) (signPoint m)) : ℂ)) ∧
      ∀ (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
        (rows : InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
        (Y : Matrix (FlatIndex m) (FlatIndex m) E)
        (g : G E (signsWAt number k j)) (rowRep : Gf E (FlatIndex m)),
      c ϑ * thirdExchangeLeftSide m j (levelChar.twistedPower j ϑ.toTameChar)
          ((S ϑ).levelModulus 2) M₀ (Ideal.Quotient.factor (h_le ϑ))
          (liftResidueChar ((S ϑ).levelModulus 2) ω ϑ.toTameChar j) Λ
          (fun Ψ ↦ thirdExchangeKernel V m j
            (levelChar.twistedPower j ϑ.toTameChar * carrierChar base m t k gap j)
            (firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j)
            ((S ϑ).levelModulus 2) Ψ
            (renameRowsCols id ((signedBasisEquiv number m j (positiveRankAt k j) hj h_rank) ∘ inl)
              (stackedDetProd (positiveColumnEquiv number m j (positiveRankAt k j) h_rank)
                (constantRows m j (positiveRankAt k j) cols rows Y))) g rowRep) =
        carrierTracePeriod ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))) m
          (carrierChar base m t k gap j) M₀ (traceChar Λ)
          (paddedCarrierTracePolynomial m j k (positiveRankAt k j) extra
            (indexOfNumber number (hk.trans_le hkr)) (fun τ h ↦ cols τ h) rows Y)
          (G.sum (G.sum (g, 1), (1, rowRep))) := by
  let M (ϑ : Twist E level) := (S ϑ).levelModulus 2
  let χ (ϑ : Twist E level) := levelChar.twistedPower j ϑ.toTameChar
  let ν (ϑ : Twist E level) :=
    firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
  let ψ (ϑ : Twist E level) := liftResidueChar (M ϑ) ω ϑ.toTameChar j
  let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
  let carrier := signedSpace E ((1 : Fin (2 * m) → ℤˣ) ⊕ᵥ (-1 : Fin m → ℤˣ))
  obtain ⟨K₃, -, κ₃, h_exchange⟩ :=
    exists_classSum_eq_thetaIntegral_up_to_scale ((stdSpace E (CarrierIndex m)).sum W)
      (.refl _) carrier (.refl _)
      (positiveColumnEquiv number m j (positiveRankAt k j) h_rank)
      (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank)
      (padSigns_eq_blockSigns_signedBasisEquiv number hk hkr hj h_rank) h_card h_large
      (fun τ ↦ DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra)
  have h_tame (ϑ : Twist E level) : IsTameFor (M ϑ) (χ ϑ) 0 (ψ ϑ) :=
    isTameFor_twistedPower_levelModulus j ϑ (S ϑ) (h_chosen ϑ) (h_twist ϑ) 2 hχ h_support
  obtain ⟨C₁₂, c₁₂, hc₁₂⟩ := ThetaLift.Rows.exists_carrierClassSumFactor hm M χ ψ h_tame
  have h_exchange_at (ϑ : Twist E level) :=
    h_exchange (by
      simpa only [Fintype.card_fin] using
        isTameFor_mul_carrierChar_of_detCount m t k gap j (h_tame ϑ) h_base
          (fun τ ↦ rfl) h_count)
  choose ζ₃ hζ₃ hζ₃_norm h_third using h_exchange_at
  let N : ℕ := card (GL (CarrierIndex m) M₀.ResidueRing)
  refine ⟨((‖κ₃‖ ^ 2 / K₃ : ℝ) : ℂ) * ((C₁₂ : ℂ) / N ^ 2),
    fun ϑ ↦ thirdExchangeFactor N κ₃ (ζ₃ ϑ) (c₁₂ ϑ), fun ϑ ↦ ⟨?_, ?_⟩⟩
  · exact norm_thirdExchangeFactor_sq (M ϑ).places base levelChar ϑ.toTameChar m t k gap j hm ht
      h_t_rank N κ₃ (ζ₃ ϑ) (c₁₂ ϑ) K₃ C₁₂ (hc₁₂ ϑ).1 (hζ₃_norm ϑ)
  · intro Λ rows Y g rowRep
    let A := constantRows m j (positiveRankAt k j) cols rows Y
    let P := renameRowsCols id ((signedBasisEquiv number m j (positiveRankAt k j) hj h_rank) ∘ inl)
      (stackedDetProd (positiveColumnEquiv number m j (positiveRankAt k j) h_rank) A)
    have h_rapid := (carrierForm_mem_rapidOfLevel_and_isAdelicHol hm (h_tame ϑ)).1 1
    have hγ := carrierChar_hasWeight (w := fun τ ↦ w₀ τ + j * gap) m t k gap j h_base (fun τ ↦ rfl)
    simp only [thirdExchangeFactor_eq]
    refine div_card_mul_stdClassSum_eq_integral_traceChar (𝔪 := M₀) (𝔪' := M ϑ)
      (a := upsilonU1 ^ m) (g := G.sum (G.sum (g, 1), (1, rowRep))) carrier W
      (h_tame ϑ).1 (h_le ϑ) hγ h_rapid (hc₁₂ ϑ).2 Λ
      (K := fun Ψ ↦ thirdExchangeKernel V m j (χ ϑ * carrierChar base m t k gap j)
        (ν ϑ) (M ϑ) Ψ P g rowRep) fun Φ Ψ hΦΨ h' ↦ ?_
    rw [← signedBlockDeterminantPoly_constantRows number hk hkr hj h_rank cols rows Y,
      eq_div_of_mul_eq'' (firstFactorLiftChar_mul_upsilonU1_pow base levelChar ϑ.toTameChar m t k gap j)]
    exact h_third ϑ A hΦΨ (ν ϑ) _

open Fintype Rows WeilData Sum MeasureTheory in
/-- The scaled third-exchange class sum equals the integral of the carrier form
against the trace kernel. -/
lemma exists_mul_thirdExchangeLeftSide_eq_carrierIntegral
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap extra : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m)
    (hm : Even m) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (h_card : card (FirstFactorIndex R m j) = card (CarrierIndex m) + 2 * mainPairPoint m k)
    (h_large : 2 * card (Fin m) + 2 ≤ card (CarrierIndex m ⊕ FirstFactorIndex R m j))
    (cols : InfinitePlace E → ℕ → ℕ) (w₀ : InfinitePlace E → ℕ)
    (h_count : ∀ τ, card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra) +
      firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)}
    (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal) :
    let M (ϑ : Twist E level) := (S ϑ).levelModulus 2
    let χ (ϑ : Twist E level) := levelChar.twistedPower j ϑ.toTameChar
    let ν (ϑ : Twist E level) :=
      firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
    let ψ (ϑ : Twist E level) := liftResidueChar (M ϑ) ω ϑ.toTameChar j
    let η (i : Option ℤˣ) := i.elim
      (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
      (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j))
    let z (i : Option ℤˣ) := i.elim (mainPairPoint m k) (signPoint m)
    ∃ (C : ℂ) (c : Twist E level → ℂ), ∀ ϑ,
      (‖c ϑ‖ : ℂ) ^ 2 = C / (∏ i : Option ℤˣ,
        (lValueProd (M ϑ).places (η i * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (z i) : ℂ)) ∧
      ∀ (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
        (rows : InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
        (Y : Matrix (FlatIndex m) (FlatIndex m) E)
        (g : G E (signsWAt number k j)) (rowRep : Gf E (FlatIndex m)),
      let A := constantRows m j (positiveRankAt k j) cols rows Y
      let P := renameRowsCols id ((signedBasisEquiv number m j (positiveRankAt k j) hj h_rank) ∘ inl)
        (stackedDetProd (positiveColumnEquiv number m j (positiveRankAt k j) h_rank) A)
      let P₀ := carrierTracePolynomial
        (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
          (fun h : Fin (positiveRankAt k j) ↦
            paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
          (fun τ ↦ card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra) +
            card (FirstFactorIndex R m j) + m)
          (fun τ h ↦ cols τ h))
        (carrierClassMinorProduct (m := m) rows Y)
      let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
      c ϑ * thirdExchangeLeftSide m j (χ ϑ) (M ϑ) M₀ (Ideal.Quotient.factor (h_le ϑ))
        (ψ ϑ) Λ
        (fun Ψ ↦ thirdExchangeKernel V m j (χ ϑ * carrierChar base m t k gap j) (ν ϑ) (M ϑ) Ψ P g rowRep) =
      ∫ x : G E (1 ⊕ᵥ -1), carrierForm E m x *
        modKernel (signedSpace E (1 ⊕ᵥ -1)) W (upsilonU1 ^ m)
          (carrierChar base m t k gap j) M₀ (traceChar Λ) P₀ x
          (G.sum (G.sum (g, 1), (1, rowRep))) ∂(signedSpace E (1 ⊕ᵥ -1)).quotMeasure :=
  exists_mul_thirdExchangeLeftSide_eq_carrierTracePeriod (gap := gap) (extra := extra)
    number V hk hkr hj h_rank hm ht h_t_rank h_card h_large cols w₀ h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le

end Exchange
