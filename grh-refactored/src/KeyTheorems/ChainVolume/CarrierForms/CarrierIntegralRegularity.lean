module

public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.ChainVolume.CarrierForms.ExchangePairBounds
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.CarrierForms.DeterminantKernelEquivariance
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber
public import KeyTheorems.ChainVolume.CarrierForms.CarrierTraceClassSums
import all KeyTheorems.ChainVolume.CarrierForms.CarrierTraceClassSums
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# Rapid decrease and holomorphicity of the carrier trace period

At the target parameter, the trace period inherits regularity
from the carrier form and the class sum.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups ThetaLift Weil

@[expose] public section

open ChainVolume

open Rows ThetaLift.Rows

open Exchange

noncomputable section

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

open Finset Matrix Function

/-- Every Weyl vector gives holomorphic Fock data for the positive letters. The
highest vector gives the positive staircase weight, and the compact group's
action on the letter polynomials extends this to its translates. -/
private lemma polyVector_letterPoly_mem_holomorphicData_pos
    {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {O : n → ℤ} {o : n → ℕ} {l : n → ℤ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} (w : NumberField.InfinitePlace E → ℤ)
    (hO : IsPosFirstOrder s O)
    (hl : ∀ a b : n, s a = s b → O a < O b → l a < l b)
    (h_inj : l.Injective)
    (h_number : ∀ a : n, o a = #{b : n | s b = s a ∧ s a * l a < s a * l b})
    (h_cols : ∀ (τ : NumberField.InfinitePlace E) (i : ℕ), Fintype.card {a : n // s a = 1} < i → κ τ i = 0)
    (ξ : WeylIndex n' κ → ℂ) :
    Fock.polyVector (realSigns E (homSigns s (1 : n' → ℤˣ))) (letterPoly s o 1 κ ξ) ∈
      holomorphicData s 1 O (fun τ ↦ staircaseWeight n' s o (Pi.single 1 (κ τ)) (-w τ))
        (fun _ ↦ Exchange.negCount s) w := by
  refine mem_holomorphicData_of_highestVector (e' := 0) (Fock.polyVector _ ∘ₗ letterPoly _ _ _ _)
    (by simp [Injective, Fin.val_inj]) (fun y η ↦ ?_)
    (letterPoly_highestVector_mem_holomorphicData hO hl h_inj h_number _ h_cols).2
  erw [realPairWeil_fockLetters, star_mulVec]
  simp [letterPoly, weylRep, ← Matrix.mulVec_transpose, Function.comp_def, Matrix.conjTranspose_transpose]

open NumberField WeilData NumberFields.Exchange in
/-- Summing positive-letter kernels over finite adelic classes preserves
holomorphy and the positive staircase weight. -/
private lemma isAdelicHol_mul_stdClassSum_modKernelStdSpace
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {O : n → ℤ} {o : n → ℕ} {l : n → ℤ}
    {cols : InfinitePlace E → ℕ → ℕ}
    (V : Space E n s) (b : AutChar E)
    {d : InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    [b.HasWeight d ψ]
    (hO : IsPosFirstOrder s O)
    (hl : ∀ a b : n, s a = s b → O a < O b → l a < l b)
    (h_inj : l.Injective)
    (h_number : ∀ a : n, o a = #{b : n | s b = s a ∧ s a * l a < s a * l b})
    (h_cols : ∀ (τ : InfinitePlace E) (i : ℕ), Fintype.card {a : n // s a = 1} < i → cols τ i = 0)
    (M : Modulus E) (K : Subgroup (Gf E n')) [HasFiniteType stdRatPoints K]
    (Ψ : Matrix n' n M.ResidueRing → ℂ) (y : Gf E n' → WeylIndex n' cols → ℂ) (c : ℂ) :
    IsAdelicHol O (fun τ ↦ staircaseWeight n' s o (Pi.single 1 (cols τ)) (-d τ))
      (fun g ↦ c * stdClassSum K (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount s)
        b M Ψ (letterPoly s o 1 cols (y h)) g h)) := by
  let _ : (upsilonU1 ^ negCount s : AutChar E).HasWeight (fun _ ↦ negCount s) 1 :=
    WeilData.hasWeight_upsilonU1_pow _
  simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta
    (polyVector_letterPoly_mem_holomorphicData_pos d hO hl h_inj h_number h_cols _) g

/-- A scalar multiple of a class sum of theta kernels on a definite space
preserves rapid forms at the principal level of the modulus. -/
private lemma mul_scalar_stdClassSum_modKernelStdSpace_mem_rapidOfLevel
    {E I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {s : I → ℤˣ} (V : Space E I s) (a b : AutChar E) (M : Modulus E)
    {N : NumberField.RingOfIntegers E} (h_modulus : M.ideal = Ideal.span {N})
    {d : NumberField.InfinitePlace E → ℤ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [b.HasWeight d ω] (h_support : ∀ w ∉ M.places, ω w = 1)
    {F : G E s → ℂ} (h_F : F ∈ rapidOfLevel V N)
    (K : Subgroup (Gf E J)) [IsLevel K] (Ψ : Matrix J I M.ResidueRing → ℂ)
    (P : Gf E J → MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ) (c : ℂ) :
    (F * fun g ↦ c * stdClassSum K (fun h ↦ modKernelStdSpace V a b M Ψ (P h) g h)) ∈ rapidOfLevel V N := by
  simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact mul_sum_mem_rapidOfLevel fun _ ↦ mul_modKernel_mem_rapidOfLevel
    (S := V) (T := stdSpace E J) (a := a) (b := b) h_modulus h_support h_F Ψ _ _

end ThetaLift.Rows

namespace Exchange

open NumberField Matrix Ideal.Quotient Space ThetaLift.Rows

open Fintype Rows WeilData Sum Function MeasureTheory in
/-- The carrier integral is a scalar multiple of the theta class sum at the
level fixing the rows of its trace datum. -/
private lemma exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap halfGap : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj₀ : 0 < j) (hj : j ≤ m)
    (h_dim : r + 1 = k + m)
    (hm : Even m) (hk_even : Even k) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (weight w₀ : InfinitePlace E → ℕ)
    (h_count : ∀ τ, card (targetDetIndex k t halfGap j (weight τ)) +
      firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)} (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal)
    (ϑ : Twist E level)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m)) :
    ∃ c : ℂ, ∀ g : G E (signsWAt number k j),
      carrierTracePeriod ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))) m
        (carrierChar base m t k gap j) M₀ (traceChar Λ)
        (paddedCarrierTracePolynomial m j k (positiveRankAt k j) (halfGap - (t + 1) / 2)
          (indexOfNumber number (hk.trans_le hkr))
          (fun τ h ↦ targetPositiveColumnCounts k t halfGap j (weight τ) h) rows Y)
        (G.sum (G.sum (g, 1), (1, rowRep))) =
        c * stdClassSum (((S ϑ).levelModulus 2).levelOfSubgroup
          (rowStabilizer (Ideal.Quotient.factor (h_le ϑ)) Λ (.trans .inl .inl)))
          (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount (signsWAt number k j))
            (firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j)
            ((S ϑ).levelModulus 2)
            (columnDatum (liftResidueChar ((S ϑ).levelModulus 2) ω ϑ.toTameChar j)
              (Ideal.Quotient.factor (h_le ϑ)) Λ (.trans .inl .inl))
            (letterPoly (signsWAt number k j) (signedBasisNumber (signsWAt number k j) number) 1
              (fun τ ↦ targetPositiveColumnCounts k t halfGap j (weight τ))
              (leftSideSeries m j ((S ϑ).levelModulus 2) M₀ (Ideal.Quotient.factor (h_le ϑ))
                (firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j)
                (levelChar.twistedPower j ϑ.toTameChar) Λ rowRep
                (stackedDetProdCoords (fun τ ↦ targetPositiveColumnCounts k t halfGap j (weight τ))
                  (positiveColumnEquiv number m j (positiveRankAt k j) (by
                    unfold positiveRankAt
                    omega))
                  (constantRows m j (positiveRankAt k j)
                    (fun τ ↦ targetPositiveColumnCounts k t halfGap j (weight τ)) rows Y)) h)) g h) := by
  let cols (τ : InfinitePlace E) := targetPositiveColumnCounts k t halfGap j (weight τ)
  let M := (S ϑ).levelModulus 2
  let reduce := Ideal.Quotient.factor (h_le ϑ)
  let χ := levelChar.twistedPower j ϑ.toTameChar
  let ν := firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
  let ψ := liftResidueChar M ω ϑ.toTameChar j
  have rank : r + j = positiveRankAt k j + m := by
    unfold positiveRankAt
    omega
  let order := positiveColumnEquiv number m j (positiveRankAt k j) rank
  let labels := signedBasisNumber (signsWAt number k j) number
  have h_size : card R = r := (card_congr number).trans (card_fin r)
  have h_first := card_firstFactorIndex (R := R) hj
  have h_card : card (FirstFactorIndex R m j) = card (CarrierIndex m) + 2 * mainPairPoint m k := by
    simp only [h_first, h_size, card_sum, card_fin, mainPairPoint]
    have h_m := Nat.even_iff.mp hm
    have h_k := Nat.even_iff.mp hk_even
    omega
  have h_large : 2 * card (Fin m) + 2 ≤ card (CarrierIndex m ⊕ FirstFactorIndex R m j) := by
    simp only [card_sum, card_fin, h_first]
    omega
  obtain ⟨_, c, hc⟩ := exists_mul_thirdExchangeLeftSide_eq_carrierTracePeriod
    number V hk hkr hj rank hm ht h_t_rank h_card h_large cols w₀ h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le
  let σ := signedBasisEquiv number m j (positiveRankAt k j) hj rank
  let pick : Fin (positiveRankAt k j) → R := indexOfNumber number (hk.trans_le hkr) ∘ Fin.val
  have h_rename : (regroupEquiv R m j).symm ∘ σ ∘ inl =
      (inl ∘ pick ⊕ᵥ (inr ∘ inr)) :=
    regroupEquiv_symm_comp_signedBasisEquiv_comp_inl number hk hkr hj rank
  have h_number (q : Fin (positiveRankAt k j)) (a : R) :
      signsWAt number k j a = 1 ∧ labels a = q ↔ a = pick q := by
    have h_row := signsWAt_eq_one_and_number_eq_iff_eq_indexOfNumber number hk hkr hj rank a q
    by_cases hs : signsWAt number k j a = 1
    · simpa only [labels, signedBasisNumber, ite_eq_left hs, pick, Function.comp_apply] using h_row
    · simpa only [hs, false_and, pick, Function.comp_apply] using h_row
  have h_neg : negCount (signsWAt number k j) + j = m := by
    rw [negCount_signsWAt_of_rank_add_one number h_dim hj₀ hj, Nat.sub_add_cancel hj]
  have h_rank : positiveRankAt k j < card (FirstFactorIndex R m j) := by
    rw [h_first, h_size]
    omega
  have h_tame : IsTameFor M χ 0 ψ :=
    isTameFor_twistedPower_levelModulus j ϑ (S ϑ) (h_chosen ϑ) (h_twist ϑ) 2 hχ h_support
  have h_carrier := isTameFor_mul_carrierChar_of_detCount m t k gap j h_tame h_base (fun _ ↦ rfl) h_count
  have h_char : ν * upsilonU1 ^ m = χ * carrierChar base m t k gap j :=
    firstFactorLiftChar_mul_upsilonU1_pow base levelChar ϑ.toTameChar m t k gap j
  refine ⟨c ϑ, fun g ↦ ?_⟩
  have h_class := thirdExchangeLeftSide_eq_classSum_of_targetParameter
    V χ ν M M₀ reduce ψ Λ Λ (Matrix.one_mul Λ) rowRep weight rows Y order σ hk hj₀ ht
    (by omega) h_rank h_neg (padSigns_eq_blockSigns_signedBasisEquiv number hk hkr hj rank)
    labels pick h_number h_rename g
    (by simpa only [h_char, card_fin] using h_carrier)
  rw [h_char] at h_class
  have h_integral := (hc ϑ).2 Λ rows Y g rowRep
  exact h_integral.symm.trans (congrArg (c ϑ * ·) h_class)

open Fintype Rows WeilData Sum Function MeasureTheory in
/-- Multiplication by the carrier integral preserves rapid forms at the principal
level generated by the exchange modulus. -/
lemma mul_carrierIntegral_mem_rapidOfLevel_of_targetParameter
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap halfGap : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj₀ : 0 < j) (hj : j ≤ m)
    (h_dim : r + 1 = k + m)
    (hm : Even m) (hk_even : Even k) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (weight w₀ : InfinitePlace E → ℕ)
    (h_count : ∀ τ, card (targetDetIndex k t halfGap j (weight τ)) +
      firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)} (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal)
    (ϑ : Twist E level)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m))
    {N : NumberField.RingOfIntegers E} (h_modulus : ((S ϑ).levelModulus 2).ideal = Ideal.span {N})
    (F : G E (signsWAt number k j) → ℂ) (h_F : F ∈ rapidOfLevel V N) :
    (F * fun g ↦ carrierTracePeriod ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))) m
           (carrierChar base m t k gap j) M₀ (traceChar Λ)
           (paddedCarrierTracePolynomial m j k (positiveRankAt k j) (halfGap - (t + 1) / 2)
             (indexOfNumber number (hk.trans_le hkr))
            (fun τ h ↦ targetPositiveColumnCounts k t halfGap j (weight τ) h) rows Y)
           (G.sum (G.sum (g, 1), (1, rowRep)))) ∈
      rapidOfLevel V N := by
  let M := (S ϑ).levelModulus 2
  let ν := firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
  let ψ := ThetaLift.liftTamePart ω ϑ.toTameChar j
  let : ν.HasWeight _ ψ := firstFactorChar_liftChar_hasWeight h_base hχ gap t k j ϑ.toTameChar
  have h_places : M.places = allowed ∪ (ϑ.Q : Set (FinPlace E)) :=
    levelModulus_places_eq_union ϑ (S ϑ) (h_chosen ϑ) (h_twist ϑ) 2
  have h_disjoint := levelPlaces_chosen_disjoint_twist ϑ (S ϑ) (h_chosen ϑ) (h_twist ϑ)
  have h_tame (w : FinPlace E) (hw : w ∉ M.places) : ψ w = 1 := by
    by_contra h
    apply hw
    rw [h_places]
    exact (liftTamePart_ne_one_iff_mem_union j ϑ h_support h_disjoint w).1 h
  obtain ⟨c, h_period⟩ := exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter
    number V hk hkr hj₀ hj h_dim hm hk_even ht h_t_rank weight w₀ h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le ϑ Λ rows Y rowRep
  rw [funext h_period]
  exact ThetaLift.Rows.mul_scalar_stdClassSum_modKernelStdSpace_mem_rapidOfLevel (ω := ψ)
    V (upsilonU1 ^ negCount (signsWAt number k j)) ν M h_modulus h_tame h_F _ _ _ c

/-- The positive-first order using `signedBasisNumber (signsWAt number k j) number`.
This abbreviates the order used in the carrier weight conditions. -/
abbrev signsWAtPositiveFirstOrder {R : Type} {r : ℕ}
    (number : R ≃ Fin r) (k j : ℕ) : R → ℤ :=
  positiveFirstOrder (signsWAt number k j) (signedBasisNumber (signsWAt number k j) number)

open Fintype Rows WeilData Sum Function MeasureTheory Finset in
/-- The carrier integral is holomorphic of the staircase weight of its
positive columns at every infinite place. -/
lemma isAdelicHol_carrierIntegral_of_targetParameter
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap halfGap : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj₀ : 0 < j) (hj : j ≤ m)
    (h_dim : r + 1 = k + m)
    (hm : Even m) (hk_even : Even k) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (weight w₀ : InfinitePlace E → ℕ)
    (h_count : ∀ τ, card (targetDetIndex k t halfGap j (weight τ)) +
      firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)} (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal)
    (ϑ : Twist E level)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m))
    {l : R → ℤ}
    (h_order : IsPosFirstOrder (signsWAt number k j) (signsWAtPositiveFirstOrder number k j))
    (hl : ∀ a b : R, signsWAt number k j a = signsWAt number k j b →
      signsWAtPositiveFirstOrder number k j a < signsWAtPositiveFirstOrder number k j b → l a < l b)
    (h_inj : l.Injective)
    (h_number : ∀ a : R, signedBasisNumber (signsWAt number k j) number a =
      #{b : R | signsWAt number k j b = signsWAt number k j a ∧
        signsWAt number k j a * l a < signsWAt number k j a * l b})
    (h_cols_zero : ∀ (τ : InfinitePlace E) (i : ℕ),
      card {a : R // signsWAt number k j a = 1} < i →
        targetPositiveColumnCounts k t halfGap j (weight τ) i = 0) :
    IsAdelicHol (signsWAtPositiveFirstOrder number k j)
      (fun τ ↦ staircaseWeight (FirstFactorIndex R m j) (signsWAt number k j)
        (signedBasisNumber (signsWAt number k j) number)
        (Pi.single 1 (targetPositiveColumnCounts k t halfGap j (weight τ)))
        (-((firstFactorCharExp t k j : ℤ) + -((w₀ τ + j * gap : ℕ) : ℤ))))
      (fun g ↦ carrierTracePeriod ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))) m
         (carrierChar base m t k gap j) M₀ (traceChar Λ)
         (paddedCarrierTracePolynomial m j k (positiveRankAt k j) (halfGap - (t + 1) / 2)
           (indexOfNumber number (hk.trans_le hkr))
          (fun τ h ↦ targetPositiveColumnCounts k t halfGap j (weight τ) h) rows Y)
         (G.sum (G.sum (g, 1), (1, rowRep)))) := by
  let ν := firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
  let : ν.HasWeight _ _ := firstFactorChar_liftChar_hasWeight h_base hχ gap t k j ϑ.toTameChar
  obtain ⟨c, h_period⟩ := exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter
    number V hk hkr hj₀ hj h_dim hm hk_even ht h_t_rank weight w₀ h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le ϑ Λ rows Y rowRep
  rw [funext h_period]
  exact ThetaLift.Rows.isAdelicHol_mul_stdClassSum_modKernelStdSpace
    V ν h_order hl h_inj h_number h_cols_zero _ _ _ _ c

end Exchange
