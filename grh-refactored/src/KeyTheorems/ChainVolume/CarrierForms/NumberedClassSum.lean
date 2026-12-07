module

public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges

/-!
# The third carrier exchange for numbered rows

The interval numbering fixes the signs, the positive row selector and the two
equivalences required to express the third exchange as a class sum.
-/

open AutomorphicForm ClassField DiscreteSeries Finset Fintype Matrix MatrixAlgebra NumberField
  NumberFields SchurModule ThetaLift ThetaLift.Rows UnitaryGroups Weil
open Fock NumberFields.Exchange SchurModule.Rows Weil.Exchange WeilData

@[expose] public section

namespace Exchange

section

variable {E n c : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype c] {r m j k t halfGap : ℕ}
  (rowNumber : n ≃ Fin r) (hr : r + 1 = k + m) (hk : 0 < k)
  (hjm : j ≤ m)
  (V : Space E n (signsWAt rowNumber k j))
  (χ ν : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
  (ψ : MulChar 𝔪.ResidueRing ℂ)
  (w : Matrix c (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
  (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
  (rowRep : Gf E (FlatIndex m)) (weight : InfinitePlace E → ℕ)
  (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
  (Y : Matrix (FlatIndex m) (FlatIndex m) E)

local notation "posRank" => positiveRankAt k j
local notation "rankEq" => rowRank_add_stage_eq_posRank_add_chainLength r k m j hr hk
local notation "order" => positiveColumnEquiv rowNumber m j posRank rankEq
local notation "basis" => signedBasisEquiv rowNumber m j posRank hjm rankEq
local notation "signs" => signsWAt rowNumber k j
local notation "labels" => (fun a ↦ ite (signs a = 1) (rowNumber a : ℕ) (r - 1 - rowNumber a))
local notation "cols" => (fun τ ↦ positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
  ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j))
local notation "A₀" => constantRows m j posRank cols rows Y

/-- With interval-numbered rows, the third carrier exchange is the class sum
of the letter-polynomial kernel for the corresponding signed basis. -/
theorem thirdExchangeLeftSide_eq_classSum_of_numberedRows
    {u : Matrix (CarrierIndex m) c 𝔪₀.ResidueRing} (hΛ : u * w = Λ)
    (hj : 0 < j) (ht : Odd t) (h_rank : posRank < card (FirstFactorIndex n m j))
    (g : G E signs)
    (h_tame : IsTameFor 𝔪 (ν * upsilonU1 ^ m)
      (fun τ ↦ (m : ℤ) - card (DetIndex (fun i : Fin posRank ↦ cols τ i)
        (halfGap - (t + 1) / 2))) ψ) :
    thirdExchangeLeftSide m j χ 𝔪 𝔪₀ reduce ψ Λ
      (fun Ψ ↦ thirdExchangeKernel V m j (ν * upsilonU1 ^ m) ν 𝔪 Ψ
        (renameRowsCols id (basis ∘ Sum.inl) (stackedDetProd order A₀)) g rowRep) =
      stdClassSum (𝔪.levelOfSubgroup (rowStabilizer reduce w (.trans .inl .inl)))
        (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount signs) ν 𝔪
          (columnDatum ψ reduce w (.trans .inl .inl))
          (letterPoly signs labels 1 cols
            (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep (stackedDetProdCoords cols order A₀) h)) g h) := by
  have hkr : k ≤ r := by omega
  let pick : Fin posRank → n := indexOfNumber rowNumber (hk.trans_le hkr) ∘ Fin.val
  have h_neg : negCount signs + j = m := by
    rw [negCount_signsWAt_of_rank_add_one rowNumber hr hj hjm, Nat.sub_add_cancel hjm]
  have h_number (q : Fin posRank) (a : n) : signs a = 1 ∧ labels a = q ↔ a = pick q := by
    have h_row := signsWAt_eq_one_and_number_eq_iff_eq_indexOfNumber rowNumber hk hkr hjm rankEq a q
    by_cases hs : signs a = 1
    · simpa only [hs, ite_true, pick, Function.comp_apply] using h_row
    · simpa only [hs, false_and, pick, Function.comp_apply] using h_row
  exact thirdExchangeLeftSide_eq_classSum_of_targetParameter
    V χ ν 𝔪 𝔪₀ reduce ψ w Λ hΛ rowRep weight rows Y order basis hk hj ht (by omega) h_rank h_neg
    (padSigns_eq_blockSigns_signedBasisEquiv rowNumber hk hkr hjm rankEq) labels pick h_number
    (regroupEquiv_symm_comp_signedBasisEquiv_comp_inl rowNumber hk hkr hjm rankEq) g
    (by simpa only [Fintype.card_fin] using h_tame)

end

end Exchange
