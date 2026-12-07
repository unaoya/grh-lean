module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.ChainVolume.ComparisonOperators.ThetaKernelIsolation
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-! # Holomorphic descent and the norms of carrier coefficients -/

open Analysis AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open Weil

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

namespace UnitaryGroups.Space

open UnitaryGroups.Rows

/-- Appending a space whose moved lattice has first minimum one cannot lower
the first minimum of the original moved lattice. -/
lemma firstMinimum_move_le_sum_of_one_le
    {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} (S : Space E n s) (T : Space E m t) (g : G E s) (h : G E t)
    (h_min : 1 ≤ (T.move h).firstMinimum) :
    (S.move g).firstMinimum ≤ ((S.sum T).move (G.sum (g, h))).firstMinimum :=
  (le_inf le_rfl ((Space.firstMinimum_le_one (V := S.move g)).trans h_min)).trans
    inf_le_firstMinimum_sum

end UnitaryGroups.Space

namespace ThetaLift.DescentPair

open NumberField Fock Finset Fintype MeasureTheory ThetaLift.Rows

/-- The conjugate of the normalized descent is holomorphic when the Fock data
of the descent pair have the indicated holomorphic weight. -/
private lemma isAdelicHol_star_normalizedDescent
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (O : DescentPair E n m) (order : n → ℤ) (u : InfinitePlace E → n → ℤ)
    {γ e : InfinitePlace E → ℤ} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight O.charW γ ψ] [AutChar.HasWeight O.charV e ψ']
    (h_hol : ∀ ξ, polyVector (realSigns E (homSigns O.signs 1)) (O.fockPoly ξ) ∈
      holomorphicData O.signs 1 order u γ e)
    (Ξ : O.FormV) :
    IsAdelicHol order u fun g ↦ star (O.normalizedDescent Ξ g) := by
  simpa [normalizedDescent, DescentPair.conjKernel, classSum, Rat.smul_def,
    ↓ finsum_eq_sum_of_fintype] using!
    fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta (h_hol _) g

/-- The fitted parameter determines the holomorphic weight of the conjugate
of a normalized descent. -/
private lemma FitsParams.isAdelicHol_star_normalizedDescent
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (τ₀ : InfinitePlace E) (Ξ : O.FormV) :
    IsAdelicHol (positiveFirstOrder O.signs O.numbering)
      (fun τ ↦ (toHCParam O.signs (-l τ)).lowestKType)
      (fun g ↦ star (O.normalizedDescent Ξ g)) := by
  let _ : O.charW.HasWeight (fun _ ↦ Exchange.negCount O.signs) 1 :=
    WeilData.hasWeight_upsilonU1_pow _
  let _ : O.charV.HasWeight (fun τ ↦ (card n / 2 : ℕ) + O.weight τ) O.tamePart :=
    O.hasWeight.hasWeight_rankTwist
  obtain ⟨⟨P, h_joint, h_top⟩, -⟩ := h_fit.exists_isJointHarmonic
  let pol := polyVector (realSigns E (homSigns O.signs 1)) ∘ₗ O.fockPoly
  refine ThetaLift.DescentPair.isAdelicHol_star_normalizedDescent O _ _ ?_ Ξ
  intro ξ
  exact mem_holomorphicData_of_highestVector pol (fun τ ↦ (h_joint τ).hasGap_row.injective)
    (realPairWeil_fockPoly O)
    (prod_mem_holomorphicData (h_fit.isPosFirstOrder_positiveFirstOrder τ₀)
      (fun τ _ _ h_sign h_order ↦ h_fit.param_lt_of_positiveFirstOrder_lt τ h_sign h_order)
      (fun τ ↦ (h_joint τ).isJointHighest) h_top).2

/-- In the stable range, the adjoint of a principal-level theta lift from
a sharp block is surjective. Hence all principal forms have holomorphic
conjugate of the fitted lowest weight. -/
lemma FitsParams.isAdelicHol_star_principalForm
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : InfinitePlace E → r → ℤ}
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (τ₀ : InfinitePlace E) (h_stable : 2 * card r < card n)
    (h_level : (∀ i j : r, O.signs i = O.signs j) ∨ Nonempty (O.levelModulus 1).places)
    (F : O.PrincipalFormW l) :
    IsAdelicHol (positiveFirstOrder O.signs O.numbering)
      (fun τ ↦ (toHCParam O.signs (-l τ)).lowestKType)
      (fun g ↦ star ((F.val : G E O.signs → ℂ) g)) := by
  let L := O.thetaLiftAtPrincipalLevel h_fit
  obtain ⟨y, hy⟩ : ∃ y : O.PrincipalFormW l, L.adjoint (L y) = F :=
    (L.adjoint ∘ₗ L).surjective_of_injective
      ((LinearMap.adjoint_comp_self_injective_iff L).mpr
        (O.thetaLiftAtPrincipalLevel_injective_of_isSharp h_fit h_stable
          (O.isSharp_blockDatum h_level))) F
  have h_descent : (F.val : G E O.signs → ℂ) = O.normalizedDescent (L y) := by
    rw [← hy]
    exact O.coe_adjoint_thetaLiftAtPrincipalLevel h_fit (L y)
  rw [h_descent]
  exact h_fit.isAdelicHol_star_normalizedDescent τ₀ (L y)

end ThetaLift.DescentPair

namespace DiscreteSeries

open NumberField Matrix MvPolynomial Norms.L2Operator Fock Prod ThetaLift.Rows

/-- By unitarity, the Fock coefficient of a nonzero polynomial is nonzero at the
identity and its norm is everywhere bounded by its norm there. -/
lemma polyMatrixCoeff_ne_zero_and_norm_le
    {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (s : n → ℤˣ) (t : m → ℤˣ) (γ e : InfinitePlace E → ℤ)
    (Q : MvPolynomial (InfinitePlace E × m × n) ℂ) (hQ : Q ≠ 0) :
    polyMatrixCoeff s t γ e Q 1 1 ≠ 0 ∧
      ∀ (h : GInf E s) (h' : GInf E t),
        ‖polyMatrixCoeff s t γ e Q h h'‖ ≤ ‖polyMatrixCoeff s t γ e Q 1 1‖ := by
  let ε := realSigns E (homSigns s t)
  let v := polyVector ε Q
  obtain ⟨_, _, _, l, h_inner, h_unitary⟩ :=
    (isUnitaryRep_detTwist (ε := ε) (f := .id _) (γ := 0) (one_mul _).ge).exists_innerProductSpace
  have h_norm :
      ‖polyMatrixCoeff s t γ e Q 1 1‖ = ‖l v‖ * ‖l v‖ := by
    simp [polyMatrixCoeff, ε, v, ← h_inner, mk_one_one, inner_self_eq_norm_sq_to_K, sq]
  have h_v : v ≠ 0 := fun h ↦ hQ (polyVector_injective (ε := ε) (h.trans (map_zero _).symm))
  have h_pos : 0 < ‖l v‖ := norm_pos_iff.mpr (by simpa using h_v)
  refine ⟨fun h ↦ ?_, fun h h' ↦ ?_⟩
  · rw [h, norm_zero] at h_norm
    exact (mul_pos h_pos h_pos).ne' h_norm.symm
  · have h_phase : ‖polyMatrixCoeff s t γ e Q h h'‖ =
        ‖inner ℂ (l v) (l (realWeil (pairHomInf (h, h')) v))‖ := by
      simp [polyMatrixCoeff, realPairWeil, v, ε, ← h_inner]
    have h_iso : ‖l (realWeil (pairHomInf (h, h')) v)‖ = ‖l v‖ := by
      simpa [ε] using h_unitary (pairHomInf (h, h')) v
    grw [h_phase, norm_inner_le_norm, h_iso, h_norm]

end DiscreteSeries

end
