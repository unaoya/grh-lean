module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import KeyTheorems.ChainVolume.ChainDeterminants.FirstTriangleLift
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts

/-! # Rallis series after transport along the first column -/

open AutomorphicForm ClassField NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift.Exchange

open Rows

namespace ThetaLift

open DiscreteSeries Fintype NumberField SchurModule

/-- The first arrow along the row of a grid satisfies the parameter block rule.
If the added block exceeds the base rank by at least six, the target rank
also exceeds twice the source rank, as required for the point-datum Rallis formula. -/
lemma firstGridArrow_paramsCorrespond_and_rank
    {E A : Type} [Field E] [NumberField E] [Fintype A]
    {r k t m halfGap offset : ℕ} (number : A ≃ Fin r) (z : Bool)
    (weight : InfinitePlace E → ℕ)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (h_r : Odd r) (h_t : Odd t) (h_stage : offset + 1 ≤ m)
    (h_sep : 500 * (card (GridNodeIndex A t z 0 0) + card (GridNodeIndex A t z 0 1)) ^ 3 ≤
      2 * halfGap - t - 2)
    (h_tail : card A + 6 ≤ t) :
    let N j := GridNodeIndex A t z 0 j
    let signs j := gridSignsAt number k t offset z 0 j
    let params j v := gridParamAt number t offset z 0 j
      (targetParameterAt k (weight v) halfGap) (liftWeightAt (weight v) halfGap)
    let γ j v := gridWeightAt (!z) (card (N j)) (liftWeightAt (weight v) halfGap (0 + offset + 1))
    ParamsCorrespond (γ 0) (γ 1) (params 0) (params 1) (signs 0) (signs 1) ∧
      2 * card (N 0) < card (N 1) := by
  refine ⟨fun v ↦ ?_, two_mul_card_gridNodeIndex_zero_lt t h_tail z⟩
  exact isBlockRule_grid_insert_last (i := 0) (j := 0) (o := offset) (weight := weight v)
      number z h_k h_sizes h_rank h_r h_t zero_le (by omega) (.inr rfl) h_sep

end ThetaLift

namespace ThetaLift.SiegelWeil

open Fintype Modulus NumberField Space

/-- The Rallis series for a point-datum arrow on the level space, after
transport along successive isometries intertwining the source representations. -/
theorem hasSum_pointDatum_of_alongNat
    {E n B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype B] [DecidableEq B]
    {s : ℕ → n → ℤˣ} {t : n ⊕ B → ℤˣ}
    (R : ∀ j, Space E n (s j)) (i : ℕ) (T : Space E (n ⊕ B) t)
    (l : ℕ → InfinitePlace E → n → ℤ) (l' : InfinitePlace E → (n ⊕ B) → ℤ)
    (step : ∀ j, (R j).Form (FormKernel.ofHC (l j) (s j)) ≃ₗᵢ[ℂ]
      (R (j + 1)).Form (FormKernel.ofHC (l (j + 1)) (s (j + 1))))
    (h_step : ∀ j g x, step j ((R j).formRep (typeKernel (l j) (s j)) g x) =
      (R (j + 1)).formRep (typeKernel (l (j + 1)) (s (j + 1))) g (step j x))
    {γ γ' : InfinitePlace E → ℤ}
    (h_correspond : ParamsCorrespond γ γ' (l i) l' (s i) t)
    (h_rank : 2 * card n < card (n ⊕ B))
    {modulus : Modulus E} {a b : AutChar E}
    {ω ω' : ∀ w : FinPlace E, MulChar (ResField w) ℂ} [a.HasWeight γ ω] [b.HasWeight γ' ω']
    (h_places : (∀ u v : n, s i u = s i v) ∨ Nonempty modulus.places)
    (h_unramified : ∀ w : FinPlace E, w ∉ modulus.places → ω' w = 1)
    (h_arrow : IsArrow (pairThetaKer (R i) T a b) (FormKernel.ofHC (l i) (s i))
      (FormKernel.ofHC l' t) (modDatum (R i) T modulus (_root_.Exchange.pointDatum modulus.ResidueRing)
        (jointHarmonic γ γ' (l i) l' (s i) t)))
    {K : Subgroup (Gf E n)} (h_principal : modulus.levelOfSubgroup ⊥ ≤ K) (h_std : K ≤ stdLevel E n)
    (x y : (R 0).Form (FormKernel.ofHC (l 0) (s 0)))
    (hy : y ∈ levelSpace ((R 0).formRep (typeKernel (l 0) (s 0))) K) :
    let lift := formLift (pairThetaKer (R i) T a b) (FormKernel.ofHC (l i) (s i))
      (FormKernel.ofHC l' t) (modDatum (R i) T modulus (_root_.Exchange.pointDatum modulus.ResidueRing)
        (jointHarmonic γ γ' (l i) l' (s i) t))
    let row := LinearIsometryEquiv.alongNat step i
    HasSum (fun q : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ ↦
      jointHarmonicPeterssonFactor (s i) T γ γ' (l i) l' *
        (cosetTerm (card (n ⊕ B)) b modulus.places.conjClosureᶜ x y q /
          card ((n ⊕ B) × n → modulus.ResidueRing)))
      (card (GL n modulus.ResidueRing) * inner ℂ (lift (row x)) (lift (row y))) := by
  exact (pointDatum_rallis_formula_on_levelSpace h_correspond.isEdge_jointHarmonic h_rank
    h_places h_unramified h_arrow (LinearIsometryEquiv.alongNat step i)
    (fun g v ↦ LinearIsometryEquiv.alongNat_intertwines step
      (fun j ↦ (R j).formRep (typeKernel (l j) (s j))) h_step (g := g) (x := v))
    h_principal h_std y hy).2 x

end ThetaLift.SiegelWeil
