module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds

/-!
# First-factor bounds from degree and denominator estimates

Upper bounds for the reflected degree, hook number and number of determinants
allow the scale and the Weyl norm to be estimated independently of the
individual columns.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries Exchange Fintype Matrix
  MatrixAlgebra NumberField NumberFields SchurModule ThetaLift ThetaLift.Rows UnitaryGroups Weil

@[expose] public section

namespace Exchange

/-- The product of the three kernel scales, the hook factor and the sign phase
is nonzero when their integer factors and the modulus parameter are nonzero. -/
theorem leftSideSeriesScaleAt_ne_zero
    {n : Type} [Fintype n] [DecidableEq n]
    (P : Parameters) (s m j d : ℕ) {δ g : ℕ} {H : ℤ}
    (hδ : δ ≠ 0) (hg : g ≠ 0) (hH : H ≠ 0) :
    leftSideSeriesScaleAt (n := n) P s m j d δ g H ≠ 0 := by
  have h_phase := (conj_modKernel_eq_mul_modKernel_neg
    (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))).1
  simp [leftSideSeriesScaleAt, modKernelScaleAt_ne_zero _ _ P hδ, hg, hH,
    ← norm_pos_iff, h_phase]

section

variable {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {m j k t halfGap width : ℕ} (g : ℕ)
  (modulus chosen : Modulus (P.E s)) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
  (ν χ : AutChar (P.E s))
  (weight : InfinitePlace (P.E s) → ℕ)
  (rows : InfinitePlace (P.E s) → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
  (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
  (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
  (x : Gf (P.E s) (FlatIndex m)) (Y : Matrix (FlatIndex m) (FlatIndex m) (P.E s))
  (h : Gf (P.E s) (FirstFactorIndex n m j))

local notation "κ" => (fun τ ↦ positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
  ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j))
local notation "degree" => reflectedColumnDegree κ (card (FirstFactorIndex n m j))
local notation "hook" => reflectedColumnHookNumber κ (card (FirstFactorIndex n m j))
local notation "series" => star (leftSideSeriesScaleAt (n := n) P s m j degree δ g hook •
  leftSideSeries m j modulus chosen reduce ν χ u x
    (stackedDetProdCoords κ order (constantRows m j (positiveRankAt k j) κ rows Y)) h)

end

end Exchange
