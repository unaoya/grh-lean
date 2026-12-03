module

public import New.NumberTheory.Marked.MarkedPlaces
public import New.AutomorphicForm.Levels.SourceForms
public import New.Setting.Data.CyclotomicPlaceOrder

/-!
# Scaled Hecke operators at marked places

At a marked prime, the local Hecke action preserves the space of source forms.
A full mark gives zero collision sum and bounds the cost of the low columns.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

section MarkedPrimes

open Finset Parameters Real Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- Let `Λ` be a marked set of primes of `E` above `p` and `l ∈ Λ`. In the finite adelic unitary
group with basis indexed by `D.X 0`, the group `maxCompactAt (D.X 0) l` of elements of the standard
maximal compact subgroup that are trivial away from `l` and `star l` lies in `D.levelX 0`, the level
that fixes the forms of `D.SourceForm`. -/
lemma IsMarked.maxCompactAt_le_levelX (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    maxCompactAt (D.X 0) l ≤ D.levelX 0 := by
  -- Neither `l` nor its conjugate contains `piM * piN`, whose norm `M * N` is prime to `p`.
  have h_notMem (v : FinPlace D.E) (hv : ↑p ∈ v.asIdeal) : D.piM * D.piN ∉ v.asIdeal := by
    intro h_mem
    have h_norm : ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) ∈ v.asIdeal := by
      rw [Nat.cast_mul, ← piM_mul_star, ← piN_mul_star, mul_mul_mul_comm]
      exact v.asIdeal.mul_mem_right _ h_mem
    obtain ⟨-, -, h_ndvd⟩ := h.not_dvd_M_mul_N
    exact h_ndvd ((v.natCast_mem_iff_dvd hv).1 h_norm)
  have h_le : maxCompactAt (D.X 0) l ≤ principalLevel (D.X 0) (D.piM * D.piN) := by
    refine inf_supportedOn_le_principalLevel fun w hw ↦ ?_
    obtain rfl : w = l := hw
    exact ⟨h_notMem w (h.natCast_mem_asIdeal hl),
      h_notMem (star w) (by simpa [mem_star_place] using h.natCast_mem_asIdeal hl)⟩
  exact h_le.trans (D.principalLevel_le_levelX 0)

/-- The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here
`T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which
preserves `D.SourceForm`. -/
noncomputable def IsMarked.scaledHeckeOperator (h : D.IsMarked Λ) (l : Λ) :
    Module.End embValRing D.SourceForm :=
  LinearMap.restrictScalars embValRing <|
    (p : ℂ) ^ heckeScalingExponent l.1 •
      (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (h.isSplit l.2)
        (D.ceilLogLifts p)).restrict
        fun _ hv ↦
          -- a vector of level `D.levelX 0` is spherical at `l`, by
          -- `maxCompactAt_le_levelX`
          heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
            (levelSpace_anti (h.maxCompactAt_le_levelX l.2) hv) IsLevel.le hv

/-- The ordered product of the scaled Hecke operators at the marked primes. -/
noncomputable def IsMarked.scaledHeckeOperatorProduct (hΛ : D.IsMarked Λ) : Module.End embValRing D.SourceForm :=
  (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod

end MarkedPrimes

end New.Data

end
