module

public import New.AutomorphicForm.RamifiedSourceForms.Integrality
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.AutomorphicForm.RamifiedSourceForms.RamificationProjection
public import New.NumberTheory.Size.PrimeLossBounds
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import New.YoungDiagram.LiftIndicesAndLabels
public import New.AutomorphicForm.SourceForms
public import New.ThetaLift.ColumnLiftData
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.YoungDiagram.Weights

/-!
# The ramified source and the local divisibility loss

The integral ramified source, its local submodule, and the rational factor obtained
from the gains and losses at the primes.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-! ### The errors in the divisibility of the composite lift -/

/-- Integral ramified forms in the local source module. -/
noncomputable def localRamifiedSourceModule (l : ℕ) [Fact l.Prime] [PadicPlace l] :
    Submodule embValRing D.SourceForm :=
  (D.IntegralSourceForm ⊓ D.RamifiedSourceForm.restrictScalars embValRing) ⊓ D.localSourceModule l

/-- Fix a prime `l` and an `l`-adic place of `ℂ`, with valuation ring `𝒪 = embValRing`. Let
`gain_l = D.gain l` be the divisibility asked of the chain of lifts at `l`, and
`err_l = D.divisibilityError l` the error allowed in it. There are `j ≤ err_l · dim_ℂ D.SourceForm`
and an `𝒪`-module `S` of source forms with two properties.
* Every finite family of integral ramified source forms is carried into `S` by a square matrix over
  `𝒪` whose determinant divides `l ^ j` (`ColengthDvd`).
* For `φ ∈ S`, the form `B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_l - err_l`: the
  `l`-adic gauge at `g` of its value at each finite adelic point `g` is at most
  `l ^ (err_l - gain_l)`.

Here `ϑ` runs over the twists whose level `ϑ.normQ` is prime to `l`, and `Ψ` over their chain data
(`IsChainDatum`), which are finitely supported coefficient functions on `D.Translations`, the tuples
of translations that define a chain of lifts. The proof now intersects the submodule from the
single-prime estimate with the integral ramified forms. -/
lemma localRamifiedSourceModule_spec (l : ℕ) [Fact l.Prime] [PadicPlace l] :
    let j := D.localSourceExponent l
    let S := D.localRamifiedSourceModule l
    j ≤ D.divisibilityError l * finrank ℂ D.SourceForm ∧
    ColengthDvd (D.IntegralSourceForm ⊓ D.RamifiedSourceForm.restrictScalars embValRing) S
      (l ^ j) ∧
    ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → l.Coprime ϑ.normQ →
      ∀ φ ∈ S, GaugeLe 1 (l ^ (D.divisibilityError l - D.gain l)) (compositeLift ϑ Ψ φ) := by
  let j := D.localSourceExponent l
  let S := D.localSourceModule l
  obtain ⟨hj, h_index, h_gauge⟩ := localSourceModule_spec (D := D) (p := l)
  let M : Submodule embValRing D.SourceForm :=
    D.IntegralSourceForm ⊓ D.RamifiedSourceForm.restrictScalars embValRing
  have h_index_inf : ColengthDvd M (M ⊓ S) (l ^ j) :=
    h_index.comap .id inf_le_left fun φ hφ_M hφ_S ↦ ⟨hφ_M, hφ_S⟩
  refine ⟨hj, h_index_inf, ?_⟩
  rintro ϑ Ψ hΨ hQ φ ⟨⟨-, h_ram⟩, hφ_S⟩
  exact h_gauge ϑ Ψ hΨ hQ φ hφ_S h_ram

/-! ### The map from source forms to target forms -/

/-- The ramified source forms `D.RamifiedSourceForm` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.RamifiedSourceForm`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.RamifiedSourceForm := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
    grw [← h_small, D.le_finrank_ramifiedSourceForm]
  rify
  linarith

end New.Data

end
