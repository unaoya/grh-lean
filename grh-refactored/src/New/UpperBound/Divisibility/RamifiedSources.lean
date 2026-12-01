module

public import New.AutomorphicForm.RamifiedSourceForms.Integrality
public import New.Lattice.TwistedLattice
public import New.UpperBound.Divisibility.LocalDivisibility
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.NumberTheory.Size.LocalPrimeSums
public import New.AutomorphicForm.ShortForms
public import New.AutomorphicForm.Levels.SourceLevelMembership
public import New.AutomorphicForm.RamifiedSourceForms.RamificationProjection
public import New.NumberTheory.Size.PrimeLossBounds
public import Lib.CM.FormalGroup.PrimeNotation
public import Lib.GLn.Dual
public import New.YoungDiagram.RegularParameters.CompatibleDiagramBoxes
public import New.JetEstimates.Kernels.GaloisJetBounds
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Weil.DualPair.GaloisLaw
public import New.ThetaFunction.Vacuum.ShortVectors
public import New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Weil.DualPair.WeilAction
public import New.ThetaFunction.Vacuum.IntegralVacuum
public import New.YoungDiagram.LiftIndicesAndLabels
public import New.ThetaLift.LiftLawsModuloN
public import New.NumberTheory.Fields.SplitLevel.Residues
public import New.YoungDiagram.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.SourceForms
public import New.AutomorphicForm.RamifiedSourceForms.ScalarFinAtPlace
public import New.ThetaLift.ColumnLiftData
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import New.ThetaLift.LiftChains
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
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

/-- For a prime `l`, the absolute value in `ℂ_l` of `c_B = D.invGainFactor` is that of
`l ^ (-g_l)`. -/
lemma norm_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    ‖(D.invGainFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.gainExponent l) := by
  push_cast [invGainFactor]
  rw [norm_prod, prod_eq_single l, norm_zpow]
  · intro p hp hpl
    have h_coprime : l.Coprime p :=
      (Nat.coprime_primes hl.out (D.prime_of_mem_smallNonsplitPrimes_union hp)).2 hpl.symm
    rw [norm_zpow, h_coprime.norm_natCast_eq_one, one_zpow]
  · -- If `l` is not in the product, then `g_l = 0`.
    rw [notMem_union, notMem_singleton]
    rintro ⟨h_notMem, hN⟩
    have h_cases : chiK P.d l = 1 ∨ D.x₁ ≤ l :=
      chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
    simp [gainExponent, D.gain_eq_zero h_cases, D.divisibilityError_eq_zero hN h_cases]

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
