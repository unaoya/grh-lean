module

public import MainProof.Data.DescentPairOfData

public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts
public import MainProof.Data.GridPathData
public import KeyTheorems.ChainVolume.ChainDeterminants.FirstTriangleLift
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleData

/-!
# Forms at the base of a triangle and the first-edge Rallis formula

The chosen level on the lower grid and the principal level on the upper grid specify the forms
at the base. Transport them along the opposite-space isometries to each row. The first lift on that
row is injective on these forms, and its inner product is given by the Rallis formula.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

section

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

namespace AdmissibleData

/-- The level at the initial node of either standard triangle. -/
abbrev triangleCornerLevel {P : Parameters} (D : AdmissibleData P) (z : Bool) :
    Subgroup (Gf D.E (D.GridIndex z 0 0)) :=
  UnitaryGroups.cornerLevel (n := fun b ↦ D.GridIndex b 0 0) D.chosenLevel D.gridLevelGen z

section Nodes

variable {P : Parameters} (D : AdmissibleData P) (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (i n : ℕ)

/-! ### The spaces and lifts of the triangle -/

/-- The space of forms on the hermitian space `D.gridSpace i z 0 n` at position `(i, n)` of the
triangle. Their type at infinity is `typeKernel`, the product over the infinite places of the
discrete series kernels, for `D.gridParam z i 0 n`, which is twice the discrete series parameter. -/
abbrev TriangleForm : Type :=
  (D.gridSpace i z 0 n).Form (FormKernel.ofHC (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The action of the finite adelic unitary group by right translation on the forms at position
`(i, n)` of the triangle. -/
abbrev triangleRep : Representation ℂ (Gf D.E (D.GridIndex z 0 n)) (D.TriangleForm z i n) :=
  formRep (D.gridSpace i z 0 n) (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The theta lift from the forms at position `(i, n)` of the triangle to those at `(i, n + 1)`,
for the twist `ϑ`. It adds the block `n + i + 1`. Its character `gridChar ϑ (!z) (n + i)` is the
character `liftChar` of index `n + i + 1`, twisted by `ϑ ^ (n + i + 1)` if `z` is false, times a
power of `upsilonU1`. Its polynomial at infinity `gridHarmonic` is the joint harmonic for the
weights of this character and the parameters of the two nodes, not negated (flag `false`). Its
finite datum is the point datum `Exchange.pointDatum` modulo `AdmissibleData.triangleModulus`. -/
def triangleLift : D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  ThetaLift.Exchange.gridTriangleLift (k := D.k) (t := D.t) (halfGap := D.halfGap)
    D.basisNumber z D.weight (fun row col ↦ D.gridSpace row z 0 col)
    D.chiZero D.chiM ϑ.toTameChar (D.triangleModulus z ϑ) i n

/-- `D.triangleBase z` consists of the forms at the base fixed by `cornerLevel`. -/
def triangleBase : Submodule ℂ (D.TriangleForm z 0 0) :=
  ThetaLift.Exchange.gridTriangleBase (k := D.k) (t := D.t) (halfGap := D.halfGap)
    D.basisNumber z D.weight (fun row col ↦ D.gridSpace row z 0 col) (D.triangleCornerLevel z)

/-! ### The first lift -/

end Nodes

/-- Transport between the first-column spaces by the successive opposite-space isometries. -/
abbrev triangleRowIsometry {P : Parameters} (D : AdmissibleData P) (z : Bool) (i : ℕ) :
    D.TriangleForm z 0 0 ≃ₗᵢ[ℂ] D.TriangleForm z i 0 :=
  ThetaLift.Exchange.gridTriangleRowIsometry (k := D.k) (t := D.t) (halfGap := D.halfGap)
    D.basisNumber z D.weight (fun row col ↦ D.gridSpace row z 0 col) (fun _ ↦ rfl) i

/-- The first-column transport intertwines the finite adelic actions. -/
lemma triangleRowIsometry_formRep {P : Parameters} (D : AdmissibleData P) (z : Bool) (i : ℕ)
    (g : Gf D.E (D.GridIndex z 0 0)) (x : D.TriangleForm z 0 0) :
    D.triangleRowIsometry z i (D.triangleRep z 0 0 g x) =
      D.triangleRep z i 0 g (D.triangleRowIsometry z i x) :=
  LinearIsometryEquiv.alongNat_intertwines (X := fun j ↦ D.TriangleForm z j 0)
    (fun j ↦ ThetaLift.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0))
    (fun j ↦ D.triangleRep z j 0)
    (fun j ↦ ThetaLift.formNegEquiv_formRep (D.gridSpace j z 0 0) (D.gridParam z j 0 0))
    (i := i) (g := g) (x := x)

/-! ## Standard data -/

/-- The two bounds for the corner level used by the point datum. -/
lemma triangleCornerLevel_bounds {P : Parameters} (D : AdmissibleData P) (z : Bool)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
    (triangleModulus z ϑ).levelOfSubgroup ⊥ ≤ D.triangleCornerLevel z ∧
      D.triangleCornerLevel z ≤ stdLevel D.E (D.GridIndex z 0 0) := by
  constructor
  · rintro _ ⟨u, hu_one : (triangleModulus z ϑ).reductionGL u = 1, rfl⟩
    cases z
    · have h_level : levelOf (n := D.Y 0) (D.levelPlaces ϑ).placeAt ⊥ ≤ D.chosenLevel :=
        (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one (H := ⊥) fun _ hg i ↦
          congrFun (Subgroup.mem_bot.1 hg) (.inl i)
      exact h_level ⟨u, (LevelPlaces.ker_reductionGL_eq _).le hu_one, rfl⟩
    · exact (mem_principalLevel_iff gridModulus_one_ideal _).mpr hu_one
  · cases z
    · exact levelOf_le_stdLevel
    · exact principalLevel_le_stdLevel

/-- The finite character of the first edge is trivial outside the triangle modulus. -/
lemma gridChar_tamePart_eq_one_off_triangleModulus {P : Parameters} (D : AdmissibleData P) (z : Bool)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (i : ℕ)
    (w : FinPlace D.E) (hw : w ∉ (triangleModulus z ϑ).places) :
    ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart (!z) (0 + i) w = 1 := by
  simp only [Nat.zero_add]
  cases z
  · exact (D.descentPair (ϑ.pow (i + 1)) (i + 1)).tame_eq_one w fun hw' ↦
      hw (places_levelModulus.ge hw')
  · exact (D.descentPair ClassField.TameChar.one (i + 1)).tame_eq_one w fun hw' ↦
      hw (places_levelModulus.ge hw')

/-- Consecutive nodes of a triangle row satisfy the numerical separation for a block insertion. -/
lemma triangle_downBlock_separation {P : Parameters} (D : AdmissibleData P) (z : Bool) {n : ℕ} (hn : n < D.m) :
    500 * (card (GridNodeIndex D.RowIndex D.t z 0 n) +
      card (GridNodeIndex D.RowIndex D.t z 0 (n + 1))) ^ 3 ≤ 2 * D.halfGap - D.t - 2 := by
  simpa only [gap, card_gridIndex, card_gridNodeIndex, D.card_rowIndex] using
    D.mul_card_gridIndex_add_pow_three_le (z := z) (j := n) (j' := n + 1)
      D.m.zero_le (by omega) D.m.zero_le (by omega)

end AdmissibleData

end

end TriangleArrows

end
