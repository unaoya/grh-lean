module

public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import New.ThetaLift.LowerRow.BlockResidueLevel
public import New.ThetaLift.LowerRow.RowLiftData

/-! # The residual level and character of the lower chain -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Space LevelPlaces Matrix Fin Units

variable {P : Parameters} {D : Data P}

/-- The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w
over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block
upper triangular at the places of Q (the right summand). -/
def lastResidueLevel (ϑ : D.TameChar) :
    Subgroup ((D.levelPlaces ϑ).ResidueGL (D.Y D.m)) :=
  blockParabolicResidueLevel (D.levelPlaces ϑ).placeAt (blockNumber D.m)

/-- The level J_m on the last space Y_m of the chain: the elements of K₀ = `UnitaryGroups.stdLevel` that are 1
modulo the chosen places above p₀, p₁ and block upper triangular modulo each place of Q. -/
abbrev lastLevel (ϑ : D.TameChar) : Subgroup (Gf D.E (D.Y D.m)) :=
  levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)

/-- The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over
all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block
l + 1 of the component k_w (`MatrixAlgebra.blockHom`) and ψ_l = `New.Data.chainTamePart` ϑ l is the tame
character of lift l + 1. The chain of compositions reads from the right: component at w, block,
determinant, character. -/
def lastLevelChar (ϑ : D.TameChar) : lastResidueLevel ϑ →* ℂ :=
  (blockParabolicDetChar (D.levelPlaces ϑ).placeAt (blockNumber D.m)
    (Fin.succ : Fin D.m → Fin (D.m + 1))
    (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))).comp (Subgroup.inclusion (by
    intro g hg
    exact (Subgroup.mem_pi Set.univ).2 fun x _ ↦ AutomorphicForm.mem_parabolic_of_mem_blockParabolicResidueLevel hg x))

end New.Data

end
