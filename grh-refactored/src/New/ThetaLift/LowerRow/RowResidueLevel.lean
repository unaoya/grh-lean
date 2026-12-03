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
    Subgroup
      (∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
        GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).placeAt x))) :=
  blockParabolicResidueLevel (D.levelPlaces ϑ).placeAt (blockNumber D.m)

/-- A family lies in `New.Data.lastResidueLevel` if and only if it is 1 at the chosen places above
p₀, p₁ and block upper triangular at the places of Q. -/
lemma mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m} :
    g ∈ lastResidueLevel ϑ ↔
      (∀ x : (D.levelPlaces ϑ).ChosenIndex, g (Sum.inl x) = 1) ∧
      ∀ x : (D.levelPlaces ϑ).TwistIndex, g (Sum.inr x) ∈ parabolic (blockNumber D.m) := by
  simp only [lastResidueLevel, blockParabolicResidueLevel, Subgroup.mem_pi, Set.mem_univ,
    forall_const, Sum.forall, Subgroup.mem_bot]

/-- A family in `New.Data.lastResidueLevel` is 1 at the chosen places above p₀, p₁. -/
lemma eq_one_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ) (x : (D.levelPlaces ϑ).ChosenIndex) :
    g (Sum.inl x) = 1 :=
  ((mem_lastResidueLevel ϑ).mp hg).left x

/-- For a tame character ϑ, the component of a family in `New.Data.lastResidueLevel` at any level
place (a chosen place above p₀, p₁ or a place of the modulus Q of ϑ) is block upper triangular for
the blocks `DiscreteSeries.blockNumber` of Y_m. -/
lemma mem_parabolic_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ)
    (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
    g x ∈ parabolic (blockNumber D.m) := by
  exact mem_parabolic_of_mem_blockParabolicResidueLevel hg x

/-- The level J_m on the last space Y_m of the chain: the elements of K₀ = `UnitaryGroups.stdLevel` that are 1
modulo the chosen places above p₀, p₁ and block upper triangular modulo each place of Q. -/
abbrev lastLevel (ϑ : D.TameChar) : Subgroup (Gf D.E (D.Y D.m)) :=
  levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)

/-- The product of the parabolic subgroups at the level places at step `j`. -/
abbrev lowerChainResidueParabolic (ϑ : D.TameChar) (j : ℕ) :
    Subgroup (LevelReductionsY ϑ j) :=
  Subgroup.pi Set.univ fun _ ↦ parabolic (blockNumber j)

/-- The character on the block triangular reductions at step `j`, obtained from the
determinant of each block after the first. -/
def lowerChainResidueChar (ϑ : D.TameChar) (j : ℕ) : lowerChainResidueParabolic ϑ j →* ℂ :=
  blockDiagonalDetChar (D.levelPlaces ϑ).placeAt (blockNumber j)
    (Fin.succ : Fin j → Fin (j + 1))
    (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
    (fun _ hg x ↦ (Subgroup.mem_pi Set.univ).1 hg x (Set.mem_univ x))

/-- The character at step `j` is the product of the tame characters of the first `j` lifts. -/
lemma lowerChainResidueChar_apply (ϑ : D.TameChar) (j : ℕ) (g : lowerChainResidueParabolic ϑ j) :
    lowerChainResidueChar ϑ j g =
      ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin j,
        chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
          ((g.val x).val.toSquareBlock (blockNumber j) l.succ).det :=
  blockDiagonalDetChar_apply _ _ _ _ _ _

/-- The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over
all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block
l + 1 of the component k_w (`MatrixAlgebra.blockHom`) and ψ_l = `New.Data.chainTamePart` ϑ l is the tame
character of lift l + 1. The chain of compositions reads from the right: component at w, block,
determinant, character. -/
def lastLevelChar (ϑ : D.TameChar) : lastResidueLevel ϑ →* ℂ :=
  (lowerChainResidueChar ϑ D.m).comp (Subgroup.inclusion (by
    intro g hg
    exact (Subgroup.mem_pi Set.univ).2 fun x _ ↦ mem_parabolic_of_mem_lastResidueLevel ϑ hg x))

end New.Data

end
