module

public import Lib.Weil.DualPair.LevelModulus
public import New.NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import New.YoungDiagram.LiftIndicesAndLabels
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains

/-!
# Levels at the chosen and twisting places

The place datum for a twist combines the chosen places with its support. The levels obtained by imposing those reductions are subgroups of the chosen level.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places
of the modulus Q of ϑ. -/
def levelPlaces : LevelPlaces D.E where
  ChosenIndex := (i : Fin 2) × D.ChosenPlace i
  TwistIndex := ϑ.Q
  chosenPlace := D.chosenPlace
  twistPlace := (↑)
  -- A chosen place contains `D.piM`; by `normQ_mem_and_notMem_of_mem_Q` a place of `ϑ.Q` or
  -- its conjugate does not.
  apart :=
    { injective := by
        have h_ne (x : Σ i : Fin 2, D.ChosenPlace i) (u : ϑ.Q) : D.chosenPlace x ≠ u := by
          grind [→ normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace]
        exact D.isConjApart_chosenPlace.injective.sumElim Subtype.val_injective h_ne
      star_ne := by
        grind [D.isConjApart_chosenPlace.star_ne, → normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace,
          ϑ.star_notMem, star_star] }

/-- The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. Here `ϖ` is the
product of the chosen places above p₀, p₁, and `Q` is the product of the places of the modulus of
`ϑ` (`New.LevelPlaces.levelModulus`). -/
abbrev twistModulus (c : ℕ) (b : Bool := true) : Modulus D.E := (D.levelPlaces ϑ).levelModulus c b

/-- For `c ≠ 0` some place divides the modulus `D.twistModulus ϑ c b`, which is `ϖ^c Q` or `ϖ^c`
with `ϖ` the product of the chosen places. -/
lemma nonempty_modulus_places {D : Data P} {ϑ : D.TameChar} {c : ℕ} {b : Bool} [NeZero c] :
    Nonempty (D.twistModulus ϑ c b).places := by
  -- Any chosen place `x` above `D.levelPrime 0` divides the product of the chosen places.
  let x : Σ i : Fin 2, D.ChosenPlace i := ⟨0, chosenEquiv 0 1⟩
  refine ⟨D.chosenPlace x, ?_⟩
  calc
    (D.twistModulus ϑ c b).ideal ≤ (∏ i, (D.chosenPlace i).asIdeal) ^ c := mul_le_left
    _ ≤ ∏ i, (D.chosenPlace i).asIdeal := pow_le_self NeZero.out
    _ ≤ (D.chosenPlace x).asIdeal := Rows.prod_places_le_iff.2 ⟨x, rfl⟩

end New.Data

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level
place: the chosen places and the places of the modulus Q of ϑ. -/
abbrev levelY : Subgroup (Gf D.E (D.Y j)) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

/-- The group `levelY ϑ j` is contained in `D.chosenLevel`, that is, its elements reduce to 1 at the
chosen places. -/
lemma levelY_le_chosenLevel : levelY ϑ j ≤ D.chosenLevel :=
  Subgroup.map_mono fun _ hk ↦ funext fun i ↦ congrFun hk (.inl i)

end ChainData

end New.Data

end
