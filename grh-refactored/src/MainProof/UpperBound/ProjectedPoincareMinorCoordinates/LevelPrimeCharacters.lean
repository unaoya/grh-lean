module

public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimeCharacters
public import MainProof.Data.ThetaLifts
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.Ranks
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.DiagonalPoints
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
import MainProof.Data.HermitianSpaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LevelPrimes

/-! # LevelPrimeCharacters -/

section LevelPrimeCharacters

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

local instance {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)

section PlacesAtLevel

open Matrix Finset Valued WithZero IsSplitLevel Gf

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N]

/-- The point supported above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` in `S`, and `1`
at the other places of `Σ_N`. -/
abbrev diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) : Gf D.E (D.X j) :=
  IsSplitLevel.levelDiagonalPoint (N := D.N) (P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex j) S

/-- The point `δ_j`, which is `diag (1, …, 1, N)` at the places of `Σ_N` that divide `π` and `1` at
the others. It takes the standard lattice at `Σ_N` to `L_j`, the lattice of integral vectors whose
last coordinate is divisible by `π`. -/
abbrev diagPointN (j : ℕ) : Gf D.E (D.X j) := D.diagPoint j D.piNPlaces

/-- A matrix `a` over `LocProd (P.conjugateInducedPlaces D.towerExp D.N)`, the product of the completions at `Σ_N`, goes to
`δ_j * embedGL a * δ_j⁻¹`. Here `embedGL a` is the unitary adelic point supported above `N` with
components `a` at `Σ_N`, and `δ_j = D.diagPointN j`. So `a` is read in a basis of `L_j`. -/
def conjEmbedGL (j : ℕ) : GL (D.X j) (LocProd (P.conjugateInducedPlaces D.towerExp D.N)) →* Gf D.E (D.X j) :=
  IsSplitLevel.conjugatedLevelEmbedding (P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN j)

/-- The split-level matrix embedding uses the basis at the level diagonal point. -/
lemma conjEmbedGL_def (j : ℕ) :
    D.conjEmbedGL j =
      IsSplitLevel.conjugatedLevelEmbedding (P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN j) :=
  rfl

end AdmissibleData

end PlacesAtLevel

namespace AdmissibleData

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) [PadicPlace D.N]

/-- The character `g ↦ χ (det g) |det g| ^ (-r / 2)` of `GL n` over the product of the completions
at `Σ_N`, for the base change `χ` of the character `chainChar ϑ i` of lift `i`. -/
noncomputable abbrev liftCharAtN {n : Type} [Fintype n] [DecidableEq n] (i r : ℕ) :
    GL n (LocProd (P.conjugateInducedPlaces D.towerExp D.N)) →* ℂˣ :=
  detCharAt (D.chainChar ϑ i).baseChange r

/-- The determinant character of the rank twist at a stage of the chain. -/
lemma detCharAt_spaceChar_rankTwist_eq_liftCharAtN {n : Type} [Fintype n] [DecidableEq n]
    (i j : ℕ) :
    detCharAt (P := P.conjugateInducedPlaces D.towerExp D.N)
      ((Weil.rankTwist (D.chainChar ϑ i) (D.X j)).spaceChar (Fintype.card (D.X j)))
      (Fintype.card (D.X j)) =
      D.liftCharAtN ϑ (n := n) i (D.n j) := by
  have h_even : Even (Fintype.card (D.X j)) := by
    rw [D.card_X, D.n_apply]
    exact D.k_even.add (D.t_odd.add_one.mul_left j)
  rw [Weil.Exchange.spaceChar_rankTwist h_even.two_dvd, D.card_X]

/-- The factor by which `Up` moves through the direct lift from `X_j` to `X_{j+1}`: the ratio of the
values of `liftCharAtN` at `diag (1, …, 1, N)` on `X_j` and on `X_{j+1}`. -/
noncomputable def upCommutationFactor (j : ℕ) : ℂˣ :=
  IsSplitLevel.upCommutationFactor (P.conjugateInducedPlaces D.towerExp D.N)
    (D.InitIndex j) (D.InitIndex (j + 1))
    (D.liftCharAtN ϑ (j + 1) (D.n (j + 1))) (D.liftCharAtN ϑ (j + 1) (D.n j))

/-- The Up commutation factor is the ratio of the two values at the split level diagonals. -/
lemma upCommutationFactor_def (j : ℕ) :
    D.upCommutationFactor ϑ j =
      D.liftCharAtN ϑ (j + 1) (D.n (j + 1))
        (diagN (D.InitIndex j) (P.conjugateInducedPlaces D.towerExp D.N)) /
      D.liftCharAtN ϑ (j + 1) (D.n j)
        (diagN (D.InitIndex (j + 1)) (P.conjugateInducedPlaces D.towerExp D.N)) := rfl

open scoped Classical in
/-- The factor for rewriting the glued datum of `X_{2i} → X_{2i+1} → X_{2i+2}` in bases of `L_{2i}`
and `L_{2i+2}^∨`: the product of the values of `liftCharAtN` at `diag (1, …, 1, N)`, taken on
`X_{2i+2}` at the places of `Σ_N` prime to `π` and on `X_{2i}` at those dividing `π`. -/
noncomputable def gluedFactor (i : ℕ) : ℂˣ :=
  IsSplitLevel.gluedFactor (P.conjugateInducedPlaces D.towerExp D.N) D.piNPlaces
    (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2))
    (D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)))
    (D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1)))

open scoped Classical in
/-- The gluing factor is the product of the values on the two complementary sets of places. -/
lemma gluedFactor_def (i : ℕ) :
    D.gluedFactor ϑ i =
      D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
        (diagN (D.InitIndex (2 * i + 2)) (P.conjugateInducedPlaces D.towerExp D.N \ D.piNPlaces)) *
      D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1))
        (diagN (D.InitIndex (2 * i)) D.piNPlaces) := rfl

end ChainAtLevel

end AdmissibleData

end
end

end LevelPrimeCharacters
