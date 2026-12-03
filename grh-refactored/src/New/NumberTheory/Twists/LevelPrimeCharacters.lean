module

public import New.NumberTheory.Twists.LiftCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import New.NumberTheory.Levels.LevelN.LevelPrimePlaces
public import New.Setting.Sizes.LiftIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import New.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import New.NumberTheory.Twists.TwistConductorPlaces

/-!
# Points at the level prime and values of lift characters
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

section PlacesAtLevel

open Matrix Finset Valued WithZero New IsSplitLevel Gf

namespace New.Data

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- The point supported above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` in `S`, and `1`
at the other places of `Σ_N`. -/
abbrev diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) : Gf D.E (D.X j) :=
  embedGL (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S)

/-- The point `δ_j`, which is `diag (1, …, 1, N)` at the places of `Σ_N` that divide `π` and `1` at
the others. It takes the standard lattice at `Σ_N` to `L_j`, the lattice of integral vectors whose
last coordinate is divisible by `π`. -/
abbrev diagPointN (j : ℕ) : Gf D.E (D.X j) := D.diagPoint j D.piNPlaces

/-- The point `δ_j^∨`, which takes the standard lattice to the dual lattice `L_j^∨` at `Σ_N`. -/
abbrev dualPointN (j : ℕ) : Gf D.E (D.X j) :=
  D.diagPointN j * (D.diagPoint j D.nonInducedPlaces)⁻¹

/-- A matrix `a` over `LocProd D.nonInducedPlaces`, the product of the completions at `Σ_N`, goes to
`δ_j * embedGL a * δ_j⁻¹`. Here `embedGL a` is the unitary adelic point supported above `N` with
components `a` at `Σ_N`, and `δ_j = D.diagPointN j`. So `a` is read in a basis of `L_j`. -/
def conjEmbedGL (j : ℕ) : GL (D.X j) (LocProd D.nonInducedPlaces) →* Gf D.E (D.X j) :=
  (MulAut.conj (D.diagPointN j)).toMonoidHom.comp embedGL

open scoped Classical in
/-- The point `D.diagPoint j S` is supported above `N`, and is `diag (1, …, 1, N)` at the places of
`Σ_N` in `S` and `1` at the other places of `Σ_N`. For an infinite place `τ`, the map
`adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[N]` through its component at the
conjugate `w̄` of the place `w = inducedPlace τ`. It sends the point to `diag (1, …, 1, N)` if `w̄`
lies in `S`, and to `1` otherwise. -/
lemma map_adeleExtension_diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) (τ : D.Φ) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.diagPoint j S).val =
      diagGL fun i : D.X j ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1 := by
  -- The embedding factors through the completion at `star (inducedPlace τ)`, a place of `Σ_N`.
  let w : FinPlace D.E := placeOfEmb (weightEmbedding ιₚ τ)
  let φ : LocField w →+* ℂ_[D.N] := placeOfEmbExtension (weightEmbedding ιₚ τ)
  have h_place : w = star (D.inducedPlace τ) := by simp [w, inducedPlace, placeOfEmb_comp_star]
  have h_factor (g : Gf D.E (D.X j)) :
      GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g.val =
        GeneralLinearGroup.map φ (g.atPlace w) := rfl
  have h_at : (D.diagPoint j S).atPlace w = diagGL fun i : D.X j ↦
      if i.isLeft then 1 else if w ∈ S then .mk0 (D.N : LocField w) NeZero.out else 1 :=
    atPlace_embedGL_diagN (n := D.InitIndex j) (S := S)
      ⟨w, by simpa [h_place] using D.star_inducedPlace_mem_nonInducedPlaces τ⟩
  rw [h_factor, h_at, ← h_place, Units.ext_iff]
  by_cases hS : w ∈ S <;> simp [hS, apply_ite Units.val, apply_ite φ]

end New.Data

end PlacesAtLevel

namespace New.Data

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

/-- The character `g ↦ χ (det g) |det g| ^ (-r / 2)` of `GL n` over the product of the completions
at `Σ_N`, for the base change `χ` of the character `chainChar ϑ i` of lift `i`. -/
noncomputable abbrev liftCharAtN {n : Type} [Fintype n] [DecidableEq n] (i r : ℕ) :
    GL n (LocProd D.nonInducedPlaces) →* ℂˣ :=
  detCharAt (D.chainChar ϑ i).baseChange r

/-- The factor by which `Up` moves through the direct lift from `X_j` to `X_{j+1}`: the ratio of the
values of `liftCharAtN` at `diag (1, …, 1, N)` on `X_j` and on `X_{j+1}`. -/
noncomputable def upCommutationFactor (j : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) (diagN (D.InitIndex j) D.nonInducedPlaces) /
    D.liftCharAtN ϑ (j + 1) (D.n j) (diagN (D.InitIndex (j + 1)) D.nonInducedPlaces)

open scoped Classical in
/-- The factor for rewriting the glued datum of `X_{2i} → X_{2i+1} → X_{2i+2}` in bases of `L_{2i}`
and `L_{2i+2}^∨`: the product of the values of `liftCharAtN` at `diag (1, …, 1, N)`, taken on
`X_{2i+2}` at the places of `Σ_N` prime to `π` and on `X_{2i}` at those dividing `π`. -/
noncomputable def gluedFactor (i : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
      (diagN (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) *
    D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)) (diagN (D.InitIndex (2 * i)) D.piNPlaces)

end ChainAtLevel

end New.Data

end
