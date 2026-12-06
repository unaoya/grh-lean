module

public import KeyTheorems.GoodTwists.Ribet.FittingBlock
public import KeyTheorems.GoodTwists.Ribet.TraceIdeals

/-!
# Row relations in Ribet's method

A row over `O[X j][G]` represents the linear combination of the elements `gen i - 1`
with those row entries as coefficients. The tie ideal records the common kernels, the
augmentation ideal multiplied by `p` or by `ρ₀`, and the relations tying `τ k` to `φ k`.
Tied rows are those whose linear combination lies in this ideal. Under the trace
hypotheses the ideal is contained in the sum of the trace left ideal and `I ρ₀`.

## Relation to the literature

Source: new. Tied rows and the tie ideal in Ribet's method, defined for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

section RibetFirstOrder

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open IsDiscreteValuationRing Matrix Module Submodule Polynomial MonoidAlgebra Finset Sum
  CompleteLattice

open Finsupp (linearCombination)

open MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

/-! ### The set-up of Ribet's method to first order

The group algebra `Λ[G]`, `Λ = O[X j]`, acts through every representation and character over `O`
(`polyAction`, `polyChar`). -/

section SetUp

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- The action of `O[X j][G]` that extends a representation `ρ` of `G` over `O`. -/
noncomputable def polyAction (J : Type) {n : Type} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n O) :
    (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix n n (MvPolynomial J O) :=
  lift (MvPolynomial J O) (Matrix n n (MvPolynomial J O)) G
    ((Algebra.ofId O (MvPolynomial J O)).mapMatrix.toMonoidHom.comp ρ)

/-- The element `c g` of `O[X j][G]` acts by `c` times the matrix `ρ g`. -/
lemma polyAction_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (c : MvPolynomial J O) :
    polyAction J ρ (MonoidAlgebra.single g c) =
      c • (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
  simp [polyAction]

/-- The action of a polynomial in a group element `g` is that polynomial in the matrix `ρ g`. -/
lemma polyAction_aeval {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (P : O[X]) :
    polyAction J ρ (aeval (MonoidAlgebra.single g (1 : MvPolynomial J O)) P) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (aeval (ρ g) P) := by
  have h_single : (polyAction J ρ).restrictScalars O (MonoidAlgebra.single g 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
    simp [polyAction_single]
  rw [← aeval_algHom_apply (Algebra.ofId O (MvPolynomial J O)).mapMatrix, ← h_single,
    aeval_algHom_apply, AlgHom.restrictScalars_apply]

/-- The action of `O[X j][G]` that extends a character `ξ` of `G` over `O`. -/
noncomputable def polyChar (J : Type) (ξ : G →* O) :
    (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O :=
  lift (MvPolynomial J O) (MvPolynomial J O) G
    ((Algebra.ofId O (MvPolynomial J O)).toMonoidHom.comp ξ)

/-- The element `c g` of `O[X j][G]` acts by `c * ξ g`. -/
lemma polyChar_single (ξ : G →* O) (g : G) (c : MvPolynomial J O) :
    polyChar J ξ (MonoidAlgebra.single g c) = c * .C (ξ g) := by
  simp [polyChar]

/-- Vectors over `O` as rows over `O[X j][G]`: the entries times the unit. -/
noncomputable def coordRows (J ι : Type) : (ι → O) →ₗ[O] ι → (MvPolynomial J O)[G] :=
  (LinearMap.toSpanSingleton O (MvPolynomial J O)[G]
    (MonoidAlgebra.of (MvPolynomial J O) G 1)).compLeft ι

/-- The action of `O[X j][G]` through `ρ` at `X j = 0`: an `O`-algebra map to matrices over `O`. -/
noncomputable def polyActionAtZero (J : Type) {n : Type} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n O) :
    (MvPolynomial J O)[G] →ₐ[O] Matrix n n O :=
  (MvPolynomial.aeval (0 : J → O)).mapMatrix.comp ((polyAction J ρ).restrictScalars O)

/-- The entry `i` of the row of `m` is `m i` times the unit of `O[X j][G]`. -/
lemma coordRows_apply {ι : Type} (m : ι → O) (i : ι) :
    coordRows J ι m i = m i • (1 : (MvPolynomial J O)[G]) :=
  rfl

/-- A character reads the entry `j` of the row of `m` as the constant `m j`. -/
lemma polyChar_coordRows {ι : Type} (ξ : G →* O) (m : ι → O) (j : ι) :
    polyChar J ξ (coordRows J ι m j) = MvPolynomial.C (m j) := by
  rw [coordRows_apply, AlgHom.map_smul_of_tower, map_one, MvPolynomial.C_eq_smul_one]

/-- At `X j = 0` the group element `g` acts as the matrix `ρ g`. -/
lemma polyActionAtZero_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (g : G) :
    polyActionAtZero J ρ (MonoidAlgebra.single g 1) = ρ g := by
  ext i j
  simp [polyActionAtZero, polyAction_single]

/-- At `X j = 0` every multiple of a variable `X j` acts as zero. -/
lemma polyActionAtZero_X_smul {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (j : J) (c : (MvPolynomial J O)[G]) :
    polyActionAtZero J ρ ((MvPolynomial.X j : MvPolynomial J O) • c) = 0 := by
  simp [polyActionAtZero, Matrix.map_smul']

/-- With all variables set to `0`, the entry `j` of the row of `m` acts as the scalar matrix
`m j`. -/
lemma polyActionAtZero_coordRows {n ι : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (m : ι → O) (j : ι) :
    polyActionAtZero J ρ (coordRows J ι m j) = m j • 1 := by
  rw [coordRows_apply, map_smul, map_one]

/-- The row `r` as the element `∑ r i (gen i - 1)` of `O[X j][G]`. -/
noncomputable def rowValue (J : Type) {ι : Type} [Fintype ι] (gen : ι → G) :
    (ι → (MvPolynomial J O)[G]) →ₗ[(MvPolynomial J O)[G]] (MvPolynomial J O)[G] :=
  Fintype.linearCombination (MvPolynomial J O)[G] (MonoidAlgebra.of (MvPolynomial J O) G ∘ gen - 1)

/-- Expand `rowValue` with each coefficient `r i` on the left of the difference `gen i - 1`. -/
lemma rowValue_apply {ι : Type} [Fintype ι] (gen : ι → G) (r : ι → (MvPolynomial J O)[G]) :
    rowValue J gen r = ∑ i : ι, r i * (MonoidAlgebra.single (gen i) 1 - 1) :=
  rfl
/-- A row over `O[X j][G]` on `W' ⊕ ι'` read on the character `ξ`, with the coordinates in `W'`
(those of the `δ w`) forgotten. -/
noncomputable def evalRowAtChar (J : Type) (ξ : G →* O) (W' ι' : Type) :
    (W' ⊕ ι' → (MvPolynomial J O)[G]) →ₗ[MvPolynomial J O] ι' → MvPolynomial J O :=
  LinearMap.funLeft (MvPolynomial J O) (MvPolynomial J O) inr ∘ₗ
    (polyChar J ξ).toLinearMap.compLeft (W' ⊕ ι')

/-- The surviving coordinate `i` is the character value `polyChar J ξ (w (inr i))`. -/
lemma evalRowAtChar_apply (ξ : G →* O) {W' ι' : Type} (w : W' ⊕ ι' → (MvPolynomial J O)[G])
    (i : ι') :
    evalRowAtChar J ξ W' ι' w i = polyChar J ξ (w (inr i)) :=
  rfl

/-- The left ideal of `O[X j][G]` spanned by the elements `r` such that, for every `g`, the family
over `x` of the traces of `r g` under `u x` lies in `𝒥`. -/
noncomputable def traceLeftIdeal : Submodule (MvPolynomial J O)[G] (MvPolynomial J O)[G] :=
  familyTraceLeftIdeal (fun x ↦ polyAction J (u x)) 𝒥

/-- An element `r` lies in `traceLeftIdeal` if for every `g` the family of the traces of `r g` under
the `u x` lies in `𝒥`. -/
lemma mem_traceLeftIdeal_of_forall {r : (MvPolynomial J O)[G]}
    (h_trace : ∀ g : G, (fun x : Y ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L)
      (polyAction J (u x) r * polyAction J (u x) (MonoidAlgebra.single g 1)).trace) ∈ 𝒥) :
    r ∈ traceLeftIdeal u 𝒥 :=
  subset_span h_trace

/-- The augmentation ideal of `O[X j][G]`: the kernel of the trivial character. -/
noncomputable def augmentationIdeal (J : Type) :
    Submodule (MvPolynomial J O)[G] (MvPolynomial J O)[G] :=
  RingHom.ker (polyChar J (1 : G →* O))

/-- An element of the group ring is in the augmentation ideal if the trivial character kills it. -/
lemma mem_augmentationIdeal {r : (MvPolynomial J O)[G]} :
    r ∈ augmentationIdeal (O := O) (G := G) J ↔ polyChar J (1 : G →* O) r = 0 :=
  RingHom.mem_ker

/-- The group ring element that ties `τ k` to `φ k` at `k = (j, b)` is
`(τ k - 1) - X j * (ε j)(φ k) * (φ k - 1)`. -/
noncomputable def tieElement (τ φ : J × Bool → G) (ε : J → O[X]) (k : J × Bool) :
    (MvPolynomial J O)[G] :=
  MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
    (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
      (MonoidAlgebra.single (φ k) 1 - 1))

/-- The tie ideal: the left ideal of `O[X j][G]` spanned by the elements that every `u x` kills, by
`p` times the augmentation ideal `I`, by the ties `τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` for
`k = (j, b)`, and by `I ρ₀`. -/
noncomputable def tieIdeal (p : O) (τ φ : J × Bool → G) (ε : J → O[X])
    (ρ₀ : (MvPolynomial J O)[G]) : Submodule (MvPolynomial J O)[G] (MvPolynomial J O)[G] :=
  (⨅ x : Y, RingHom.ker (polyAction J (u x))) ⊔
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] (p • 1)) ⊔
    span (MvPolynomial J O)[G] (Set.range (tieElement τ φ ε)) ⊔
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] ρ₀)

/-- What every `u x` kills lies in the tie ideal. -/
lemma ker_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} :
    (⨅ x : Y, RingHom.ker (polyAction J (u x))) ≤ tieIdeal u p τ φ ε ρ₀ :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

/-- `p` times the augmentation ideal lies in the tie ideal. -/
lemma map_augmentationIdeal_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}
    {ρ₀ : (MvPolynomial J O)[G]} :
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] (p • 1)) ≤
      tieIdeal u p τ φ ε ρ₀ :=
  le_sup_right.trans (le_sup_left.trans le_sup_left)

/-- The tie `τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` of index `k = (j, b)` lies in the tie
ideal. -/
lemma tie_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    (k : J × Bool) :
    tieElement τ φ ε k ∈ tieIdeal u p τ φ ε ρ₀ :=
  mem_sup_left (mem_sup_right (subset_span ⟨k, rfl⟩))

/-- For `r` in the augmentation ideal, `r ρ₀` lies in the tie ideal. -/
lemma mul_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    {r : (MvPolynomial J O)[G]} (hr : r ∈ augmentationIdeal (O := O) (G := G) J) :
    r * ρ₀ ∈ tieIdeal u p τ φ ε ρ₀ :=
  mem_sup_right (mem_map_of_mem hr)

/-- The tied rows: the rows `r` whose element `∑ r i (gen i - 1)` lies in the tie ideal. -/
noncomputable def tiedRows {ι : Type} [Fintype ι] (gen : ι → G) (p : O) (τ φ : J × Bool → G)
    (ε : J → O[X]) (ρ₀ : (MvPolynomial J O)[G]) :
    Submodule (MvPolynomial J O)[G] (ι → (MvPolynomial J O)[G]) :=
  comap (rowValue J gen) (tieIdeal u p τ φ ε ρ₀)

/-- A row is tied exactly when its group algebra element `rowValue J gen r` lies in the tie ideal. -/
lemma mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {p : O} {τ φ : J × Bool → G}
    {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} {r : ι → (MvPolynomial J O)[G]} :
    r ∈ tiedRows u gen p τ φ ε ρ₀ ↔ rowValue J gen r ∈ tieIdeal u p τ φ ε ρ₀ :=
  Iff.rfl

/-- The row `c₁ z γ + (1 - e) z a` with `e = c₁ (γ - 1)`. If the `z g` are coordinates of the
`u · g - 1`, its element is `e + (1 - e) (a - 1)` up to elements that every `u x` kills
(`polyAction_rowValue_normaliserRow`). -/
noncomputable def normaliserRow {ι : Type} (z : G → ι → O) (γ a : G) (c₁ : O) :
    ι → (MvPolynomial J O)[G] :=
  c₁ • coordRows J ι (z γ) +
    (1 - c₁ • (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1)) • coordRows J ι (z a)

/-- The element `ρ₀ = e + (1 - e) (a - 1)` that Ribet's method uses, with `e = c₁ (γ - 1)`. -/
noncomputable def tiedNormaliser (J : Type) (γ a : G) (c₁ : O) : (MvPolynomial J O)[G] :=
  c₁ • (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1) +
    (1 - c₁ • (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1)) *
      (MonoidAlgebra.single a (1 : MvPolynomial J O) - 1)

/-- The trace of a matrix over `O`, read in `MvPolynomial J L`, is the trace of its image over
`O[X j]`. -/
lemma C_algebraMap_trace (A : Matrix σ σ O) :
    MvPolynomial.C (algebraMap O L A.trace) = algebraMap (MvPolynomial J O) (MvPolynomial J L)
      ((Algebra.ofId O (MvPolynomial J O)).mapMatrix A).trace := by
  simp [trace]

/-- The sum of the generator family `δ` and the inclusions of `s₀` and `s` into `G`.
The abbreviation lets each of the three restrictions compute by the corresponding sum inclusion. -/
abbrev ribetGenerators {W' : Type} (δ : W' → G) (s₀ s : Finset G) : W' ⊕ s₀ ⊕ s → G :=
  δ ⊕ᵥ ((↑) ⊕ᵥ (↑))

omit [Group G] in
/-- On the right summand, the generator is the included element of `s`. -/
lemma ribetGenerators_inr_inr {W' : Type} (δ : W' → G) (s₀ s : Finset G) (g : s) :
    ribetGenerators δ s₀ s (.inr (.inr g)) = (g : G) := rfl

/-- The `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1`: for all `g` and `x`,
`u x g - 1 = ∑ z g i (u x (gen i) - 1)`. -/
def AreCoordinates {ι : Type} [Fintype ι] (gen : ι → G) (z : G → ι → O) : Prop :=
  ∀ g : G, Fintype.linearCombination O (fun (i : ι) (x : Y) ↦ u x (gen i) - 1) (z g) =
    fun x : Y ↦ u x g - 1

variable {u} in
/-- At `g`, the coordinates express `u · g - 1` as a linear combination of the generator differences. -/
lemma AreCoordinates.linearCombination_eq {ι : Type} [Fintype ι] {gen : ι → G}
    {z : G → ι → O} (hz : AreCoordinates u gen z) (g : G) :
    Fintype.linearCombination O (fun (i : ι) (x : Y) ↦ u x (gen i) - 1) (z g) =
      fun x : Y ↦ u x g - 1 := by
  rw [AreCoordinates] at hz
  exact hz g

end SetUp

section TiedRows

variable {O Y G J σ : Type} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G]
  (u : Y → G →* Matrix σ σ O)

variable {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O} {p : O} {τ φ : J × Bool → G}
  {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- Under `u x`, the element `∑ m i (gen i - 1)` of the row of a vector `m` over `O` acts as the
combination of the matrices `u x (gen i) - 1` with coefficients `m i`. -/
lemma polyAction_rowValue_coordRows (x : Y) (m : ι → O) :
    polyAction J (u x) (rowValue J gen (coordRows J ι m)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix
        (Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1) m x) := by
  rw [rowValue_apply, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coordRows_apply, smul_one_mul, AlgHom.map_smul_of_tower, Pi.smul_apply, map_smul,
    map_sub, map_one, polyAction_single, one_smul]

/-- If the `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1`, then the element of the
row of `z g` acts under `u x` as `g - 1`. -/
lemma polyAction_rowValue_coordRows_of_areCoordinates (hz : AreCoordinates u gen z) (x : Y)
    (g : G) :
    polyAction J (u x) (rowValue J gen (coordRows J ι (z g))) =
      polyAction J (u x) (MonoidAlgebra.single g 1) - 1 := by
  simp only [polyAction_rowValue_coordRows, hz.linearCombination_eq g, polyAction_single,
    one_smul, map_sub, map_one]

/-- The element `∑ w i (gen i - 1)` of every row `w` lies in the augmentation ideal. -/
lemma rowValue_mem_augmentationIdeal (w : ι → (MvPolynomial J O)[G]) :
    rowValue J gen w ∈ augmentationIdeal (O := O) (G := G) J := by
  simp [mem_augmentationIdeal, rowValue_apply, polyChar_single]

/-- A row whose element `∑ r i (gen i - 1)` is killed by every `u x` is tied, that is, its element
lies in the tie ideal. -/
lemma mem_tiedRows_of_forall_eq_zero {r : ι → (MvPolynomial J O)[G]}
    (h_zero : ∀ x : Y, polyAction J (u x) (rowValue J gen r) = 0) :
    r ∈ tiedRows u gen p τ φ ε ρ₀ :=
  (mem_tiedRows u).2
    (ker_le_tieIdeal u ((Submodule.mem_iInf _).2 fun x ↦ RingHom.mem_ker.2 (h_zero x)))

/-- The cocycle rule. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Then the row of
`z (g h) - z g` minus `g` times the row of `z h` is tied, as every `u x` kills its element. -/
lemma coordRows_cocycle_mem_tiedRows (hz : AreCoordinates u gen z) (g h : G) :
    coordRows J ι (z (g * h) - z g) -
      MonoidAlgebra.single g (1 : MvPolynomial J O) • coordRows J ι (z h) ∈
      tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  -- The element acts as `(g h - 1) - (g - 1) - g (h - 1) = 0`.
  have h_mul : polyAction J (u x) (MonoidAlgebra.single (g * h) 1) =
      polyAction J (u x) (MonoidAlgebra.single g 1) *
        polyAction J (u x) (MonoidAlgebra.single h 1) := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  simp [polyAction_rowValue_coordRows_of_areCoordinates u hz, h_mul, mul_sub]

/-- If the `z g` are coordinates of the `u · g - 1` (`hz`), then the row `coordRows J ι (z (gen i))`
minus the unit vector `i` is tied: it lies in `tiedRows u gen p τ φ ε ρ₀`, so its element
`∑ r i (gen i - 1)` lies in the tie ideal. -/
lemma coordRows_gen_sub_single_mem_tiedRows [DecidableEq ι] (hz : AreCoordinates u gen z) (i : ι) :
    coordRows J ι (z (gen i)) - Pi.single i 1 ∈ tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_unit : rowValue (O := O) J gen (Pi.single i 1) = MonoidAlgebra.single (gen i) 1 - 1 := by
    simp [rowValue]
  simp [polyAction_rowValue_coordRows_of_areCoordinates u hz, h_unit]

/-- If the `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1` (`AreCoordinates`) and
`∑ θ g (u · g - 1) = 0`, then the row `coordRows` of `∑ θ g z g` lies in
`tiedRows u gen p τ φ ε ρ₀`. -/
lemma coordRows_linearCombination_mem_tiedRows (hz : AreCoordinates u gen z) (θ : G →₀ O)
    (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
    coordRows J ι (linearCombination O z θ) ∈ tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_comb : Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1)
      (linearCombination O z θ) = linearCombination O (fun (g : G) (y : Y) ↦ u y g - 1) θ := by
    simp only [Finsupp.apply_linearCombination, Function.comp_def, hz.linearCombination_eq]
  rw [polyAction_rowValue_coordRows, h_comb, hθ, Pi.zero_apply, map_zero]

/-- `p` times a row is tied: its element lies in `p` times the augmentation ideal. -/
lemma smul_mem_tiedRows (w : ι → (MvPolynomial J O)[G]) : p • w ∈ tiedRows u gen p τ φ ε ρ₀ := by
  have h_smul : rowValue J gen (p • w) = rowValue J gen w * (p • 1) := by
    rw [LinearMap.map_smul_of_tower, mul_smul_one]
  rw [mem_tiedRows, h_smul]
  exact map_augmentationIdeal_le_tieIdeal u (mem_map_of_mem (rowValue_mem_augmentationIdeal w))

end TiedRows

section TiedRelations

variable {O L Y G J σ : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- The ties. Let `u x` (`x : Y`) be representations of `G` over `O`, let the `z g` be coordinates
of the families `(u x g - 1)_x` in the `(u x (gen l) - 1)_x`, and let `i = (j, b)`. For every `p`
and `ρ₀`, the row of `z (τ i)` minus `X j * (ε j)(φ i)` times the row of `z (φ i)` is tied: its
element is the tie `τ i - 1 - X j * (ε j)(φ i) * (φ i - 1)` plus elements that every `u x` kills. -/
lemma coordRows_tau_sub_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (i : J × Bool) :
    coordRows J ι (z (τ i)) - (MvPolynomial.X i.1 : MvPolynomial J O) •
      aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1) • coordRows J ι (z (φ i)) ∈
        tiedRows u gen p τ φ ε ρ₀ := by
  have h_ker (g : G) : rowValue J gen (coordRows J ι (z g)) - (MonoidAlgebra.single g 1 - 1) ∈
      ⨅ x : Y, RingHom.ker (polyAction J (u x)) := by
    simp [RingHom.mem_ker, polyAction_rowValue_coordRows_of_areCoordinates u hz]
  set c : (MvPolynomial J O)[G] := aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1) with hc
  have h_val : rowValue J gen (coordRows J ι (z (τ i)) -
      (MvPolynomial.X i.1 : MvPolynomial J O) • c • coordRows J ι (z (φ i))) =
      tieElement τ φ ε i +
      ((rowValue J gen (coordRows J ι (z (τ i))) - (MonoidAlgebra.single (τ i) 1 - 1)) -
        (MvPolynomial.X i.1 : MvPolynomial J O) • (c *
          (rowValue J gen (coordRows J ι (z (φ i))) - (MonoidAlgebra.single (φ i) 1 - 1)))) := by
    simp only [tieElement, ← hc, map_sub, LinearMap.map_smul_of_tower, map_smul,
      smul_eq_mul, mul_sub, smul_sub]
    abel
  rw [mem_tiedRows, h_val]
  refine add_mem (tie_mem_tieIdeal u i) (ker_le_tieIdeal u ?_)
  exact sub_mem (h_ker (τ i))
    (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ c (h_ker (φ i))))

/-- If the `z g` are coordinates of the `u · g - 1`, then the element of the row `normaliserRow`
acts under every `u x` as `ρ₀ = e + (1 - e) (a - 1)`, `e = c₁ (γ - 1)` (`tiedNormaliser`). -/
lemma polyAction_rowValue_normaliserRow {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (x : Y) :
    polyAction J (u x) (rowValue J gen (normaliserRow z γ a c₁)) =
      polyAction J (u x) (tiedNormaliser J γ a c₁) := by
  simp [normaliserRow, tiedNormaliser, polyAction_rowValue_coordRows_of_areCoordinates u hz,
    AlgHom.map_smul_of_tower]

/-- The multiples of `ρ₀`. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`,
with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Put
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`) in `O[X j][G]`, the variables
`X j` being indexed by `J`, and let `c₁ z γ + (1 - n) z a` be its row (`normaliserRow`). Then
`g - 1` times this row is tied. -/
lemma sub_one_smul_normaliserRow_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (g : G) :
    (MonoidAlgebra.single g (1 : MvPolynomial J O) - 1) • normaliserRow z γ a c₁ ∈
      tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁) := by
  -- The row value is `(g - 1) ρ₀` plus `g - 1` times an element that every `u x` kills.
  set g₁ : (MvPolynomial J O)[G] := MonoidAlgebra.single g 1 - 1 with hg₁
  have h_diff : rowValue J gen (g₁ • normaliserRow z γ a c₁) = g₁ * tiedNormaliser J γ a c₁ +
      g₁ * (rowValue J gen (normaliserRow z γ a c₁) - tiedNormaliser J γ a c₁) := by
    rw [map_smul, smul_eq_mul, mul_sub, add_sub_cancel]
  have h_aug : g₁ ∈ augmentationIdeal (O := O) (G := G) J := by
    simp [hg₁, mem_augmentationIdeal, polyChar_single]
  have h_ker : rowValue J gen (normaliserRow z γ a c₁) - tiedNormaliser J γ a c₁ ∈
      ⨅ x : Y, RingHom.ker (polyAction J (u x)) := by
    simp [RingHom.mem_ker, polyAction_rowValue_normaliserRow u hz]
  rw [mem_tiedRows, h_diff]
  exact add_mem (mul_mem_tieIdeal u h_aug) (ker_le_tieIdeal u (Ideal.mul_mem_left _ g₁ h_ker))

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, and let the generators
`gen` with index in `W'` be the `δ w`. Suppose that the polynomial `o w * (X - 1)` kills every
`u x (δ w)`. Then the row whose only entry, at `w`, is the value of the polynomial `o w` at `δ w` in
the group algebra `O[X j][G]` is tied, as every `u x` kills its element. -/
lemma single_mem_tiedRows {W' κ' : Type} [Fintype W'] [DecidableEq W'] [Fintype κ'] [DecidableEq κ']
    {gen : W' ⊕ κ' → G} {δ : W' → G} (h_gen : ∀ w : W', gen (inl w) = δ w)
    {o : W' → O[X]} (hδ_poly : ∀ (w : W') (x : Y), aeval (u x (δ w)) (o w * (X - 1)) = 0) (w : W') :
    Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w)) ∈
      tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_val : rowValue J gen
      (Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) =
      aeval (MonoidAlgebra.single (δ w) (1 : MvPolynomial J O)) (o w * (X - 1)) := by
    simp [rowValue, h_gen]
  rw [h_val, polyAction_aeval, hδ_poly, map_zero]

/-- If `𝒥` holds `p` times the traces of all `u · g` (part of `IsTraceIdeal`), then `p` lies in the
left ideal spanned by the elements with traces in `𝒥`. -/
lemma smul_one_mem_traceLeftIdeal (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    p • (1 : (MvPolynomial J O)[G]) ∈ traceLeftIdeal u 𝒥 := by
  refine mem_traceLeftIdeal_of_forall u 𝒥 fun g ↦ ?_
  have h_act (x : Y) :
      polyAction J (u x) (p • 1) * polyAction J (u x) (MonoidAlgebra.single g 1) =
        (Algebra.ofId O (MvPolynomial J O)).mapMatrix (p • u x g) := by
    rw [AlgHom.map_smul_of_tower, map_one, smul_one_mul, polyAction_single, one_smul, map_smul]
  simpa only [h_act, ← C_algebraMap_trace, trace_smul] using h𝒥.smul_trace_mem g

/-- If `𝒥` holds the traces of the ties against all `g` (part of `IsTraceIdeal`), then the tie
`τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` of index `k = (j, b)` lies in the left ideal spanned by
the elements with traces in `𝒥`. -/
lemma tie_mem_traceLeftIdeal (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    (k : J × Bool) :
    tieElement τ φ ε k ∈ traceLeftIdeal u 𝒥 := by
  refine mem_traceLeftIdeal_of_forall u 𝒥 fun g ↦ ?_
  have h_τ (x : Y) : polyAction J (u x) (MonoidAlgebra.single (τ k) 1 - 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (u x (τ k) - 1) := by
    rw [map_sub, map_sub, map_one, map_one, polyAction_single, one_smul]
  have h_φ (x : Y) :
      polyAction J (u x) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (aeval (u x (φ k)) ((X - 1) * ε k.1)) := by
    rw [← polyAction_aeval, mul_comm (X - 1 : O[X])]
    simp
  have h_act (x : Y) : polyAction J (u x) (tieElement τ φ ε k) *
      polyAction J (u x) (MonoidAlgebra.single g 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix ((u x (τ k) - 1) * u x g) -
        (MvPolynomial.X k.1 : MvPolynomial J O) • (Algebra.ofId O (MvPolynomial J O)).mapMatrix
          (aeval (u x (φ k)) ((X - 1) * ε k.1) * u x g) := by
    rw [tieElement, map_sub, map_smul, h_τ, h_φ, polyAction_single, one_smul, sub_mul,
      smul_mul_assoc, ← map_mul, ← map_mul]
  have h_X : algebraMap (MvPolynomial J O) (MvPolynomial J L) (MvPolynomial.X k.1) =
      MvPolynomial.X k.1 := by simp
  simp only [h_act]
  simpa only [trace_sub, trace_smul, map_sub, smul_eq_mul, map_mul, h_X,
    C_algebraMap_trace] using h𝒥.trace_relation_mem g k

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`. If the `S`-module `𝒥`
of families `Y → L[X j]` contains the traces under the `u x` of the `p g` and of the ties times `g`,
for `g : G`, then the tie ideal lies in the sum of `I ρ₀` and the left ideal spanned by the `r` with
the traces of all `r g` in `𝒥` (`traceLeftIdeal`). -/
lemma tieIdeal_le (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε) :
    tieIdeal u p τ φ ε ρ₀ ≤ traceLeftIdeal u 𝒥 ⊔
      (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] ρ₀) := by
  rw [tieIdeal]
  refine sup_le_sup_right (sup_le (sup_le ?_ ?_) ?_) _
  -- The three inclusions: what every `u x` kills, `p` times `I`, and the ties.
  · refine fun r hr ↦ mem_traceLeftIdeal_of_forall u 𝒥 fun g ↦ ?_
    have h_zero (x : Y) : polyAction J (u x) r = 0 :=
      RingHom.mem_ker.1 ((Submodule.mem_iInf _).1 hr x)
    simp [h_zero, ← Pi.zero_def]
  · rintro _ ⟨r, -, rfl⟩
    exact Ideal.mul_mem_left _ r (smul_one_mem_traceLeftIdeal u 𝒥 h𝒥)
  · exact span_le.2 (Set.range_subset_iff.2 (tie_mem_traceLeftIdeal u 𝒥 h𝒥))

end TiedRelations

end GoodTwists.Selmer

end RibetFirstOrder
