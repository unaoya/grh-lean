module

public import KeyTheorems.GoodTwists.Ribet.TiedRows

/-!
# Determinants of tied rows in Ribet's method

On the main summand, `exists_tiedRows_addVal_det_le` constructs matrices whose determinants
are bounded by cocycle lengths. On the characters, `characterRowImage` evaluates and clears
the pivot coordinates, and `nonempty_characterRows` builds matrices that work for all of
the characters at once using the Fitting bounds.

## Relation to the literature

Source: new. Matrices of tied rows with bounded determinants in Ribet's method, shown for this
proof.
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

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The matrix on the main summand -/

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Let `γ` act through
`ρ` as the scalar `y`, with `c₁ (y - 1) = 1`, and put `ρ₀ = n + (1 - n) (a - 1)` with
`n = c₁ (γ - 1)` (`tiedNormaliser`). Through `ρ` at `X j = 0` (`polyActionAtZero`), the row of `z γ`
has the same image as a tied row. -/
lemma normaliserRow_polyActionAtZero {r ι : Type} [Fintype r] [DecidableEq r]
    [Fintype ι] (ρ : G →* Matrix r r O) {γ : G} {y : O} (hργ : ρ γ = y • 1) {c₁ : O}
    (hc₁ : c₁ * (y - 1) = 1) (a : G) {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) :
    let t := (MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1) • normaliserRow z γ a c₁
    t ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁) ∧ ∀ j : ι,
      polyActionAtZero J ρ (t j) = polyActionAtZero J ρ (coordRows J ι (z γ) j) := by
  have h_one (A : Matrix r r O) : c₁ • (y • A - A) = A :=
    calc c₁ • (y • A - A) = (c₁ * (y - 1)) • A := by rw [mul_smul, sub_smul, one_smul]
      _ = A := by rw [hc₁, one_smul]
  refine ⟨sub_one_smul_normaliserRow_mem_tiedRows u hz γ a c₁ γ, fun j ↦ ?_⟩
  simp [normaliserRow, polyActionAtZero_single, hργ, h_one, mul_add, sub_mul, map_smul, sub_smul]

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Let the matrices
`ρ g` span, and let `γ` act through `ρ` as the scalar `y` with `c₁ (y - 1) = 1`. Let `b₀` bound the
length of the module of cocycles of `ρ` with values in `K/O` (`K` the fraction field) that obey the
linear relations among the families `(u x g - 1)_x` and vanish at the `τ k` and at `γ`. Then some
square matrix of tied rows, for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`),
has through `ρ` at `X j = 0` a determinant of valuation at most `b₀`. -/
lemma exists_tiedRows_addVal_det_le
  [IsDomain O] [IsDiscreteValuationRing O] [Fintype J] {r ι : Type} [Fintype r] [DecidableEq r]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤)
    {γ : G} {y : O}
    (hργ : ρ γ = y • 1) {c₁ : O} (hc₁ : c₁ * (y - 1) = 1) (a : G) {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀) :
    ∃ B₀ : Matrix ι ι (MvPolynomial J O)[G],
      (∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map (polyActionAtZero J ρ))).det ≤ b₀ := by
  -- At `X j = 0` the tie of index `k` is the row of `z (τ k)`.
  have h_τ (k : J × Bool) : ∃ t ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁), ∀ j : ι,
      polyActionAtZero J ρ (t j) = polyActionAtZero J ρ (coordRows J ι (z (τ k)) j) := by
    refine ⟨coordRows J ι (z (τ k)) - (MvPolynomial.X k.1 : MvPolynomial J O) •
        aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) • coordRows J ι (z (φ k)),
      coordRows_tau_sub_mem_tiedRows u hz k, fun j ↦ ?_⟩
    rw [Pi.sub_apply, map_sub, Pi.smul_apply, polyActionAtZero_X_smul, sub_zero]
  exact exists_block_rows u ρ hρ_span (polyActionAtZero J ρ) (MonoidAlgebra.of (MvPolynomial J O) G)
    (polyActionAtZero_single ρ) (coordRows J ι) (polyActionAtZero_coordRows ρ) gen z
    (tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) τ γ hb₀
    (coordRows_cocycle_mem_tiedRows u hz) (coordRows_gen_sub_single_mem_tiedRows u hz)
      (coordRows_linearCombination_mem_tiedRows u hz) h_τ
    ⟨_, normaliserRow_polyActionAtZero u ρ hργ hc₁ a hz⟩

/-! ### The matrix on the characters -/

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, let the generators
`gen` be the `δ w` and the `gen' i`, with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and
`x` (`AreCoordinates`), and let the character `ξ` be trivial at `γ`. Read rows on `ξ` with the
`δ`-coordinates forgotten (`evalRowAtChar`), apply a linear map `A`, and let `K` contain the image
of the tied rows for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`). Then for
every linear form `Ψ` with values in `O / p` on coordinate vectors that kills the vectors sent into
`K`, the function `Ψ ∘ z` is a cocycle for `ξ` in the sense of `IsCharacterCocycle`: it obeys the
linear relations among the families `(u x g - 1)_x`, vanishes at the `δ w`, and if it vanishes at
`γ` then every `ξ g - 1` kills its value at `a`. -/
lemma isCharacterCocycle_of_tiedRows [IsDomain O] [IsDiscreteValuationRing O] {ξ : G →* O}
    [Fintype W] {δ : W → G} {ι' : Type} [Fintype ι'] {gen' : ι' → G} {z : G → W ⊕ ι' → O}
    (hz : AreCoordinates u (δ ⊕ᵥ gen') z)
    {γ a : G} (hξγ : ξ γ = 1) (c₁ : O) {r' : Type}
    (A : (ι' → MvPolynomial J O) →ₗ[MvPolynomial J O] r' → MvPolynomial J O)
    {K : Submodule (MvPolynomial J O) (r' → MvPolynomial J O)}
    (hK : ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
      (MvPolynomial J O)).map (A ∘ₗ evalRowAtChar J ξ W ι') ≤ K) :
    ∀ c ∈ formsMod ((A ∘ₗ evalRowAtChar J ξ W ι').restrictScalars O ∘ₗ coordRows J (W ⊕ ι')) z K p,
      IsCharacterCocycle u ξ δ γ a c := by
  classical
  set Φ : (W ⊕ ι' → O) →ₗ[O] r' → MvPolynomial J O :=
    (A ∘ₗ evalRowAtChar J ξ W ι').restrictScalars O ∘ₗ coordRows J (W ⊕ ι')
  -- A tied row that `ξ` reads as `m` off the `δ`-coordinates puts `Φ m` into `K`.
  have h_row (m : W ⊕ ι' → O) {w : W ⊕ ι' → (MvPolynomial J O)[G]}
      (hw : w ∈ tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁))
      (h_read : ∀ i : ι', polyChar J ξ (w (inr i)) = MvPolynomial.C (m (inr i))) :
      Φ m ∈ K := by
    have h_eq : evalRowAtChar J ξ W ι' w = evalRowAtChar J ξ W ι' (coordRows J (W ⊕ ι') m) := by
      funext i
      rw [evalRowAtChar_apply, evalRowAtChar_apply, h_read, polyChar_coordRows]
    exact hK ⟨w, hw, congrArg A h_eq⟩
  have h_cocycle (g h : G) : Φ (z (g * h) - z g - ξ g • z h) ∈ K := by
    refine h_row _ (coordRows_cocycle_mem_tiedRows u hz g h) fun i ↦ ?_
    simp [polyChar_coordRows, polyChar_single]
  have h_δ (w : W) : Φ (z (δ w)) ∈ K := by
    refine h_row _ (coordRows_gen_sub_single_mem_tiedRows u hz (inl w)) fun i ↦ ?_
    simp [polyChar_coordRows]
  have h_rel (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      Φ (linearCombination O z θ) ∈ K :=
    h_row _ (coordRows_linearCombination_mem_tiedRows u hz θ hθ) fun i ↦
      polyChar_coordRows ξ _ (inr i)
  -- On `ξ`, the row `(g - 1) normaliserRow` is `(ξ g - 1) (c₁ z γ + z a)`, as `ξ γ = 1`.
  have h_fix (g : G) : Φ ((ξ g - 1) • (c₁ • z γ + z a)) ∈ K := by
    refine h_row _ (sub_one_smul_normaliserRow_mem_tiedRows u hz γ a c₁ g) fun i ↦ ?_
    simp [normaliserRow, polyChar_coordRows, polyChar_single, hξγ, AlgHom.map_smul_of_tower,
      MvPolynomial.smul_eq_C_mul]
  exact isCharacterCocycle_of_mem_formsMod u Φ z K ξ δ a γ c₁ h_cocycle h_δ h_rel h_fix

/-- The ties hold on the character `ξ e`. Let `u x` (`x : Y`) be matrix representations of the group
`G` over `O`, let the generators `gen` be the `δ w` and the `gen' i`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`), and let `ε k.1` have
the value `1` modulo `p` at `ξ e (φ k)`. Then the row of `z (τ k) - X k.1 · z (φ k)`, read on `ξ e`
with the `δ`-coordinates forgotten (`evalRowAtChar`) and then mapped by `A`, is the image of a tied
row for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`). -/
lemma tie_mem_map_tiedRows {t : ℕ} {ξ : Fin t → G →* O} [Fintype W] {δ : W → G}
    {ι' : Type} [Fintype ι'] {gen' : ι' → G} {z : G → W ⊕ ι' → O}
    (hz : AreCoordinates u (δ ⊕ᵥ gen') z)
    {γ a : G} {c₁ : O} (e : Fin t) {r' : Type}
    (A : (ι' → MvPolynomial J O) →ₗ[MvPolynomial J O] r' → MvPolynomial J O) (k : J × Bool)
    (hε : p ∣ (ε k.1).eval (ξ e (φ k)) - 1) :
    A (fun l : ι' ↦ polyChar J (ξ e) (coordRows J (W ⊕ ι') (z (τ k)) (inr l))) -
        (MvPolynomial.X k.1 : MvPolynomial J O) •
          A (fun l : ι' ↦ polyChar J (ξ e) (coordRows J (W ⊕ ι') (z (φ k)) (inr l))) ∈
      ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
        (MvPolynomial J O)).map (A ∘ₗ evalRowAtChar J (ξ e) W ι') := by
  -- On `ξ e` the factor is `1 + p c`; the row `p X c z (φ k)` is tied and corrects the tie.
  obtain ⟨c, hc⟩ : ∃ c : O, (ε k.1).eval (ξ e (φ k)) - 1 = p * c := hε
  have h_ε : polyChar J (ξ e)
      (aeval (MonoidAlgebra.single (φ k) (1 : MvPolynomial J O)) (ε k.1)) = 1 + .C p * .C c := by
    rw [← map_mul, ← hc, map_sub, map_one, add_sub_cancel]
    simp [polyChar_single, aeval_eq_sum_range, eval_eq_sum_range, MvPolynomial.smul_eq_C_mul]
  refine ⟨_, add_mem (coordRows_tau_sub_mem_tiedRows u hz k) (smul_mem_tiedRows u
    ((.X k.1 : MvPolynomial J O) • coordRows J (W ⊕ ι') (c • z (φ k)))), ?_⟩
  rw [← A.map_smul, ← A.map_sub, LinearMap.comp_apply]
  refine congrArg A (funext fun l ↦ ?_)
  have h_ring (x y₁ y₂ p' c' : MvPolynomial J O) :
      y₁ - x * ((1 + p' * c') * y₂) + p' * (x * (c' * y₂)) = y₁ - x * y₂ := by ring
  simp [h_ε, h_ring, coordRows, polyChar_single, evalRowAtChar_apply, MvPolynomial.smul_eq_C_mul]

/-- On the character `ξ`, retain the final coordinates of a row after subtracting
`∑ i, r (inl i) • ν i` with the entries of the pivot rows `ν i` read on `ξ`. -/
noncomputable def subtractCharacterPivotRows {S₀ S' : Type} [Fintype S₀] [Fintype S'] [DecidableEq S']
    (ξ : G →* O) (ν : S₀ → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]) :
    (S₀ ⊕ S' → MvPolynomial J O) →ₗ[MvPolynomial J O] S' → MvPolynomial J O :=
  vecMulLinear (fromRows (-of fun (i : S₀) (j : S') ↦ polyChar J ξ (ν i (inr (inr j))))
    (1 : Matrix S' S' (MvPolynomial J O)))

/-- The image of the rows in `N` on the character `ξ` after eliminating the pivot coordinates
`S₀` by the rows `ν i`. The resulting rows retain only the coordinates in `S'`. -/
noncomputable def characterRowImage {S₀ S' : Type} [Fintype S₀] [Fintype S'] [DecidableEq S'] (ξ : G →* O)
    (ν : S₀ → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G])
    (N : Submodule (MvPolynomial J O)[G] (W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G])) :
    Submodule (MvPolynomial J O) (S' → MvPolynomial J O) :=
  (N.restrictScalars (MvPolynomial J O)).map
    (subtractCharacterPivotRows ξ ν ∘ₗ evalRowAtChar J ξ W (S₀ ⊕ S'))

/-- The Fitting block of one character `ξ e`. Let `u x` (`x : Y`) be matrix representations of the
group `G` over `O`, a discrete valuation ring with valuation `v`, let `gen` list the `δ w` and the
members of `s₀` and of `s` (`ribetGenerators`), with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all
`g` and `x` (`AreCoordinates`), and let the characters be trivial on `γ`. Suppose that `p ≠ 0`, that
`ε j` is `1` modulo `p` at `ξ e (φ (j, b))`, and that every module `Z` of character cocycles for
`ξ e` satisfies `HasTriangleCost` along the `j` of type `ty j = e`. Read the tied rows for
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`) on `ξ e` (`evalRowAtChar`), and
subtract from the `s`-part of each row the `s`-parts of any given rows `ν i`, weighted by the
`s₀`-coordinates of the row. Then some `Γ`, whose constant term has valuation at most
`b e + (#{ty j = e} + #s) v(C)`, has `Γ ∏ X j` (over `ty j = e`) in the Fitting ideal of the image,
enlarged by the vectors over the colon ideal `(𝔫 : ∏ X j)` (over `ty j < e`). Here `𝔫` is spanned by
the monomials that do not divide the product of all variables (`nonDivisorIdeal`). `HasTriangleCost`
asks for a set `A ⊆ G` such that, with `Z₀` the part of `Z` vanishing on `A`: for `j` of type `e`
and `c ∈ Z₀`, `C` kills `c (τ (j, true)) - c (τ (j, false))` as soon as
`c (τ (i, true)) = c (τ (i, false))` for all `i < j` and `c (φ (i, true)) = c (φ (i, false))` for
the `i < j` of type `e`; and the length of `Z / Z₀` plus the length of `Z₁` modulo its `C`-torsion
is at most `b e`, for every submodule `Z₁ ≤ Z₀` whose members vanish at all `τ k` and have
`c (φ (j, true)) = c (φ (j, false))` for `j` of type `e`. -/
lemma exists_mem_fittingIdeal_character
  [IsDomain O] [IsDiscreteValuationRing O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0) {C : O} (ty : J →o Fin t)
    {b : Fin t → ℕ∞} (e : Fin t) (hε : ∀ k : J × Bool, p ∣ (ε k.1).eval (ξ e (φ k)) - 1)
    (h_cost : ∀ Z : Submodule O (G → Unit → QuotSpan p),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (ν : s₀ → W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) :
    ∃ Γ : MvPolynomial J O,
      addVal O (constantCoeff Γ) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C ∧
      Γ * ∏ j : J with ty j = e, MvPolynomial.X j ∈ fittingIdeal
        (characterRowImage (ξ e) ν
          (tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)) ⊔
        (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} • ⊤) := by
  let Λ : Type := MvPolynomial J O
  let v : (W ⊕ s₀ ⊕ s → O) →ₗ[O] W ⊕ s₀ ⊕ s → Λ[G] := coordRows J (W ⊕ s₀ ⊕ s)
  let A : (s₀ ⊕ s → Λ) →ₗ[Λ] s → Λ := subtractCharacterPivotRows (ξ e) ν
  let F : (W ⊕ s₀ ⊕ s → Λ[G]) →ₗ[Λ] s → Λ := A ∘ₗ evalRowAtChar J (ξ e) W (s₀ ⊕ s)
  let K : Submodule Λ (s → Λ) :=
    characterRowImage (ξ e) ν
      (tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)) ⊔
      (nonDivisorIdeal O J).colon {∏ j with ty j < e, MvPolynomial.X j} • ⊤
  let Φ : (W ⊕ s₀ ⊕ s → O) →ₗ[O] s → Λ := F.restrictScalars O ∘ₗ v
  have h_cocycle : ∀ c ∈ formsMod Φ z K p, IsCharacterCocycle u (ξ e) δ γ a c :=
    isCharacterCocycle_of_tiedRows u hz (hξγ e) c₁ A le_sup_left
  have h_smul (w : W ⊕ s₀ ⊕ s → O) : Φ (p • w) ∈ K :=
    mem_sup_left ⟨p • v w, smul_mem_tiedRows u (v w), by simp [Φ, F, A]⟩
  have h_gen (g : s) : Φ (z g) - Pi.single g (1 : Λ) ∈ K := by
    have h_unit : F (Pi.single (inr (inr g)) 1) = Pi.single g 1 := by
      ext1
      simp [Λ, F, A, subtractCharacterPivotRows, evalRowAtChar_apply, vecMul_eq_sum,
        Pi.single_apply, one_apply, ite_apply, eq_comm]
    have h_row : Φ (z g) - Pi.single g 1 = F (v (z g) - Pi.single (inr (inr g)) 1) := by
      simp [Φ, h_unit]
    rw [h_row]
    exact mem_sup_left (mem_map_of_mem (coordRows_gen_sub_single_mem_tiedRows u hz (inr (inr g))))
  have h_tie (k : J × Bool) : Φ (z (τ k)) - (MvPolynomial.X k.1 : Λ) • Φ (z (φ k)) ∈ K :=
    mem_sup_left (tie_mem_map_tiedRows u hz e A k (hε k))
  refine exists_mul_prod_X_mem_fittingIdeal hp (h_cost _ h_cocycle) h_smul h_gen
    (fun j ↦ h_tie (j, true)) (fun j ↦ h_tie (j, false)) fun j hj i hij ↦ ?_
  -- An earlier variable `X i` has type `e`, or it lies in the colon ideal.
  have hj_type : ty j = e := by simpa using hj
  obtain h_eq | h_lt : ty i = e ∨ ty i < e := ((ty.mono hij.le).trans_eq hj_type).eq_or_lt
  · exact .inl (by simp [h_eq])
  · exact .inr fun w ↦ mem_sup_right (smul_mem_smul (X_mem_colon_nonDivisorIdeal h_lt) mem_top)

/-- Complete the rows `L k` (`k : κ`) to a square matrix by, for each `w : W`, the row with entry
`o w (δ w)` at `inl w` and `0` elsewhere. If the character `ξ` is `1` at every `δ w`, then this
matrix read on `ξ` (`polyChar`) is block triangular. Its determinant is `∏ o w (1)` times the
determinant of the matrix `L k (inr k')` read on `ξ`, that is, the `L k` without the coordinates in
`W`. -/
lemma det_map_polyChar_tame_rows {κ : Type} [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {ξ : G →* O} {δ : W → G} (hξδ : ∀ w : W, ξ (δ w) = 1) (o : W → O[X])
    (L : κ → W ⊕ κ → (MvPolynomial J O)[G]) :
    ((of (Sum.elim (fun w : W ↦
        Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) L)).map
          (polyChar J ξ)).det =
      .C (∏ w : W, (o w).eval 1) *
        ((of fun k k' : κ ↦ L k (inr k')).map (polyChar J ξ)).det := by
  set P : Matrix (W ⊕ κ) (W ⊕ κ) (MvPolynomial J O) := (of (Sum.elim (fun w : W ↦
    Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) L)).map
      (polyChar J ξ) with hP
  have h_blocks : P = fromBlocks (diagonal fun w ↦ .C ((o w).eval 1)) 0 P.toBlocks₂₁
      ((of fun k k' : κ ↦ L k (inr k')).map (polyChar J ξ)) := by
    ext1 (w | k) (w' | k')
    · simp [hP, polyChar_single, hξδ, diagonal_apply, Pi.single_apply, eq_comm,
        apply_ite (polyChar J ξ), aeval_eq_sum_range, MvPolynomial.smul_eq_C_mul,
        eval_eq_sum_range]
    · simp [hP]
    · rfl
    · rfl
  rw [h_blocks, det_fromBlocks_zero₁₂, det_diagonal, map_prod]

/-- The matrices for the characters `ξ e`: weights `w e i` (`coeff`) and matrices `B e i`
(`charMatrix`) over `O[X j]` whose weighted determinants add up to `d e` (`detSum`); matrices `M i`
(`tiedMatrix`) of tied rows with `det (M i on ξ e) = c₀ det (B e (i e))`, where `c₀` is `C ^ #s`
times the product of the values at `1` of the polynomials `o`; and `d e + ζ e = Γ e ∏ X j`
(`ty j = e`), with `ζ e` (`correction`) in the colon ideal `(𝔫 : ∏ X j)` (`ty j < e`,
`𝔫 = nonDivisorIdeal O J`) and `Γ e` (`multiplier`) of constant term of valuation at most
`b e + (#{ty j = e} + #s) * addVal O C`. -/
structure CharacterRows [IsDomain O] [IsDiscreteValuationRing O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    (ξ : Fin t → G →* O) [Fintype W] [DecidableEq W] (δ : W → G) (o : W → O[X])
    (s₀ s : Finset G) (γ a : G) (c₁ C p : O) (τ φ : J × Bool → G) (ε : J → O[X]) (ty : J →o Fin t)
    (b : Fin t → ℕ∞) where
  /-- The number of matrices on each character. -/
  count : Fin t → ℕ
  /-- The weights `w e i`. -/
  coeff : ∀ e : Fin t, Fin (count e) → MvPolynomial J O
  /-- The matrices `B e i` over `O[X j]`. -/
  charMatrix : ∀ e : Fin t, Fin (count e) → Matrix s s (MvPolynomial J O)
  /-- The matrices `M i` of tied rows, one for each choice of a `B e i` on every character. -/
  tiedMatrix : (∀ e : Fin t, Fin (count e)) → Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) (MvPolynomial J O)[G]
  /-- The multipliers `Γ e` of `∏ X j`. -/
  multiplier : Fin t → MvPolynomial J O
  /-- The sums `d e` of the weighted determinants. -/
  detSum : Fin t → MvPolynomial J O
  /-- The parts `ζ e` in the colon ideals. -/
  correction : Fin t → MvPolynomial J O
  /-- The rows of the `M i` are tied. -/
  tied : ∀ (i : ∀ e : Fin t, Fin (count e)) (j : W ⊕ s₀ ⊕ s),
    tiedMatrix i j ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)
  /-- On `ξ e`, `M i` has determinant `c₀ det (B e (i e))`. -/
  det_map : ∀ (i : ∀ e : Fin t, Fin (count e)) (e : Fin t),
    ((tiedMatrix i).map (polyChar J (ξ e))).det =
    .C ((∏ v : W, (o v).eval 1) * C ^ #s) * (charMatrix e (i e)).det
  /-- The weighted determinants on `ξ e` add up to `d e`. -/
  sum_det : ∀ e : Fin t, ∑ i : Fin (count e), coeff e i * (charMatrix e i).det = detSum e
  /-- The bound for the constant term of `Γ e`. -/
  addVal_constantCoeff_le : ∀ e : Fin t,
    addVal O (constantCoeff (multiplier e)) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C
  /-- `ζ e` times the product of the variables of earlier types lies in `nonDivisorIdeal`. -/
  correction_mem_colon : ∀ e : Fin t,
    correction e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j}
  /-- `d e + ζ e = Γ e ∏ X j` over the `j` of type `e`. -/
  add_eq_mul_prod : ∀ e : Fin t, detSum e + correction e = multiplier e * ∏ j : J with ty j = e,
    MvPolynomial.X j

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, and let `gen` list the
`δ w` and the members of `s₀` and of `s` (`ribetGenerators`), with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Suppose that
`p ≠ 0`, that the characters `ξ e` are trivial on `γ`, and that in every module of character
cocycles for a `ξ e` a member that vanishes on `s` is zero (`IsDetectedBy`). Then there are tied
rows `ν i`, for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`), whose `s₀`-part
is the unit vector `i` on every character. -/
lemma exists_unit_rows_mem_tiedRows
  [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq G] {t : ℕ} {ξ : Fin t → G →* O}
    [Fintype W] [DecidableEq W] {δ : W → G} {s₀ s : Finset G} {z : G → W ⊕ s₀ ⊕ s → O}
    (hz : AreCoordinates u (ribetGenerators δ s₀ s) z) {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1)
    (c₁ : O) (hp : p ≠ 0)
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    ∃ ν : s₀ → W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G],
      (∀ i : s₀, ν i ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)) ∧
      ∀ (e : Fin t) (i j : s₀), polyChar J (ξ e) (ν i (inr (inl j))) = if j = i then 1 else 0 := by
  let N : Submodule (MvPolynomial J O)[G] (W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) :=
    tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)
  -- The forms modulo `p` that kill the image of `N` give cocycles, so `s` detects them.
  have h_one (e : Fin t) (i : s₀) :
      ∃ w ∈ N, ∀ j : s₀, polyChar J (ξ e) (w (inr (inl j))) = if j = i then 1 else 0 := by
    let F : (W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) →ₗ[MvPolynomial J O] s₀ → MvPolynomial J O :=
      LinearMap.funLeft _ _ inl ∘ₗ evalRowAtChar J (ξ e) W (s₀ ⊕ s)
    let Z : Submodule O (G → Unit → QuotSpan p) :=
      formsMod (F.restrictScalars O ∘ₗ coordRows J (W ⊕ s₀ ⊕ s)) z
        ((N.restrictScalars (MvPolynomial J O)).map F) p
    have hZ : ∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c :=
      isCharacterCocycle_of_tiedRows u hz (hξγ e) c₁ (LinearMap.funLeft _ _ inl) le_rfl
    exact exists_unit_row (polyChar J (ξ e)) N (coordRows J (W ⊕ s₀ ⊕ s)) (ribetGenerators δ s₀ s) z
      hp (smul_mem_tiedRows u) (coordRows_gen_sub_single_mem_tiedRows u hz)
      (ribetGenerators_inr_inr δ s₀ s) F
      (fun _ _ ↦ rfl) (h_detect e Z hZ) i
  choose rows h_rows h_eval using h_one
  let order := List.ofFn (id : Fin t → Fin t)
  let ν := commonUnitRow (fun j : s₀ ↦ inr (inl j)) order rows
  have h_row (i : s₀) :=
    commonUnitRow_spec (fun e ↦ polyChar J (ξ e)) N (fun j : s₀ ↦ inr (inl j)) order
      rows h_rows h_eval i
  exact ⟨ν, fun i ↦ (h_row i).1, fun e i ↦
    (h_row i).2 e ((List.mem_ofFn' (id : Fin t → Fin t) e).2 ⟨e, rfl⟩)⟩

/-- Let the rows `ν i ∈ N` be the unit vectors on the `S₀`-coordinates under the character `χ`
(`polyChar`). Read `N` on `χ` (`evalRowAtChar`) and eliminate the `S₀`-coordinates by the `ν i`. An
element `d` of the Fitting ideal of the image is a combination of determinants of matrices `B i`
whose rows lift to rows `B' i j ∈ N`: on `χ`, `B' i j` is zero on the `S₀`-coordinates and is row
`j` of `B i` on the `S'`-coordinates. -/
lemma exists_sum_mul_det_of_mem_fittingIdeal_evalRowAtChar {S₀ S' : Type} [Fintype S₀]
    [DecidableEq S₀] [Fintype S'] [DecidableEq S'] (χ : G →* O)
    {N : Submodule (MvPolynomial J O)[G] (W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G])}
    {ν : S₀ → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, polyChar J χ (ν i (inr (inl j))) = if j = i then 1 else 0)
    {d : MvPolynomial J O}
    (hd : d ∈ fittingIdeal (characterRowImage χ ν N)) :
    ∃ (l : ℕ) (w : Fin l → MvPolynomial J O) (B : Fin l → Matrix S' S' (MvPolynomial J O))
      (B' : Fin l → S' → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]),
      (∀ (i : Fin l) (j : S'), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : S') (k : S₀), polyChar J χ (B' i j (inr (inl k))) = 0) ∧
      (∀ (i : Fin l) (j : S'), (fun k : S' ↦ polyChar J χ (B' i j (inr (inr k)))) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by
  unfold characterRowImage at hd
  obtain ⟨l, w, B, B₁, hB₁, hB₁_eq, hw⟩ := exists_sum_mul_det_of_mem_fittingIdeal_map hd
  let B' (i : Fin l) (j : S') := subCoordinateLinearCombination ν (B₁ i j)
  have h_clear (i : Fin l) (j : S') := subCoordinateLinearCombination_spec (polyChar J χ) hν hν_eq (hB₁ i j)
  exact ⟨l, w, B, B', fun i j ↦ (h_clear i j).1, fun i j ↦ (h_clear i j).2.1,
    fun i j ↦ (h_clear i j).2.2.trans (hB₁_eq i j), hw⟩

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, let `gen` list the
`δ v` and the members of `s₀` and of `s` (`ribetGenerators`), with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`), and put
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`). The characters `ξ e` are
trivial on `γ` and on the `δ v`; `o v * (X - 1)` kills the `u x (δ v)`; `p ≠ 0` and `ε j` is `1`
modulo `p` at the `ξ e (φ (j, b))`; `q e` is `C` on `ξ e` and `0` on the other characters. Every
module `Z` of character cocycles for `ξ e` satisfies `HasTriangleCost` along the `j` of type
`ty j = e`, and a member of `Z` that vanishes on `s` is zero (`IsDetectedBy`). Then
(`CharacterRows`) there are matrices `B e i` and weights `w e i` over `O[X j]`, and for each choice
`i` of one `B e (i e)` on every character a matrix of tied rows with determinant
`(∏ o v (1)) C ^ #s det (B e (i e))` on `ξ e`, such that `∑ w e i det (B e i)` is `Γ e ∏ X j` (over
`ty j = e`) modulo the colon ideal `(nonDivisorIdeal O J : ∏ X j)` (over `ty j < e`), for a
polynomial `Γ e` whose constant term has valuation at most `b e + (#{ty j = e} + #s) * addVal O C`.
`HasTriangleCost` asks for a set `A ⊆ G` such that, with `Z₀` the part of `Z` vanishing on `A`: for
`j` of type `e` and `c ∈ Z₀`, `C` kills `c (τ (j, true)) - c (τ (j, false))` as soon as
`c (τ (i, true)) = c (τ (i, false))` for all `i < j` and `c (φ (i, true)) = c (φ (i, false))` for
the `i < j` of type `e`; and the length of `Z / Z₀` plus the length of `Z₁` modulo its `C`-torsion
is at most `b e`, for every submodule `Z₁ ≤ Z₀` whose members vanish at all `τ k` and have
`c (φ (j, true)) = c (φ (j, false))` for `j` of type `e`. -/
lemma nonempty_characterRows [IsDomain O] [IsDiscreteValuationRing O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]}
    (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
    (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0) {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0)
    (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1) {C : O}
    {q : Fin t → (MvPolynomial J O)[G]}
    (hq : ∀ e e' : Fin t, polyChar J (ξ e') (q e) = if e' = e then .C C else 0)
    (ty : J →o Fin t) {b : Fin t → ℕ∞}
    (h_cost : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    Nonempty (CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b) := by
  let Λ : Type := MvPolynomial J O
  let η (e : Fin t) : Λ[G] →ₐ[Λ] Λ := polyChar J (ξ e)
  let N : Submodule Λ[G] (W ⊕ s₀ ⊕ s → Λ[G]) :=
    tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)
  obtain ⟨ν, hν, hν_eq⟩ : ∃ ν : s₀ → W ⊕ s₀ ⊕ s → Λ[G], (∀ i : s₀, ν i ∈ N) ∧
      ∀ (e : Fin t) (i j : s₀), η e (ν i (inr (inl j))) = if j = i then 1 else 0 :=
    exists_unit_rows_mem_tiedRows u hz hξγ c₁ hp h_detect
  -- `K e` is the image of `N` on `ξ e`, with the `s₀`-coordinates eliminated by the `ν i`, and
  -- `𝔮 e` is the colon ideal of the variables of earlier types.
  let K (e : Fin t) : Submodule Λ (s → Λ) := characterRowImage (ξ e) ν N
  let 𝔮 (e : Fin t) : Ideal Λ := (nonDivisorIdeal O J).colon {∏ j with ty j < e, .X j}
  have h_block (e : Fin t) : ∃ Γ : Λ,
      addVal O (constantCoeff Γ) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C ∧
      Γ * ∏ j with ty j = e, .X j ∈ fittingIdeal (K e ⊔ 𝔮 e • ⊤) :=
    exists_mem_fittingIdeal_character u hz hξγ c₁ hp ty e (hε e) (h_cost e) ν
  choose Γ hΓ_val hΓ using h_block
  have h_split (e : Fin t) :
      ∃ d ∈ fittingIdeal (K e), ∃ ζ ∈ 𝔮 e, d + ζ = Γ e * ∏ j with ty j = e, .X j :=
    mem_sup.1 (fittingIdeal.sup_smul_top_le (hΓ e))
  choose d hd ζ hζ hdζ using h_split
  have h_expand (e : Fin t) : ∃ (l : ℕ) (w : Fin l → Λ) (B : Fin l → Matrix s s Λ)
      (B' : Fin l → s → W ⊕ s₀ ⊕ s → Λ[G]),
      (∀ (i : Fin l) (j : s), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : s) (k : s₀), η e (B' i j (inr (inl k))) = 0) ∧
      (∀ (i : Fin l) (j : s), (fun k : s ↦ η e (B' i j (inr (inr k)))) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d e :=
    exists_sum_mul_det_of_mem_fittingIdeal_evalRowAtChar (ξ e) hν (hν_eq e) (hd e)
  choose l w B B' hB' hB'_zero hB'_eq hw using h_expand
  -- Choose one `B e (i e)` for each `e`. Without the coordinates of the `δ v`, the rows `ν j` and
  -- `B' e (i e) j` meet the hypotheses of `exists_rows_det_eq_pow_mul_det`.
  let forget : (W ⊕ s₀ ⊕ s → Λ[G]) →ₗ[Λ[G]] s₀ ⊕ s → Λ[G] := LinearMap.funLeft _ _ inr
  have h_several (i : ∀ e : Fin t, Fin (l e)) : ∃ M' : Matrix (s₀ ⊕ s) (s₀ ⊕ s) Λ[G],
      (∀ k : s₀ ⊕ s, ∃ r ∈ N, forget r = M' k) ∧
      ∀ e : Fin t, (M'.map (η e)).det = .C C ^ #s * (B e (i e)).det := by
    simpa using exists_rows_det_eq_pow_mul_det η (μ := fun _ ↦ .C C) hq (N.map forget)
      (fun e j ↦ ⟨forget (ν j), mem_map_of_mem (hν j), hν_eq e j⟩) (fun e ↦ B e (i e))
      fun e j ↦ ⟨forget (B' e (i e) j), mem_map_of_mem (hB' e (i e) j), hB'_zero e (i e) j,
        congrFun (hB'_eq e (i e) j)⟩
  -- The rows of `M' i` come from tied rows `L i k`; the relations of the `δ v` complete them.
  choose M' hM' hM'_det using h_several
  choose L hL hL_eq using hM'
  let M (i : ∀ e : Fin t, Fin (l e)) : Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) Λ[G] :=
    of (Sum.elim (fun v ↦ Pi.single (inl v) (aeval (MonoidAlgebra.of Λ G (δ v)) (o v))) (L i))
  have hM (i : ∀ e : Fin t, Fin (l e)) (j : W ⊕ s₀ ⊕ s) : M i j ∈ N := by
    obtain v | k := j
    · exact single_mem_tiedRows u (fun _ ↦ rfl) hδ_poly v
    · exact hL i k
  have hM_det (i : ∀ e : Fin t, Fin (l e)) (e : Fin t) :
      ((M i).map (η e)).det = .C ((∏ v : W, (o v).eval 1) * C ^ #s) * (B e (i e)).det := by
    have forget_L : (of fun k k' : s₀ ⊕ s ↦ L i k (inr k')) = M' i := funext (hL_eq i)
    rw [det_map_polyChar_tame_rows (fun v ↦ hξδ v e), forget_L, hM'_det, map_mul, map_pow,
      mul_assoc]
  exact ⟨{ count := l, coeff := w, charMatrix := B, tiedMatrix := M, multiplier := Γ
           detSum := d, correction := ζ
           tied := hM
           det_map := hM_det
           sum_det := hw
           addVal_constantCoeff_le := hΓ_val
           correction_mem_colon := hζ
           add_eq_mul_prod := hdζ }⟩

end Steps

end GoodTwists.Selmer

end RibetFirstOrder
