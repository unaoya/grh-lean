module

public import KeyTheorems.Exchange.Squares.ComposedLifts

/-!
# One square: up then down against down then up

The exchange identity `Exchange.exchange_identity` for the space `U₁ ⊕ U₂`, read as a statement
on theta lifts of forms from `U₁` to `U₂`: its kernels are products of kernels for `U₁` and `U₂`.

* `Exchange.pairTransposedLift_comp_pairLift_mul`,
  `Exchange.pairLift_comp_pairTransposedLift_mul`: the path up to `A` and down, and the path
  down to `A'` and up, transform by the tame character.
* `Exchange.IsSquare`: the conditions on the four pairs of a square.
* `Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul`: for four pairs with their own
  splitting characters, the two paths agree on matched functions up to the factor `κ / c`, where `κ`
  may be zero.
* `Exchange.one_square_identity_of_isEdgeFamily`: the case of two families of characters indexed
  by finite types, in the form of the relation `Exchange.SquareLaw`.

Notions from other files:
* `Weil.modDatum S T 𝔪 Ψ v`: the theta datum on `Hom(S, T)` with real part the Fock vector `v`, given
  by the function `Ψ` on matrices modulo `𝔪` at the places dividing `𝔪` and by the vacuum elsewhere.
  The point datum at `x` is the case `Ψ = Pi.single x 1`, the indicator function of `x`;
* `Weil.Fock.fockMoment N v` is `∫ (1 + ‖z‖) ^ N * |v z| dz`, the moment of order `N` of the Fock
  vector `v`;
* a type of forms on a space is a function on its real unitary group, which prescribes the
  behavior of a form at the infinite places;
* `ClassField.AutChar E`: the continuous characters of `[U(1)]`, the norm-one ideles of `E` modulo those
  from `E`;
* `ThetaLift.Exchange.pairLift`, `ThetaLift.Exchange.pairTransposedLift`: the lift and the transposed lift;
* `ThetaLift.Exchange.IsPairEdge a b e e' P`, an edge `e → e'`: each of the families of characters `a`,
  `b` has a fixed weight, and for these weights the types `e`, `e'` and the Fock vector of `P` are
  such that the theta integral lifts forms of type `e` to forms of type `e'`;
  `ThetaLift.Exchange.IsEdgeFamily` asks this of one family of characters indexed by finite types;

## Relation to the literature

Source: new. The exchange identity read as one square of theta lifts, shown for this proof. The
references below concern ingredients.

A transposed lift followed by a lift is a multiple, possibly zero, of a lift followed by a
transposed lift. For forms on two unitary groups, the theta liftings through a group `A` and through
a group `A'` of no larger rank agree on matched ramified data, up to the L-value constant of the
exchange theorem and a factor free of the twist that may be zero. This moves lifts past each other
in chains. The seesaw principle and a rank-one exchange of periods are known in the literature.
Related work: Kudla, Seesaw dual reductive pairs, 1984; Chan, Period identities of CM forms on
quaternion algebras, 2020; He, Compositions of theta correspondences, 2005.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil

open ThetaLift

open Exchange

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange

open MeasureTheory Matrix Fintype Fock Space WeilData Rows NumberField

variable {E n n' n₁ n₂ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-- The lift followed by the transposed lift with point data from the two column blocks of `x`. -/
def columnBlockPairLiftComp (V : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
    {e : GInf E s' → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    (a₁ a₂ b₁ b₂ : AutChar E)
    (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ)
    {𝔪 : Modulus E} (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
  pairTransposedLift U₂ V a₂ b₂ P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
    pairLift U₁ V a₁ b₁ P₁ (Pi.single x.toCols₁ 1) e₁ e

/-- The transposed lift followed by the lift with point data from the two row blocks of `y`. -/
def rowBlockPairLiftComp (V' : Space E n s) (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
    {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    (a₁' a₂' b₁' b₂' : AutChar E)
    (P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ)
    {𝔪 : Modulus E} (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
  pairLift V' U₂ b₂' a₂' P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
    pairTransposedLift V' U₁ b₁' a₁' P₁' (Pi.single y.toRows₁ 1) e₁ e'

/-- For matched `Ψ`, `Ψ'`, the square identity is `κ • (∑ x, Ψ x • Θ i x) = c • (∑ y, Ψ' y • Θ' i y)`.
The right-hand coefficient `c` is nonzero and `κ` may vanish.

The family satisfies `IsSquare`: the four pairs are edges; `ν i` is tame for `𝔪 i ≠ 1`: weight `μ`
at infinity, tame part nontrivial exactly at the places dividing `𝔪 i`, defining `χ i` on the
residue ring; `card n' = card n + 2 gap`; the number `N` of negative signs of `W = U₁ ⊕ U₂` is that of
`V` and `V'` together, with `2 N + 2 ≤ card (n₁ ⊕ n₂) ≤ 2 μ τ + 2 N`; the splitting characters
`x ↦ α (x / x̄) * υ x ^ (-m)` of spaces of rank `m` with character `α`, `υ` being the splitting
character of the Weil data, multiply in pairs to the inverse base change of `ν i`. Let `σ` order the
index set of `W` as that of `V'` followed by that of `V`. Let `Θ i x` be the lift from `U₁` to `V`
followed by the transposed lift to `U₂`, and `Θ' i y` the transposed lift to `V'` followed by the
lift to `U₂`, the data modulo `𝔪 i` being the indicator functions of the blocks of `x`, `y`.

The normalization multiplier `K` is positive. The comparison `κ` from
`exists_integral_sourceSumThetaIntegrand_eq_mul_integral_lift` scales the pairing for the polynomial lift
through `V` to the integral for the real exchange datum. It may be zero. For each `i` there is `c` with
`‖c‖ ^ 2 = K * lValueProd (𝔪 i).places (ν i) gap`. Here `lValueProd S ν gap = ∏_{w ∈ S} q_w ^ (gap ^ 2) ∏_{1 ≤ z ≤ gap} |L^S(z, ν)| ^ 2`, with `q_w`
the residue cardinality and `L^S(z, ν)` the Euler product of the base change of `ν` outside
`S ∪ S̄`. Matched over the whole residue ring (`⊤`) means: as `k` runs over the invertible matrices
indexed by `n₁ ⊕ n₂`, `Ψ` vanishes off the blocks `x` of rows `n'` of `k⁻¹`, `Ψ'` vanishes off the
blocks `y` of columns `n` of `k`, and `Ψ x = χ i (det k) * Ψ' y` for the two blocks of one `k`. -/
theorem exists_sum_pairLift_comp_pairTransposedLift_eq_smul
    (V' : Space E n s) (V : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
    {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
    {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ} (σ : n ⊕ n' ≃ n₁ ⊕ n₂) {gap : ℕ}
    {μ : InfinitePlace E → ℤ} {𝔪 : I → Modulus E} {ν : I → AutChar E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h_square : IsSquare e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂' gap μ 𝔪 ν χ) :
    let Θ (i : I) :=
      columnBlockPairLiftComp V U₁ U₂ (e := e) (e₁ := e₁) (e₂ := e₂)
        (a₁ i) (a₂ i) (b₁ i) (b₂ i) P₁ P₂ (𝔪 := 𝔪 i)
    let Θ' (i : I) :=
      rowBlockPairLiftComp V' U₁ U₂ (e' := e') (e₁ := e₁) (e₂ := e₂)
        (a₁' i) (a₂' i) (b₁' i) (b₂' i) P₁' P₂' (𝔪 := 𝔪 i)
    ∃ K > (0 : ℝ),
      ∃ (w : PairFock E (s₁ ⊕ᵥ s₂) s') (κ : ℂ), IsSchwartzVector w ∧
      (∀ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing), HasLeftInv xᵀ →
        ∀ (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)),
        ∫ q : (G E s₁ × G E s₂) × G E s',
          sourceSumThetaIntegrand V U₁ U₂ (b₁ i / b₂ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w q
            ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod V.quotMeasure =
          κ * ∫ g : G E s₂, f₂ g * Θ i x f₁ g ∂U₂.quotMeasure) ∧
      ∀ i : I, ∃ c : ℂ,
      c ≠ 0 ∧ ‖c‖ ^ 2 = K * lValueProd (𝔪 i).places (ν i) gap ∧
      ∀ (Ψ : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing → ℂ)
        (Ψ' : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing → ℂ),
        AreMatched ⊤ σ (χ i) Ψ Ψ' →
          κ • (∑ x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing, Ψ x • Θ i x) =
            c • (∑ y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing, Ψ' y • Θ' i y) := by
  intro Θ Θ'
  obtain ⟨h_signs, h_rank, h_range, h_tame, h₁, h₂, h₁', h₂', ha, ha', hb₁, hb₂⟩ := h_square
  -- All four products of characters of `[U(1)]` are the character `rankTwist ν⁻¹` of `W`.
  have h_card : card (n₁ ⊕ n₂) = card n' + card n := by simp [← card_congr σ, add_comm]
  have h_even : 2 ∣ card (n₁ ⊕ n₂) := ⟨card n + gap, by omega⟩
  replace ha (i : I) : a₁ i * a₂ i = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂) :=
    (spaceChar_mul_spaceChar_eq_iff card_sum h_even).1 (ha i)
  replace ha' (i : I) : a₁' i * a₂' i = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂) :=
    (spaceChar_mul_spaceChar_eq_iff card_sum h_even).1 (ha' i)
  have hb (i : I) : b₁ i * b₁' i = b₂ i * b₂' i := by
    rw [(spaceChar_mul_spaceChar_eq_iff h_card h_even).1 (hb₁ i),
      (spaceChar_mul_spaceChar_eq_iff h_card h_even).1 (hb₂ i)]
  have h𝔪 (i : I) : Nonempty (𝔪 i).places := by
    obtain ⟨h_places, -⟩ := h_tame i
    exact h_places
  -- One character `ν₀` relates both pairs: `b₂ * ν₀ = b₁` on `V` and `b₁' * ν₀ = b₂'` on `V'`.
  let ν₀ (i : I) : AutChar E := b₁ i / b₂ i
  have hν₀ (i : I) : b₂ i * ν₀ i = b₁ i := mul_div_cancel (b₂ i) (b₁ i)
  have hν₀' (i : I) : b₁' i * ν₀ i = b₂' i := by
    rw [← mul_div_assoc, mul_comm, hb, mul_div_cancel_left]
  -- Apply the exchange identity to the Fock vector `v` of the product of `P₁'` and `P₂'`.
  let v : PairFock E s (s₁ ⊕ᵥ s₂) :=
    polyVector _ (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')
  have hv : IsSchwartzVector v := fun N ↦ fockMoment_polyVector_ne_top N _
  obtain ⟨K, hK, w, hw, h_exch⟩ :=
    exchange_identity (U₁.sum U₂) V V' σ h_signs h_rank h_range hv
  obtain ⟨κ, hκ⟩ := exists_integral_sourceSumThetaIntegrand_eq_mul_integral_lift V U₁ U₂ h₁ h₂ hν₀ h𝔪 hw
  refine ⟨K, hK, w, κ, hw, hκ, fun i ↦ ?_⟩
  obtain ⟨c, hc, h_size, h_exch_i⟩ := h_exch (𝔪 i) (ν i) (χ i) (h_tame i)
  refine ⟨c, hc, h_size, fun Ψ Ψ' h_matched ↦ ?_⟩
  -- Forms are determined by their pairings with the forms `f₂ = conj z` of type `ē₂`.
  refine LinearMap.ext fun f₁ ↦ ext_inner_left ℂ fun z ↦ ?_
  let f₂ : U₂.Form (star e₂) := conjForm rfl z
  have hf₁ : f₁.val ∈ U₁.RapidAutomorphicForm := f₁.prop.mem_rapidAutomorphicForm h₁.isCuspKernel
  have hf₂ : f₂.val ∈ U₂.RapidAutomorphicForm := f₂.prop.mem_rapidAutomorphicForm h₂.isCuspKernel
  have h_inner (L : U₂.Form e₂) : inner ℂ z L = ∫ g, f₂ g * L g ∂U₂.quotMeasure := rfl
  let μU : Measure (G E s₁ × G E s₂) := U₁.quotMeasure.prod U₂.quotMeasure
  let F (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) : (G E s₁ × G E s₂) × G E s' → ℂ :=
    sourceSumThetaIntegrand V U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w
  let F' (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) : (G E s₁ × G E s₂) × G E s → ℂ :=
    targetSumThetaIntegrand V' U₁ U₂ (ν₀ i) (a₁' i * a₂' i) (b₁' i) f₁ f₂ y v
  -- The exchange identity at `g₁ ⊕ g₂`, expanded in point data and multiplied by
  -- `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`.
  have h_exch_at (g : G E s₁ × G E s₂) : ∫ h, ∑ x, Ψ x • F x (g, h) ∂V.quotMeasure =
      c * ∫ h, ∑ y, Ψ' y • F' y (g, h) ∂V'.quotMeasure := by
    have h_theta : thetaIntegral (U₁.sum U₂) V (rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)) (b₁ i)
          (modDatum (U₁.sum U₂) V (𝔪 i) Ψ w) (G.sum g) =
        c * ∫ h, pairTheta V' (U₁.sum U₂) (b₁' i) (rankTwist (ν i)⁻¹ (n₁ ⊕ n₂))
          (modDatum V' (U₁.sum U₂) (𝔪 i) Ψ' v) (h, G.sum g) ∂V'.quotMeasure :=
      h_exch_i (b₁ i) (b₁' i) (hb₁ i) Ψ Ψ' h_matched (G.sum g)
    simp only [F, F', ha, ha']
    exact integral_sum_sourceSumThetaIntegrand_eq_mul V' V U₁ U₂ (ν₀ i) h_theta
  -- The side of `V`: `Ψ` lives on onto matrices.
  have h_up : ∫ g, ∫ h, ∑ x, Ψ x • F x (g, h) ∂V.quotMeasure ∂μU =
      ∑ x, Ψ x • (κ * inner ℂ z (Θ i x f₁)) := by
    refine integral_integral_sum_eq (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact integrable_sourceSumThetaIntegrand V U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) (h𝔪 i) hf₁ hf₂
        (hasLeftInv_transpose_of_areMatched h_matched hx) hw
    · rw [h_inner]
      exact hκ i x (hasLeftInv_transpose_of_areMatched h_matched hx) f₁ f₂
  -- The side of `V'`: `Ψ'` lives on left invertible matrices.
  have h_down : ∫ g, ∫ h, ∑ y, Ψ' y • F' y (g, h) ∂V'.quotMeasure ∂μU =
      ∑ y, Ψ' y • inner ℂ z (Θ' i y f₁) := by
    simp only [h_inner]
    exact integral_integral_sum_targetSumThetaIntegrand V' U₁ U₂ h₁' h₂' i (hν₀' i) (h𝔪 i)
      (fun y hy ↦ hasLeftInv_of_areMatched h_matched hy) hf₁ hf₂
  have h_scalar : κ * ∑ x, Ψ x * inner ℂ z (Θ i x f₁) =
      c * ∑ y, Ψ' y * inner ℂ z (Θ' i y f₁) := by
    -- integrate `h_exch_at` over `U₁ × U₂`
    have h_eq : ∑ x, Ψ x • (κ * inner ℂ z (Θ i x f₁)) =
        c * ∑ y, Ψ' y • inner ℂ z (Θ' i y f₁) := by
      rw [← h_up, ← h_down, ← integral_const_mul]
      exact integral_congr_ae (.of_forall h_exch_at)
    simpa only [smul_eq_mul, mul_left_comm (Ψ _), ← Finset.mul_sum] using h_eq
  calc
    inner ℂ z ((κ • ∑ x, Ψ x • Θ i x) f₁) = κ * ∑ x, Ψ x * inner ℂ z (Θ i x f₁) := by simp
    _ = c * ∑ y, Ψ' y * inner ℂ z (Θ' i y f₁) := h_scalar
    _ = inner ℂ z ((c • ∑ y, Ψ' y • Θ' i y) f₁) := by simp

/-- One square: two ways to lift forms from `U₁` to `U₂`, through `V` or through `V'`, transform by
the same character and agree on matched functions up to a constant.

Let `E` be a CM field with Weil data, which fix a splitting Hecke character `υ` of `E`. Let `V'`,
`V`, `U₁`, `U₂` be hermitian spaces over `E` with index sets `n`, `n'`, `n₁`, `n₂` and signs `s`,
`s'`, `s₁`, `s₂` at the infinite places (`V'` goes with the unprimed letters). Let `σ` order the
index set of `W = U₁ ⊕ U₂` as `n` followed by `n'`. The types `e'`, `e`, `e₁`, `e₂` are functions on
the real unitary groups (`GInf`) of the four spaces; a type prescribes the behavior of a form at the
infinite places, and `U₁.Form e₁` is the space of forms of type `e₁` on `U₁`. For `i` in a set `I`,
the pairs `(U₁, V)`, `(U₂, V)`, `(V', U₁)`, `(V', U₂)` carry the characters `(a₁ i, b₁ i)`,
`(a₂ i, b₂ i)`, `(b₁' i, a₁' i)`, `(b₂' i, a₂' i)` of `[U(1)]`, the norm-one ideles of `E` modulo
those from `E`, and the polynomials `P₁`, `P₂`, `P₁'`, `P₂'`, whose Fock vectors are the real theta
data.

The hypothesis `IsSquare` says:
* the rank of `V` is that of `V'` plus `2 gap`;
* the number `N` of negative signs of `W` is that of `V` and `V'` together, and
  `2 N + 2 ≤ card (n₁ ⊕ n₂) ≤ 2 μ τ + 2 N` at every infinite place `τ`;
* `ν i` is tame for `𝔪 i ≠ 1`: it has weight `μ` at the infinite places, and its tame part is
  nontrivial exactly at the places dividing `𝔪 i` and defines the character `χ i` of the residue
  ring `R = 𝓞 E / 𝔪 i`;
* the four pairs are edges `e₁ → e`, `ē₂ → ē`, `ē' → ē₁`, `e' → e₂`, a bar being complex conjugation
  (`ThetaLift.Exchange.IsPairEdge`): the characters have weights independent of `i`, and the theta
  integral lifts forms of the first type to forms of the second;
* with `α[m]` the Hecke character `x ↦ α (x / x̄) * υ x ^ (-m)`, each of the four products
  `a₁[card n₁] a₂[card n₂]`, `a₁'[card n₁] a₂'[card n₂]`, `b₁[card n'] b₁'[card n]`,
  `b₂[card n'] b₂'[card n]` at `i` is the inverse of the base change `x ↦ ν i (x / x̄)`.

For a matrix `x` over `R`, `Θ i x` is the theta lift (`pairLift`) from `U₁` to `V` followed by the
transposed lift (`pairTransposedLift`) to `U₂`; the data modulo `𝔪 i` are the indicator functions of
the two column blocks of `x`. For a matrix `y` over `R`, `Θ' i y` is the transposed lift from `U₁`
to `V'` followed by the lift to `U₂`, for the indicator functions of the two row blocks of `y`.
Then:

(a) `Θ i (g x) = χ i (det g) • Θ i x` and `Θ' i (y g) = χ i (det g) • Θ' i y` for invertible `g`.

(b) There are `C > 0` and a number `κ`, possibly zero, both independent of `i`, and for each `i` a
nonzero coefficient `c` whose squared norm is the normalization multiplier times the L-value
product. For all matched `Ψ`, `Ψ'`,
`κ • (∑ Ψ x • Θ i x) = c • (∑ Ψ' y • Θ' i y)`. Here `S` is the set of places
dividing `𝔪 i`, and `lValueProd S ν gap = ∏_{w ∈ S} q_w ^ (gap ^ 2) ∏_{1 ≤ z ≤ gap} |L^S(z, ν)| ^ 2`, with
`q_w` the residue cardinality and `L^S(z, ν)` the Euler product of the base change of `ν` outside
`S ∪ S̄`.
The proof uses `inv_rankTwist_inv`. -/
theorem equivariant_and_exists_sum_eq_of_areMatched {E n n' n₁ n₂ : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
    (V' : Space E n s) (V : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂) {I : Type*}
    {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
    {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ} (σ : n ⊕ n' ≃ n₁ ⊕ n₂) {gap : ℕ}
    {μ : InfinitePlace E → ℤ} {𝔪 : I → Modulus E} {ν : I → AutChar E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h_square : IsSquare e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂' gap μ 𝔪 ν χ) :
    let Θ (i : I) :=
      columnBlockPairLiftComp V U₁ U₂ (e := e) (e₁ := e₁) (e₂ := e₂)
        (a₁ i) (a₂ i) (b₁ i) (b₂ i) P₁ P₂ (𝔪 := 𝔪 i)
    let Θ' (i : I) :=
      rowBlockPairLiftComp V' U₁ U₂ (e' := e') (e₁ := e₁) (e₂ := e₂)
        (a₁' i) (a₂' i) (b₁' i) (b₂' i) P₁' P₂' (𝔪 := 𝔪 i)
    -- (a)
    (∀ (i : I) (g : GL n' (𝔪 i).ResidueRing) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing),
      Θ i (g.val * x) = χ i g.val.det • Θ i x) ∧
    (∀ (i : I) (g : GL n (𝔪 i).ResidueRing) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing),
      Θ' i (y * g.val) = χ i g.val.det • Θ' i y) ∧
    -- (b)
    ∃ K > (0 : ℝ),
      ∃ (w : PairFock E (s₁ ⊕ᵥ s₂) s') (κ : ℂ), IsSchwartzVector w ∧
      (∀ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing), HasLeftInv xᵀ →
        ∀ (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)),
        ∫ q : (G E s₁ × G E s₂) × G E s',
          sourceSumThetaIntegrand V U₁ U₂ (b₁ i / b₂ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w q
            ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod V.quotMeasure =
          κ * ∫ g : G E s₂, f₂ g * Θ i x f₁ g ∂U₂.quotMeasure) ∧
      ∀ i : I, ∃ c : ℂ,
      c ≠ 0 ∧ ‖c‖ ^ 2 = K * lValueProd (𝔪 i).places (ν i) gap ∧
      ∀ (Ψ : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing → ℂ)
        (Ψ' : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing → ℂ),
        AreMatched ⊤ σ (χ i) Ψ Ψ' →
          κ • (∑ x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing, Ψ x • Θ i x) =
            c • (∑ y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing, Ψ' y • Θ' i y) := by
  intro Θ Θ'
  -- Both products of characters of `U₁` and `U₂` are the character `rankTwist ν⁻¹` of `W`, whose
  -- inverse is tame for `(𝔪, χ)`.
  have h_card : card (n₁ ⊕ n₂) = card n' + card n := by simp [← card_congr σ, add_comm]
  have h_rank : card n' = card n + 2 * gap := h_square.card_eq
  have h_even : 2 ∣ card (n₁ ⊕ n₂) := ⟨card n + gap, by omega⟩
  have h_tame_inv (i : I) {α₁ α₂ : AutChar E}
      (hα : α₁.spaceChar (card n₁) * α₂.spaceChar (card n₂) = (ν i).baseChange⁻¹) :
      ∃ μ' : InfinitePlace E → ℤ, IsTameFor (𝔪 i) (α₁ * α₂)⁻¹ μ' (χ i) := by
    rw [(spaceChar_mul_spaceChar_eq_iff card_sum h_even).1 hα]
    exact ⟨_, (h_square.tame i).inv_rankTwist_inv (n₁ ⊕ n₂)⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · obtain ⟨μ', h_tame'⟩ : ∃ μ' : InfinitePlace E → ℤ,
        IsTameFor (𝔪 i) (a₁ i * a₂ i)⁻¹ μ' (χ i) := h_tame_inv i (h_square.spaceChar_mul_up i)
    exact pairTransposedLift_comp_pairLift_mul V U₁ U₂ h_square.edge₁ h_square.edge₂ i h_tame'
  · obtain ⟨μ', h_tame'⟩ : ∃ μ' : InfinitePlace E → ℤ,
        IsTameFor (𝔪 i) (a₁' i * a₂' i)⁻¹ μ' (χ i) := h_tame_inv i (h_square.spaceChar_mul_down i)
    exact pairLift_comp_pairTransposedLift_mul V' U₁ U₂ h_square.edge₁' h_square.edge₂' i h_tame'
  · exact exists_sum_pairLift_comp_pairTransposedLift_eq_smul V' V U₁ U₂ σ h_square

/-- The case of `Exchange.equivariant_and_exists_sum_eq_of_areMatched` in which the characters
of `[U(1)]` come from two families `a`, `b` indexed by finite types: `a` on the pairs `(U₁, V)` and
`(V', U₂)`, `b` on `(U₂, V)` and `(V', U₁)`, with `a i p * b i q = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)`
whenever `card p + card q = card n₁ + card n₂`; here `rankTwist α N = α * upsilonU1 ^ (card N / 2)`,
with `upsilonU1` the restriction to `[U(1)]` of the fixed splitting character. A type of forms is a
function on the real unitary group (`GInf`); `k₁`, `k₂`, `k`, `k'` are pairs of conjugate types on
`U₁`, `U₂`, `V`, `V'`, the edges `h₂`, `h₁'` of the family `b` are taken at `d`, the edges `h₁`,
`h₂'` of the family `a` at `!d`, and the forms in the conclusion have types `k₁ !d`, `k₂ !d`. The
four edges are edge families: the characters of each family have fixed weights, a common tame part,
and the theta integral with the Fock vector of the given polynomial lifts forms of the type at that
edge's index (`d` or `!d`) to forms of the type at the same index. The number `N` of negative signs
of `W = U₁ ⊕ U₂` is that of `V` and `V'` together, the rank of `V` is that of `V'` plus `2 gap`,
`2 N + 2 ≤ card (n₁ ⊕ n₂) ≤ 2 μ τ + 2 N` at every infinite place `τ`, and `ν i` is tame of weight
`μ` for the modulus `𝔪 i`: it has weight `μ` at infinity, and its tame part is ramified exactly at
the primes of `𝔪 i` and defines the character `χ i` of the residue ring.

Send a form `f` from `U₁` to `U₂` through `V` (`Θ i x`: lift, then transposed lift) or through `V'`
(`Θ' i y`: transposed lift, then lift), the data modulo `𝔪 i` being the indicator functions of the
blocks of `x` or `y`. There are `C` and `κ`, and for each `i` some `c ≠ 0` with
`‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) gap`, such that for every functional `l` the functions
`L x = l (Θ i x f)` and `L' y = l (Θ' i y f)` satisfy `Exchange.SquareLaw` with constant
`κ / c`: both transform by `χ i ∘ det`, and `∑ Ψ' L' = (κ / c) ∑ Ψ L` for all matched `Ψ`, `Ψ'`.
Dividing the comparison `κ ∑ Ψ L = c ∑ Ψ' L'` by the nonzero `c` supplies the ratio used by the
finite Fourier identity and the transfers of periods in `ChainNorms` and `Turns`. -/
lemma one_square_identity_of_isEdgeFamily (V' : Space E n s) (V : Space E n' s')
    (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂) {I : Type*}
    {k₁ : Bool → GInf E s₁ → ℂ} {k₂ : Bool → GInf E s₂ → ℂ} {d : Bool}
    {k : Bool → GInf E s' → ℂ} {Φ₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {Φ₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ} {k' : Bool → GInf E s → ℂ}
    {Φ₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {Φ₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    {a b : I → ∀ (m : Type) [Fintype m], AutChar E} {ν : I → AutChar E} {𝔪 : I → Modulus E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h₂ : IsEdgeFamily b k₂ k d Φ₂) (h₁ : IsEdgeFamily a k₁ k (!d) Φ₁)
    (h₂' : IsEdgeFamily a k' k₂ (!d) Φ₂') (h₁' : IsEdgeFamily b k' k₁ d Φ₁') (σ : n ⊕ n' ≃ n₁ ⊕ n₂)
    (h_signs : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s) (gap : ℕ)
    (h_rank : card n' = card n + 2 * gap) (h_few_neg : 2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂))
    {μ : InfinitePlace E → ℤ}
    (hμ : ∀ τ : InfinitePlace E, card (n₁ ⊕ n₂) ≤ 2 * μ τ + 2 * negCount (s₁ ⊕ᵥ s₂))
    (h_tame : ∀ i : I, IsTameFor (𝔪 i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card n₁ + card n₂ → a i p * b i q = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) :
        U₁.Form (k₁ !d) →ₗ[ℂ] U₂.Form (k₂ !d) :=
      modTransposedLift U₂ V (b i) Φ₂ (Pi.single x.toCols₂ 1) (k !d) (k₂ !d) ∘ₗ
        modLift U₁ V (a i) Φ₁ (Pi.single x.toCols₁ 1) (k₁ !d) (k !d)
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) :
        U₁.Form (k₁ !d) →ₗ[ℂ] U₂.Form (k₂ !d) :=
      modLift V' U₂ (a i) Φ₂' (Pi.single y.toRows₂ 1) (k' !d) (k₂ !d) ∘ₗ
        modTransposedLift V' U₁ (b i) Φ₁' (Pi.single y.toRows₁ 1) (k₁ !d) (k' !d)
    ∃ (C : ℝ) (κ : ℂ), ∀ i : I, ∃ c : ℂ,
      c ≠ 0 ∧
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) gap ∧
      ∀ (f : U₁.Form (k₁ !d)) (l : U₂.Form (k₂ !d) →ₗ[ℂ] ℂ),
        SquareLaw (χ i) σ (κ / c) (fun x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing ↦ l (Θ i x f))
          (fun y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing ↦ l (Θ' i y f)) := by
  intro Θ Θ'
  have h_card : card (n₁ ⊕ n₂) = card n' + card n := by simp [← card_congr σ, add_comm]
  have h_card' : card n' + card n = card n₁ + card n₂ := h_card.symm.trans card_sum
  have h_even : 2 ∣ card (n₁ ⊕ n₂) := ⟨card n + gap, by omega⟩
  -- in each pair of ranks the two splitting characters multiply to the inverse base change of `ν`
  have h_ab (i : I) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card n₁ + card n₂) :
      (a i p).spaceChar (card p) * (b i q).spaceChar (card q) = (ν i).baseChange⁻¹ :=
    (spaceChar_mul_spaceChar_eq_iff (card_sum.trans hpq.symm) h_even).2 (h_chars i hpq)
  have h_ba (i : I) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card n₁ + card n₂) :
      (b i p).spaceChar (card p) * (a i q).spaceChar (card q) = (ν i).baseChange⁻¹ := by
    rw [mul_comm, h_ab i ((add_comm (card q) (card p)).trans hpq)]
  obtain ⟨h_left, h_right, K, -, -, κ, -, -, h_law⟩ :=
    equivariant_and_exists_sum_eq_of_areMatched V' V U₁ U₂ σ
    { negCount_eq := h_signs
      card_eq := h_rank
      exchangeRange := ⟨h_few_neg, hμ⟩
      tame := h_tame
      edge₁ := h₁.isPairEdge
      edge₂ := h₂.isPairEdge_star
      edge₁' := h₁'.isPairEdge_star
      edge₂' := h₂'.isPairEdge
      spaceChar_mul_up := fun i ↦ h_ab i rfl
      spaceChar_mul_down := fun i ↦ h_ba i rfl
      spaceChar_mul_first := fun i ↦ h_ab i h_card'
      spaceChar_mul_second := fun i ↦ h_ba i h_card' }
  refine ⟨K, κ, fun i ↦ ?_⟩
  obtain ⟨c, hc, h_size, h_sum_eq⟩ := h_law i
  -- each clause is an identity of linear maps, evaluated at `f` and followed by `l`
  refine ⟨c, hc, h_size, fun f l ↦
    { left_mul := fun g x ↦ ?_
      right_mul := fun g y ↦ ?_
      sum_eq_of_areMatched := fun Ψ Ψ' hΨ ↦ ?_ }⟩
  · have h_map : Θ i (g.val * x) = χ i g.val.det • Θ i x := h_left i g x
    rw [h_map, LinearMap.smul_apply, map_smul, smul_eq_mul]
  · have h_map : Θ' i (y * g.val) = χ i g.val.det • Θ' i y := h_right i g y
    rw [h_map, LinearMap.smul_apply, map_smul, smul_eq_mul]
  · have h_sum : κ • (∑ x, Ψ x • Θ i x) = c • (∑ y, Ψ' y • Θ' i y) :=
      h_sum_eq Ψ Ψ' hΨ
    have h_map : ∑ y, Ψ' y • Θ' i y = (κ / c) • ∑ x, Ψ x • Θ i x := by
      calc
        _ = c⁻¹ • (c • ∑ y, Ψ' y • Θ' i y) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = _ := by rw [← h_sum, smul_smul, div_eq_inv_mul]
    simpa using congrArg (fun L ↦ l (L f)) h_map

end Exchange

end
