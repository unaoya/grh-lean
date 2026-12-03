module

public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains

/-!
# Weighted chains in triangles of inner product spaces

The rows are weighted composites of linear maps. The squares commute up to scalars, and the
first arrows are adjoint to the maps down to the next row on a fixed subspace. These conditions
give injectivity there. With the adjoint law for all squares, the same construction gives the
Gram form of a weighted chain.
-/

open MatrixAlgebra

@[expose] public section

/-! ## Triangles of arrows: injectivity and Gram forms of chains -/

section TriangleNorms

open ComplexInnerProductSpace Finset Module ComplexConjugate

namespace MatrixAlgebra.Exchange

variable {I V : Type}
  {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
  [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {B : Type*} [CommMonoid B]
  (m : ℕ) (w : I → ℕ → ℕ) (M : (I → ℂ) → B → Prop) (L : ℕ → ℕ → B) (A : B)
  (a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1))
  (d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n) (j : ∀ i : ℕ, V →ₗᵢ[ℂ] F i 0)

/-- The square at `(i, n)` commutes up to `β`: on `F i (n + 1)`, `w t n` times `a ∘ d` equals
`w t (n + 2) / conj (β t)` times `d ∘ a`. Where `β t = 0` the second scalar is `0`. -/
def SquareCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i (n + 1)),
    (w t n : ℂ) • a t (i + 1) n (d t i n y) =
      (w t (n + 2) / conj (β t) : ℂ) • d t i (n + 1) (a t i (n + 1) y)

/-- The adjoint law of the square at `(i, n)` with constant `κ`: every `z` in `F i (n + 2)` has an
adjoint vector `x` for `a`, and `⟪d x, y⟫ = κ t * ⟪d z, a y⟫` for all `y`. -/
def SquareAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (z : F i (n + 1 + 1)), ∃ x : F i (n + 1),
    (∀ y : F i (n + 1), ⟪a t i (n + 1) y, z⟫ = ⟪y, x⟫) ∧
    ∀ y : F (i + 1) n, ⟪d t i n x, y⟫ = κ t * ⟪d t i (n + 1) z, a t (i + 1) n y⟫

/-- A triangle of size `m` of inner product spaces `F i n` with arrows
`a t i n : F i n → F i (n + 1)` and `d t i n : F i (n + 1) → F (i + 1) n`, weights `w t n` and
isometries `j i : V → F i 0`. The squares commute up to scalars. On the copies of `V`, `a` is
adjoint to `d`, and `d ∘ a` maps each copy injectively to the next. -/
structure IsTriangle : Prop where
  /-- Each square, for `i + n + 2 ≤ m`, commutes up to a scalar function. -/
  square_commutes (i n : ℕ) (h : i + (n + 1) < m) : ∃ β : I → ℂ, SquareCommutes w a d i n β
  /-- On the copies of `V`, the first arrow `a` of row `i` is adjoint to `d`. -/
  first_adjoint (i : ℕ) (hi : i < m) (t : I) (y : V) (z : F i (0 + 1)) :
    ⟪z, a t i 0 (j i y)⟫ = ⟪d t i 0 z, j (i + 1) y⟫
  /-- `d ∘ a` maps the copy of `V` in row `i` to the copy of `V` in row `i + 1`. -/
  comp_mem_range (i : ℕ) (hi : i < m) (t : I) (y : V) :
    d t i 0 (a t i 0 (j i y)) ∈ Set.range (j (i + 1))
  /-- `d ∘ a` has trivial kernel on the copy of `V` in row `i`. -/
  eq_zero_of_first (i : ℕ) (hi : i < m) (t : I) (y : V) (hy : d t i 0 (a t i 0 (j i y)) = 0) : y = 0

/-- The moduli of the constants of the squares of a triangle of size `m`, and the adjoint law. -/
structure HasSquareModuli : Prop where
  /-- The constant `1` has modulus `1`. -/
  modulus_one : M 1 1
  /-- Moduli multiply. -/
  modulus_mul {c c' : I → ℂ} {f f' : B} (hc : M c f) (hc' : M c' f') : M (c * c') (f * f')
  /-- The square at `(i, n)`, for `i + n + 2 ≤ m`, commutes up to a scalar function of modulus
  `L (i + 1) (i + 1 + n + 1)`. -/
  exists_modulus_commutes (i n : ℕ) (h : i + (n + 1) < m) :
    ∃ β : I → ℂ, M β (L (i + 1) (i + 1 + n + 1)) ∧ SquareCommutes w a d i n β
  /-- Each square, for `i + n + 2 ≤ m`, obeys the adjoint law with a constant of modulus `A`. -/
  square_adjoint (i n : ℕ) (h : i + (n + 1) < m) : ∃ κ : I → ℂ, M κ A ∧ SquareAdjoint a d i n κ

/-- The composite `F i 0 → F i n` of the first `n` arrows `a t i k` (`k < n`) of row `i`, each
multiplied by its weight `w t k`. -/
noncomputable abbrev weightedChain (t : I) (i : ℕ) : ∀ n : ℕ, F i 0 →ₗ[ℂ] F i n :=
  compUpTo fun k : ℕ ↦ (w t k : ℂ) • a t i k

lemma weightedChain_zero_apply (t : I) (i : ℕ) (y : F i 0) : weightedChain w a t i 0 y = y :=
  rfl

lemma weightedChain_succ_apply (t : I) (i n : ℕ) (y : F i 0) :
    weightedChain w a t i (n + 1) y = (w t n : ℂ) • a t i n (weightedChain w a t i n y) :=
  rfl

/-- `d` moves past the `n`-chain (the weighted composite of the first `n` arrows `a` of a row) up to
`β`: the `n`-chain of row `i + 1` after `d ∘ a` is `w t (n + 1) / (w t 1 * w t 0 * conj (β t))`
times `d` after the `(n + 1)`-chain of row `i`. Where `β t = 0` this scalar is `0`. -/
def ChainCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i 0),
    weightedChain w a t (i + 1) n (d t i 0 (a t i 0 y)) =
      (w t (n + 1) / (w t 1 * w t 0 * conj (β t)) : ℂ) • d t i n (weightedChain w a t i (n + 1) y)

/-- The arrow `a t i n` that follows the `n`-chain is adjoint to `d` on chains, up to `κ`:
`⟪z, a X⟫ = κ * ⟪d z, Y⟫` for all `z` and all `y` in `V`. Here `X` is the `n`-chain of row `i` at
`j i y`, and `Y` is the `n`-chain of row `i + 1` at `j (i + 1) y`. -/
def ChainAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (y : V) (z : F i (n + 1)),
    ⟪z, a t i n (weightedChain w a t i n (j i y))⟫ =
      κ t * ⟪d t i n z, weightedChain w a t (i + 1) n (j (i + 1) y)⟫

variable {m w M L A a d j}

/-- Take weights `w t n`, arrows `a t i n : F i n → F i (n + 1)` along row `i` and maps
`d t i n : F i (n + 1) → F (i + 1) n` down a row, all depending on a parameter `t`. Let `X i n` be
the `n`-chain of row `i`, the weighted composite of its first `n` arrows. Suppose that for each `t`
`X (i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`
(`ChainCommutes`) and `w n • a ∘ d = (w (n + 2) / conj β') • d ∘ a` on `F i (n + 1)`
(`SquareCommutes`). Then the first law holds with `n + 1` for `n` and `β * β'` for `β`. -/
lemma ChainCommutes.succ {i n : ℕ} {β β' : I → ℂ} (h_chain : ChainCommutes w a d i n β)
    (h_square : SquareCommutes w a d i n β') :
    ChainCommutes w a d i (n + 1) (β * β') := by
  intro t y
  set Y : F i (n + 1) := weightedChain w a t i (n + 1) y with hY
  set c : ℂ := w t (n + 1) / (w t 1 * w t 0 * conj (β t))
  calc
    weightedChain w a t (i + 1) (n + 1) (d t i 0 (a t i 0 y)) =
        c • (w t n : ℂ) • a t (i + 1) n (d t i n Y) := by
      rw [weightedChain_succ_apply, h_chain, map_smul, smul_comm]
    _ = c • (w t (n + 2) / conj (β' t) : ℂ) • d t i (n + 1) (a t i (n + 1) Y) := by rw [h_square]
    _ = (w t (n + 2) / (w t 1 * w t 0 * conj ((β * β') t)) : ℂ) •
        d t i (n + 1) (weightedChain w a t i (n + 1 + 1) y) := by
      rw [weightedChain_succ_apply, ← hY, map_smul, smul_smul, smul_smul, Pi.mul_apply, map_mul]
      congr 1
      ring

/-- Let `X i n` be the weighted composite of the first `n` arrows `a` of row `i`, applied to
`j i y`. Suppose `⟪z, a (X i n)⟫ = κ * ⟪d z, X (i + 1) n⟫` for all `y` and `z` (`ChainAdjoint`) and
that every `z` in `F i (n + 2)` has a vector `x` with `⟪a v, z⟫ = ⟪v, x⟫` and
`⟪d x, v'⟫ = κ' * ⟪d z, a v'⟫` for all `v`, `v'` (`SquareAdjoint`). Then the first law holds with
`n + 1` for `n` and `κ * κ'` for `κ`. -/
lemma ChainAdjoint.succ {i n : ℕ} {κ κ' : I → ℂ} (h_chain : ChainAdjoint w a d j i n κ)
    (h_square : SquareAdjoint a d i n κ') :
    ChainAdjoint w a d j i (n + 1) (κ * κ') := by
  -- Move the last arrow to the other side of the inner product: `x` is its adjoint vector at `z`.
  intro t y z
  obtain ⟨x, adjoint_a, adjoint_d⟩ : ∃ x : F i (n + 1),
      (∀ v : F i (n + 1), ⟪a t i (n + 1) v, z⟫ = ⟪v, x⟫) ∧
      ∀ v : F (i + 1) n, ⟪d t i n x, v⟫ = κ' t * ⟪d t i (n + 1) z, a t (i + 1) n v⟫ :=
    h_square t z
  rw [weightedChain_succ_apply, weightedChain_succ_apply]
  set X : F i n := weightedChain w a t i n (j i y)
  set Y : F (i + 1) n := weightedChain w a t (i + 1) n (j (i + 1) y)
  calc
    ⟪z, a t i (n + 1) ((w t n : ℂ) • a t i n X)⟫ = w t n * ⟪x, a t i n X⟫ := by
      rw [← inner_conj_symm, adjoint_a, inner_conj_symm, inner_smul_right]
    _ = w t n * (κ t * ⟪d t i n x, Y⟫) := by rw [h_chain]
    _ = (κ * κ') t * ⟪d t i (n + 1) z, (w t n : ℂ) • a t (i + 1) n Y⟫ := by
      rw [adjoint_d, inner_smul_right, Pi.mul_apply]
      ring

/-- Multiply the supplied square coefficients along the row. -/
def chainSquareProduct {I : Type*} (c : ℕ → I → ℂ) (n : ℕ) : I → ℂ :=
  ∏ k ∈ range n, c k

private lemma exists_squareFactorFamily {I : Type*} {n : ℕ} {R : ℕ → (I → ℂ) → Prop}
    (h : ∀ k < n, ∃ c, R k c) : ∃ c : ℕ → I → ℂ, ∀ k < n, R k (c k) := by
  induction n with
  | zero => exact ⟨fun _ ↦ 1, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    obtain ⟨last, hlast⟩ := h n (Nat.lt_succ_self n)
    refine ⟨Function.update c n last, fun k hk ↦ ?_⟩
    obtain hk | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · simpa only [Function.update_of_ne hk.ne] using hc k hk
    · simpa only [Function.update_self] using hlast

/-- Adjoints along a row use the product of its individual square factors. -/
lemma IsTriangle.chainAdjoint_spec (h_tri : IsTriangle m w a d j)
    (h_moduli : HasSquareModuli m w M L A a d) (i n : ℕ) (hi : i + n < m) (c : ℕ → I → ℂ)
    (hc : ∀ k < n, M (c k) A ∧ SquareAdjoint a d i k (c k)) :
    M (chainSquareProduct c n) (A ^ n) ∧ ChainAdjoint w a d j i n (chainSquareProduct c n) := by
  induction n with
  | zero =>
    refine ⟨by simpa [chainSquareProduct] using h_moduli.modulus_one, fun t y z ↦ ?_⟩
    simp [chainSquareProduct, weightedChain_zero_apply, h_tri.first_adjoint i hi]
  | succ n ih =>
    obtain ⟨hm, h_chain⟩ := ih (by lia) (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))
    obtain ⟨hm', h_square⟩ := hc n (Nat.lt_succ_self n)
    simp only [chainSquareProduct, prod_range_succ, pow_succ]
    exact ⟨by simpa [chainSquareProduct] using h_moduli.modulus_mul hm hm', h_chain.succ h_square⟩

/-- Take a triangle of size `m` (`IsTriangle`): spaces `F i n` with arrows `a` along the rows and
maps `d : F i (n + 1) → F (i + 1) n`, such that `⟪v, a (j i y)⟫ = ⟪d v, j (i + 1) y⟫` on the
isometric copies `j i` of `V`. Read `M c f` as "the function `c` of the parameter `t : I` has
modulus `f`". Suppose that this relation is unital and multiplicative, that the squares commute up
to constants with the moduli `L`, and that every `z` at the corner of a square has a vector `x` with
`⟪a v, z⟫ = ⟪v, x⟫` and `⟪d x, v'⟫ = κ' * ⟪d z, a v'⟫`, where `M κ' A` (`HasSquareModuli`). Then
for `i + n < m` there is `κ` with `M κ (A ^ n)` and `⟪z, a (X i n)⟫ = κ * ⟪d z, X (i + 1) n⟫`
(`ChainAdjoint`), where `X i n` is the weighted composite of `n` arrows of row `i` at `j i y`. -/
lemma IsTriangle.exists_chainAdjoint (h_tri : IsTriangle m w a d j)
    (h_moduli : HasSquareModuli m w M L A a d) (i n : ℕ) (hi : i + n < m) :
    ∃ κ : I → ℂ, M κ (A ^ n) ∧ ChainAdjoint w a d j i n κ := by
  obtain ⟨c, hc⟩ := exists_squareFactorFamily (n := n) (fun k hk ↦ h_moduli.square_adjoint i k (by lia))
  exact ⟨chainSquareProduct c n, h_tri.chainAdjoint_spec h_moduli i n hi c hc⟩

/-- For nonzero weights, `d` moves past the empty chain with constant `1`. -/
lemma chainCommutes_zero [∀ (t : I) (n : ℕ), NeZero (w t n)] (i : ℕ) :
    ChainCommutes w a d i 0 1 := by
  intro t y
  simp [weightedChain_zero_apply, weightedChain_succ_apply, NeZero.ne, ← div_div]

/-- The product of the factors of the squares commutes the row past the descent. -/
lemma chainCommutes_spec [∀ (t : I) (n : ℕ), NeZero (w t n)] (i n : ℕ) (c : ℕ → I → ℂ)
    (hc : ∀ k < n, SquareCommutes w a d i k (c k)) :
    ChainCommutes w a d i n (chainSquareProduct c n) := by
  induction n with
  | zero => simpa [chainSquareProduct] using chainCommutes_zero i
  | succ n ih =>
    simpa only [chainSquareProduct, prod_range_succ] using
      (ih (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))).succ (hc n (Nat.lt_succ_self n))

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): arrows `a` along the rows and
maps `d : F i (n + 1) → F (i + 1) n` whose squares commute up to scalars, and isometries
`j i : V → F i 0`. Let `X i n` be the weighted composite of the first `n` arrows of row `i`. For
`i + n < m` there is a function `β` of the parameter with
`X (i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`
(`ChainCommutes`). -/
lemma IsTriangle.exists_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (i n : ℕ) (hi : i + n < m) :
    ∃ β : I → ℂ, ChainCommutes w a d i n β := by
  obtain ⟨c, hc⟩ := exists_squareFactorFamily (n := n) (fun k hk ↦ h_tri.square_commutes i k (by lia))
  exact ⟨chainSquareProduct c n, chainCommutes_spec i n c hc⟩

/-- The modulus of the commutation factor is the product of the supplied square moduli. -/
lemma HasSquareModuli.chainCommutes_spec [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_moduli : HasSquareModuli m w M L A a d) (i n : ℕ) (c : ℕ → I → ℂ)
    (hc : ∀ k < n, M (c k) (L (i + 1) (i + 1 + k + 1)) ∧ SquareCommutes w a d i k (c k)) :
    M (chainSquareProduct c n) (∏ k ∈ Ioc (i + 1) (i + 1 + n), L (i + 1) k) ∧
      ChainCommutes w a d i n (chainSquareProduct c n) := by
  refine ⟨?_, Exchange.chainCommutes_spec i n c fun k hk ↦ (hc k hk).2⟩
  induction n with
  | zero => simpa [chainSquareProduct, Ioc_self] using h_moduli.modulus_one
  | succ n ih =>
    rw [chainSquareProduct, prod_range_succ, ← add_assoc, prod_Ioc_succ_top (by lia)]
    exact h_moduli.modulus_mul (ih fun k hk ↦ hc k (Nat.lt_succ_of_lt hk)) (hc n (Nat.lt_succ_self n)).1

/-- Take weights `w t n ≠ 0`, arrows `a t i n : F i n → F i (n + 1)` and maps
`d t i n : F i (n + 1) → F (i + 1) n`, with a parameter `t : I`. Suppose that the relation `M c f`,
read "`c` has modulus `f`", is unital and multiplicative and that for `i + n + 2 ≤ m` the square
`w n • a ∘ d = (w (n + 2) / conj β') • d ∘ a` on `F i (n + 1)` holds with some `β'` of modulus
`L (i + 1) (i + n + 2)` (part of `HasSquareModuli`). Let `X i n` be the weighted composite of the
first `n` arrows of row `i`. For `i + n < m` some `β` whose modulus is the product of the
`L (i + 1) k` over `i + 1 < k ≤ i + 1 + n` satisfies
`X (i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` (`ChainCommutes`). -/
lemma HasSquareModuli.exists_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_moduli : HasSquareModuli m w M L A a d) (i n : ℕ) (hi : i + n < m) :
    ∃ β : I → ℂ, M β (∏ k ∈ Ioc (i + 1) (i + 1 + n), L (i + 1) k) ∧ ChainCommutes w a d i n β := by
  obtain ⟨c, hc⟩ :=
    exists_squareFactorFamily (n := n) (fun k hk ↦ h_moduli.exists_modulus_commutes i k (by lia))
  exact ⟨chainSquareProduct c n, h_moduli.chainCommutes_spec i n c hc⟩

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): spaces `F i n`, arrows `a`
along the rows and maps `d` down a row whose squares commute up to scalars, and isometries
`j i : V → F i 0` such that `d ∘ a` maps the image of `j i` injectively to that of `j (i + 1)`.
For `i + n ≤ m` and any parameter `t : I`, the weighted composite of the first `n` arrows of row
`i` is injective on the image of `V`: if it kills `j i y`, then `y = 0`. -/
lemma IsTriangle.eq_zero_of_weightedChain_eq_zero [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {t : I} (n i : ℕ) (hi : i + n ≤ m) (y : V)
    (hy : weightedChain w a t i n (j i y) = 0) :
    y = 0 := by
  induction n generalizing i y with
  | zero => rwa [weightedChain_zero_apply, map_eq_zero_iff _ (j i).injective] at hy
  | succ n ih =>
    -- Pass to row `i + 1`: the chain there kills `x`, where `j x = d (a (j y))`.
    obtain ⟨β, h_commutes⟩ := h_tri.exists_chainCommutes i n (by lia)
    obtain ⟨x, hx⟩ := h_tri.comp_mem_range i (by lia) t y
    have h_next : weightedChain w a t (i + 1) n (j (i + 1) x) = 0 := by
      rw [hx, h_commutes, hy, map_zero, smul_zero]
    have hx_zero : x = 0 := ih (i + 1) (by lia) x h_next
    exact h_tri.eq_zero_of_first i (by lia) t y (by rw [← hx, hx_zero, map_zero])

/-- Take a triangle of size `m` with nonzero weights and `V ≠ 0` (`IsTriangle`): arrows `a` along
the rows and maps `d` down a row whose squares commute up to scalars, and isometries
`j i : V → F i 0` such that `d ∘ a` maps the image of `j i` injectively to that of `j (i + 1)`. Let
`X i n` be the weighted composite of the first `n` arrows of row `i` and let `i + n < m`. If `X
(i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`, then `β`
vanishes at no parameter `t : I`. -/
lemma IsTriangle.ne_zero_of_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)] [Nontrivial V]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + n < m) {β : I → ℂ}
    (h_commutes : ChainCommutes w a d i n β) (t : I) :
    β t ≠ 0 := by
  intro hβ_zero
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨x, hx⟩ : ∃ x : V, j (i + 1) x = d t i 0 (a t i 0 (j i y)) :=
    h_tri.comp_mem_range i (by lia) t y
  -- The scalar of `ChainCommutes` is a quotient by `0`, that is `0`: the chain of row `i + 1`
  -- kills `x`.
  have h_next : weightedChain w a t (i + 1) n (j (i + 1) x) = 0 := by
    simp [hx, h_commutes t, hβ_zero]
  have hx_zero : x = 0 := h_tri.eq_zero_of_weightedChain_eq_zero n (i + 1) (by lia) x h_next
  exact hy (h_tri.eq_zero_of_first i (by lia) t y (by rw [← hx, hx_zero, map_zero]))

/-- For a parameter `t : I`, the Gram form of the `(n + 1)`-chain of row `i` is expressed through
the `n`-chain of row `i + 1`. This holds for `i + n < m` in a triangle of size `m` with nonzero
weights. Let `X i n` be the weighted composite of the first `n` arrows of row `i`. Suppose `X
(i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`
(`ChainCommutes`). Suppose `⟪v, a (X i n (j i y))⟫ = κ * ⟪d v, X (i + 1) n (j (i + 1) y)⟫` for all
`y`, `v` (`ChainAdjoint`). Suppose also `j (i + 1) x' = d (a (j i x))`. Then the form of the longer
chain at `(x, z)` is `κ * β * (w 0 * w 1 * w n / w (n + 1))` times the form of the shorter chain at
`(x', z)`. -/
lemma IsTriangle.inner_weightedChain_succ [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + n < m) {β κ : I → ℂ}
    (h_commutes : ChainCommutes w a d i n β) (h_adjoint : ChainAdjoint w a d j i n κ) {t : I}
    {x x' : V} (hx' : j (i + 1) x' = d t i 0 (a t i 0 (j i x))) (z : V) :
    ⟪weightedChain w a t i (n + 1) (j i x), weightedChain w a t i (n + 1) (j i z)⟫ =
      κ t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) *
        ⟪weightedChain w a t (i + 1) n (j (i + 1) x'),
          weightedChain w a t (i + 1) n (j (i + 1) z)⟫ := by
  rcases subsingleton_or_nontrivial V with h_trivial | h_nontrivial
  · simp [Subsingleton.elim z 0]
  have hβ : β t ≠ 0 := h_tri.ne_zero_of_chainCommutes hi h_commutes t
  set X : F i (n + 1) := weightedChain w a t i (n + 1) (j i x) with hX
  set X' : F (i + 1) n := weightedChain w a t (i + 1) n (j (i + 1) x')
  set Y : F (i + 1) n := weightedChain w a t (i + 1) n (j (i + 1) z)
  have chain_x' : X' = (w t (n + 1) / (w t 1 * w t 0 * conj (β t)) : ℂ) • d t i n X := by
    rw [hX, ← h_commutes, ← hx']
  have inner_chain_x' : ⟪X', Y⟫ = w t (n + 1) / (w t 1 * w t 0 * β t) * ⟪d t i n X, Y⟫ := by
    simp [chain_x', mul_comm]
  have hw (k : ℕ) : (w t k : ℂ) ≠ 0 := NeZero.ne _
  calc
    ⟪X, weightedChain w a t i (n + 1) (j i z)⟫ = w t n * (κ t * ⟪d t i n X, Y⟫) := by
      rw [weightedChain_succ_apply, inner_smul_right, h_adjoint]
    _ = κ t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) * ⟪X', Y⟫ := by
      rw [inner_chain_x']
      field [hβ, hw 0, hw 1, hw (n + 1)]

/-- Add one row to the factor of the weighted Gram form. -/
def weightedChainStepFactor {I : Type*} (adjoint commutation tail row : I → ℂ) : I → ℂ :=
  adjoint * commutation * tail * row

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): arrows `a` along the rows and
maps `d` down a row, with `a` adjoint to `d` on the isometric copies `j i` of `V`. Suppose that the
relation `M c f`, read "`c` has modulus `f`", is multiplicative, that the squares
`w n • a ∘ d = (w (n + 2) / conj β) • d ∘ a` at `(i, n)` hold with `β` of modulus
`L (i + 1) (i + n + 2)`, and that they obey the adjoint law `SquareAdjoint` with constants of
modulus `A` (`HasSquareModuli`). Let `s : U → V` be a map, `S t i` endomorphisms of `U` for the
parameters `t : I`, and `C i` functions of modulus `1`, with
`w 0 * ⟪a x, a (s y)⟫ = C i * ⟪x, s (S t i y)⟫` for each row `i < m`. For `i + n = m` the weighted
composite of the `n` arrows of row `i` has the Gram form `κ * (w 0 * w 1 ^ n / w n) * ⟪x, s (T y)⟫`,
`T = S t i ⋯ S t (m - 1)`. The modulus of `κ` is the product of the `A * L r k` over `i < r < k ≤ m`. -/
lemma IsTriangle.exists_inner_weightedChain_eq [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (h_moduli : HasSquareModuli m w M L A a d)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {s : U → V} (S : I → ℕ → End ℂ U) {C : ℕ → I → ℂ} (hC : ∀ i : ℕ, M (C i) 1)
    (hS : ∀ i < m, ∀ (t : I) (x : V) (y : U),
      w t 0 * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫ = C i t * ⟪x, s (S t i y)⟫)
    (n i : ℕ) (hi : i + n = m) :
    ∃ κ : I → ℂ,
      M κ (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, A * L r k) ∧
      ∀ (t : I) (x : V) (y : U),
        ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫ =
          κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x, s (((List.range' i n).map (S t)).prod y)⟫ := by
  -- Induction on `n`, from row `i + 1` to row `i`. The Gram form of the chain of row `i` at `x` is
  -- a multiple of that of the shorter chain of row `i + 1` at `x'`, where `j x' = d (a (j x))`;
  -- pairing with `x'` is the Gram form of the first arrow.
  induction n generalizing i with
  | zero =>
    obtain rfl : i = m := hi
    exact ⟨1, by simpa [Ioc_self] using h_moduli.modulus_one, fun t x y ↦ by
      simp [weightedChain_zero_apply, NeZero.ne]⟩
  | succ n ih =>
    have hin_lt : i + n < m := by lia
    have hi_lt : i < m := by lia
    have h_end : i + 1 + n = m := by lia
    obtain ⟨κ, hκ, gram_next⟩ := ih (i + 1) h_end
    obtain ⟨β, hβ, h_commutes⟩ : ∃ β : I → ℂ,
        M β (∏ k ∈ Ioc (i + 1) m, L (i + 1) k) ∧ ChainCommutes w a d i n β := by
      simpa only [h_end] using h_moduli.exists_chainCommutes i n hin_lt
    obtain ⟨κ', hκ', h_adjoint⟩ := h_tri.exists_chainAdjoint h_moduli i n hin_lt
    -- The squares between rows `i` and `i + 1` give the factors with `r = i + 1`.
    have h_row : A ^ n * (∏ k ∈ Ioc (i + 1) m, L (i + 1) k) =
        ∏ k ∈ Ioc (i + 1) m, A * L (i + 1) k := by
      rw [prod_mul_distrib, prod_const, Nat.card_Ioc, show m - (i + 1) = n by omega]
    have h_modulus : M (κ' * β * κ * C i) (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, A * L r k) := by
      rw [← prod_Ioc_consecutive _ i.le_succ hi_lt, Nat.Ioc_succ_singleton, prod_singleton]
      simpa only [h_row, mul_one] using
        h_moduli.modulus_mul (h_moduli.modulus_mul (h_moduli.modulus_mul hκ' hβ) hκ) (hC i)
    refine ⟨weightedChainStepFactor κ' β κ (C i), h_modulus, fun t x y ↦ ?_⟩
    unfold weightedChainStepFactor
    rw [List.range'_succ, List.map_cons, List.prod_cons, End.mul_apply]
    obtain ⟨x', hx'⟩ : ∃ x' : V, j (i + 1) x' = d t i 0 (a t i 0 (j i x)) :=
      h_tri.comp_mem_range i hi_lt t x
    set T : End ℂ U := ((List.range' (i + 1) n).map (S t)).prod
    have gram_first : w t 0 * ⟪x', s (T y)⟫ = C i t * ⟪x, s (S t i (T y))⟫ := by
      rw [← (j (i + 1)).inner_map_map, hx', ← h_tri.first_adjoint i hi_lt, hS i hi_lt]
    have hw (k : ℕ) : (w t k : ℂ) ≠ 0 := NeZero.ne _
    calc
      ⟪weightedChain w a t i (n + 1) (j i x), weightedChain w a t i (n + 1) (j i (s y))⟫ =
          κ' t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) *
            (κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x', s (T y)⟫) := by
        rw [h_tri.inner_weightedChain_succ hin_lt h_commutes h_adjoint hx', gram_next]
      _ = κ' t * β t * κ t * (w t 0 * w t 1 ^ (n + 1) / w t (n + 1)) * (w t 0 * ⟪x', s (T y)⟫) := by
        field [hw n, hw (n + 1)]
      _ = (κ' * β * κ * C i) t * (w t 0 * w t 1 ^ (n + 1) / w t (n + 1)) *
          ⟪x, s (S t i (T y))⟫ := by
        rw [gram_first, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
        ring

end MatrixAlgebra.Exchange

end TriangleNorms
