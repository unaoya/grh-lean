module

public import Foundations.LinearAlgebra.Base -- shake: keep

/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`. Here only the indices occur.

A path goes from `(m, 0)` to `(0, m)` by steps up (`j` grows) or left (`i` falls) and meets the
diagonal once, at some `(l, l)`. Its first half lies in the grid of the `Ỹ` and its second half in
that of the `Y`. Both halves are recorded in one shape, as paths from `(0, m)` to `(l, l)` by steps
down or right. The half in the grid of the `Y` is read backwards, the way conjugate forms move. The
half in the grid of the `Ỹ` is read forwards, the way forms move, with the two indices exchanged: a
step left is recorded as a step down, and a step up as a step right.

## Main definitions and results

* `ThetaLift.GridPath`: a monotone path in one grid. `ThetaLift.TwoGridPath`: a path through both grids, given
  by two halves that meet on the diagonal.
* `ThetaLift.TwoGridPath.Turn`: a turn replaces a node `(i, j)` by `(i + 1, j + 1)`.
* `ThetaLift.TwoGridPath.nextTurn_spec`: every path but the last can be turned.
* `ThetaLift.TwoGridPath.turn_induction`: induction backwards along turns, one at each `(i, j)` with
  `i, j < m`, from the last path to the first.

## Relation to the literature
Source: known.
-/

open MatrixAlgebra

@[expose] public section



noncomputable section

namespace ThetaLift

open Finset

/-- A monotone path in a grid from the node `(a₀, b₀)` to the node `(a, b)`: each step lowers the
second index or raises the first. -/
inductive GridPath (a₀ b₀ : ℕ) : ℕ → ℕ → Type
  /-- The path without steps. -/
  | nil : GridPath a₀ b₀ a₀ b₀
  /-- A path followed by the step from `(a, b + 1)` to `(a, b)`. -/
  | down {a b : ℕ} (p : GridPath a₀ b₀ a (b + 1)) : GridPath a₀ b₀ a b
  /-- A path followed by the step from `(a, b)` to `(a + 1, b)`. -/
  | right {a b : ℕ} (p : GridPath a₀ b₀ a b) : GridPath a₀ b₀ (a + 1) b

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

/-- Follow the path from `(a₀, b₀)` to `(a, b)` by one from `(a, b)` to `(a', b')`. -/
def append (p : GridPath a₀ b₀ a b) : ∀ {a' b' : ℕ}, GridPath a b a' b' → GridPath a₀ b₀ a' b'
  | _, _, nil => p
  | _, _, down q => (p.append q).down
  | _, _, right q => (p.append q).right

/-- The path down the first column, from `(0, m)` to `(0, b)`. -/
def column (hb : b ≤ m) : GridPath 0 m 0 b :=
  Nat.decreasingInduction (motive := fun b _ ↦ GridPath 0 m 0 b) (fun _ _ p ↦ p.down) nil hb

/-- The path along the row `m`, from `(0, m)` to `(a, m)`. -/
def row (m : ℕ) : ∀ a : ℕ, GridPath 0 m a m
  | 0 => nil
  | a + 1 => (row m a).right

/-- The unit squares between the first column and the steps down of a path, each named by its
corner with the least indices: the step from `(a, b + 1)` to `(a, b)` contributes the `(i, b)` with
`i < a`. -/
def squares : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (ℕ × ℕ)
  | _, _, nil => ∅
  | a, b, down p => p.squares ∪ range a ×ˢ {b}
  | _, _, right p => p.squares

lemma column_self : column (le_refl m) = nil := by
  rw [column, Nat.decreasingInduction_self]

/-- The path down the first column from `(0, m)` to `(0, b)`, for `b < m`, is the one to
`(0, b + 1)` followed by a step down. -/
lemma column_of_lt (hb : b < m) : column hb.le = (column hb).down := by
  rw [column, column, Nat.decreasingInduction_succ_left (smn := hb)]

/-- Along a path from `(a₀, b₀)` to `(a, b)` the first index does not fall and the second does
not grow. -/
lemma le_and_le (p : GridPath a₀ b₀ a b) : a₀ ≤ a ∧ b ≤ b₀ := by
  induction p <;> omega

/-- The only path from `(0, m)` to `(a, m)` is `row m a`, the one that stays in the row `m`. -/
lemma eq_row (p : GridPath 0 m a m) : p = row m a := by
  have h_no_down {k : ℕ} (q : GridPath 0 m k (m + 1)) : False := by grind [q.le_and_le]
  induction a with
  | zero =>
    cases p with
    | nil => rfl
    | down q => exact (h_no_down q).elim
  | succ a ih =>
    cases p with
    | down q => exact (h_no_down q).elim
    | right q => rw [row, ih q]

/-- The squares to the left of the steps down of `p` followed by `q` are those of `p` and those
of `q`. -/
lemma squares_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).squares = p.squares ∪ q.squares := by
  induction q <;> simp [append, squares, *]

/-- A square `s` to the left of a step down of a path from `(a₀, b₀)` to `(a, b)` lies to the left
of the column `a` and between the rows `b` and `b₀`. -/
lemma bounds_of_mem_squares {p : GridPath a₀ b₀ a b} {s : ℕ × ℕ} (hs : s ∈ p.squares) :
    s.1 < a ∧ b ≤ s.2 ∧ s.2 < b₀ := by
  induction p with
  | nil => simp [squares] at hs
  | down p ih => grind [squares, p.le_and_le]
  | right p ih => grind [squares]

/-- The path along a row has no step down, hence no squares. -/
lemma squares_row (m a : ℕ) : (row m a).squares = ∅ := by
  induction a <;> simp [row, squares, *]

/-- Let a path follow `q` to `(i, j + 1)`, step down to `(i, j)`, step right to `(i + 1, j)` and
follow `r`. Then the unit square with lower left corner `(i, j)` is not among the `squares` of the
path, the unit squares to the left of its steps down. -/
lemma notMem_squares_down_right_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) : (i, j) ∉ (q.down.right.append r).squares := by
  have hq : (i, j) ∉ q.squares := by grind [→ bounds_of_mem_squares]
  have hr : (i, j) ∉ r.squares := by grind [→ bounds_of_mem_squares]
  simp [squares_append, squares, hq, hr]

/-- Let a path follow `q` to `(i, j + 1)`, go to `(i + 1, j)` in two steps and follow `r`. If it
passes through `(i + 1, j + 1)` instead of `(i, j)`, then its set of `squares`, the unit squares to
the left of its steps down, gains the square with lower left corner `(i, j)`. -/
lemma squares_right_down_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) :
    (q.right.down.append r).squares = insert (i, j) (q.down.right.append r).squares := by
  have h_strip : range (i + 1) ×ˢ {j} = insert (i, j) (range i ×ˢ {j}) := by grind
  simp [squares_append, squares, h_strip]

/-- Remove the final step if it goes down. -/
def downPrefix : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Option (GridPath a₀ b₀ a (b + 1))
  | _, _, .down q => some q
  | _, _, .nil | _, _, .right _ => none

/-- A prefix returned by `downPrefix` reconstructs the original path. -/
lemma downPrefix_spec (p : GridPath a₀ b₀ a b) {q : GridPath a₀ b₀ a (b + 1)}
    (h : p.downPrefix = some q) : p = q.down := by
  cases p <;> simp_all [downPrefix]

/-- Find and turn a down–right corner by inspecting the right steps at the end of the path. -/
def turnCorner : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Option ((ℕ × ℕ) × GridPath a₀ b₀ a b)
  | _, _, .nil | _, _, .down _ => none
  | _, _, @right _ _ a b p =>
    match p.downPrefix with
    | some q => some ((a, b), q.right.down)
    | none => (turnCorner p).map fun (s, q) ↦ (s, q.right)

/-- A successful scan gives the two pieces of the path around its down–right corner. With no
corner, the path ends in a down step or stays in its starting row. -/
lemma turnCorner_spec (p : GridPath a₀ b₀ a b) :
    match p.turnCorner with
    | some ((i, j), q') =>
      ∃ (q : GridPath a₀ b₀ i (j + 1)) (r : GridPath (i + 1) j a b),
        q' = q.right.down.append r ∧ p = q.down.right.append r
    | none => (∃ q, p.downPrefix = some q) ∨ b = b₀ := by
  induction p with
  | nil => exact .inr rfl
  | down q _ => exact .inl ⟨q, rfl⟩
  | @right a b p ih =>
    cases hd : p.downPrefix with
    | some q =>
      simp only [turnCorner, hd]
      exact ⟨q, .nil, rfl, by rw [downPrefix_spec p hd, append]⟩
    | none =>
      cases ht : p.turnCorner with
      | some sq =>
        obtain ⟨⟨i, j⟩, q'⟩ := sq
        rw [ht] at ih
        obtain ⟨q, r, hq', he⟩ := ih
        simp only [turnCorner, hd, ht, Option.map_some]
        exact ⟨q, r.right, congrArg GridPath.right hq', congrArg GridPath.right he⟩
      | none =>
        rw [ht] at ih
        have hb := ih.resolve_left (by simp [hd])
        simp only [turnCorner, hd, ht, Option.map_none]
        exact .inr hb

end GridPath

/-- A path from `(m, 0)` to `(0, m)` by steps up or left, through the two grids. It meets the
diagonal at `(l, l)` with `l = diagonalIndex`. Both halves are recorded as paths from `(0, m)` to
`(l, l)`: `half false` is the part after the diagonal read backwards, in the grid of the `Y`, where
`(a, b)` is `Y^a_b`, and `half true` is the part before the diagonal with the two indices
exchanged, in the grid of the `Ỹ`, where `(a, b)` is `Ỹ^b_a`. -/
structure TwoGridPath (m : ℕ) where
  /-- The index `l` of the node `(l, l)` at which the path meets the diagonal. -/
  diagonalIndex : ℕ
  /-- The halves in the two grids, each recorded as a path from `(0, m)` to the diagonal node. -/
  half : Bool → GridPath 0 m diagonalIndex diagonalIndex

namespace TwoGridPath

variable {m : ℕ} {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}

/-- The first path, through `(0, 0)`: it goes left from `Ỹ^m_0` to `Ỹ^0_0` and up from `Y^0_0` to
`Y^0_m`, so both halves are recorded as going down the first column. -/
def first (m : ℕ) : TwoGridPath m := ⟨0, fun _ : Bool ↦ .column m.zero_le⟩

/-- The last path, through `(m, m)`: it goes up from `Ỹ^m_0` to `Ỹ^m_m` and left from `Y^m_m` to
`Y^0_m`, so both halves are recorded as going along the row `m`. -/
def last (m : ℕ) : TwoGridPath m := ⟨m, fun _ : Bool ↦ .row m m⟩

/-- `Turn Γ (i, j) Γ'`: the path `Γ` reaches `(i, j)` from the right and leaves it upwards, and `Γ'`
arises from `Γ` by replacing the node `(i, j)` by `(i + 1, j + 1)`. -/
inductive Turn : TwoGridPath m → ℕ × ℕ → TwoGridPath m → Prop
  /-- A turn off the diagonal, at a corner `(a, b)` where one half comes down and leaves to the
  right. For `half true` the node has the indices `(b, a)`. -/
  | inner (Γ : TwoGridPath m) (z : Bool) {a b : ℕ} (q : GridPath 0 m a (b + 1))
      (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex)
      (hΓ : Γ.half z = q.down.right.append r) :
      Turn Γ (bif z then (b, a) else (a, b))
        ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩
  /-- A turn on the diagonal: both halves end with a step down. -/
  | diagonal {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
      Turn ⟨j, fun z : Bool ↦ (q z).down⟩ (j, j) ⟨j + 1, fun z : Bool ↦ (q z).right⟩

/-- The unit squares between the first path and `Γ`, each named by its corner with the least
indices: the `(i, j)` with `i, j < Γ.diagonalIndex`, the squares of `Γ.half false`, and the mirror
images in the diagonal of the squares of `Γ.half true`. -/
def squares (Γ : TwoGridPath m) : Finset (ℕ × ℕ) :=
  range Γ.diagonalIndex ×ˢ range Γ.diagonalIndex ∪ (Γ.half false).squares ∪
    (Γ.half true).squares.image Prod.swap

/-- The unit square with least corner `s` lies between the first path, through `(0, 0)`, and the
path `Γ` if and only if both indices of `s` are less than `Γ.diagonalIndex`, or `s` lies to the left
of a step down of `Γ.half false`, or its mirror image `s.swap` lies to the left of a step down of
`Γ.half true`. -/
lemma mem_squares : s ∈ Γ.squares ↔
    (s.1 < Γ.diagonalIndex ∧ s.2 < Γ.diagonalIndex) ∨
    s ∈ (Γ.half false).squares ∨
    s.swap ∈ (Γ.half true).squares := by
  grind [squares]

/-- A path from `(m, 0)` to `(0, m)` meets the diagonal at a node with indices at most `m`. -/
lemma diagonalIndex_le (Γ : TwoGridPath m) : Γ.diagonalIndex ≤ m := (Γ.half false).le_and_le.2

/-- Let `Γ` be a path from `(m, 0)` to `(0, m)` by steps up or left. The set `Γ.squares` of unit
squares between `Γ` and the path `first m` through `(0, 0)`, each named by its corner `(i, j)` with
the least indices, has only members with `i, j < m`. -/
lemma squares_subset (Γ : TwoGridPath m) : Γ.squares ⊆ range m ×ˢ range m := by
  rintro ⟨i, j⟩ hs
  suffices i < m ∧ j < m by simpa
  have hl : Γ.diagonalIndex ≤ m := Γ.diagonalIndex_le
  obtain ⟨hi : i < Γ.diagonalIndex, hj : j < Γ.diagonalIndex⟩ | h_false | h_true :=
    mem_squares.mp hs
  · omega
  · obtain ⟨hi : i < Γ.diagonalIndex, -, hj : j < m⟩ := GridPath.bounds_of_mem_squares h_false
    omega
  · obtain ⟨hj : j < Γ.diagonalIndex, -, hi : i < m⟩ := GridPath.bounds_of_mem_squares h_true
    omega

/-- No unit square lies between the first path, through `(0, 0)`, and itself. -/
lemma squares_first : (first m).squares = ∅ := by
  grind [squares, first, → GridPath.bounds_of_mem_squares]

/-- For the last path `last m`, the one through `(m, m)`, the set `(last m).squares` is exactly the
`(i, j)` with `i, j < m`, that is `range m ×ˢ range m`. -/
lemma squares_last : (last m).squares = range m ×ˢ range m := by
  simp [squares, last, GridPath.squares_row]

/-- Let `Γ` and `Γ'` be paths in `TwoGridPath m` with `Γ.Turn s Γ'`. Then `s ∉ Γ.squares`, and
`Γ'.squares` is `Γ.squares` with `s` inserted. -/
lemma Turn.squares_eq (h_turn : Γ.Turn s Γ') :
    s ∉ Γ.squares ∧ Γ'.squares = insert s Γ.squares := by
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    obtain ⟨-, hb : Γ.diagonalIndex ≤ b⟩ := r.le_and_le
    have h_notMem : (a, b) ∉ (Γ.half z).squares := by
      simpa [hΓ] using GridPath.notMem_squares_down_right_append q r
    have h_notMem_swap (z' : Bool) : (b, a) ∉ (Γ.half z').squares := by
      grind [→ GridPath.bounds_of_mem_squares]
    have h_insert : (q.right.down.append r).squares = insert (a, b) (Γ.half z).squares := by
      simp [hΓ, GridPath.squares_right_down_append]
    constructor
    · cases z <;> simp [mem_squares, hb.not_gt, h_notMem, h_notMem_swap]
    · cases z <;> simp [squares, h_insert]
  | @diagonal j q =>
    have h_notMem (z : Bool) : (j, j) ∉ (q z).down.squares :=
      fun h_mem ↦ lt_irrefl j (GridPath.bounds_of_mem_squares h_mem).1
    have h_block : range (j + 1) ×ˢ range (j + 1) = insert (j, j)
        (range j ×ˢ range j ∪ range j ×ˢ {j} ∪ (range j ×ˢ {j}).image Prod.swap) := by
      rw [image_swap_product]
      grind
    refine ⟨by simp [mem_squares, h_notMem], ?_⟩
    simp only [squares, GridPath.squares, h_block, image_union, insert_union]
    ac_rfl

/-- If a path from `(m, 0)` to `(0, m)` has a turn at the node `s = (i, j)`, then `i, j < m`. -/
lemma Turn.mem_product (h_turn : Γ.Turn s Γ') : s ∈ range m ×ˢ range m := by
  obtain ⟨-, h_eq⟩ := h_turn.squares_eq
  exact Γ'.squares_subset (by simp [h_eq])

/-- Let `Γ'` arise from `Γ`, a path from `(m, 0)` to `(0, m)` by steps up or left, by replacing the
node `(i, j)` by `(i + 1, j + 1)`, where `i < j`. The turn takes place in `Γ.half false`, the part
of `Γ` after the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`, read backwards from `(0, m)`.
This half splits as a path `q` to `(i, j + 1)`, a step down, a step right and a path `r` to the
diagonal. The path `Γ'` has these two steps exchanged, and has the same diagonal node and the same
other half. -/
lemma Turn.corner_of_lt {i j : ℕ} (h_turn : Γ.Turn (i, j) Γ') (hij : i < j)
    (P : Prop)
    (h : ∀ (q : GridPath 0 m i (j + 1))
        (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half false = q.down.right.append r →
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half false (q.right.down.append r)⟩ → P) :
    P := by
  generalize hs : (i, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    cases z <;> cases hs
    · exact h q r hΓ rfl
    · omega
  | diagonal q => grind

/-- Let `Γ'` arise from `Γ`, a path from `(m, 0)` to `(0, m)` by steps up or left, by replacing the
node `(i, j)` by `(i + 1, j + 1)`, where `j < i`. The turn takes place in `Γ.half true`, the part
of `Γ` from `(m, 0)` to the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`, recorded with the
two indices exchanged, so that the node `(i, j)` appears as `(j, i)`. This half splits as a path
`q` to `(j, i + 1)`, a step down, a step right and a path `r` to the diagonal. The path `Γ'` has
these two steps exchanged, and has the same diagonal node and the same other half. -/
lemma Turn.corner_of_gt {i j : ℕ} (h_turn : Γ.Turn (i, j) Γ') (hji : j < i)
    (P : Prop)
    (h : ∀ (q : GridPath 0 m j (i + 1))
        (r : GridPath (j + 1) i Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half true = q.down.right.append r →
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half true (q.right.down.append r)⟩ → P) :
    P := by
  generalize hs : (i, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    cases z <;> cases hs
    · omega
    · exact h q r hΓ rfl
  | diagonal q => grind

/-- A turn at `(j, j)` takes place on the diagonal: both halves reach `(j, j + 1)`, and their last
step, down to `(j, j)`, is replaced by the step right to `(j + 1, j + 1)`. -/
lemma Turn.diagonal_cases {j : ℕ} (h_turn : Γ.Turn (j, j) Γ')
    (P : Prop)
    (h : ∀ q : Bool → GridPath 0 m j (j + 1),
      Γ = ⟨j, fun z : Bool ↦ (q z).down⟩ →
      Γ' = ⟨j + 1, fun z : Bool ↦ (q z).right⟩ → P) : P := by
  generalize hs : (j, j) = s at h_turn
  cases h_turn with
  | @inner _ z a b q r hΓ =>
    have hab : a + 1 ≤ Γ.diagonalIndex ∧ Γ.diagonalIndex ≤ b := r.le_and_le
    grind
  | diagonal q =>
    cases hs
    exact h q rfl rfl

/-- Find the first corner in the false half and then in the true half. If both scans fail,
turn the two final down steps simultaneously. The last path is returned unchanged. -/
def nextTurn (Γ : TwoGridPath m) : (ℕ × ℕ) × TwoGridPath m :=
  match (Γ.half false).turnCorner, (Γ.half true).turnCorner with
  | some (s, q), _ => (s, ⟨Γ.diagonalIndex, Function.update Γ.half false q⟩)
  | none, some (s, q) => (s.swap, ⟨Γ.diagonalIndex, Function.update Γ.half true q⟩)
  | none, none =>
    ((Γ.diagonalIndex, Γ.diagonalIndex),
      match (Γ.half false).downPrefix, (Γ.half true).downPrefix with
      | some q₀, some q₁ => ⟨Γ.diagonalIndex + 1, fun z ↦ (if z then q₁ else q₀).right⟩
      | _, _ => Γ)

/-- The square returned by the next-turn scan. -/
def nextTurnSquare (Γ : TwoGridPath m) : ℕ × ℕ := Γ.nextTurn.1

/-- The path returned by the same next-turn scan. -/
def nextTurnPath (Γ : TwoGridPath m) : TwoGridPath m := Γ.nextTurn.2

/-- Scanning the two halves of any path short of the last produces a valid turn. -/
lemma nextTurn_spec (hΓ : Γ ≠ last m) : Γ.Turn Γ.nextTurnSquare Γ.nextTurnPath := by
  have hm : Γ.diagonalIndex ≠ m := by
    rintro h
    apply hΓ
    cases Γ with
    | mk j half =>
      dsimp at h
      subst j
      exact congrArg (TwoGridPath.mk m) (funext fun z ↦ (half z).eq_row)
  cases h₀ : (Γ.half false).turnCorner with
  | some sq =>
    obtain ⟨⟨a, b⟩, p⟩ := sq
    have h_spec := (Γ.half false).turnCorner_spec
    rw [h₀] at h_spec
    obtain ⟨q, r, hp, he⟩ := h_spec
    simpa [nextTurnSquare, nextTurnPath, nextTurn, h₀, hp] using Turn.inner Γ false q r he
  | none =>
    cases h₁ : (Γ.half true).turnCorner with
    | some sq =>
      obtain ⟨⟨a, b⟩, p⟩ := sq
      have h_spec := (Γ.half true).turnCorner_spec
      rw [h₁] at h_spec
      obtain ⟨q, r, hp, he⟩ := h_spec
      simpa [nextTurnSquare, nextTurnPath, nextTurn, h₀, h₁, hp] using Turn.inner Γ true q r he
    | none =>
      have h_down (z : Bool) (h : (Γ.half z).turnCorner = none) :
          ∃ q, (Γ.half z).downPrefix = some q := by
        have h_spec := (Γ.half z).turnCorner_spec
        rw [h] at h_spec
        exact h_spec.resolve_right hm
      obtain ⟨q₀, hd₀⟩ := h_down false h₀
      obtain ⟨q₁, hd₁⟩ := h_down true h₁
      let q (z : Bool) := if z then q₁ else q₀
      have h_halfEq : Γ.half = fun z ↦ (q z).down := funext fun z ↦ by
        cases z
        · exact (Γ.half false).downPrefix_spec hd₀
        · exact (Γ.half true).downPrefix_spec hd₁
      have h_pathEq : Γ = ⟨Γ.diagonalIndex, fun z ↦ (q z).down⟩ := by
        cases Γ
        exact congrArg (TwoGridPath.mk _) h_halfEq
      simp only [nextTurnSquare, nextTurnPath, nextTurn, h₀, h₁, hd₀, hd₁]
      exact Eq.mpr (congrArg (fun p ↦ p.Turn (Γ.diagonalIndex, Γ.diagonalIndex)
        ⟨Γ.diagonalIndex + 1, fun z ↦ (q z).right⟩) h_pathEq) (Turn.diagonal q)

/-- Let a property of a path and a finite set of index pairs hold for the last path, through
`(m, m)`, and the empty set. Suppose that for each turn at `s` from `Γ` to `Γ'` and each set `T`
without `s`, it passes from `Γ'` and `T` to `Γ` and `insert s T`. It suffices to verify this for
the turn computed by `nextTurnSquare` and `nextTurnPath`. Then it holds for the first path through
`(0, 0)` and the set of all `(i, j)` with `i, j < m`. -/
lemma turn_induction {motive : TwoGridPath m → Finset (ℕ × ℕ) → Prop} (h_last : motive (last m) ∅)
    (h_turn : ∀ (Γ : TwoGridPath m) (T : Finset (ℕ × ℕ)),
      Γ.Turn Γ.nextTurnSquare Γ.nextTurnPath → Γ.nextTurnSquare ∉ T →
        motive Γ.nextTurnPath T → motive Γ (insert Γ.nextTurnSquare T)) :
    motive (first m) (range m ×ˢ range m) := by
  -- Induction on the number of squares between `Γ` and the last path.
  suffices h_above_path : ∀ (k : ℕ) (Γ : TwoGridPath m),
      #(range m ×ˢ range m \ Γ.squares) = k → motive Γ (range m ×ˢ range m \ Γ.squares) by
    simpa [squares_first] using h_above_path _ (first m) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Γ hk
    obtain rfl | h_ne := eq_or_ne Γ (last m)
    · simpa [squares_last] using h_last
    let s := Γ.nextTurnSquare
    let Γ' := Γ.nextTurnPath
    have hΓΓ' : Γ.Turn s Γ' := nextTurn_spec h_ne
    obtain ⟨hs : s ∉ Γ.squares, h_eq : Γ'.squares = insert s Γ.squares⟩ := hΓΓ'.squares_eq
    have h_new : s ∉ range m ×ˢ range m \ Γ'.squares := by simp [h_eq]
    have h_above : range m ×ˢ range m \ Γ.squares =
        insert s (range m ×ˢ range m \ Γ'.squares) := by
      rw [h_eq, sdiff_insert, insert_erase (mem_sdiff.mpr ⟨hΓΓ'.mem_product, hs⟩)]
    rw [h_above] at hk ⊢
    exact h_turn Γ _ hΓΓ' h_new (ih _ (by simp [← hk, h_new]) Γ' rfl)

end TwoGridPath


/-- The nodes of the two grids: `(false, i, j)` is the space `Y^i_j` of grid `Y`, and
`(true, i, j)` is the space `Ỹ^j_i` of grid `Ỹ`. -/
abbrev GridNode : Type := Bool × ℕ × ℕ

/-- The edge from `(a, b)` to `(a, b + 1)` in the grid `z`: the vertical edge `Y^a_b → Y^a_(b+1)`
or the horizontal edge `Ỹ^b_a → Ỹ^(b+1)_a`.
The matrix in `ThetaLift.GridEdgeTuple` for this edge has rows at `(z, a, b + 1)` and columns at `(z, a, b)`.
The abbreviation lets `GridPath.formMap` use this matrix in `transposedMove` directly. -/
abbrev columnEdge (z : Bool) (a b : ℕ) : GridNode × GridNode := ((z, a, b), z, a, b + 1)

/-- The edge from `(a, b)` to `(a + 1, b)` in the grid `z`: the horizontal edge `Y^a_b → Y^(a+1)_b`
or the vertical edge `Ỹ^b_a → Ỹ^b_(a+1)`.
The matrix in `ThetaLift.GridEdgeTuple` for this edge has rows at `(z, a + 1, b)` and columns at `(z, a, b)`.
The abbreviation lets `GridPath.formMap` use this matrix in `liftMove` directly. -/
abbrev rowEdge (z : Bool) (a b : ℕ) : GridNode × GridNode := ((z, a, b), z, a + 1, b)

namespace GridPath

variable {z : Bool} {a₀ b₀ a b a' b' : ℕ}

/-- The edges in the grid `z` of a monotone path from the node `(a₀, b₀)` to `(a, b)`: a step `down`
from `(a, b + 1)` to `(a, b)` gives `columnEdge z a b`, and a step `right` from `(a, b)` to
`(a + 1, b)` gives `rowEdge z a b`. -/
def edges (z : Bool) : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (GridNode × GridNode)
  | _, _, nil => ∅
  | a, b, down p => insert (columnEdge z a b) (p.edges z)
  | _, b, right (a := a) p => insert (rowEdge z a b) (p.edges z)

lemma edges_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).edges z = p.edges z ∪ q.edges z := by
  induction q with
  | nil => simp [append, edges]
  | down q ih | right q ih => simp [append, edges, ih]

/-- Both ends of an edge `(u, v)` of a path from `(a₀, b₀)` to `(a, b)` lie in the grid `z` of the
path and in the rectangle spanned by its ends: the pairs of indices satisfy
`(a₀, b) ≤ u.2 ≤ v.2 ≤ (a, b₀)` in the componentwise order. -/
lemma eq_and_le_of_mem_edges {p : GridPath a₀ b₀ a b} {u v : GridNode} (he : (u, v) ∈ p.edges z) :
    u.1 = z ∧
      v.1 = z ∧
      (a₀, b) ≤ u.2 ∧
      u.2 ≤ v.2 ∧
      v.2 ≤ (a, b₀) := by
  -- The edge is the last step, bounded by `GridPath.le_and_le`, or an edge of the shorter path.
  induction p with
  | nil => simp [edges] at he
  | @down a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b + 1 ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, le_trans (by simp) h_lower, h_step, h_upper⟩
  | @right a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, h_lower, h_step, h_upper.trans (by simp)⟩

/-- A path from `(a₀, b₀)` to `(a, b)` has at most `(a - a₀) + (b₀ - b)` edges, stated without
subtraction. -/
lemma card_edges_le (p : GridPath a₀ b₀ a b) : #(p.edges z) + a₀ + b ≤ a + b₀ := by
  induction p with
  | nil => simp [edges]
  | @down a b p ih =>
    have h_card : #((down p).edges z) ≤ #(p.edges z) + 1 := card_insert_le ..
    omega
  | @right a b p ih =>
    have h_card : #((right p).edges z) ≤ #(p.edges z) + 1 := card_insert_le ..
    omega

/-- The edges of the column from `(0, m)` down to `(0, b)` in the grid `z` are those from `(0, i)`
to `(0, i + 1)` with `b ≤ i < m`. -/
lemma edges_column {b m : ℕ} (hb : b ≤ m) :
    (GridPath.column hb).edges z = (Ico b m).image (columnEdge z 0) := by
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, GridPath.edges]
  | of_succ b hb ih =>
    simp [GridPath.column_of_lt hb, GridPath.edges, ih, ← insert_Ico_add_one_left_eq_Ico hb]

/-- Paths in different grids have disjoint edges. -/
lemma disjoint_edges_of_ne {c₀ d₀ c d : ℕ} {z' : Bool}
    (p : GridPath a₀ b₀ a b) (q : GridPath c₀ d₀ c d) (hz : z ≠ z') :
    Disjoint (p.edges z) (q.edges z') := by
  rw [disjoint_left]
  rintro ⟨u, v⟩ hu hv
  exact hz ((eq_and_le_of_mem_edges hu).1.symm.trans (eq_and_le_of_mem_edges hv).1)

end GridPath

/-- The edges of a path `Γ` through the two grids: those of its halves `Γ.half z`, each a path in
the grid `z` from the node `(0, m)` to the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`. -/
def TwoGridPath.edges {m : ℕ} (Γ : TwoGridPath m) : Finset (GridNode × GridNode) :=
  (Γ.half false).edges false ∪ (Γ.half true).edges true

namespace TwoGridPath

/-- Continue both halves by a downward step to the diagonal node `(j, j)`. -/
abbrev downPath {m j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) : TwoGridPath m :=
  ⟨j, fun z ↦ (q z).down⟩

/-- Continue both halves by a rightward step to the diagonal node `(j + 1, j + 1)`. -/
abbrev rightPath {m j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) : TwoGridPath m :=
  ⟨j + 1, fun z ↦ (q z).right⟩

/-- The lower continuation adds the two column edges at `(j, j)`. -/
lemma edges_downPath {m j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (downPath q).edges =
      insert (columnEdge true j j) (insert (columnEdge false j j)
        ((q false).edges false ∪ (q true).edges true)) := by
  simp [TwoGridPath.edges, GridPath.edges, insert_comm]

/-- The upper continuation adds the two row edges at `(j, j + 1)`. -/
lemma edges_rightPath {m j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (rightPath q).edges =
      insert (rowEdge true j (j + 1)) (insert (rowEdge false j (j + 1))
        ((q false).edges false ∪ (q true).edges true)) := by
  simp [TwoGridPath.edges, GridPath.edges, insert_comm]

/-- An edge lies on the first path exactly when it is an edge of the first column of a grid. -/
lemma mem_edges_first {m : ℕ} {e : GridNode × GridNode} :
    e ∈ (TwoGridPath.first m).edges ↔ ∃ z : Bool, ∃ i < m, columnEdge z 0 i = e := by
  simp [TwoGridPath.edges, TwoGridPath.first, GridPath.edges_column]

/-- The last path consists of the row `m` in each grid. -/
lemma edges_last (m : ℕ) : (last m).edges =
    (range m).image (fun j : ℕ ↦ rowEdge false j m) ∪
      (range m).image fun j : ℕ ↦ rowEdge true j m := by
  have h_row (z : Bool) (a : ℕ) :
      (GridPath.row m a).edges z = (range a).image fun j ↦ rowEdge z j m := by
    induction a with
    | zero => rfl
    | succ a ih => rw [GridPath.row, GridPath.edges, ih, range_add_one, image_insert]
  exact congrArg₂ (· ∪ ·) (h_row false m) (h_row true m)

/-- A product over the edges of the last path factors into the row products in the two grids. -/
lemma prod_edges_last {M : Type*} [CommMonoid M] (m : ℕ) (w : GridNode × GridNode → M) :
    ∏ e ∈ (last m).edges, w e = ∏ z : Bool, ∏ j ∈ range m, w (rowEdge z j m) := by
  have h_inj (z : Bool) : Set.InjOn (fun j ↦ rowEdge z j m) (range m) := by simp [Set.InjOn]
  rw [edges_last, prod_union (by simp [disjoint_left]), prod_image (h_inj false),
    prod_image (h_inj true), Fintype.prod_bool, mul_comm]

end TwoGridPath

end ThetaLift

end
