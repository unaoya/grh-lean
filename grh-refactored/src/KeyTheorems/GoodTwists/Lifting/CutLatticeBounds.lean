module

public import KeyTheorems.GoodTwists.Lifting.LongGap
public import KeyTheorems.GoodTwists.Lifting.SafeMoves

/-!
# Cuts and lattice bounds for Kummer charts

A nearest cut at `i.stepBack l` and the associated lattice bounds give the scaled cup
coboundary criterion `isScaledCupCoboundary_of_cut_windows`.

## Relation to the literature

Source: new. Cuts and lattice bounds giving the scaled cup coboundary criterion, shown for this
proof.
-/

@[expose] public section

open New GoodTwists

namespace New.Lift.KummerChart
end New.Lift.KummerChart
namespace New.Lift.KummerChart.CutSizes
end New.Lift.KummerChart.CutSizes
namespace New.Lift.KummerChart.Letter
end New.Lift.KummerChart.Letter
namespace New.Lift.KummerChart.Letter.IsKillingCut
end New.Lift.KummerChart.Letter.IsKillingCut
namespace New.Lift.KummerChart.PairingSide
end New.Lift.KummerChart.PairingSide
namespace New.Lift.KummerChart.PairingSide.SidePairing
end New.Lift.KummerChart.PairingSide.SidePairing

namespace GoodTwists
namespace Lift
section  -- declarations of `New.Lift.KummerChart`
open New.Lift.KummerChart
open New.Lift
open New.Lift.KummerChart

section SparseThickLetters

open Period Finset

variable {p : ℕ} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}

open New.Lift.KummerChart.Letter in
/-- The letter `i.stepBack l` is the nearest cut before `i`. -/
structure _root_.New.Lift.KummerChart.Letter.IsNearestCut (i : k.Letter) (cut : k.Letter → Prop) (l : ℕ) : Prop where
  /-- The cut is at least one step back. -/
  pos : 0 < l
  /-- The letter `l` steps back is a cut. -/
  cut_stepBack : cut (i.stepBack l)
  /-- No letter strictly between it and `i` is a cut. -/
  not_cut : ∀ a ∈ Set.Ioo 0 l, ¬cut (i.stepBack a)

open New.Lift.KummerChart.Letter in
/-- Each of the `l` letters `i.stepBack a` with `a < l` has the sign `ρ`, or its far window
`[β, β + V]` ends at or below `η`. -/
def _root_.New.Lift.KummerChart.Letter.HasSignBefore (i : k.Letter) (ε : k.Letter → ℤˣ) (β : k.Letter → ℕ) (η V l : ℕ)
    (ρ : ℤˣ) : Prop :=
  ∀ a < l, ε (i.stepBack a) = ρ ∨ β (i.stepBack a) + V ≤ η

open New.Lift.KummerChart.Letter in
/-- A long gap at the pivot `i.stepBack t`, one of the `l` letters after `i.stepBack l` up to `i`:
the far window of the pivot starts far out, and the other letters have the opposite sign or small
far windows. The number `ω` bounds the low window and the far windows before the pivot. -/
structure _root_.New.Lift.KummerChart.Letter.IsLongGap (i : k.Letter) (ε : k.Letter → ℤˣ) (s β : k.Letter → ℕ)
    (η V J s₀ ω l t : ℕ) : Prop where
  /-- The chart is unramified. -/
  isUnramified : k.IsUnramified
  /-- The prime is at least `5`. -/
  five_le : 5 ≤ p
  /-- The letter `l` steps back has shift `0`. -/
  shift_eq_zero : s (i.stepBack l) = 0
  /-- The pivot is `J + 1` letters after `i.stepBack l`. -/
  pivot_add : t + (J + 1) = l
  /-- The far window of the pivot starts beyond `s₀ + ω (1 + p + ⋯ + p ^ J)`. -/
  lt_far_pivot : s₀ + ω * ∑ a ∈ range (J + 1), p ^ a < β (i.stepBack t)
  /-- The other letters have the opposite sign, or a far window that ends at or below `η`. -/
  sign_ne_or_far_le : ∀ a < l, a ≠ t → ε (i.stepBack a) ≠ ε (i.stepBack t) ∨ β (i.stepBack a) + V ≤
    η
  /-- The low window ends at or below `ω`. -/
  low_le : η ≤ ω
  /-- The far windows of the letters before the pivot end at or below `ω`. -/
  far_le : ∀ a < l, t < a → β (i.stepBack a) + V ≤ ω

open New.Lift.KummerChart.Letter in
/-- None of the `J` letters after `i` satisfies `T`. -/
def _root_.New.Lift.KummerChart.Letter.HasThinSuccessors (i : k.Letter) (T : k.Letter → Prop) (J : ℕ) : Prop :=
  ∀ t ≥ 1, t ≤ J → ¬T ((k.letterFrob ^ t) i)

open New.Lift.KummerChart.Letter in
/-- Suppose that no three letters with `T` follow one another with both gaps between `1` and `J`.
If `i.stepBack r` satisfies `T` and does not have thin successors, that is, one of the `J` letters
after it satisfies `T` too, then `i.stepBack (r + (J + 1))` has thin successors: none of the `J`
letters before `i.stepBack r` satisfies `T`. -/
lemma _root_.New.Lift.KummerChart.Letter.hasThinSuccessors_stepBack_add {T : k.Letter → Prop} {J : ℕ}
    (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i))
    (i : k.Letter) (r : ℕ) (h_after : ¬(i.stepBack r).HasThinSuccessors T J)
    (h_thick : T (i.stepBack r)) :
    (i.stepBack (r + (J + 1))).HasThinSuccessors T J := by
  refine fun n hn_pos hn h_before ↦ h_after fun t ht_pos ht ↦ ?_
  set j : k.Letter := (k.letterFrob ^ n) (i.stepBack (r + (J + 1))) with hj
  have h_letters : (k.letterFrob ^ (J + 1 - n)) j = i.stepBack r := by
    simp [hj, pow_add, pow_sub _ (hn.trans J.le_succ)]
  have h_not : ¬T ((k.letterFrob ^ (J + 1 - n + t)) j) :=
    h_sparse j _ (by grind) t (mem_Icc.2 ⟨ht_pos, ht⟩) h_before (by rwa [h_letters])
  rwa [add_comm, pow_add, Equiv.Perm.mul_apply, h_letters] at h_not

open New.Lift.KummerChart.Letter in
/-- The two kinds of letters `i` at which `p ^ κ * E ^ s i` is shown to kill the cokernel. -/
inductive _root_.New.Lift.KummerChart.Letter.IsKillingCut (i : k.Letter) (s β : k.Letter → ℕ) (W J G s₀ κ : ℕ) : Prop
  /-- The shift is `0` and the next `J` letters have `β + W ≤ G`. -/
  | of_thin (shift_eq_zero : s i = 0)
      (next_le : ∀ t ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G)
  /-- The chart is unramified, `p ≥ 5`, and the shift lies in `[s₀ - κ, β i)`. -/
  | of_isUnramified (shift_lt : s i < β i) (isUnramified : k.IsUnramified) (five_le : 5 ≤ p)
      (le_add_shift : s₀ ≤ κ + s i)

/-- The size conditions of the scheme of cuts, for shifts `s i`, far windows that start at `β i`
and a width `W`. The shifted far windows end at or below `2 b`, and `G` bounds `β + W` at the `J`
letters after a thin cut (`Letter.IsKillingCut.of_thin`). The number `n` bounds `G / (p - 1)`, and
`s₀` bounds `(β i + W) / (p - 3)` if `p ≥ 5`. The number `X` is the cost of one letter or level,
`δ` the cost of the depth `2 b`, and `p ^ κ` is the killer at a cut. Here `k.differentBound` is `0`
if the ramification index `k.e` is `1`, and `v_p(k.e) + 1` otherwise. -/
structure _root_.New.Lift.KummerChart.CutSizes (k : KummerChart Γ) (s β : k.Letter → ℕ) (W X δ κ b n J s₀ G : ℕ) : Prop where
  /-- The unit of cost `X` is large against `n`, `log_p (2 b)`, `W` and `G`. -/
  le_cost : n + p.log (2 * b) + (J + 1 + k.differentBound) * W + k.differentBound * G ≤ X
  /-- The exponent `κ` exceeds `12 ((J + 1) X + δ)`. -/
  cost_lt : 12 * ((J + 1) * X + δ) < κ
  /-- The depth `2 b` times the ramification index is at most `p ^ (J + 1) δ`. -/
  ramification_mul_le : k.e * (2 * b) ≤ p ^ (J + 1) * δ
  /-- The ramification index is at most `p ^ (J + 1) / 8`. -/
  ramification_le : 8 * k.e ≤ p ^ (J + 1)
  /-- The shifted far windows end at or below `2 b`. -/
  far_le : ∀ i : k.Letter, β i + s i + W ≤ 2 * b
  /-- The bound `G` is at most `(p - 1) n`. -/
  thin_le : G ≤ (p - 1) * n
  /-- For `p ≥ 5` the far windows end at or below `(p - 3) s₀`. -/
  far_le_of_five_le : 5 ≤ p → ∀ i : k.Letter, β i + W ≤ (p - 3) * s₀

open New.Lift.KummerChart.Letter New.Lift.KummerChart.Letter.IsKillingCut in
/-- If `i` satisfies `i.IsKillingCut s β W J G s₀ κ`, then either the shift `s i` is `0`, or
`s i < β i` and `k.differentBound = 0`. -/
lemma _root_.New.Lift.KummerChart.Letter.IsKillingCut.shift_eq_zero_or_lt {i : k.Letter} {s β : k.Letter → ℕ} {W J G s₀ κ : ℕ}
    (h_cut : i.IsKillingCut s β W J G s₀ κ) : s i = 0 ∨ s i < β i ∧ k.differentBound = 0 := by
  obtain h_zero | ⟨h_lt, ⟨-, -, h_diff⟩⟩ := h_cut
  exacts [.inl h_zero, .inr ⟨h_lt, h_diff⟩]

/-- The exponents of the standard point at a cut with shift `s`, where the cut before is `l` steps
back. The point has the exponents `raisedOrdersAtZero (-s)` (`-u`, lowered by `s` at the level `0`)
and the depth `standardDepth s η (l + 1)` (`-u`, raised by `s` at the level `0` and by `η` at the
levels up to `l`). This depth improves the exponents: they become the depth where they were
positive, and the minimum of the depth and `0` elsewhere (`JumpLattice.improvedOrders`). -/
def _root_.New.Lift.KummerChart.cutOrders (s η l : ℕ) : ℕ → ℤ → ℤ :=
  JumpLattice.improvedOrders (raisedOrdersAtZero (-s)) (PairingSide.standardDepth s η (l + 1))

/-- The depth of the point at which a side rests when the walk meets a cut with a long gap: `r` at
the level `t` of the pivot, `1` at the other levels below `l`, and `-u` beyond. -/
def _root_.New.Lift.KummerChart.longGapDepth (l t r a : ℕ) (u : ℤ) : ℤ :=
  if a = t then r else if a < l then 1 else -u

open New.Lift.KummerChart.Letter in
/-- The steps that may be needed to deepen a point at `i` of a side whose far windows have the
signs `σ`: two windows, around `0` and `∓ β`, at each of the first `2 J + 2` levels. -/
noncomputable def _root_.New.Lift.KummerChart.Letter.windowSteps (i : k.Letter) (σ : k.Letter → ℤˣ) (s β : k.Letter → ℕ)
    (W J : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  (range (2 * J + 2)).sigma fun a ↦ twoWindows ((if a = 0 then s i else 0) + W)
    ((if σ (i.stepBack a) = 1 then -1 else 1) * β (i.stepBack a))

open New.Lift.KummerChart.CutSizes in
/-- The steps `i.windowSteps σ s β W J` are the pairs `(a, m)` of a level `a < 2 J + 2` and an
integer `m` near `0` or near `-σ j • β j`, where `j = i.stepBack a` and `σ j` is any sign; near
means within `s i + W` at the level `0` and within `W` at the others. The step `(a, m)` costs
`k.cost a m = v_p(m) + d + 3 a`, with `v_p(0) = 0` and `d = k.differentBound`, which is `0` if the
ramification index `k.e` is `1` and `v_p(k.e) + 1` otherwise. Assume the size conditions `CutSizes`:
they make the cost `X` of a level large against `n`, `log_p (2 b)`, `W` and `G`, make `κ` exceed
`12 ((J + 1) X + δ)`, and bound every `β j + s j + W` by `2 b`. With `W ≥ 4` and `s i + W ≤ p n`,
and if `s i` or `d` is `0`, the steps then cost at most `24 κ - 4 δ` together. -/
lemma _root_.New.Lift.KummerChart.CutSizes.sum_cost_windowSteps_le {σ : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {W X δ κ b n J s₀ G : ℕ} (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) (hW : 4 ≤ W)
    {i : k.Letter} (h_shift : s i + W ≤ p * n) (h_zero : s i = 0 ∨ k.differentBound = 0) :
    κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, k.cost q.1 q.2 ≤ 25 * κ := by
  -- By `sum_twoWindows_le` each of the `2 J + 2` levels costs at most `30 X`.
  have h_level (a : ℕ) (ha : a ∈ range (2 * J + 2)) :
      ∑ m ∈ twoWindows ((if a = 0 then s i else 0) + W)
        ((if σ (i.stepBack a) = 1 then -1 else 1) * β (i.stepBack a)), k.cost a m ≤ 30 * X := by
    set centre : ℤ := (if σ (i.stepBack a) = 1 then -1 else 1) * β (i.stepBack a) with h_centre
    -- The shift `r` occurs only at the level `0`, where it is `0` or the steps cost only `v_p(m)`.
    obtain ⟨r, hr, hr_le, hr_zero⟩ : ∃ r : ℕ, (if a = 0 then s i else 0) = r ∧
        r ≤ min (s i) (s (i.stepBack a)) ∧ (r = 0 ∨ k.differentBound + 3 * a = 0) := by
      obtain rfl | ha_pos := a.eq_zero_or_pos
      · exact ⟨s i, rfl, (min_self (s i)).ge, h_zero⟩
      · exact ⟨0, ite_eq_right ha_pos.ne', Nat.zero_le _, .inl rfl⟩
    have h_far : β (i.stepBack a) + s (i.stepBack a) + W ≤ 2 * b := h_sizes.far_le _
    have h_abs : |centre| = β (i.stepBack a) := by simp [h_centre, apply_ite]
    have h_rest : (4 * (r + W) + 2) * (k.differentBound + 3 * a) ≤
        5 * W * (6 * (J + 1 + k.differentBound)) := by
      rw [mem_range] at ha
      obtain rfl | h_free := hr_zero
      · exact Nat.mul_le_mul (by omega) (by omega)
      · simp [h_free]
    have h_width : r + W ≤ p * n := by omega
    have h_range : |centre| + (r + W : ℕ) ≤ (2 * b : ℕ) := by omega
    rw [hr]
    calc _ ≤ 8 * n + 2 * p.log (2 * b) + (4 * (r + W) + 2) * (k.differentBound + 3 * a) :=
          sum_twoWindows_le (Fact.out : p.Prime) n (2 * b) h_width h_range
      _ ≤ 30 * X := by linarith [h_sizes.le_cost, Nat.zero_le (k.differentBound * G)]
  have h_sum : ∑ q ∈ i.windowSteps σ s β W J, k.cost q.1 q.2 ≤ (2 * J + 2) * (30 * X) := by
    simpa [Letter.windowSteps, sum_sigma] using sum_le_card_nsmul _ _ _ h_level
  linarith [h_sizes.cost_lt]

section  -- declarations of `New.Lift.KummerChart.PairingSide`
open New.Lift.KummerChart.PairingSide
open New.Lift.KummerChart.PairingSide

variable {O : k.Coeffs} {S S' : PairingSide O}

/-- Let `S` be a side whose jumps at each letter `i` are at most `β i + W`. Let the size conditions
`CutSizes` hold: `β + s + W ≤ 2 b` for the shifts `s`, the cost `X` is large against `n`, `W` and
`G`, with `G ≤ (p - 1) n`, the depth `2 b` costs `δ` over `J + 1` letters, and
`κ > 12 ((J + 1) X + δ)` (`s₀` plays no part). If `β + W ≤ G` at the `J` letters after `i`, then
`p ^ κ` kills the cokernel at `i`: it multiplies `A_inf ⊗ C`, for the lattice
`C = S.paramLattice`, into the image of the extension of level `0`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.killsCokernel_zero_of_next_le {s β : k.Letter → ℕ} {W X δ κ b n J s₀ G : ℕ}
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G)
    (h_jump : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ≤ β i + W) {i : k.Letter}
    (h_next : ∀ t ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G) : S.KillsCokernel i κ 0 := by
  -- All jumps are at most `2 b` and those at the `J` letters after `i` are at most `G`. The size
  -- conditions bound the three terms of the cokernel bound with weights by multiples of `X`, `δ`.
  have h_jump_all (i' : k.Letter) (u : ℤ) (hu : u ∈ S.jumpSet i') : u ≤ (2 * b : ℕ) := by
    have h_far : β i' + s i' + W ≤ 2 * b := h_sizes.far_le i'
    have h_le : u ≤ β i' + W := h_jump i' u hu
    omega
  have h_jump_next : ∀ t ∈ Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ G :=
    fun t ht u hu ↦ (h_jump _ u hu).trans (mod_cast h_next t ht)
  refine killsCokernel_zero_of_jumps_le h_jump_all h_jump_next h_sizes.ramification_le ?_
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h_step : k.differentBound * G + n ≤ X := by
    linarith [h_sizes.le_cost, Nat.zero_le ((J + 1 + k.differentBound) * W)]
  have h_different : (k.differentBound * G : ℝ) ≤ X := mod_cast le_of_add_le_left h_step
  have h_thin : (G : ℝ) / (p - 1) ≤ X := by
    have h_nat : G ≤ (p - 1) * X :=
      h_sizes.thin_le.trans (Nat.mul_le_mul_left _ (le_of_add_le_right h_step))
    rw [div_le_iff₀' (sub_pos.2 (mod_cast hp)), ← Nat.cast_pred (by omega)]
    exact_mod_cast h_nat
  have h_depth : (k.e * (2 * b : ℕ) : ℝ) / p ^ (J + 1) ≤ δ :=
    (div_le_iff₀' (by positivity)).2 (mod_cast h_sizes.ramification_mul_le)
  have h_total : 2 * J * X + (2 * J + 4) * X + 8 * δ ≤ κ := by
    linarith [h_sizes.cost_lt, Nat.zero_le (J * X)]
  calc _ = (2 * J * (k.differentBound * G) : ℝ) + (2 * J + 4) * (G / (p - 1)) +
          8 * (k.e * (2 * b : ℕ) / p ^ (J + 1)) := by ring
    _ ≤ 2 * J * X + (2 * J + 4) * X + 8 * δ := by gcongr
    _ ≤ κ := mod_cast h_total

/-- The cokernel at a cut of the side `S`. Let its jumps at each letter `i` be at most `β i + W`,
for shifts `s i`, and let the size conditions `CutSizes` hold. Then `p ^ κ * E ^ s i`, with `E` the
distinguished element, kills the cokernel of the extension over `S.paramLattice` at every letter `i`
with `IsKillingCut`: `s i = 0` and the next `J` letters have `β + W ≤ G`, or the chart is
unramified, `p ≥ 5` and `s₀ - κ ≤ s i < β i`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut {s β : k.Letter → ℕ} {W X δ κ b n J s₀ G : ℕ}
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G)
    (h_jump : ∀ i : k.Letter, ∀ u ∈ S.jumpSet i, u ≤ β i + W) {i : k.Letter}
    (h_cut : i.IsKillingCut s β W J G s₀ κ) : S.KillsCokernel i κ (s i) := by
  cases h_cut with
  | of_thin hs_zero h_next =>
    simpa only [hs_zero] using killsCokernel_zero_of_next_le h_sizes h_jump h_next
  | of_isUnramified _ hk hp hs₀ =>
    have h_bound (i' : k.Letter) : β i' + W ≤ (p - 3) * (κ + s i) :=
      (h_sizes.far_le_of_five_le hp i').trans (Nat.mul_le_mul_left (p - 3) hs₀)
    exact killsCokernel_of_isUnramified κ (s i)
      (fun i' u hu ↦ (h_jump i' u hu).trans (mod_cast h_bound i')) hk hp

/-- The points `S.pointsOver c i e o₁ o₀` are the vectors of the extension of `C = S.paramLattice`
at the letter `i` over `p ^ e c` that have the orders `o₁` (divisibility by `t ^ (o₁ a u)` at
`φ^a E` on the jump `u`) and the depth `o₀` (the orders of all `g • x - x`, `g` in `Γ'`). Let `x` be
one. Let `steps` contain every pair `(a, m)` with `o₀ a u ≤ m < o a u` for a jump `u` at
`i.stepBack a`, the letter `a` steps before `i`, and let `e'` be at least `e` plus the costs
`k.cost a m = v_p(m) + k.differentBound + 3 a` of the steps. Then there is a point over `p ^ e' c`
of depth `o` with any orders `o'` that are at most `o` where `o₁` is positive and at most `min o 0`
elsewhere. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_sum_cost_le {c : S.paramLattice} {i : k.Letter} {e e' : ℕ}
    {o₁ o₀ o o' : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e o₁ o₀)
    (steps : Finset (Σ _ : ℕ, ℤ)) (h_cost : e + ∑ q ∈ steps, k.cost q.1 q.2 ≤ e')
    (h_steps : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ m : ℤ, o₀ a u ≤ m → m < o a u →
      ⟨a, m⟩ ∈ steps)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a),
      o' a u ≤ JumpLattice.improvedOrders o₁ o a u) :
    (S.pointsOver c i e' o' o).Nonempty := by
  exact (pointsOver_nonempty_of_costs hx steps h_steps h_cost).mono fun y hy ↦
    mem_pointsOver_of_le hy h_exponent fun _ _ _ ↦ le_rfl

/-- The standard point of a side `S` at a cut `i`. Let the jumps of `S` lie in `[-η, η]` and in the
far windows `σ j • [β j, β j + V]` of signs `σ j`. Let `η ≥ 1`, `V + 4 η ≤ W`, let the shifts `s`
have `s i + W ≤ p n`, let the size conditions `CutSizes` hold, let the cut be of a kind at which the
cokernel is killed, and let `l ≤ 2 J + 1` be its distance to the cut before. Then for `c` in
`S.paramLattice` the extension has a point at `i` over `p ^ (25 κ) c` with the orders
`cutOrders (s i) η l` and with depth `standardDepth (s i) η (l + 1)`: `-u`, raised by `s i` at the
level `0` and by `η` at the levels up to `l`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pointsOver_cutOrders_nonempty {s β : k.Letter → ℕ} {η V W X δ κ b n J s₀ G : ℕ}
    {σ : k.Letter → ℤˣ} (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (S.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    (h_cut : i.IsKillingCut s β W J G s₀ κ) {l : ℕ} (hl : l ≤ 2 * J + 1) (c : S.paramLattice) :
    (S.pointsOver c i (25 * κ) (cutOrders (s i) η l)
      (standardDepth (s i) η (l + 1))).Nonempty := by
  obtain ⟨x, hx⟩ : (S.pointsOver c i κ (raisedOrdersAtZero (-s i))
    (raisedOrdersAtZero (-s i))).Nonempty :=
    pointsOver_nonempty_of_killsCokernel
      (killsCokernel_of_isKillingCut h_sizes (fun j u ↦ (hU j).le_add (by omega)) h_cut) c
  have h_cost : κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, cost q.1 q.2 ≤ 25 * κ :=
    h_sizes.sum_cost_windowSteps_le (by omega) h_shift
      (h_cut.shift_eq_zero_or_lt.imp_right And.right)
  refine pointsOver_nonempty_of_costs hx (i.windowSteps σ s β W J) (fun a u hu m hm_ge hm_lt ↦ ?_)
    (by omega)
  -- The steps lie at the levels up to `l`, within `s i + η` or `η` of `-u`.
  simp only [Letter.windowSteps, mem_sigma, mem_range, mem_union, mem_Icc, ← Units.val_eq_one]
  grind [raisedOrdersAtZero, standardDepth, hU (i.stepBack a) u hu]

/-- Let the jumps of the side `S` at the letter `i` lie in `[-η, η]` and in the far window
`σ • [β i, β i + V]`, and let `i` be a cut of a kind at which the cokernel is killed, with shift
`s i`. Let `x` be a standard point at `i` over `p ^ e c`: the depth (the orders of all `g • x - x`)
is `standardDepth (s i) η (l + 1)`, that is `-u` raised by `s i` at the level `0` and by `η` at the
levels up to `l`, and the orders `cutOrders (s i) η l` are `-u - s i` at the level `0` and `-u`
above, improved by this depth. As no jump lies in `[-s i, -η)`, the point `x` has the orders
`raisedOrdersAtZero (-η)`, a pole of order at most `η` at the distinguished element `E`, and it has
the depth `plainDepth (s i) η l η` that a cut without long gap asks. -/
lemma _root_.New.Lift.KummerChart.PairingSide.mem_pointsOver_plainDepth_of_cutOrders {s β : k.Letter → ℕ} {η V W κ J s₀ G e : ℕ}
    {σ : ℤˣ} {i : k.Letter} {l : ℕ} {c : S.paramLattice} {x : S.extensionLattice.Ambient}
    (hU : FitsWindows η σ (β i) V (S.jumpSet i)) (h_cut : i.IsKillingCut s β W J G s₀ κ)
    (hx : x ∈ S.pointsOver c i e (cutOrders (s i) η l) (standardDepth (s i) η (l + 1))) :
    x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth (s i) η l η) := by
  have h_shift : s i = 0 ∨ s i < β i := h_cut.shift_eq_zero_or_lt.imp_right And.left
  have h_gap : ∀ u ∈ S.jumpSet i, -(s i : ℤ) ≤ u → -(η : ℤ) ≤ u := by
    intro u hu hu_ge
    obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows hU hu <;> omega
  have h_pole : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (standardDepth (s i) η (l + 1)) :=
    mem_pointsOver_raisedOrdersAtZero_of_gap hx (Int.natCast_nonneg η) h_gap
      (fun a u _ ↦ by grind [cutOrders, raisedOrdersAtZero, standardDepth])
      fun a u _ ↦ by grind [raisedOrdersAtZero, standardDepth]
  refine mem_pointsOver_of_le h_pole (fun a u _ ↦ le_rfl) fun a u _ ↦ ?_
  simp only [plainDepth, standardDepth]
  omega

/-- The stop at `i` when the nearest cut before it, `i.stepBack l` (`l` letters back), is followed
by a long gap. Let `S` have its jumps in `[-η, η]` and in far windows of width `V` at `β` with signs
`σ`. The long gap at the pivot `i.stepBack t`, `J + 1` letters after the cut, means that its far
window starts beyond `s₀ + ω (1 + ⋯ + p ^ J)`, where `ω` bounds the windows before it; its signs
`ε` are not tied to `σ`. Let `σ` be `-1` at the pivot, and let the jumps at the other letters after
the cut be at least `-η`. Let the size conditions hold: `2 b` bounds the shifted far windows
`β + s + W`, `G` the windows of the `J` letters after a thin cut, `n` bounds `G / (p - 1)`, and
`κ` is large against the costs. Let `η ≥ 1`, `V + 4 η ≤ W`, `s i + W ≤ p n`, `l ≤ 2 J + 1`, and let
the cut be of a kind at which the cokernel is killed. Then `S` has a point over `p ^ (25 κ) c` at
which it can rest (a stop): its orders `stopOrders η l` are `max 0 (-u - η)` below the level `l` and
`-u` from `l` on, and its depth `longGapDepth l t (2 b)` is `2 b` at the level `t`, `1` at the
others below `l` and `-u` from `l` on. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pointsOver_longGapDepth_nonempty {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} {σ : k.Letter → ℤˣ} (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (S.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) (h_pivot : σ (i.stepBack t) = -1)
    (h_up : ∀ a : ℕ, a < l → a ≠ t → ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u) (c : S.paramLattice) :
    (S.pointsOver c i (25 * κ) (stopOrders η l) (longGapDepth l t (2 * b))).Nonempty := by
  -- The long gap gives a point over `p ^ (κ + 4 δ)` of depth `2 b` at the pivot. Carry it to `i` by
  -- `φ ^ t`, and raise its depth from `0` to `1` at the levels between `t` and `l`.
  obtain ⟨hk, hp, hs_cut, rfl, h_long, -, h_low, h_thin⟩ := h_gap
  obtain ⟨he_one, h_free⟩ := hk.right
  have h_jump (j : k.Letter) (u : ℤ) (hu : u ∈ S.jumpSet j) : u ≤ β j + W :=
    (hU j).le_add (by omega) hu
  have h_kill_cut : S.KillsCokernel ((i.stepBack t).stepBack (J + 1)) κ 0 := by
    simpa only [Letter.stepBack_add, hs_cut] using killsCokernel_of_isKillingCut h_sizes h_jump h_cut
  have h_kill_pivot : S.KillsCokernel (i.stepBack t) 0 s₀ :=
    killsCokernel_of_isUnramified 0 s₀ (fun j u hu ↦ (h_jump j u hu).trans
      (by simpa using mod_cast h_sizes.far_le_of_five_le hp j)) hk hp
  have h_small (a : ℕ) (ha : a < J + 1) : ∀ u ∈ S.jumpSet ((i.stepBack t).stepBack a), u ≤ ω := by
    intro u hu
    obtain rfl | ha_pos := a.eq_zero_or_pos
    · exact (jump_le_of_fitsWindows (hU _) (.inl h_pivot) u hu).trans (mod_cast h_low)
    · rw [Letter.stepBack_add] at hu
      have h_far_le : β (i.stepBack (t + a)) + V ≤ ω := h_thin (t + a) (by omega) (by omega)
      obtain h_low_jump | h_pos | h_neg := low_or_far_of_fitsWindows (hU _) hu <;> omega
  have h_far_pivot : β (i.stepBack t) + s (i.stepBack t) + W ≤ 2 * b := h_sizes.far_le _
  have h_three : 3 ≤ p ^ (J + 1) := (by omega : 3 ≤ p).trans (Nat.le_self_pow J.succ_ne_zero p)
  have h_depth : 2 * b ≤ p ^ (J + 1) * δ := by simpa [he_one] using h_sizes.ramification_mul_le
  let N := s₀ + ω * ∑ a ∈ range (J + 1), p ^ a
  change N < β (i.stepBack t) at h_long
  obtain ⟨x, hx⟩ : Set.Nonempty (S.pointsOver c (i.stepBack t) (κ + 4 * δ)
      (JumpLattice.shiftedStdOrders (J + 1) fun u ↦ if u < -N then (2 * b : ℕ) else 0)
      (JumpLattice.shiftedStdOrders (J + 1) fun _ ↦ (2 * b : ℕ))) :=
    pointsOver_nonempty_of_long_gap hk h_three h_depth h_kill_cut h_kill_pivot h_small rfl
      (by omega) c
  have h_cost : κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, cost q.1 q.2 ≤ 25 * κ :=
    h_sizes.sum_cost_windowSteps_le (by omega) h_shift (.inr h_free)
  -- The point `φ ^ t • x` at `i` has the exponents and depth of `x`, shifted up by `t` levels.
  refine pointsOver_nonempty_of_sum_cost_le (phi_pow_smul_mem_pointsOver (l := t) hx)
    (i.windowSteps σ s β W J) h_cost (fun a u _ m hm_ge hm_lt ↦ ?_) fun a u hu ↦ ?_
  · -- The only steps are `(a, 0)` with `t < a < l`.
    simp only [Letter.windowSteps, JumpLattice.shiftedOrders, JumpLattice.shiftedStdOrders,
      stdOrders,
      longGapDepth, mem_sigma, mem_range, mem_union, mem_Icc] at hm_ge hm_lt ⊢
    omega
  · -- At the pivot no jump lies in `[-N, -η)`; at the other levels below `l` the side is up.
    have h_window : a = t → -η ≤ u ∨ β (i.stepBack t) ≤ -u ∧ -u ≤ β (i.stepBack t) + V := by
      rintro rfl
      obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows (hU _) hu <;> omega
    have h_up_level : a < t + (J + 1) → a ≠ t → -η ≤ u := fun ha hat ↦ h_up a ha hat u hu
    simp only [stopOrders, JumpLattice.improvedOrders, JumpLattice.shiftedOrders,
      JumpLattice.shiftedStdOrders, stdOrders, longGapDepth]
    omega

/-- The inequality that makes a move safe at a cut with a long gap. The move has the minimum of the
exponents `cutOrders s η l` and of `cutOrders 0 η l₀` shifted up by `l` levels (`0` below `l`).
The side at rest has the depth `longGapDepth l t r`, where `t < l` and `0 < r`. At the level `a` let
`u ≤ η` if `t ≠ a < l` and `u < η + r` if `a = t`. Then for every `v` the exponent at `u` and the
depth at `v` add up to at least `ruleBound l 0 a (u + v)`, which is `1` for `a < l` and `-(u + v)`
for `a ≥ l`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.ruleBound_le_inf_add_longGapDepth {η l l₀ t r s a : ℕ} {u : ℤ} (ht : t < l) (hr : 0 < r)
    (h_down : a < l → a ≠ t → u ≤ η) (h_pivot : a = t → u < η + r) (v : ℤ) :
    ruleBound l 0 a (u + v) ≤
      (cutOrders s η l ⊓ JumpLattice.shiftedOrders l 0 (cutOrders 0 η l₀)) a u +
        longGapDepth l t r a v := by
  simp only [Pi.inf_apply, ruleBound, cutOrders, JumpLattice.improvedOrders,
    JumpLattice.shiftedOrders, raisedOrdersAtZero, standardDepth, longGapDepth]
  omega

/-- Let the side `R`, which moves first to a stop and rests there, have jumps in `[-η, η]` and in
far windows `σ j • [β j, β j + V]`, and let the other side `R'` have those of signs `-σ`. Let
`η ≥ 1`, `V + 4 η ≤ W`, `s i + W ≤ p n`, let the size conditions hold, and let the letter
`l ≤ 2 J + 1` steps before `i` be a cut at which the cokernel is killed, followed by a long gap with
pivot `i.stepBack t` where `σ` is `-1`. Let the far windows at the levels `a ≠ t` below `l` be small
or of the sign opposite to that at the pivot. Then `R` has a point `q` over `p ^ (25 κ) c` with
orders `stopOrders η l` and depth `longGapDepth l t (2 b)` that has this property: `R'` moves from
`φ ^ l` of its standard point at that cut, whose own cut before is any `l₀` letters back, to its
standard point at `i`, so the move has the minimum of the two systems `cutOrders`; at each jump `u`
of `R'` this order and the depth at any `v` add up to at least `ruleBound l 0`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pointsOver_nonempty_and_ruleBound_le_of_isLongGap {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} {R R' : PairingSide O} {σ : k.Letter → ℤˣ} (hη : 1 ≤ η)
    (hW : V + 4 * η ≤ W) (hR : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (R.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l l₀ t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) (h_pivot : σ (i.stepBack t) = -1)
    (hR' : ∀ i : k.Letter, FitsWindows η (-σ i) (β i) V (R'.jumpSet i))
    (h_sign : ∀ a < l, a ≠ t →
      σ (i.stepBack a) ≠ σ (i.stepBack t) ∨ β (i.stepBack a) + V ≤ η) (c : R.paramLattice) :
    (R.pointsOver c i (25 * κ) (stopOrders η l) (longGapDepth l t (2 * b))).Nonempty ∧
      ∀ a : ℕ, ∀ u ∈ R'.jumpSet (i.stepBack a), ∀ v : ℤ, ruleBound l 0 a (u + v) ≤
        (cutOrders (s i) η l ⊓ JumpLattice.shiftedOrders l 0 (cutOrders 0 η l₀)) a u +
          longGapDepth l t (2 * b) a v := by
  have ht : t < l := by grind [h_gap.pivot_add]
  have h_far : β (i.stepBack t) + s (i.stepBack t) + W ≤ 2 * b := h_sizes.far_le _
  have h_opposite (a : ℕ) (ha : a < l) (hat : a ≠ t) :
      σ (i.stepBack a) = 1 ∨ β (i.stepBack a) + V ≤ η := by
    simpa only [h_pivot, Int.units_ne_iff_eq_neg, neg_neg] using h_sign a ha hat
  refine ⟨pointsOver_longGapDepth_nonempty hη hW hR h_sizes h_shift hl h_cut h_gap h_pivot
    (fun a ha hat ↦ neg_le_jump_of_fitsWindows (hR _) (h_opposite a ha hat)) c, ?_⟩
  intro a u hu v
  refine ruleBound_le_inf_add_longGapDepth ht (by omega) (fun ha hat ↦ ?_) ?_ v
  · exact jump_le_of_fitsWindows (hR' _) ((h_opposite a ha hat).imp_left neg_inj.2) u hu
  · -- The jumps at the pivot are less than `η + 2 b`.
    rintro rfl
    grind [low_or_far_of_fitsWindows (hR' _) hu]

open New.Lift.KummerChart.PairingSide.SidePairing in
/-- Let the sides `S`, `S'`, paired by `h`, have jumps in `[-η, η]` and in opposite far windows
`∓ε j • [β j, β j + V]`. Let the cut `i.stepBack l` have shift `0` and be followed up to `i` by a
long gap: the far window at the pivot `i.stepBack t` starts far out and the others have the opposite
sign or are small. Let `x`, `x'` at `i` and `x₀`, `x₀'` at `i.stepBack l` be points of the two sides
over `p ^ (25 κ) c`, `p ^ (25 κ) c'` with the orders `cutOrders` of standard points at these cuts
and any depths `d`, `d₀`. Let `h_cut` say that the cut is of a kind at which the cokernels of `S`
and `S'` are killed, and `h_kill` that `p ^ κ` kills that of the Tate dual side, with lattice
`Hom(Y ⊗ Y', O(1))`, there. Let the size conditions `CutSizes` hold with `η ≥ 1`, `V + 4 η ≤ W`,
`s i + W ≤ p n` and `l ≤ 2 J + 1`. Then one side has a stop, at which it rests while the other side
moves from `φ ^ l` of its point at `i.stepBack l` to its point at `i`, and this move is safe:
`p ^ κ` times its pairing with all `g • q - q` (`q` the stop) lies in the image of `W(𝔪^♭)`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l l₀ t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_kill : h.tateDualSide.KillsCokernel (i.stepBack l) κ 0)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) {c : S.paramLattice} {c' : S'.paramLattice}
    {d d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i (25 * κ) (cutOrders (s i) η l) d)
    (hx' : x' ∈ S'.pointsOver c' i (25 * κ) (cutOrders (s i) η l) d)
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) (25 * κ) (cutOrders 0 η l₀) d₀)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) (25 * κ) (cutOrders 0 η l₀) d₀) :
    (∃ q ∈ S.stopPoints c i (25 * κ) η l, h.IsSafeMoveSnd κ q (FrobGroup.φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i (25 * κ) η l,
        h.IsSafeMoveFst κ (FrobGroup.φ ^ l • x₀ - x) q' := by
  -- The side with the negative far window at the pivot leads; by symmetry one lemma serves both.
  obtain hε | hε := Int.units_eq_one_or (ε (i.stepBack t))
  · have h_sign : ∀ a < l, a ≠ t →
        -ε (i.stepBack a) ≠ -ε (i.stepBack t) ∨ β (i.stepBack a) + V ≤ η := by
      simpa only [ne_eq, neg_inj] using h_gap.sign_ne_or_far_le
    obtain ⟨⟨q, hq⟩, h_rule⟩ := pointsOver_nonempty_and_ruleBound_le_of_isLongGap (R' := S') (l₀ := l₀)
      hη hW hU
      h_sizes h_shift hl h_cut h_gap (neg_inj.2 hε) (by simpa only [neg_neg] using hU') h_sign c
    exact .inl ⟨q, mem_stopPoints_of_mem_pointsOver hq, h.isSafeMoveSnd_of_killsCokernel h_kill
      (sub_mem_kerWithOrders_of_pointsOver hx' (phi_pow_smul_mem_pointsOver hx₀')) hq
      fun a u hu v _ ↦ h_rule a u hu v⟩
  · obtain ⟨⟨q', hq'⟩, h_rule⟩ := pointsOver_nonempty_and_ruleBound_le_of_isLongGap (R' := S) (l₀ := l₀)
      hη hW hU'
      h_sizes h_shift hl h_cut h_gap hε hU h_gap.sign_ne_or_far_le c'
    exact .inr ⟨q', mem_stopPoints_of_mem_pointsOver hq', h.isSafeMoveFst_of_killsCokernel h_kill
      (sub_mem_kerWithOrders_of_pointsOver hx (phi_pow_smul_mem_pointsOver hx₀)) hq'
      fun a u hu v _ ↦ h_rule a u hu v⟩

open New.Lift.KummerChart.PairingSide.SidePairing in
/-- Let the paired sides have their jumps at each letter `j` in `[-η, η]` and in opposite far
windows `∓ε j • [β j, β j + V]`. Let `i` be a plain cut: `0 < l`, and the `l` letters after
`i.stepBack l` share the sign `ρ`, up to far windows that end at or below `η`. Let `x`, `x'` at `i`
and `x₀`, `x₀'` at `i.stepBack l` be points of the two sides over `p ^ e c`, `p ^ e c'` with orders
`-u` on each jump `u`, lowered by `η` at the distinguished element `E` (level `0`). Let `x`, `x'`
have the depth `plainDepth s η l η`: `-u`, raised by `s` at the level `0` and by `η` at the levels
up to `l`. Let `p ^ κ * E ^ s` kill the cokernel at `i` of the Tate dual side, with lattice
`Hom(Y ⊗ Y', O(1))`. Then one side has a stop, at which it rests while the other side moves from
`φ ^ l` of its point at `i.stepBack l` to its point at `i`, safely: `p ^ κ` times the pairing of
this move with all `g • q - q` (`q` the stop) lies in the image of `W(𝔪^♭)`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_hasSignBefore {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ}
    {η V κ e : ℕ} (h : S.SidePairing S')
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i)) {i : k.Letter} {l s : ℕ}
    {ρ : ℤˣ} (hl : 0 < l) (h_kill : h.tateDualSide.KillsCokernel i κ s)
    (h_plain : i.HasSignBefore ε β η V l ρ) {c : S.paramLattice} {c' : S'.paramLattice}
    {d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth s η l η))
    (hx' : x' ∈ S'.pointsOver c' i e (raisedOrdersAtZero (-η)) (plainDepth s η l η))
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) e (raisedOrdersAtZero (-η)) d₀)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) e (raisedOrdersAtZero (-η)) d₀) :
    (∃ q ∈ S.stopPoints c i e η l, h.IsSafeMoveSnd κ q (FrobGroup.φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i e η l, h.IsSafeMoveFst κ (FrobGroup.φ ^ l • x₀ - x) q' := by
  obtain rfl | rfl := Int.units_eq_one_or ρ
  · have h_down (a : ℕ) (ha : a < l) : ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ η :=
      jump_le_of_fitsWindows (hU _) ((h_plain a ha).imp_left neg_inj.2)
    have h_up (a : ℕ) (ha : a < l) : ∀ u ∈ S'.jumpSet (i.stepBack a), -η ≤ u :=
      neg_le_jump_of_fitsWindows (hU' _) (h_plain a ha)
    exact .inl ⟨_, h.mem_stopPoints_and_isSafeMoveSnd hl h_kill h_down h_up hx hx' hx₀'⟩
  · have h_down (a : ℕ) (ha : a < l) : ∀ u ∈ S'.jumpSet (i.stepBack a), u ≤ η :=
      jump_le_of_fitsWindows (hU' _) (h_plain a ha)
    have h_up (a : ℕ) (ha : a < l) : ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u :=
      neg_le_jump_of_fitsWindows (hU _) ((h_plain a ha).imp_left neg_eq_iff_eq_neg.2)
    exact .inr ⟨_, h.mem_stopPoints_and_isSafeMoveFst hl h_kill h_down h_up hx' hx hx₀⟩

open New.Lift.KummerChart.PairingSide.SidePairing in
/-- Upper bounds on the jumps of three sides: two paired sides `S`, `S'` and the Tate dual side of
the pairing, with lattice `Hom(Y ⊗ Y', O(1))`, whose jumps are `0` and the `-(u + u') - 1` for jumps
`u` of `S` and `u'` of `S'`. If at the letter `i` the jumps of the paired sides lie in the low
window `[-η, η]` and in opposite far windows `∓ε i • [β i, β i + V]`, and `V + 4 η ≤ W`, then the
jumps of all three sides at `i` are at most `β i + W`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.SidePairing.jumps_le_of_fitsWindows {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ} {η V W : ℕ}
    (h : S.SidePairing S') (hW : V + 4 * η ≤ W)
    {i : k.Letter} (h_left : FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (h_right : FitsWindows η (ε i) (β i) V (S'.jumpSet i)) :
    (∀ w ∈ h.tateDualSide.jumpSet i, w ≤ β i + W) ∧
      (∀ u ∈ S.jumpSet i, u ≤ β i + W) ∧ ∀ u' ∈ S'.jumpSet i, u' ≤ β i + W := by
  refine ⟨fun w hw ↦ ?_, fun u ↦ h_left.le_add (by omega), fun u' ↦ h_right.le_add (by omega)⟩
  -- The jumps of the Tate dual side are `0` and the `-(u + u') - 1`.
  obtain rfl | ⟨u, hu, u', hu', rfl⟩ := h.mem_tateDualSide_jumpSet_iff.1 hw
  · positivity
  have h_sum := h_left.neg_add_le_max_of_opposite h_right hu hu'
  have h_max : max (2 * (η : ℤ)) ((β i : ℤ) + V + η) ≤ β i + W :=
    max_le (by omega) (by omega)
  omega

open New.Lift.KummerChart.PairingSide.SidePairing in
/-- The scheme of cuts, a chosen set of letters. Let paired sides have their jumps in the low window
`[-η, η]` and in opposite far windows `∓ε i • [β i, β i + V]`. Suppose that `η ≥ 1`, `V + 4 η ≤ W`,
that the shifts have `s i + W ≤ p n`, and that the size conditions `CutSizes` hold: `2 b` bounds all
`β i + s i + W`, `n` bounds `G / (p - 1)`, `s₀` bounds `(β i + W) / (p - 3)` for `p ≥ 5`, and `κ` is
large against the cost `X` of one of `J + 1` levels and the cost `δ` of the depth `2 b`. Let each
cut `i` be of a kind at which the cokernel is killed (`IsKillingCut`): `s i = 0` and `β + W ≤ G` at
the next `J` letters, or the chart is unramified, `p ≥ 5` and `s₀ - κ ≤ s i < β i`. Let every letter
have a cut at most `2 J + 1` steps back. Suppose also that the letters after the nearest cut share
the sign of some `i.stepBack t`, up to small far windows, or have a long gap with pivot
`i.stepBack t`. Then, for every `e ≥ 51 κ` and `c`, `c'` in the lattices `paramLattice` of the
sides, the cup product of the cocycles of `c` and `p ^ e c'` is a coboundary. The two standard
points each use exponent `25 * κ`. Adding the exponent `κ` for the safe moves gives `51 * κ`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows {cut : k.Letter → Prop} {ε : k.Letter → ℤˣ}
    {s β : k.Letter → ℕ} {η V W X δ κ b n J s₀ G ω e : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η)
    (hW : V + 4 * η ≤ W) (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) (h_shift : ∀ i : k.Letter, s i + W ≤ p * n)
    (h_killing : ∀ i : k.Letter, cut i → i.IsKillingCut s β W J G s₀ κ)
    (h_cut_before : ∀ i : k.Letter, ∃ l ∈ Set.Ioc 0 (2 * J + 1), cut (i.stepBack l))
    (h_gap : ∀ (i : k.Letter) (l : ℕ), i.IsNearestCut cut l → ∃ t : ℕ,
      i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨ i.IsLongGap ε s β η V J s₀ ω l t)
    (he : 51 * κ ≤ e) (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary e c c' := by
  -- Apply the walk. At each cut both sides get a standard point over `p ^ (25 κ)`. The side whose
  -- far window at the pivot is negative leads; its stop is its own point at a plain cut, and comes
  -- from the long gap at the other cuts.
  -- The letter `i.stepBack (l i)` is the nearest cut before `i`.
  classical
  let l (i : k.Letter) := Nat.find (h_cut_before i)
  have hl_le (i : k.Letter) : l i ≤ 2 * J + 1 := (Nat.find_spec (h_cut_before i)).1.2
  have hl_nearest (i : k.Letter) : i.IsNearestCut cut (l i) := by
    obtain ⟨⟨h_pos, h_le⟩, h_cut⟩ := Nat.find_spec (h_cut_before i)
    exact ⟨h_pos, h_cut, fun a ⟨ha_pos, ha_lt⟩ ha_cut ↦
      Nat.find_min (h_cut_before i) ha_lt ⟨⟨ha_pos, ha_lt.le.trans h_le⟩, ha_cut⟩⟩
  have hl_least (i : k.Letter) : IsLeast {a : ℕ | 0 < a ∧ cut (i.stepBack a)} (l i) :=
    ⟨⟨(hl_nearest i).pos, (hl_nearest i).cut_stepBack⟩, fun a ⟨ha_pos, ha_cut⟩ ↦
      le_of_not_gt fun ha_lt ↦ (hl_nearest i).not_cut a ⟨ha_pos, ha_lt⟩ ha_cut⟩
  have h_kill (i : k.Letter) (hi : cut i) : h.tateDualSide.KillsCokernel i κ (s i) :=
    killsCokernel_of_isKillingCut h_sizes
      (fun j ↦ (h.jumps_le_of_fitsWindows hW (hU j) (hU' j)).left) (h_killing i hi)
  -- The standard points of a side `R`; they also have the depth that a plain cut asks.
  have h_points {R : PairingSide O} {σ : k.Letter → ℤˣ}
      (hR : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (R.jumpSet i)) (d : R.paramLattice) :
      ∃ x : k.Letter → R.extensionLattice.Ambient,
        (∀ i, cut i → x i ∈ R.pointsOver d i (25 * κ) (cutOrders (s i) η (l i))
          (standardDepth (s i) η (l i + 1))) ∧
        ∀ i, cut i →
          x i ∈ R.pointsOver d i (25 * κ) (raisedOrdersAtZero (-η))
            (plainDepth (s i) η (l i) η) := by
    choose! x hx using fun i hi ↦
      pointsOver_cutOrders_nonempty hη hW hR h_sizes (h_shift i) (h_killing i hi) (hl_le i) d
    exact ⟨x, hx, fun i hi ↦
      mem_pointsOver_plainDepth_of_cutOrders (hR i) (h_killing i hi) (hx i hi)⟩
  obtain ⟨x, hx, hx_plain⟩ := h_points hU c
  obtain ⟨x', hx', hx'_plain⟩ := h_points hU' c'
  refine h.isScaledCupCoboundary_of_stops cut l s x x' hl_least h_kill
    (fun i hi ↦ mem_standardPoints_of_plainDepth (hx_plain i hi))
    (fun i hi ↦ mem_standardPoints_of_plainDepth (hx'_plain i hi)) (fun i hi ↦ ?_) (by omega)
  have h_before : cut (i.stepBack (l i)) := (hl_nearest i).cut_stepBack
  obtain ⟨t, h_plain | h_long⟩ := h_gap i (l i) (hl_nearest i)
  · exact h.exists_stop_of_hasSignBefore hU hU' (hl_nearest i).pos (h_kill i hi) h_plain
      (hx_plain i hi) (hx'_plain i hi) (hx_plain _ h_before) (hx'_plain _ h_before)
  · -- The cut before a long gap has shift `0`.
    have h_kill_before := h_kill _ h_before
    have hx_before := hx _ h_before
    have hx'_before := hx' _ h_before
    rw [h_long.shift_eq_zero] at h_kill_before hx_before hx'_before
    exact h.exists_stop_of_isLongGap hη hW hU hU' h_sizes (h_shift i) (hl_le i)
      (h_killing _ h_before) h_kill_before h_long (hx i hi) (hx' i hi) hx_before hx'_before

end

end SparseThickLetters

end
end Lift
end GoodTwists
