module

public import KeyTheorems.GoodTwists.Lifting.DeepConstantBounds

/-!
# Few low jumps: length lost to depth and a submodule cupping to zero

For a side `S` (`New.Lift.KummerChart.PairingSide`), orders and depths are functions `o l u` of a
level `l` and a line `u`. The level `0` belongs to the prime `E` of the chart `k`.
`New.relLength S T` is the length of `S / (S ⊓ T)`. A point `x` of the extension lies in
`S.deepElements i c` if it lies over a constant at `i` and has the depth `c`: the differences
`g • x - x` have exponents `c` for all `g` in the subgroup `Γ'` of the chart. On an unramified
chart, this file bounds the length lost when the depth is raised, for a side with few jumps in the
low window. It concludes that most constants have deep points above them, and that these constants
satisfy the cup conditions with exponent `0`.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.deepConstants`: the constants below the points of the extension
  with a given pole order and depth.
* `New.Lift.KummerChart.PairingSide.scaledCupLattice`: the submodule of
  bounded colength that cups to zero.

Notions from other files:
* `New.Lift.KummerChart`: a Kummer chart `k` of the group `Γ` over `G_p`: a ring `Λ⟦z⟧` inside
  `A_inf` with a distinguished element `E` (`E = z + p` if the chart is unramified) and a subgroup
  `Γ'` of `Γ` of index prime to `p`. Its letters are the units of the residue field
  `𝔽_{p ^ k.f}`; a letter singles out embeddings of the coefficients, and `i.stepBack l` is the
  letter `l` steps of Frobenius before `i`.
* `New.Lift.KummerChart.PairingSide`: one side of a pairing: lattices `Y` and `paramLattice`, an
  `O`-linear map `cocycleMap` from `paramLattice` to the crystalline cocycles `Z_f(Y)`, and for each
  letter a finite set of integers that contains `0`. `S.extensionLattice` is the extension of the
  trivial lattice `paramLattice` by `Y` given by the cocycles of `S`, with the jump sets of `S`.
* Orders `o l u` prescribe, for every level `l` and jump `u` at `i.stepBack l`, a power of the
  uniformiser of `B_dR⁺` that divides the value of an element on the line `u` at the level `l`. An
  element has depth `o` if its differences with its translates by `Γ'` have orders `o`.
* `New.Lift.KummerChart.cost`: the cost `k.cost l n = v_p(n) + d + 3 l` of the step `n` at the level
  `l`, with `v_p(0) = 0`; here `d = 0` if the index `e` of the chart is `1`, and `d = v_p(e) + 1`
  otherwise.
* `New.Lift.KummerChart.PairingSide.KillsCokernel`: `p ^ κ * E ^ a` kills the cokernel at the letter
  `i`: it multiplies the letter-`i` part of `A_inf ⊗ C` into the image of the extension's module of
  standard exponents of level `0`.
* `GoodTwists.Lift.FitsWindows`: `FitsWindows η ε b W U` says that `U` lies in the union of the low window
  `[-η, η]` and the far window `ε • [b, b + W]`.
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup conditions with exponent `H` for `c` and `c'`:
  the cup product of the cocycles `S.cocycleMap c` and `p ^ H • S'.cocycleMap c'` is a continuous
  coboundary.

## Relation to the literature

Source: new. Length lost to depth and a submodule cupping to zero for sides with few low jumps,
shown for this proof.

See `KeyTheorems.GoodTwists.Lifting.CutExponentBounds` and `KeyTheorems.GoodTwists.Lifting.CupOrthogonalityBounds`
for related work. Here removal of the pole yields points with nonnegative orders. The length bound
then counts the low jumps with multiplicity and gives a submodule on which the cup product vanishes
without a scalar factor.
-/

@[expose] public section

open New GoodTwists

section FewLowJumps

namespace New.Lift.KummerChart
end New.Lift.KummerChart
namespace New.Lift.KummerChart.PairingSide
end New.Lift.KummerChart.PairingSide

namespace GoodTwists
namespace Lift
section  -- declarations of `New.Lift.KummerChart`
open New.Lift.KummerChart
section  -- declarations of `New.Lift.KummerChart.PairingSide`
open New.Lift.KummerChart.PairingSide
open New.Lift
open New.Lift.KummerChart
open New.Lift.KummerChart.PairingSide

open Submodule Finset JumpLattice Period Int

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

/-- Let the chart `k` be unramified, `p ≥ 5`, and let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, for every letter `j`. Let `X` be a side over the coefficients
`O`, all of whose jumps, the elements of its sets `X.jumpSet j`, are at most `(p - 3) (κ + s)`, so
that `p ^ κ * E ^ s` kills its cokernels (`E = z + p`). Let the integers in `[-s - u, t - u)` lie
within `6 (a + η + W)` of `0` or `± b i` for the jumps `u` at the letter `i`. Then `X` has an
element of the extension over `p ^ κ • x` at `i` of depth `raisedOrdersAtZero t`, that is, its
differences with its translates by the group of the chart have order `t - u` at the level `0` and
`-u` above on the line of the jump `u`. Its own orders are `t - u` at the level `0` if `u < -s`,
else `min (t - u) 0`, and `-u` above. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pointsOver_raisedOrdersAtZero_nonempty {k : KummerChart Γ} {O : k.Coeffs}
    (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ} {b : Letter → ℕ}
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    {X : PairingSide O} (x : X.paramLattice) (i : Letter) (κ s : ℕ) (t : ℤ)
    (h_top : ∀ j : Letter, ∀ u ∈ X.jumpSet j, u ≤ ((p - 3) * (κ + s) : ℕ))
    (h_near : ∀ u ∈ X.jumpSet i, ∀ y : ℤ, -s - u ≤ y → y < t - u →
      y ∈ twoWindows (6 * (a + η + W)) (b i) ∪ twoWindows (6 * (a + η + W)) (-b i)) :
    (X.pointsOver x i κ (improvedOrders (raisedOrdersAtZero (-s)) (raisedOrdersAtZero t))
      (raisedOrdersAtZero t)).Nonempty := by
  refine pointsOver_nonempty_of_near_steps hk (hb_gap i) (pointsOver_nonempty_of_killsCokernel
    (killsCokernel_of_isUnramified κ s h_top hk hp) x) ?_ fun _ _ _ ↦ le_rfl
  rintro (_ | l) u hu y hy_ge hy_lt
  · exact ⟨rfl, h_near u hu y hy_ge hy_lt⟩
  · exact absurd hy_lt (not_lt.2 hy_ge)

/-- Let `S` be a side on an unramified chart `k` and `p ≥ 5`; at every letter `j` let
`b j + W + η ≤ (p - 3) a`, let `p` divide no nonzero integer within `6 (a + η + W)` of `0` or
`± b j`, and let the jumps lie in `[-η, η]` or in `ε j • [b j, b j + W]`. Then there is an element
of the extension over `p ^ s • d` at the letter `i` of depth `raisedOrdersAtZero (2a + η)`: its
differences with its translates by the group of the chart have order `2a + η - u` at the level `0`
and `-u` above on the line of the jump `u`. With `a - s` taken in `ℕ`, its own orders are
`2a + η - u` at the level `0` if `u < -(a - s)`, else `min (2a + η - u) 0`, and `-u` above. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : Letter} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b : Letter → ℕ} {ε : Letter → ℤˣ}
    (hb_le : ∀ j : Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j)) (s : ℕ)
    (d : S.paramLattice) :
    (S.pointsOver d i s (improvedOrders (raisedOrdersAtZero (-(a - s : ℕ)))
      (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η))).Nonempty := by
  refine pointsOver_raisedOrdersAtZero_nonempty hk hp hb_gap d i s (a - s) _ (fun j u hu ↦ ?_)
    fun u hu y hy_ge hy_lt ↦ ?_
  · grw [← le_add_tsub]
    grind [low_or_far_of_fitsWindows (h_window j) hu]
  · grind [low_or_far_of_fitsWindows (h_window i) hu, mem_twoWindows_union_iff]

/-- Let `S` be a side on an unramified chart `k` and `p ≥ 5`; at every letter `j` let
`b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, and let the jumps of `S` lie in `[-η, η]` or in
`ε j • [b j, b j + W]`. Write `raisedOrdersAtZero t` for the orders that on the line of a jump `u`
are `t - u` at the level `0` and `-u` above. With `a - s` taken in `ℕ`, a point with orders
`raisedOrdersAtZero (-(a - s))` and depth `raisedOrdersAtZero (2a + η)` has the improved orders:
`2a + η - u` at the level `0` if `u < -(a - s)`, else `min (2a + η - u) 0`, and `-u` above. If
`raisedOrdersAtZero t` is at most these on the jumps, then `p ^ s` times the letter-`i` part
`S.constantAt i d` of `1 ⊗ d` lies in `S.deepConstants i t`: below an element of the extension with
orders `raisedOrdersAtZero t` and depth `raisedOrdersAtZero (2a + η)`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.pow_smul_constantAt_mem_deepConstants {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : k.Letter} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (_hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j)) (s : ℕ)
    (d : S.paramLattice) {t : ℤ}
    (ht : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), raisedOrdersAtZero t l u ≤
      improvedOrders (raisedOrdersAtZero (-(a - s : ℕ))) (raisedOrdersAtZero (2 * a + η)) l u) :
    p ^ s • S.constantAt i d ∈ S.deepConstants i t (raisedOrdersAtZero (2 * a + η)) := by
  -- `p ^ s E ^ (a - s)` kills the cokernel, which gives a deep point over `p ^ s • d`.
  obtain ⟨x, hx_mem, hx_const, hx_exp, hx_inv⟩ : Set.Nonempty (S.pointsOver d i s
      (improvedOrders (raisedOrdersAtZero (-(a - s : ℕ))) (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η))) :=
    pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows hk hp hb_le hb_gap h_window s d
  have hx_deep : ⟨x, hx_mem⟩ ∈ S.deepElements i (raisedOrdersAtZero (2 * a + η)) :=
    mem_deepElements_iff_mem_range_and_invariantsMod.2 ⟨by simp [hx_const, nsmul_mem], hx_inv⟩
  exact ⟨⟨x, hx_mem⟩, ⟨mem_withOrders_of_le hx_exp ht, hx_deep⟩, by simp [hx_const]⟩

/-- Lowering the pole order by one. Let `S` be a side on an unramified chart `k`, `i` a letter,
`t < 0` and `t < s`. `S.deepConstants i t o` consists of the constants at `i` below elements of the
extension with orders `raisedOrdersAtZero t` and depth `o`. Suppose that `p ^ a` times every
constant at `i` lies in this module for `t + 1` and the depth `raisedOrdersAtZero s`. Then its
quotient from `t` to `t + 1` has length (`relLength`) at most `a` times the residue degree `k.f`
times the multiplicity of the jump `t` at `i`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_deepConstants_add_one_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} {i : Letter} (hk : k.IsUnramified) {a : ℕ} {s t : ℤ} (ht_neg : t < 0)
    (hts : t < s)
    (h_kill : ∀ d : S.paramLattice, p ^ a • S.constantAt i d ∈ S.deepConstants i (t + 1)
      (raisedOrdersAtZero s)) :
    relLength (S.deepConstants i t (raisedOrdersAtZero s))
      (S.deepConstants i (t + 1) (raisedOrdersAtZero s)) ≤
      (a * (k.f * S.jumpMultiplicity i t) : ℕ) := by
  rw [deepConstants, ← relLength_comap]
  refine relLength_le_of_relations a (fun x ⟨_, ⟨d, hd⟩, _⟩ ↦ ?_) fun x hx ↦ ?_
  · simpa [hd] using h_kill d
  obtain ⟨hx_exp, hx_deep⟩ :
      (∀ j, (x j : S.extensionLattice.Ambient) ∈ S.extensionLattice.withOrders i
        (raisedOrdersAtZero t)) ∧
        ∀ j, x j ∈ S.deepElements i (raisedOrdersAtZero s) := forall_and.1 fun j ↦ (hx j).1
  -- As `t ≠ 0`, the extension has no more jumps `t` than the sublattice.
  have h_jumps : S.extensionLattice.jumpMultiplicity (i.stepBack 0) t ≤ S.jumpMultiplicity i t :=
    sum_le_sum fun _ _ ↦ jump_extensionRep_le _ ht_neg.ne
  obtain ⟨β, j, hβ_one, h_comb⟩ := exists_sum_smul_mem_locKisinPart_sup (raisedOrdersAtZero t) hk 0
    i h_jumps
    (by simp [raisedOrdersAtZero]) x hx_exp
  have h_raise_le (l : ℕ) (v : ℤ) :
      raiseOrder (raisedOrdersAtZero t) 0 t l v ≤ raiseOrdersAt (raisedOrdersAtZero t) 0 l v := by
    simp only [raiseOrder, raiseOrdersAt]
    omega
  have h_raised : ∑ j, β j • x j ∈
      locKisinPart (S.extensionLattice.withOrders i (raiseOrder (raisedOrdersAtZero t) 0 t)) := by
    rwa [sup_of_le_right fun _ hy ↦ mem_withOrders_of_le hy fun l v _ ↦ h_raise_le l v] at h_comb
  have h_deep : ∑ j, β j • x j ∈ S.deepElements i (raisedOrdersAtZero s) :=
    sum_smul_mem _ β fun j _ ↦ hx_deep j
  -- A deep point with one more exponent on the line `t` has a pole of order at most `-(t + 1)`.
  have h_improved (l : ℕ) (v : ℤ) : raisedOrdersAtZero (t + 1) l v ≤
      improvedOrders (raiseOrder (raisedOrdersAtZero t) 0 t) (raisedOrdersAtZero s) l v := by
    simp only [raisedOrdersAtZero, raiseOrder, improvedOrders]
    omega
  have h_exp : ∑ j, β j • x j ∈ locKisinPart
    (S.extensionLattice.withOrders i (raisedOrdersAtZero (t + 1))) :=
    mem_withOrders_of_le (mem_withOrders_improvedOrders h_raised h_deep.2) fun l v _ ↦
      h_improved l v
  exact ⟨β, j, hβ_one, mem_map_of_mem ⟨h_exp, h_deep⟩⟩

/-- Removing the pole. Let `S` be a side on an unramified chart `k` and `p ≥ 5`; at every letter `j`
let `b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, let the jumps of `S` lie in `[-η, η]` or in
`ε j • [b j, b j + W]`, and let `n j` bound the residue degree `k.f` times the number of jumps in
`[-η, η]`, counted with multiplicity. The constants at the letter `i` are the letter-`i` parts
`S.constantAt i d` of `1 ⊗ d`. Their quotient by those that lie below elements of the extension
without pole (orders `-u` on each jump line `u`) and of depth `raisedOrdersAtZero (2a + η)` has
length at most `a * n i`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_constantAt_range_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n : Letter → ℕ} {ε : Letter → ℤˣ} (hb_le : ∀ j : Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j) (i : Letter) :
    relLength (S.constantAt i).range (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η))) ≤
      (a * n i : ℕ) := by
  -- Every constant has a deep point with a pole of order at most `η`. Lower the order stepwise:
  -- the step from `t` to `t + 1` loses at most `a * k.f` times the number of jumps `t`.
  have h_start :
      relLength (S.constantAt i).range (S.deepConstants i (-η) (raisedOrdersAtZero (2 * a + η))) =
        0 := by
    rw [relLength_eq_zero]
    rintro _ ⟨d, rfl⟩
    rw [← one_smul ℕ (S.constantAt i d), ← pow_zero p]
    refine pow_smul_constantAt_mem_deepConstants hk hp hb_le hb_gt hb_gap h_window 0 d
      fun l u hu ↦ ?_
    -- No jump lies in `[-a, -η)`.
    have h_far : 6 * (a + η + W) < b (i.stepBack l) := hb_gt _
    simp only [raisedOrdersAtZero, improvedOrders]
    obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows (h_window _) hu <;> omega
  have h_kill (t : ℤ) (ht : t ≤ 0) (d : S.paramLattice) :
      p ^ a • S.constantAt i d ∈ S.deepConstants i t (raisedOrdersAtZero (2 * a + η)) :=
    pow_smul_constantAt_mem_deepConstants hk hp hb_le hb_gt hb_gap h_window a d fun l u _ ↦ by
      simp only [raisedOrdersAtZero, improvedOrders]
      omega
  have h_pole : ∀ t : ℤ, -η ≤ t → t ≤ 0 →
      relLength (S.constantAt i).range (S.deepConstants i t (raisedOrdersAtZero (2 * a + η))) ≤
        (a * ∑ u ∈ Ico (-η : ℤ) t, k.f * S.jumpMultiplicity i u : ℕ) := by
    refine Int.leInduction (fun _ ↦ h_start.trans_le bot_le) fun t ht ih ht_le ↦ ?_
    rw [← sum_Ico_add_eq_sum_Ico_add_one ht, mul_add]
    exact relLength_trans (ih (by lia))
      (relLength_deepConstants_add_one_le hk (by lia) (by lia) (h_kill (t + 1) ht_le))
  grw [h_pole 0 (by lia) le_rfl, Ico_subset_Icc_self, η.cast_nonneg, hn]

/-- In the unramified chart the steps `0, …, N` at the level `0` together cost `v_p(N!)`. Here the
cost of a step `n` at the level `0` is `v_p(n) + k.differentBound`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.sum_cost_zero_eq_padicValNat_factorial {k : KummerChart Γ} (hk : k.IsUnramified) (N : ℕ) :
    ∑ m ∈ Ico (0 : ℤ) (N + 1), k.cost 0 m = padicValNat p N.factorial := by
  have h_cost (m : ℤ) : k.cost 0 m = padicValInt p m := by simp [cost, hk.2]
  simp only [h_cost]
  induction N with
  | zero => simp [show Ico (0 : ℤ) 1 = {0} from rfl]
  | succ N ih =>
    rw [Nat.cast_succ, ← insert_Ico_right_eq_Ico_add_one (by positivity), sum_insert (by simp), ih,
      ← Nat.cast_succ, padicValInt.of_nat, Nat.factorial_succ,
      padicValNat.mul N.succ_ne_zero N.factorial_ne_zero]

/-- In the unramified chart the steps `0, …, N` at the level `0` together cost at most `m` if
`N ≤ (p - 1) m`, by Legendre's formula. -/
lemma _root_.New.Lift.KummerChart.PairingSide.sum_cost_zero_le {k : KummerChart Γ} (hk : k.IsUnramified) {N m : ℕ} (hN : N ≤ (p - 1) * m) :
    ∑ y ∈ Ico (0 : ℤ) (N + 1), k.cost 0 y ≤ m := by
  rw [sum_cost_zero_eq_padicValNat_factorial hk]
  refine le_of_mul_le_mul_left ?_ (tsub_pos_of_lt (Fact.out : p.Prime).one_lt)
  grw [sub_one_mul_padicValNat_factorial, Nat.sub_le, hN]

/-- Let the Kummer chart `k` of the prime `p ≥ 5` be unramified, so that the cost `k.cost 0 y` of
the step `y` at the level `0` is `v_p(y)`, with `v_p(0) = 0`. Let `β + W + η ≤ (p - 3) a`, let `p`
divide no nonzero integer within `6 (a + η + W)` of `0` or `± β`, and let `t` be the least multiple
of `p` that is at least `β + W + a + η`. For `u` in `[-η, η]` or in `-[β, β + W]`, the steps `y`
with `2a + η - u ≤ y < t` cost at most `a + 1` together, and nothing if `u` is not in
`[-η, η]`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.sum_cost_zero_Ico_multiple_le {k : KummerChart Γ} (hk : k.IsUnramified) (hp : 5 ≤ p)
    {a η W β : ℕ} {u t : ℤ}
    (h_top : β + W + η ≤ (p - 3) * a) (h_gap : NoMultipleNear p (6 * (a + η + W)) (β : ℤ))
    (hu : (-η ≤ u ∧ u ≤ η) ∨ (β ≤ -u ∧ -u ≤ β + W)) (ht_dvd : (p : ℤ) ∣ t)
    (_ht_ge : β + W + a + η ≤ t) (ht_lt : t < β + W + a + η + p) :
    ∑ y ∈ Ico (2 * a + η - u) t, k.cost 0 y ≤ if u ∈ Icc (-η : ℤ) η then a + 1 else 0 := by
  split_ifs with h_low
  · -- the steps lie in `[0, t]`, and `t ≤ (p - 1) (a + 1)`
    have h_split : (p - 1) * (a + 1) = (p - 3) * a + 2 * a + (p - 1) := by
      rw [show p - 1 = p - 3 + 2 by omega]
      ring
    have h_bound : t.toNat ≤ (p - 1) * (a + 1) := by omega
    have h_sub : Ico (2 * a + η - u) t ⊆ Ico (0 : ℤ) (t.toNat + 1) :=
      Ico_subset_Ico (by grind) (by omega)
    exact (sum_le_sum_of_subset h_sub).trans (sum_cost_zero_le hk h_bound)
  · -- a step `y < t` divisible by `p` has `y ≤ t - p`, so it is near `β` and hence is `0`
    refine sum_nonpos fun y hy ↦ cost_le_of_isUnramified hk fun h_dvd ↦
      h_gap.eq_zero_of_dvd ?_ h_dvd
    have h_dist : (p : ℤ) ≤ t - y := le_of_dvd (sub_pos.2 (mem_Ico.1 hy).2) (ht_dvd.sub h_dvd)
    grind [mem_twoWindows_union_iff]

/-- Let the Kummer chart `k` be unramified, so that the cost `k.cost 1 y` of the step `y` at the
level `1` is `v_p(y) + 3`. Let `6 (a + η + W) < β`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± β`, and let `u` lie in `[-η, η]` or in `σ • [β, β + W]`. The depth
`negativeWindowDepth a η W β' 1 u` is `W + 1 - u`, plus `2a` if `|u| ≤ η`; the window start `β'`
enters this function only at the level `0`, so it is arbitrary here. The steps `y ≥ -u` below this
depth cost at most `3 (W + 1)`, plus `6a` if `|u| ≤ η`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.sum_cost_one_Ico_negativeWindowDepth_le {k : KummerChart Γ} (hk : k.IsUnramified)
    {a η W β : ℕ} (β' : ℕ) {σ : ℤˣ} {U : Finset ℤ} {u : ℤ} (h_far : 6 * (a + η + W) < β)
    (h_gap : NoMultipleNear p (6 * (a + η + W)) (β : ℤ)) (h_window : FitsWindows η σ β W U)
    (hu : u ∈ U) :
    ∑ y ∈ Ico (-u) (negativeWindowDepth a η W β' 1 u), k.cost 1 y ≤
      3 * (W + 1) + if u ∈ Icc (-η : ℤ) η then 6 * a else 0 := by
  have h_depth :
      negativeWindowDepth a η W β' 1 u = W + 1 - u + if -η ≤ u ∧ u ≤ η then 2 * a else 0 := by
    simp [negativeWindowDepth, abs_le]
  -- there are at most `W + 1 + 2 a` steps, each prime to `p` or `0`, hence of cost at most `3`
  have h_step : ∀ y ∈ Ico (-u) (negativeWindowDepth a η W β' 1 u), k.cost 1 y ≤ 3 * 1 := fun y hy ↦
    cost_le_of_isUnramified hk
      (h_gap.eq_zero_of_dvd (by grind [low_or_far_of_fitsWindows h_window hu]))
  grw [sum_le_card_nsmul _ _ _ h_step, h_depth, Int.card_Ico, smul_eq_mul]
  grind

/-- Let `S` be a side on an unramified Kummer chart `k` and `p ≥ 5`. At every letter `j` let
`b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, let the jumps of `S` lie in `[-η, η]` or in
`ε j • [b j, b j + W]`, and let `n j` and `r j` bound the residue degree `k.f` times the numbers of
low jumps and of all jumps, counted with multiplicity. Let `ε i = -1` and let `m = i.stepBack 1` be
the previous letter. `S.deepConstants i 0 o` consists of the constants at `i` below elements of the
extension without pole (orders `-u` on the line of each jump `u`) and of depth `o`. The depth
`raisedOrdersAtZero (2a + η)` is `2a + η - u` at the level `0` and `-u` above; the depth
`negativeWindowDepth a η W (b i)` is `b i + W + a + η` at the level `0`, `W + 1 - u` (plus `2a` if
`|u| ≤ η`) at the level `1`, and `-u` above. The quotient of the constants for the first depth by
those for the second has length at most `(a + 1) n i + 3 (W + 1) r m + 6a n m`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_deepConstants_negativeWindowDepth_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : k.Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
    (i : k.Letter) (hε : ε i = -1) :
    relLength (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η)))
        (S.deepConstants i 0 (negativeWindowDepth a η W (b i))) ≤
      ↑((a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  -- Use `relLength_deepConstants_le` twice: change the depth at the level `0` to a constant
  -- multiple of `p` (where it falls, nothing is paid), then raise the depth at the level `1`.
  have hp_pos : (0 : ℤ) < p := natCast_pos.2 p.pos_of_neZero
  have h_win : ∀ u ∈ S.jumpSet i, (-η ≤ u ∧ u ≤ η) ∨ (b i ≤ -u ∧ -u ≤ b i + W) := by
    simpa [FitsWindows, hε] using h_window i
  -- The ceiling quotient gives the least multiple of `p` at or above the required depth.
  let bound : ℤ := b i + W + a + η
  let q : ℤ := (bound + p - 1) / p
  have h_division : (bound + p - 1) % p + q * p = bound + p - 1 :=
    Int.emod_add_ediv_mul _ _
  have h_rem_ge := Int.emod_nonneg (bound + p - 1) hp_pos.ne'
  have h_rem_lt := Int.emod_lt_of_pos (bound + p - 1) hp_pos
  have ⟨hq_ge, hq_lt⟩ :
      b i + W + a + η ≤ q * p ∧ q * p < b i + W + a + η + p := by
    change bound ≤ q * p ∧ q * p < bound + p
    omega
  let d (l : ℕ) (u : ℤ) : ℤ := if l = 0 then q * p else -u
  -- Level `0`: far lines are free, and a low line costs at most `a + 1`.
  have h_cost_zero : ∀ u ∈ S.jumpSet i, ∑ y ∈ Ico (raisedOrdersAtZero (2 * a + η) 0 u) (d 0 u),
    k.cost 0 y ≤
      0 + if u ∈ Icc (-η : ℤ) η then a + 1 else 0 := fun u hu ↦ by
    simpa [d, raisedOrdersAtZero] using sum_cost_zero_Ico_multiple_le hk hp (hb_le i) (hb_gap i)
      (h_win u hu)
      (dvd_mul_left _ q) hq_ge hq_lt
  have h_level_zero : relLength (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η)))
      (S.deepConstants i 0 d) ≤ ↑(0 * r i + (a + 1) * n i) := by
    refine relLength_deepConstants_le d hk hn hr 0 0 (a + 1) (fun v y hy ↦ ?_)
      (fun l u _ ↦ ?_) (fun l hl u _ ↦ ?_) antitoneOn_const h_cost_zero
    · rw [mem_Ioo, pow_zero] at hy
      omega
    · simp only [raisedOrdersAtZero]
      omega
    · simp only [d, raisedOrdersAtZero]
      omega
  -- Level `1`: a line has `W + 1` steps, `2 * a` more if it is low; each costs at most `3`.
  set m : Letter := i.stepBack 1
  have hm_far : 6 * (a + η + W) < b m := hb_gt m
  have h_cost_one : ∀ u ∈ S.jumpSet m, ∑ y ∈ Ico (d 1 u) (negativeWindowDepth a η W (b i) 1 u),
    k.cost 1 y ≤
      3 * (W + 1) + if u ∈ Icc (-η : ℤ) η then 6 * a else 0 := fun u hu ↦ by
    simpa [d] using
      sum_cost_one_Ico_negativeWindowDepth_le hk (b i) hm_far (hb_gap m) (h_window m) hu
  have h_anti : AntitoneOn (negativeWindowDepth a η W (b i) 1) (S.jumpSet m) := fun u hu v hv h_le ↦
    by
    have hu_win := low_or_far_of_fitsWindows (h_window m) hu
    have hv_win := low_or_far_of_fitsWindows (h_window m) hv
    simp only [negativeWindowDepth, one_ne_zero, ite_false, ite_true, abs_le]
    lia
  have h_level_one : relLength (S.deepConstants i 0 d)
      (S.deepConstants i 0 (negativeWindowDepth a η W (b i))) ≤
        ↑(3 * (W + 1) * r m + 6 * a * n m) := by
    refine relLength_deepConstants_le _ hk hn hr 1 _ _ (fun _ y hy ↦ ?_) ?_ ?_ h_anti h_cost_one
    · -- no multiple of `p` lies strictly between `q * p` and `q * p + p`
      exact (not_dvd_iff_lt_mul_succ y hp_pos).2 ⟨q, by simpa [d, mul_comm, mul_add] using hy⟩
    · -- the jumps `u` at `i` have `-u ≤ b i + W + η ≤ q * p`
      rintro (_ | l) u hu
      · have hu_win : (-η ≤ u ∧ u ≤ η) ∨ (b i ≤ -u ∧ -u ≤ b i + W) := h_win u hu
        simp only [d, ite_true]
        omega
      · simp [d]
    · -- at the level `0` the depth only falls, from `q * p` to `b i + W + a + η`
      rintro (_ | _ | l) hl u -
      · simpa only [d, negativeWindowDepth, ite_true] using hq_ge
      · exact absurd rfl hl
      · simp [d, negativeWindowDepth]
  simpa using relLength_trans h_level_zero h_level_one

/-- Let `S` be a side on an unramified Kummer chart `k` and `p ≥ 5`. At every letter `j` let
`b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, let the jumps of `S` lie in `[-η, η]` or in
`ε j • [b j, b j + W]`, and let `n j` and `r j` bound the residue degree `k.f` times the numbers of
low jumps and of all jumps, counted with multiplicity. The constants at the letter `i` are the
letter-`i` parts `S.constantAt i d` of `1 ⊗ d` for `d` in `S.paramLattice`. Their quotient by those
that lie below an element of the extension without pole whose differences with its translates by the
group of the chart have orders `fewLowJumpsDepth a η W (b i) (ε i)` has length at most
`(2a + 1) n i + 3 (W + 1) r m + 6a n m`, where `m = i.stepBack 1` is the previous letter. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_constantAt_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : k.Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j) (i : k.Letter) :
    relLength (S.constantAt i).range (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))) ≤
      ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  have h_pole : relLength (S.constantAt i).range
    (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η))) ≤
      ↑(a * n i) :=
    relLength_constantAt_range_deepConstants_le hk hp hb_le hb_gt hb_gap h_window hn i
  rw [fewLowJumpsDepth]
  split_ifs with hε
  · exact h_pole.trans (mod_cast by lia)
  · exact (relLength_trans h_pole (relLength_deepConstants_negativeWindowDepth_le hk hp hb_le hb_gt
    hb_gap
      h_window hn hr i ((units_eq_one_or _).resolve_left hε))).trans (mod_cast by lia)

/-- Let the jumps of `T` and `S` at a letter `i` lie in `[-η, η]` or in far windows `∓σ [β, β + W]`
of opposite signs. Then each jump `u` of the Tate dual side of a pairing of `T` and `S` lies near
`0`, `β` or `-β`: such a jump is `0` or `-(v + w) - 1` for jumps `v` of `T` and `w` of `S`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.tateDualSide_jump_near {k : KummerChart Γ} {O : k.Coeffs} {S : k.PairingSide O} {i : Letter}
    {η W : ℕ} {T : PairingSide O} (P : SidePairing T S) {σ : ℤˣ} {β : ℕ}
    (hT_window : FitsWindows η (-σ) β W (T.jumpSet i))
    (hS_window : FitsWindows η σ β W (S.jumpSet i)) {u : ℤ}
    (hu : u ∈ P.tateDualSide.jumpSet i) :
    (-(2 * η + W + 1) ≤ u ∧ u ≤ 2 * η + W) ∨
      (β ≤ u + η + 1 ∧ u + 1 ≤ β + W + η) ∨
      (β ≤ -u + η ∧ -u ≤ β + W + η + 1) := by
  obtain rfl | ⟨v, hv, w, hw, rfl⟩ := P.mem_tateDualSide_jumpSet_iff.1 hu
  · omega
  · grind [hT_window v hv, hS_window w hw, Units.val_neg]

/-- Let `b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j` at every letter `j`. If the jumps of the
paired sides `T` and `S` lie in `[-η, η]` or in far windows `∓ε j [b j, b j + W]` of opposite signs,
then the jumps of the Tate dual side are at most `(p - 3) a`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.tateDualSide_jump_le {k : KummerChart Γ} {O : k.Coeffs} {S : k.PairingSide O} {a η W : ℕ}
    {b : Letter → ℕ} {ε : Letter → ℤˣ}
    (hb_le : ∀ i : Letter, b i + W + η ≤ (p - 3) * a) (hb_gt : ∀ i : Letter, 6 * (a + η + W) < b i)
    (hS_window : ∀ i : Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    {T : PairingSide O} (P : SidePairing T S)
    (hT_window : ∀ j : Letter, FitsWindows η (-ε j) (b j) W (T.jumpSet j)) (j : Letter) (u : ℤ)
    (hu : u ∈ P.tateDualSide.jumpSet j) : u ≤ ((p - 3) * a : ℕ) := by
  grind [tateDualSide_jump_near P (hT_window j) (hS_window j) hu, hb_le j, hb_gt j]

/-- The inequality for a safe move at the level `1`. Let `6 (a + η + W) < β`, let the jump `u` of
the moving side lie in `[-η, η]` or in `-σ • [β, β + W]`, and the jump `v` of the resting side in
`[-η, η]` or in `σ • [β, β + W]`; then `-u - v - 1` is the jump of the Tate dual side that pairs
with them. Write `e t w` for `improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero t) 0 w`,
which is `t - w` if `w < -a` and `min (t - w) 0` otherwise. The sum of the orders `e a (-u - v - 1)`
of the dual point and `min (-u) (e (2a + η) u)` of the move and of the depth
`negativeWindowDepth a η W β' 1 v` of the resting point is positive. -/
lemma _root_.New.Lift.KummerChart.PairingSide.improvedOrders_add_negativeWindowDepth_one_pos {a η W : ℕ} {σ : ℤˣ} {β β' : ℕ}
    {U V : Finset ℤ}
    {u v : ℤ} (h_far : 6 * (a + η + W) < β) (hU_window : FitsWindows η (-σ) β W U) (hu : u ∈ U)
    (hV_window : FitsWindows η σ β W V) (hv : v ∈ V) :
    0 < improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero a) 0 (-u - v - 1) +
      min (-u) (improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η)) 0 u) +
      negativeWindowDepth a η W β' 1 v := by
  set dualExp : ℤ := improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero a) 0
    (-u - v - 1) with h_dual
  set movedExp : ℤ := min (-u) (improvedOrders (raisedOrdersAtZero (-a))
    (raisedOrdersAtZero (2 * a + η)) 0 u)
    with h_moved
  simp only [improvedOrders, raisedOrdersAtZero, ite_true, min_def] at h_dual h_moved
  have h_moved_any : -a - u ≤ movedExp := by omega
  have h_depth_ge : W + 1 - v ≤ negativeWindowDepth a η W β' 1 v := by grind [negativeWindowDepth]
  obtain hv_low | ⟨hv_far, hu_low⟩ | ⟨hv_far, hu_far, h_close⟩ :
      (-η ≤ v ∧ v ≤ η) ∨ ((β ≤ v ∨ β ≤ -v) ∧ -η ≤ u ∧ u ≤ η) ∨
        (β ≤ v ∨ β ≤ -v) ∧ (β ≤ u ∨ β ≤ -u) ∧ -W ≤ u + v ∧ u + v ≤ W := by
    grind [hU_window u hu, hV_window v hv, Units.val_neg]
  · have h_depth : negativeWindowDepth a η W β' 1 v = W + 1 - v + 2 * a := by
      simp [negativeWindowDepth, abs_le, hv_low]
    have h_dual_ge : -a - (-u - v - 1) ≤ dualExp := by omega
    omega
  · have h_dual_ge : a - (-u - v - 1) ≤ dualExp := by omega
    omega
  · have h_dual_ge : -(W + 1) - (-u - v - 1) ≤ dualExp := by omega
    have h_moved_far : -u ≤ movedExp := by omega
    omega

/-- Let the chart `k` be unramified, `p ≥ 5` and `η ≥ 1`; at every letter `j` let
`b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, and let the jumps of the paired sides `S` and `T` lie in
`[-η, η]` or in the opposite far windows `± ε j • [b j, b j + W]`. Let `x₀` and `x` be points of `T`
over `c` at the letter before `i` and at `i`, of depth `raisedOrdersAtZero (2a + η)`. At the level
`0` their own orders are `2a + η - u` if `u < -a`, else `min (2a + η - u) 0`, and `-u` above. Let
`x'` be a point of `S` over `d` at `i` with any orders `o'` and depth
`negativeWindowDepth a η W (b i)`: `b i + W + a + η` at the level `0`, `W + 1 - u` (plus `2a` if
`|u| ≤ η`) at the level `1`, and `-u` above. Then the move by `φ x₀ - x`, with `φ` the Frobenius, is
safe with `x'` at rest: for every `g` in the group `k.galMonoid` of the chart, `P` pairs the
components in the lattices of `T` and `S` of `φ x₀ - x` and `g • x' - x'` into the image of
`W(𝔪^♭)`, the Witt vectors of the maximal ideal of the tilt. -/
lemma _root_.New.Lift.KummerChart.PairingSide.isSafeMoveFst_of_negativeWindowDepth {k : KummerChart Γ} {O : k.Coeffs} {S : k.PairingSide O}
    (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ} {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (hS_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hη : 1 ≤ η) {T : k.PairingSide O} (P : T.SidePairing S)
    (hT_window : ∀ j : k.Letter, FitsWindows η (-ε j) (b j) W (T.jumpSet j)) {c : T.paramLattice}
    {d : S.paramLattice} {i : k.Letter} {o' : ℕ → ℤ → ℤ} {x₀ x : T.extensionLattice.Ambient}
    {x' : S.extensionLattice.Ambient}
    (hx : x ∈ T.pointsOver c i 0
      (improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η)))
    (hx₀ : x₀ ∈ T.pointsOver c (i.stepBack 1) 0
      (improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η)))
      (raisedOrdersAtZero (2 * a + η)))
    (hx' : x' ∈ S.pointsOver d i 0 o' (negativeWindowDepth a η W (b i))) :
    P.IsSafeMoveFst 0 (FrobGroup.φ ^ 1 • x₀ - x) x' := by
  -- Apply the rule, weight by weight, with `φ` of a point of the Tate dual side at the letter
  -- before `i` that has been deepened to `raisedOrdersAtZero a` by near steps.
  let z : ℕ → ℤ → ℤ := improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero a)
  let o : ℕ → ℤ → ℤ := improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η))
  obtain ⟨x'', hx''⟩ : (P.tateDualSide.pointsOver 1 (i.stepBack 1) 0 z
    (raisedOrdersAtZero a)).Nonempty := by
    refine pointsOver_raisedOrdersAtZero_nonempty hk hp hb_gap 1 (i.stepBack 1) 0 a a
      (by simpa only [zero_add] using tateDualSide_jump_le hb_le hb_gt hS_window P hT_window)
      fun u hu y hy_ge hy_lt ↦ ?_
    rw [mem_twoWindows_union_iff]
    obtain h_low | h_pos | h_neg :=
      tateDualSide_jump_near P (hT_window _) (hS_window _) hu <;> omega
  have h_anti (l : ℕ) : Antitone (z l) := fun u v h_le ↦ by
    simp only [z, improvedOrders, raisedOrdersAtZero]
    omega
  have h_standard (s t : ℤ) (l : ℕ) (w : ℤ) :
      improvedOrders (raisedOrdersAtZero s) (raisedOrdersAtZero t) (l + 1) w = -w := by
    simp only [improvedOrders, raisedOrdersAtZero]
    omega
  refine P.isSafeMoveFst_of_orders hx'' h_anti
    (sub_mem_kerWithOrders_of_pointsOver hx (phi_pow_smul_mem_pointsOver hx₀)) hx'
    fun l u hu v hv ↦ ?_
  rcases l with _ | _ | m
  · -- At the level `0` the depth `b i + W + a + η` exceeds the pole of `x`.
    change 0 < 0 + min (o 0 u) 0 + (b i + W + a + η)
    have h_far : 6 * (a + η + W) < b i := hb_gt i
    simp only [o, improvedOrders, raisedOrdersAtZero, ite_true]
    obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows (hT_window i) hu <;> omega
  · change 0 < z 0 (-u - v - 1) + min (o (0 + 1) u) (o 0 u) + negativeWindowDepth a η W (b i) 1 v
    rw [show o (0 + 1) u = -u from h_standard _ _ 0 u]
    exact improvedOrders_add_negativeWindowDepth_one_pos (hb_gt _) (hT_window _) hu (hS_window _) hv
  · -- At the higher levels the three orders are the standard ones.
    change 0 < z (m + 1) (-u - v - 1) + min (o (m + 2) u) (o (m + 1) u) + -v
    simp only [z, o, h_standard]
    omega

/-- Let `S` be a side on an unramified chart `k` and `p ≥ 5`. At every letter `i` let
`b i + W + η ≤ (p - 3) a` and `6 (a + η + W) < b i`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b i`, let the jumps lie in `[-η, η]` or in `ε i • [b i, b i + W]`, and
let `n i` and `r i` bound the residue degree `k.f` times the numbers of low jumps and of all jumps,
counted with multiplicity. Take the `d` in `S.paramLattice` such that at every letter `i` the
letter-`i` part `S.constantAt i d` of `1 ⊗ d` lies below an element of the extension without pole
whose differences with its translates by the group of the chart have the orders
`fewLowJumpsDepth a η W (b i) (ε i)`. They form a `ℤ_[p]`-submodule of `S.paramLattice` with
quotient of length at most `11 ∑ i, (n i (a + 1) + r i (W + 1))`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    (hn : ∀ i : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i u ≤ n i)
    (hr : ∀ i : k.Letter, ∑ u ∈ S.jumpSet i, k.f * S.jumpMultiplicity i u ≤ r i) :
    relLength (⊤ : Submodule ℤ_[p] S.paramLattice)
        (⨅ i : k.Letter, (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap
          (S.constantAt i)) ≤
      (11 * ∑ i : k.Letter, (n i * (a + 1) + r i * (W + 1)) : ℕ) := by
  have h_len (i : Letter) :
      relLength ⊤ ((S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap
          (S.constantAt i)) ≤
        ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
    rw [relLength_comap, Submodule.map_top]
    exact relLength_constantAt_deepConstants_le hk hp hb_le hb_gt hb_gap h_window hn hr i
  -- `i ↦ i.stepBack 1` permutes the letters
  have h_perm (f : Letter → ℕ) : ∑ i : Letter, f (i.stepBack 1) = ∑ i : Letter, f i := by
    simp [Equiv.sum_comp]
  grw [relLength_iInf_le, sum_le_sum fun i _ ↦ h_len i]
  norm_cast
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, h_perm]
  lia

/-- The lattice of constants with deep lifts at every letter is
`⨅ i, (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap (S.constantAt i)`. -/
noncomputable def _root_.New.Lift.KummerChart.PairingSide.scaledCupLattice {k : KummerChart Γ} {O : k.Coeffs} (S : k.PairingSide O)
    (a η W : ℕ) (b : k.Letter → ℕ) (ε : k.Letter → ℤˣ) : Submodule ℤ_[p] S.paramLattice :=
  ⨅ i : k.Letter, (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap (S.constantAt i)

/-- The lattice `V = S.scaledCupLattice a η W b ε` satisfies
`relLength ⊤ V ≤ 11 * ∑ i, (n i * (a + 1) + r i * (W + 1))`.
For the opposite windows and every `d ∈ V`, the cup condition is
`P.IsScaledCupCoboundary 0 c d`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.scaledCupLattice_spec {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (hb_le : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    (hn_low : ∀ i : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i u ≤ n i)
    (hr_all : ∀ i : k.Letter, ∑ u ∈ S.jumpSet i, k.f * S.jumpMultiplicity i u ≤ r i) (hη : 1 ≤ η) :
    let V := S.scaledCupLattice a η W b ε
    relLength (⊤ : Submodule ℤ_[p] S.paramLattice) V ≤
        (11 * ∑ i : k.Letter, (n i * (a + 1) + r i * (W + 1)) : ℕ) ∧
      ∀ (T : k.PairingSide O) (P : T.SidePairing S) (c : T.paramLattice),
        (∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (T.jumpSet i)) →
        ∀ d ∈ V, P.IsScaledCupCoboundary 0 c d := by
  -- `V` is the set of `d` whose part at each letter `i` lies in the module of
  -- `relLength_constantAt_deepConstants_le`. For `d ∈ V` both sides have standard points at every
  -- letter, and the walk applies: the stop is the point of `T` where `ε i = 1`, else that of `S`.
  let δ (i : Letter) : ℕ → ℤ → ℤ := fewLowJumpsDepth a η W (b i) (ε i)
  refine ⟨relLength_iInf_comap_deepConstants_le hk hp hb_le hb_gt hb_gap h_window hn_low hr_all,
    fun T P c hT_window d hd ↦ ?_⟩
  let o : ℕ → ℤ → ℤ := improvedOrders (raisedOrdersAtZero (-a)) (raisedOrdersAtZero (2 * a + η))
  have h_right (i : Letter) :
      ∃ x' : S.extensionLattice.Ambient, x' ∈ S.pointsOver d i 0 (raisedOrdersAtZero 0) (δ i) := by
    obtain ⟨x, ⟨hx_exp, -, hx_deep⟩, hx_const⟩ : S.constantAt i d ∈ S.deepConstants i 0 (δ i) :=
      (mem_iInf _).1 hd i
    exact ⟨x, x.prop, by simpa using hx_const, hx_exp, hx_deep⟩
  -- `T` has deep points at every letter, and `E ^ a` kills the cokernels of the Tate dual side.
  have h_left (i : Letter) :
      ∃ x : T.extensionLattice.Ambient, x ∈ T.pointsOver c i 0 o
        (raisedOrdersAtZero (2 * a + η)) := by
    simpa only [Set.Nonempty, Nat.sub_zero] using
      pointsOver_raisedOrdersAtZero_nonempty_of_fitsWindows hk hp hb_le hb_gap hT_window 0 c
  have h_kill (i : Letter) : P.tateDualSide.KillsCokernel i 0 a :=
    killsCokernel_of_isUnramified 0 a
      (by simpa only [zero_add] using tateDualSide_jump_le hb_le hb_gt h_window P hT_window) hk hp
  choose x hx using h_left
  choose x' hx' using h_right
  -- No jump of `T` lies in `[-a, -η)`, so its points have a pole of order at most `η`.
  have hx_plain (i : Letter) : x i ∈ T.pointsOver c i 0 (raisedOrdersAtZero (-η))
    (plainDepth a η 1 0) := by
    have h_gap : ∀ u ∈ T.jumpSet i, -(a : ℤ) ≤ u → -(η : ℤ) ≤ u := by
      intro u hu hu_ge
      have h_far : 6 * (a + η + W) < b i := hb_gt i
      obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows (hT_window i) hu <;> omega
    have h_pole : x i ∈ T.pointsOver c i 0 (raisedOrdersAtZero (-η))
      (raisedOrdersAtZero (2 * a + η)) :=
      mem_pointsOver_raisedOrdersAtZero_of_gap (hx i) (natCast_nonneg η) h_gap
        (fun l u _ ↦ by grind [raisedOrdersAtZero]) fun l u _ ↦
          raisedOrdersAtZero_mono (by omega) l u
    refine mem_pointsOver_of_le h_pole (fun l u _ ↦ le_rfl) fun l u _ ↦ ?_
    simp only [plainDepth, standardDepth, raisedOrdersAtZero]
    omega
  have hx'_standard (i : Letter) : x' i ∈ S.standardPoints d i 0 a η 1 := by
    refine mem_pointsOver_of_le (hx' i) (fun l u _ ↦ raisedOrdersAtZero_mono (by omega) l u)
      fun l u hu ↦ ?_
    have hu_ge : l = 0 → -u ≤ b i + W := by
      rintro rfl
      have h_far : 6 * (a + η + W) < b i := hb_gt i
      obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows (h_window i) hu <;> omega
    simp only [δ, fewLowJumpsDepth, ite_apply, standardDepth, raisedOrdersAtZero,
      negativeWindowDepth]
    lia
  refine P.isScaledCupCoboundary_of_stops_at_all_letters x x' h_kill
    (fun i ↦ mem_standardPoints_of_plainDepth (hx_plain i)) hx'_standard (fun i ↦ ?_) le_rfl
  obtain hε | hε := units_eq_one_or (ε i)
  · have h_down : ∀ u ∈ T.jumpSet i, u ≤ η :=
      jump_le_of_fitsWindows (hT_window i) (.inl (neg_inj.2 hε))
    have h_up : ∀ u ∈ S.jumpSet i, -η ≤ u := neg_le_jump_of_fitsWindows (h_window i) (.inl hε)
    exact .inl ⟨_, P.mem_stopPoints_and_isSafeMoveSnd one_pos (h_kill i)
      (forall_mem_U_stepBack_of_lt_one h_down)
      (forall_mem_U_stepBack_of_lt_one h_up) (hx_plain i) (hx'_standard i) (hx' (i.stepBack 1))⟩
  · have h_down : ∀ u ∈ S.jumpSet i, u ≤ η := jump_le_of_fitsWindows (h_window i) (.inl hε)
    have hx'_deep : x' i ∈ S.pointsOver d i 0 (raisedOrdersAtZero 0)
      (negativeWindowDepth a η W (b i)) := by
      simpa [δ, fewLowJumpsDepth, hε] using hx' i
    have h_safe : P.IsSafeMoveFst 0 (FrobGroup.φ ^ 1 • x (i.stepBack 1) - x i) (x' i) :=
      isSafeMoveFst_of_negativeWindowDepth hk hp hb_le hb_gt hb_gap h_window hη P hT_window (hx i)
        (hx (i.stepBack 1)) hx'_deep
    exact .inr ⟨x' i, mem_stopPoints_of_down one_pos (forall_mem_U_stepBack_of_lt_one h_down)
      (hx'_standard i), h_safe⟩

end
end
end Lift
end GoodTwists

end FewLowJumps
