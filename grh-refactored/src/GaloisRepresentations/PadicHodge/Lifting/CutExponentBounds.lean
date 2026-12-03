module

public import GaloisRepresentations.PadicHodge.Lifting.CutLatticeBounds

/-!
# Exponent bounds by cuts for paired sides of a Kummer chart: sparse thick letters, two sizes

This file concerns two paired sides `S`, `S'` over a Kummer chart, whose distinguished element is
written `E`. Letters `i : k.Letter` are permuted by Frobenius `k.letterFrob`. The jumps
`S.jumpSet i`, `S'.jumpSet i` lie in `[-η, η] ∪ ∓ε i • [β i, β i + V]` (`PadicHodge.Lift.FitsWindows`),
with opposite far windows, and `V + 4η ≤ W`. A cut a bounded number of letters back from each
letter then gives the bound for the exponent in `PadicHodge.Lift.Pairing.IsScaledCupCoboundary`; two
choices of cuts treat the cases of two sizes of far windows: one where the thick letters, those
with the larger size, are sparse, and one where they form any pattern.

## Main definitions and results

* `PadicHodge.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut`: at a cut `i`, `p ^ κ * E ^ s i`
  kills the cokernel.
* `PadicHodge.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_hasSignBefore`,
  `PadicHodge.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap`: the stop of the walk at a
  plain cut and at a cut with a long gap.
* `PadicHodge.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows`: the scheme.
  It derives the bound from a cut 1 to `2J + 1` letters back from each letter.
* `PadicHodge.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick`,
  `PadicHodge.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern`: two choices of
  cuts and constants.

Notions from other files:
* `PadicHodge.Lift.KummerChart`: a ring `k.S` = Λ⟦z⟧ in A_inf, where Λ = `WittFq k.f` = W(𝔽_{p^f}), and a
  subgroup Γ' of Γ of index prime to p that fixes Λ. It is unramified (`IsUnramified`) if E = z + p
  and the ramification index `k.e` is 1. The number `k.differentBound` is 0 if `k.e = 1` and
  v_p(e) + 1 otherwise.
* `PadicHodge.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `PadicHodge.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in the tilt of the ring of integers of C_p; `i.stepBack a` is the
  letter `a` Frobenius steps back.
* `PadicHodge.Lift.KummerChart.PairingSide`, `PadicHodge.Lift.KummerChart.PairingSide.KillsCokernel`: one side
  of a pairing: lattices Y and C (`paramLattice`), an O-linear map `cocycleMap` from C to the
  crystalline cocycles Z_f(Y), and for each letter a finite set of integers that contains 0, the
  jumps. The extension `extensionLattice` of C by Y maps by `projTrivial` to `trivialLattice`, the
  lattice C with trivial action. `KillsCokernel`: `p ^ κ * E ^ s` multiplies the part of A_inf ⊗ C
  at a letter into the image of the standard module of level 0 of the extension.
* `PadicHodge.Lift.KummerChart.PairingSide.pointsOver`: `S.pointsOver c i e o d` is the set of the vectors
  `x` of the Kisin module of the extension, with all φ^a E inverted, that lie over `p ^ e c` at `i`,
  have the orders `o` and have the depth `d`: every `g • x - x` with `g` in Γ' has exponents `d`.
* `PadicHodge.Lift.raisedOrdersAtZero`: the orders `raisedOrdersAtZero t` are `-u` on the jump `u`, raised
  by `t` at E. The vectors with orders `raisedOrdersAtZero (-s)` have a pole of order at most `s` at
  E.
* `PadicHodge.Lift.Pairing.IsSafeMoveFst`, `PadicHodge.Lift.Pairing.IsSafeMoveSnd`: one side moves by a vector
  while the other rests at a point `x`. The move is safe for `κ` if, for all `g` in Γ', `p ^ κ`
  times the pairing of `g • x - x` with the move (for the second side, with `g` times the move) lies
  in the image of W(𝔪^♭).

## Relation to the literature

Source: new. Rank-free exponent bounds by cuts for paired sides of a Kummer chart, shown for this
proof. The references below concern ingredients.

Take crystalline lattices with weights in short windows near 0 and near large weights, in the cases
of no small negative weight, two sizes, or sparse large weights. For these, an explicit power of p,
independent of the rank, makes crystalline classes cup to zero with those of congruent dual
lattices. This bounds the loss at the places above p in the Selmer bound. The case of small weights
and a rank-free factorial torsion bound by Sen operators are known in the literature. Related work:
Gao–Liu, Integral filtered Sen theory and applications, 2024; Iovita–Marmora, Continuity of the
finite Bloch–Kato cohomology, 2015; Y. Min, Congruences of first syntomic cohomology groups, 2026.
-/

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

namespace PadicHodge.Lift
end PadicHodge.Lift
namespace PadicHodge.Lift.KummerChart
end PadicHodge.Lift.KummerChart
namespace PadicHodge.Lift.KummerChart.IsUnramified
end PadicHodge.Lift.KummerChart.IsUnramified
namespace PadicHodge.Lift.KummerChart.Letter
end PadicHodge.Lift.KummerChart.Letter
namespace PadicHodge.Lift.KummerChart.Letter.IsNearestCut
end PadicHodge.Lift.KummerChart.Letter.IsNearestCut

@[expose] public section

namespace PadicHodge.Lift.KummerChart
open ClassField.Lift NumberFields.Lift

section SparseThickLetters

open Period Finset

variable {p : ℕ} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}

namespace PairingSide

variable {O : k.Coeffs} {S S' : PairingSide O}

open ClassField.Lift NumberFields.Lift in
/-- The size conditions `CutSizes` of the scheme of cuts (letters at which the exponent bound is
anchored) with all shifts `0`, for far windows of the jumps that start at `β i ≤ max b W` at each
letter `i`. They ask that the cost `X` of a level dominate `n`, `log_p (2 b)`, `W` and `G`, that
`κ` exceed `12 ((J + 1) X + δ)`, that `β i + W ≤ 2 b`, and that `G`, `β i + W` and `2 e b` be at
most `(p - 1) n`, `(p - 3) s₀` (if `p ≥ 5`) and `p ^ (J + 1) δ`. Let `8 e ≤ p ^ (J + 1)`,
`2 e (b + W) ≤ p ^ (J + 1) δ` and
`4 (J + 1 + d) W + ⌊log_p (2 (b + W))⌋ ≤ X`, where `e = k.e` is the ramification index and
`d = k.differentBound` is `0` if `e = 1` and `v_p(e) + 1` otherwise. Then the conditions hold with
`κ = 12 ((J + 1) X + δ) + 1`, with `b + W` in place of `b`, with `n = G = 2 W` and with
`s₀ = ⌊(b + 2 W) / (p - 3)⌋ + 1`. -/
lemma _root_.PadicHodge.Lift.KummerChart.cutSizes_zero_shift {β : k.Letter → ℕ} {W X δ b J : ℕ}
    (hβ_le : ∀ i : k.Letter, β i ≤ max b W)
    (h_ram : 8 * k.e ≤ p ^ (J + 1)) (h_depth : k.e * (2 * (b + W)) ≤ p ^ (J + 1) * δ)
    (hX : 4 * (J + 1 + k.differentBound) * W + p.log (2 * (b + W)) ≤ X) :
    k.CutSizes (fun _ : k.Letter ↦ 0) β W X δ (12 * ((J + 1) * X + δ) + 1) (b + W) (2 * W) J
      ((b + 2 * W) / (p - 3) + 1) (2 * W) where
  le_cost := by lia
  cost_lt := Nat.lt_succ_self _
  ramification_mul_le := h_depth
  ramification_le := h_ram
  far_le i :=
    calc β i + 0 + W ≤ max b W + 0 + W := by grw [hβ_le i]
      _ ≤ 2 * (b + W) := by omega
  thin_le := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  far_le_of_five_le hp i :=
    calc β i + W ≤ max b W + W := Nat.add_le_add_right (hβ_le i) W
      _ ≤ b + 2 * W := by omega
      _ ≤ (p - 3) * ((b + 2 * W) / (p - 3) + 1) := (Nat.lt_mul_div_succ _ (by omega)).le

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.IsUnramified in
/-- On an unramified chart the ramification index `k.e` is `1`, so `8 e ≤ p ^ 2` if `p ≥ 3`. -/
lemma _root_.PadicHodge.Lift.KummerChart.IsUnramified.eight_mul_e_le_sq (hk : k.IsUnramified)
    (hp : 3 ≤ p) : 8 * k.e ≤ p ^ 2 := by
  calc 8 * k.e ≤ 3 ^ 2 := by simp [hk.right.1]
    _ ≤ p ^ 2 := pow_le_pow_left' hp 2

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter in
/-- Let the far windows `± [β i, β i + V]` start at `b` at the b-letters, or thick letters (those
with `T`), and at `G` at the others, the thin ones, where `η ≥ 1` and `G + V ≤ η`. Among the letters
`i.stepBack r` with `r < l`, let only those with `r = 0` or `r + (J + 1) = l` be possibly thick. Let
the chart be unramified with `p ≥ 7` and `10 p ^ J η ≤ b`, or let the sign `ε` be constant. Then for
some pivot `i.stepBack t` these `l` letters have the sign of the pivot or a far window that ends at
or below `η` (`HasSignBefore`), or there is a long gap among them: the pivot is `J + 1` steps after
`i.stepBack l`, its window starts beyond `s₀ + ω (1 + ⋯ + p ^ J)` and the others have the opposite
sign or small windows (`IsLongGap` with all shifts `0`, `s₀ = ⌊(b + 10 η) / (p - 3)⌋ + 1` and
`ω = η`). -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.signBefore_zero_or_longGap_sub {T : k.Letter → Prop}
    {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ} {η V b J G : ℕ} {i : k.Letter} {l : ℕ} (hη : 1 ≤ η)
    (hβ_thick : ∀ i : k.Letter, T i → β i = b) (hβ_thin : ∀ i : k.Letter, ¬T i → β i = G)
    (hG : G + V ≤ η)
    (h_unramified_or_constSign :
      k.IsUnramified ∧ 7 ≤ p ∧ 10 * p ^ J * η ≤ b ∨ ∀ i i' : k.Letter, ε i = ε i')
    (h_thick_positions : ∀ r : ℕ, r < l → T (i.stepBack r) → r = 0 ∨ r + (J + 1) = l) :
    i.HasSignBefore ε β η V l (ε (i.stepBack 0)) ∨
      i.IsLongGap ε (fun _ : k.Letter ↦ 0) β η V J ((b + 10 * η) / (p - 3) + 1) η l
        (l - (J + 1)) := by
  by_cases h_sign : i.HasSignBefore ε β η V l (ε (i.stepBack 0))
  · exact .inl h_sign
  -- The pivot `i.stepBack t` is a b-letter and its sign is not that of `i`; so `t + (J + 1) = l`.
  obtain ⟨t, ht_lt, ht_sign, ht_far⟩ :
      ∃ t < l, ε (i.stepBack t) ≠ ε (i.stepBack 0) ∧ η < β (i.stepBack t) + V := by
    simpa only [Letter.HasSignBefore, not_forall, not_or, not_le, exists_prop] using h_sign
  obtain ⟨hk, hp, hb⟩ :=
    h_unramified_or_constSign.resolve_right fun h_const ↦ ht_sign (h_const _ _)
  have ht_thick : T (i.stepBack t) := by grind
  have h_pivot : t + (J + 1) = l :=
    (h_thick_positions t ht_lt ht_thick).resolve_left fun ht_zero ↦ ht_sign (by rw [ht_zero])
  -- The letters other than `i` and the pivot are thin, so their far windows are small.
  have h_small (a : ℕ) (ha : a < l) (ha_ne : a ≠ t) (ha_pos : a ≠ 0) :
      β (i.stepBack a) + V ≤ η := by
    rwa [hβ_thin _ fun h_thick ↦ (h_thick_positions a ha h_thick).elim ha_pos (by omega)]
  -- The geometric sum is at most `2 p ^ J`, and `(b + 10 η) / 4 + 1 + 2 p ^ J η < b`.
  have h_lt_pivot : (b + 10 * η) / (p - 3) + 1 + η * ∑ a ∈ range (J + 1), p ^ a < b := by
    have h_sum : ∑ a ∈ range (J + 1), p ^ a ≤ 2 * p ^ J := by
      rw [sum_range_succ, two_mul, add_le_add_iff_right]
      exact (Nat.geomSum_lt (by omega) (by simp)).le
    have h_div : (b + 10 * η) / (p - 3) ≤ (b + 10 * η) / 4 :=
      Nat.div_le_div_left (by omega) four_pos
    have hη_le : η ≤ p ^ J * η := Nat.le_mul_of_pos_left η (by positivity)
    calc _ ≤ (b + 10 * η) / 4 + 1 + η * (2 * p ^ J) := by gcongr
      _ < b := by lia
  rw [show l - (J + 1) = t by omega]
  refine .inr
    { isUnramified := hk
      five_le := by omega
      shift_eq_zero := rfl
      pivot_add := h_pivot
      lt_far_pivot := h_lt_pivot.trans_eq (hβ_thick _ ht_thick).symm
      sign_ne_or_far_le := fun a ha ha_ne ↦ ?_
      low_le := le_rfl
      far_le := fun a ha ha_gt ↦ h_small a ha ha_gt.ne' (by omega) }
  obtain rfl | ha_pos := eq_or_ne a 0
  · exact .inl ht_sign.symm
  · exact .inr (h_small a ha ha_ne ha_pos)

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter in
/-- Suppose that no three letters with `T` follow one another with both gaps between `1` and `J`.
Then some letter `i.stepBack l` with `0 < l ≤ 2 * J + 1` is followed by `J` letters without `T`. -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.exists_stepBack_hasThinSuccessors {T : k.Letter → Prop}
    [DecidablePred T] {J : ℕ}
    (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i)) (i : k.Letter) :
    ∃ l ∈ Set.Ioc 0 (2 * J + 1), (i.stepBack l).HasThinSuccessors T J := by
  let cuts := (Ioc 0 (2 * J + 1)).filter fun l ↦ ∀ t ∈ Icc 1 J,
    ¬T ((k.letterFrob ^ t) (i.stepBack l))
  have h_mem {l : ℕ} : l ∈ cuts ↔
      l ∈ Set.Ioc 0 (2 * J + 1) ∧ (i.stepBack l).HasThinSuccessors T J := by
    simp only [cuts, mem_filter, mem_Ioc, Set.mem_Ioc, mem_Icc, Letter.HasThinSuccessors, and_imp]
  have h_nonempty : cuts.Nonempty := by
    -- If the letter `J + 1` steps back fails, then a letter `r` steps back has `T`, with `1 ≤ r ≤ J`.
    -- That letter or the one `J + 1` steps before it has the property.
    by_cases h_first : (i.stepBack (J + 1)).HasThinSuccessors T J
    · exact ⟨J + 1, h_mem.mpr ⟨⟨J.succ_pos, by omega⟩, h_first⟩⟩
    obtain ⟨n, hn_pos, hn_le, h_next⟩ :
        ∃ n : ℕ, n ≥ 1 ∧ n ≤ J ∧ T ((k.letterFrob ^ n) (i.stepBack (J + 1))) := by
      simpa only [Letter.HasThinSuccessors, not_forall, not_not, exists_prop] using h_first
    have h_thick : T (i.stepBack (J + 1 - n)) := by simpa [pow_sub _ hn_le.step] using h_next
    by_cases h_second : (i.stepBack (J + 1 - n)).HasThinSuccessors T J
    · exact ⟨J + 1 - n, h_mem.mpr ⟨by grind, h_second⟩⟩
    · exact ⟨J + 1 - n + (J + 1), h_mem.mpr ⟨by grind,
        Letter.hasThinSuccessors_stepBack_add h_sparse i _ h_second h_thick⟩⟩
  obtain ⟨l, hl⟩ := h_nonempty
  exact ⟨l, h_mem.mp hl⟩

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter PadicHodge.Lift.KummerChart.Letter.IsNearestCut in
/-- Suppose that no three letters with `T` follow one another with both gaps between `1` and `J`.
Let `i.stepBack l` be the nearest letter before `i` that is followed by `J` letters without `T`.
Then a letter `i.stepBack r` with `T` and `r < l` is `i` itself or lies `J + 1` steps after
`i.stepBack l`. -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.IsNearestCut.eq_zero_or_add_eq_of_hasThinSuccessors
    {T : k.Letter → Prop} {J l r : ℕ} {i : k.Letter}
    (h_nearest : i.IsNearestCut (fun i' : k.Letter ↦ i'.HasThinSuccessors T J) l)
    (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i))
    (hr : r < l) (h_thick : T (i.stepBack r)) : r = 0 ∨ r + (J + 1) = l := by
  refine r.eq_zero_or_pos.imp_right fun hr_pos ↦ le_antisymm ?_ ?_
  · -- The letter with `T` is not among the `J` letters after `i.stepBack l`.
    by_contra h_near
    have h_after : T ((k.letterFrob ^ (l - r)) (i.stepBack l)) := by
      simpa [← pow_mul_pow_sub _ hr.le] using h_thick
    exact h_nearest.cut_stepBack (l - r) (by omega) (by omega) h_after
  · -- Otherwise the letter `r + (J + 1)` steps back would be a nearer cut.
    by_contra h_far
    have h_cut : (i.stepBack (r + (J + 1))).HasThinSuccessors T J :=
      Letter.hasThinSuccessors_stepBack_add h_sparse i r (h_nearest.not_cut r ⟨hr_pos, hr⟩) h_thick
    exact h_nearest.not_cut (r + (J + 1)) (by grind) h_cut

/-- Sparse b-letters. Let the sides `S`, `S'` of a Kummer chart be paired by `h`; each side has
lattices Y and `C = paramLattice`, a map `cocycleMap` from C to the crystalline cocycles of Y, and a
finite set of jumps at each letter. The b-letters, or thick letters, are those with `T i`. At each
b-letter `i`, let each jump of `S` lie in `[-η, η]` or in the far window `-ε i [b, b + V]`, and each
jump of `S'` in `[-η, η]` or in `ε i [b, b + V]`. At the other letters `G` replaces `b`. Here
`η ≥ 1` and `G + V ≤ η`. Suppose that no three b-letters follow one another under Frobenius with
both gaps between `1` and `J ≥ 1`. Suppose also that the chart is unramified with `p ≥ 7` and
`10 p ^ J η ≤ b`, or that the sign `ε` is constant and `8 e ≤ p ^ (J + 1)`. Let
`2 e (b + 5 η) ≤ p ^ (J + 1) δ` and `20 (J + 1 + d) η + ⌊log_p (2 (b + 5 η))⌋ ≤ X`. Here `e = k.e`
is the ramification index, and `d = k.differentBound` is `0` if `e = 1` and `v_p(e) + 1` otherwise.
Then for `c` in `S.paramLattice` and `c'` in `S'.paramLattice`, the cup product of the cocycles
`S.cocycleMap c` and `p ^ (10³ (δ + (J + 1) X)) • S'.cocycleMap c'` is a coboundary
(`IsScaledCupCoboundary`). -/
lemma SidePairing.isScaledCupCoboundary_sparse_thick {T : k.Letter → Prop} [DecidablePred T]
    {ε : k.Letter → ℤˣ} {η V X δ b J G : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (if T i then b else G) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (if T i then b else G) V (S'.jumpSet i))
    (hG : G + V ≤ η) (hJ : 1 ≤ J) (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      T i → T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i))
    (h_unramified_or_constSign : k.IsUnramified ∧ 7 ≤ p ∧ 10 * p ^ J * η ≤ b ∨
      (∀ i i' : k.Letter, ε i = ε i') ∧ 8 * k.e ≤ p ^ (J + 1))
    (h_depth : k.e * (2 * (b + 5 * η)) ≤ p ^ (J + 1) * δ)
    (hX : 20 * (J + 1 + k.differentBound) * η + p.log (2 * (b + 5 * η)) ≤ X)
    (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary (10 ^ 3 * (δ + (J + 1) * X)) c c' := by
  -- Apply `isScaledCupCoboundary_of_cut_windows` without shifts, cutting at the letters that are
  -- followed by `J` thin letters, with the width `W = 5 η` and the least `κ` it allows.
  let β (i : k.Letter) : ℕ := if T i then b else G
  let κ : ℕ := 12 * ((J + 1) * X + δ) + 1
  let s₀ : ℕ := (b + 10 * η) / (p - 3) + 1
  have hβ_thick (i : k.Letter) (hi : T i) : β i = b := ite_eq_left hi
  have hβ_thin (i : k.Letter) (hi : ¬T i) : β i = G := ite_eq_right hi
  have hβ_le (i : k.Letter) : β i ≤ max b (5 * η) := by grind
  have h_ram : 8 * k.e ≤ p ^ (J + 1) := by
    obtain ⟨hk, hp, -⟩ | ⟨-, h_ram⟩ := h_unramified_or_constSign
    · exact (hk.eight_mul_e_le_sq (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · exact h_ram
  have h_sizes :
      k.CutSizes (fun _ ↦ 0) β (5 * η) X δ κ (b + 5 * η) (2 * (5 * η)) J s₀ (2 * (5 * η)) := by
    simpa [s₀, κ, ← mul_assoc] using cutSizes_zero_shift hβ_le h_ram h_depth (by linarith)
  have hW : V + 4 * η ≤ 5 * η := by omega
  have h_width : 0 + 5 * η ≤ p * (2 * (5 * η)) := by nlinarith [(Fact.out : p.Prime).two_le]
  have h_killing (i : k.Letter) (hi : i.HasThinSuccessors T J) :
      i.IsKillingCut (fun _ ↦ 0) β (5 * η) J (2 * (5 * η)) s₀ κ := by
    refine .of_thin rfl fun t ht ↦ ?_
    obtain ⟨ht_pos, ht_le⟩ := mem_Icc.1 ht
    rw [hβ_thin _ (hi t ht_pos ht_le)]
    omega
  have h_gap (i : k.Letter) (l : ℕ) (h_nearest : i.IsNearestCut (·.HasThinSuccessors T J) l) :
      ∃ t : ℕ, i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨
        i.IsLongGap ε (fun _ ↦ 0) β η V J s₀ η l t := by
    rcases Letter.signBefore_zero_or_longGap_sub hη hβ_thick hβ_thin hG
        (h_unramified_or_constSign.imp_right And.left)
        (fun _ ↦ h_nearest.eq_zero_or_add_eq_of_hasThinSuccessors h_sparse) with hs | hg
    · exact ⟨0, .inl hs⟩
    · exact ⟨l - (J + 1), .inr hg⟩
  have h_exponent : 51 * κ ≤ 10 ^ 3 * (δ + (J + 1) * X) := by lia
  exact h.isScaledCupCoboundary_of_cut_windows hη hW hU hU' h_sizes (fun _ ↦ h_width) h_killing
    (Letter.exists_stepBack_hasThinSuccessors h_sparse) h_gap h_exponent c c'

open ClassField.Lift NumberFields.Lift in
/-- The size conditions `CutSizes` of the scheme of cuts with `J = 1`, on an unramified chart with
`p ≥ 7`. Here `β i` is the start of the far window of the jumps at the letter `i` and `s i` its
shift, the pole order at `E` allowed if `i` is a cut; let `β i ≤ b` and `s i ≤ ⌊b / p⌋ - 7 K`. Let
`b < K p ^ 2`, `2 G < K p` and `W ≤ K`. Then they hold with the costs
`X = 3 K + ⌊log_p (2 (b + W))⌋` and `δ = 4 K`, with `κ = 12 (2 X + δ) + 1`, `n = K` and
`s₀ = ⌊b / p⌋ + 12 K`, and with `b + W` and `G + W` in place of `b` and `G`. -/
lemma _root_.PadicHodge.Lift.KummerChart.cutSizes_of_isUnramified {s β : k.Letter → ℕ} {W b G K : ℕ}
    (hk : k.IsUnramified) (hp : 7 ≤ p)
    (hβ_le : ∀ i : k.Letter, β i ≤ b) (hs_le : ∀ i : k.Letter, s i ≤ b / p - 7 * K)
    (hbK : b < K * p ^ 2) (hGK : 2 * G < K * p) (hWK : W ≤ K) :
    k.CutSizes s β W (3 * K + p.log (2 * (b + W))) (4 * K)
      (12 * (2 * (3 * K + p.log (2 * (b + W))) + 4 * K) + 1) (b + W) K 1 (b / p + 12 * K)
      (G + W) := by
  obtain ⟨he_one, h_different⟩ := hk.right
  have hK_pos : 0 < K := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hGK)
  have hK_seven : K * 7 ≤ K * p := mul_le_mul_right hp K
  exact
    { le_cost := by
        rw [h_different]
        omega
      cost_lt := by omega
      ramification_mul_le := by
        have hK_sq : K ≤ K * p ^ 2 := Nat.le_mul_of_pos_right K (by positivity)
        calc k.e * (2 * (b + W)) = 2 * (b + W) := by rw [he_one, one_mul]
          _ ≤ p ^ (1 + 1) * (4 * K) := by lia
      ramification_le := hk.eight_mul_e_le_sq (by omega)
      far_le i :=
        calc β i + s i + W ≤ b + (b / p - 7 * K) + W := by grw [hβ_le i, hs_le i]
          _ ≤ b + b + W := by grw [Nat.sub_le, Nat.div_le_self]
          _ ≤ 2 * (b + W) := by omega
      thin_le := by
        rw [Nat.sub_one_mul, mul_comm p K]
        omega
      far_le_of_five_le _ i := by
        -- `b - (p - 3) (b / p) < 3 (b / p) + p ≤ 4 p K`
        have h_lt_div : b < b / p * p + p := b.lt_div_mul_add (by omega)
        have h_div_lt : b / p < K * p := Nat.div_lt_of_lt_mul (by lia)
        have hpK : p ≤ K * p := Nat.le_mul_of_pos_left p hK_pos
        have h_expand : (p - 3) * (b / p + 12 * K) + 3 * (b / p + 12 * K) =
            b / p * p + 12 * (K * p) := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
          ring
        grw [hβ_le i]
        omega }

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter in
/-- A long gap of length `2`, on an unramified chart with `p ≥ 7`. Let the far window of the jumps,
of width `V` beside the low window `[-η, η]`, start at `b` at `i`, and at `G` with
`G + 7 K ≤ ⌊b / p⌋` at the letter before `i`, which has the opposite sign; let `s`, the shift, be
`0` at the letter two steps back. If `b < K p ^ 2` and `V + 4 η ≤ W ≤ K`, then the gap is long with
`J = 1`, `s₀ = ⌊b / p⌋ + 12 K` and `ω = G + W`: the windows before `i` end at or below `ω`, and `b`
exceeds `s₀ + ω (1 + p)`. -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.isLongGap_two_zero {ε : k.Letter → ℤˣ}
    {s β : k.Letter → ℕ} {η V W b G K : ℕ} (hk : k.IsUnramified) (hp : 7 ≤ p)
    {i : k.Letter} (hβ_pivot : β i = b) (hβ_prev : β (i.stepBack 1) = G)
    (h_shift : s (i.stepBack 2) = 0) (h_sign : ε (i.stepBack 1) ≠ ε (i.stepBack 0))
    (hG_le : G + 7 * K ≤ b / p) (hbK : b < K * p ^ 2) (hW : V + 4 * η ≤ W) (hWK : W ≤ K) :
    i.IsLongGap ε s β η V 1 (b / p + 12 * K) (G + W) 2 0 := by
  -- The left side is at most `(p + 2) (b / p) - (6 p - 6) K`, which is less than `b`.
  have h_lt_pivot : b / p + 12 * K + (G + W) * (1 + p) < b := by
    have hK_seven : K * 7 ≤ K * p := mul_le_mul_right hp K
    have h_div_le : b / p * p ≤ b := b.div_mul_le_self p
    have h_div_lt : b / p < K * p := Nat.div_lt_of_lt_mul (by lia)
    have h_mul : (G + W + 6 * K) * (1 + p) ≤ b / p * (1 + p) := Nat.mul_le_mul_right _ (by omega)
    lia
  have h_prev (a : ℕ) (ha : a < 2) (ha_ne : a ≠ 0) : a = 1 := by omega
  exact
    { isUnramified := hk
      five_le := by omega
      shift_eq_zero := h_shift
      pivot_add := rfl
      lt_far_pivot := by simpa [sum_range_succ, hβ_pivot] using h_lt_pivot
      sign_ne_or_far_le a ha ha_ne := .inl (by rwa [h_prev a ha ha_ne])
      low_le := by omega
      far_le a ha ha_pos := by grind [h_prev a ha ha_pos.ne'] }

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter in
/-- Frobenius sends the letter `a + 1` steps before `i` to the letter `a` steps before `i`. -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.letterFrob_stepBack_succ (i : k.Letter) (a : ℕ) :
    k.letterFrob (i.stepBack (a + 1)) = i.stepBack a := by
  simp [pow_succ]

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter in
/-- Suppose `cut` holds at every letter `i` with `T i` and at every letter `i` with
`¬T (k.letterFrob i)`, where `k.letterFrob` sends a letter `x` to `x ^ p`. Then `cut (i.stepBack 1)`
or `cut (i.stepBack 2)` holds, that is, `cut` holds at one of the two letters before `i`. -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.cut_stepBack_one_or_two {cut T : k.Letter → Prop}
    (h_cut_thick : ∀ i : k.Letter, T i → cut i)
    (h_cut_thin : ∀ i : k.Letter, ¬T (k.letterFrob i) → cut i) (i : k.Letter) :
    cut (i.stepBack 1) ∨ cut (i.stepBack 2) := by
  by_cases h_thick : T (i.stepBack 1)
  · exact .inl (h_cut_thick _ h_thick)
  · exact .inr (h_cut_thin _ (by rwa [i.letterFrob_stepBack_succ 1]))

open ClassField.Lift NumberFields.Lift PadicHodge.Lift.KummerChart.Letter PadicHodge.Lift.KummerChart.Letter.IsNearestCut in
/-- On an unramified chart with `p ≥ 7`, let the far windows start at `b` at the b-letters (those
with `T`) and at `G` at the others, the thin ones. Let the shifts be at most `⌊b / p⌋ - 7 K`, and
`0` at the letters with a thin successor, where `0 < G`, `b < K p ^ 2` and `V + 4 η ≤ W ≤ K`. The
cuts are the letters whose shift is less than the start of their far window; let the b-letters and
the letters with a thin successor be cuts. If `i.stepBack l` is the nearest cut before `i`, then
each of the `l` letters after it has the sign of `i` or a far window that ends at or below `η`
(`HasSignBefore`), or there is a long gap with pivot `i` (pivot index `0`): its window starts beyond
`s₀ + ω (1 + p)`, for `s₀ = ⌊b / p⌋ + 12 K` and `ω = G + W`, and the letter before has the opposite
sign. -/
lemma _root_.PadicHodge.Lift.KummerChart.Letter.IsNearestCut.hasSignBefore_or_isLongGap_of_two_sizes
    {T : k.Letter → Prop} {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ} {η V W b G K : ℕ}
    {i : k.Letter} {l : ℕ} (h_nearest : i.IsNearestCut (fun i' : k.Letter ↦ s i' < β i') l)
    (hk : k.IsUnramified) (hp : 7 ≤ p) (hβ_thick : ∀ i : k.Letter, T i → β i = b)
    (hβ_thin : ∀ i : k.Letter, ¬T i → β i = G) (hs_le : ∀ i : k.Letter, s i ≤ b / p - 7 * K)
    (hs_thin_succ : ∀ i : k.Letter, ¬T (k.letterFrob i) → s i = 0)
    (h_cut_thick : ∀ i : k.Letter, T i → s i < β i)
    (h_cut_thin_succ : ∀ i : k.Letter, ¬T (k.letterFrob i) → s i < β i)
    (hG_pos : 0 < G) (hbK : b < K * p ^ 2) (hW : V + 4 * η ≤ W) (hWK : W ≤ K) :
    i.HasSignBefore ε β η V l (ε (i.stepBack 0)) ∨
      i.IsLongGap ε s β η V 1 (b / p + 12 * K) (G + W) l 0 := by
  have hl_le : l ≤ 2 := by
    by_contra hl_gt
    obtain h_one | h_two := i.cut_stepBack_one_or_two h_cut_thick h_cut_thin_succ
    · exact h_nearest.not_cut 1 (by grind) h_one
    · exact h_nearest.not_cut 2 (by grind) h_two
  by_cases h_opposite : l = 2 ∧ ε (i.stepBack 1) ≠ ε (i.stepBack 0)
  · -- The letter before `i` is not a cut, so it is not a b-letter and `i` is a b-letter.
    obtain ⟨rfl, h_sign⟩ := h_opposite
    have h_not_cut : ¬s (i.stepBack 1) < β (i.stepBack 1) := h_nearest.not_cut 1 (by simp)
    have h_prev_thin : ¬T (i.stepBack 1) := mt (h_cut_thick _) h_not_cut
    have h_thick : T i := by
      by_contra h_thin
      exact h_not_cut (h_cut_thin_succ _ (by rwa [i.letterFrob_stepBack_succ 0]))
    -- As that letter is not a cut, `0 < G ≤ s (i.stepBack 1) ≤ b / p - 7 K`.
    have hβ_prev : β (i.stepBack 1) = G := hβ_thin _ h_prev_thin
    have hG_le : G + 7 * K ≤ b / p := by grind [hs_le (i.stepBack 1)]
    have h_shift : s (i.stepBack 2) = 0 := hs_thin_succ _ (by rwa [i.letterFrob_stepBack_succ 1])
    exact .inr (Letter.isLongGap_two_zero hk hp (hβ_thick i h_thick) hβ_prev h_shift h_sign
      hG_le hbK hW hWK)
  · refine .inl fun r hr ↦ .inl ?_
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rfl
    · exact by_contra fun h_sign ↦ h_opposite ⟨by omega, h_sign⟩

/-- Let the Kummer chart `k` over `Γ` be unramified, and let the fixed prime `p` be at least `7`.
Let the sides `S`, `S'`, paired by `h`, have their jumps at each letter `i` in `[-η, η]` and in
opposite far windows of signs `∓ε i` and width `V`, which start at `b` at the b-letters (those with
`T i`) and at `G` at the others, where `0 < G ≤ b`, `η ≥ 1` and `V + 4 η ≤ W`. If `b < K p ^ 2`,
`2 G < K p` and `W ≤ K`, then the cup product of the cocycles `S.cocycleMap c` and `p ^ (10⁴
(K + ⌊log_p (2 (b + W))⌋)) • S'.cocycleMap c'` is a coboundary. -/
lemma SidePairing.isScaledCupCoboundary_any_pattern {T : k.Letter → Prop} [DecidablePred T]
    {ε : k.Letter → ℤˣ} {η V W b G K : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (if T i then b else G) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (if T i then b else G) V (S'.jumpSet i))
    (hk : k.IsUnramified) (hp : 7 ≤ p) (hG_pos : 0 < G) (hGb : G ≤ b) (hbK : b < K * p ^ 2)
    (hGK : 2 * G < K * p) (hWK : W ≤ K) (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary (10 ^ 4 * (K + p.log (2 * (b + W)))) c c' := by
  -- Apply `isScaledCupCoboundary_of_cut_windows` with `J = 1`. A letter whose successor is a
  -- b-letter has shift `b / p - 7 K`, the others have shift `0`; the cuts are the letters with
  -- `s i < β i`.
  let β (i : k.Letter) : ℕ := if T i then b else G
  let s (i : k.Letter) : ℕ := if T (k.letterFrob i) then b / p - 7 * K else 0
  let X : ℕ := 3 * K + p.log (2 * (b + W))
  let κ : ℕ := 12 * (2 * X + 4 * K) + 1
  let s₀ : ℕ := b / p + 12 * K
  have hβ_thick (i : k.Letter) (hi : T i) : β i = b := ite_eq_left hi
  have hβ_thin (i : k.Letter) (hi : ¬T i) : β i = G := ite_eq_right hi
  have hβ_le (i : k.Letter) : β i ≤ b := by grind
  have hs_thin_succ (i : k.Letter) (hi : ¬T (k.letterFrob i)) : s i = 0 := ite_eq_right hi
  have hs_le (i : k.Letter) : s i ≤ b / p - 7 * K := by grind
  have h_sizes : k.CutSizes s β W X (4 * K) κ (b + W) K 1 s₀ (G + W) :=
    cutSizes_of_isUnramified hk hp hβ_le hs_le hbK hGK hWK
  have h_shift (i : k.Letter) : s i + W ≤ p * K := by
    have hK_seven : 7 * K ≤ p * K := Nat.mul_le_mul_right K hp
    have h_div_lt : b / p < p * K := Nat.div_lt_of_lt_mul (by lia)
    calc s i + W ≤ b / p - 7 * K + K := Nat.add_le_add (hs_le i) hWK
      _ ≤ p * K := by omega
  -- A cut with a thin successor has shift `0`; one whose successor is a b-letter has
  -- `s₀ ≤ s i + 19 K`.
  have h_killing (i : k.Letter) (hi : s i < β i) : i.IsKillingCut s β W 1 (G + W) s₀ κ := by
    by_cases h_thick : T (k.letterFrob i)
    · refine .of_isUnramified hi hk (by omega) ?_
      simp only [s, ite_eq_left h_thick]
      omega
    · refine .of_thin (hs_thin_succ i h_thick) fun t ht ↦ ?_
      obtain rfl : t = 1 := by simpa using ht
      rw [pow_one, hβ_thin _ h_thick]
  -- Thick letters are cuts, and so are the letters with a thin successor.
  have h_cut_thick (i : k.Letter) (hi : T i) : s i < β i :=
    calc s i ≤ b / p := (hs_le i).trans (Nat.sub_le _ _)
      _ < b := Nat.div_lt_self (hG_pos.trans_le hGb) (by omega)
      _ = β i := (hβ_thick i hi).symm
  have h_cut_thin_succ (i : k.Letter) (hi : ¬T (k.letterFrob i)) : s i < β i :=
    calc s i < G := by rwa [hs_thin_succ i hi]
      _ ≤ β i := by grind
  have h_cut_before (i : k.Letter) :
      ∃ l ∈ Set.Ioc 0 (2 * 1 + 1), s (i.stepBack l) < β (i.stepBack l) :=
    (i.cut_stepBack_one_or_two h_cut_thick h_cut_thin_succ).elim (⟨1, by simp, ·⟩) (⟨2, by simp, ·⟩)
  have h_gap (i : k.Letter) (l : ℕ) (h_nearest : i.IsNearestCut (fun i' ↦ s i' < β i') l) :
      ∃ t : ℕ, i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨
        i.IsLongGap ε s β η V 1 s₀ (G + W) l t :=
    ⟨0, h_nearest.hasSignBefore_or_isLongGap_of_two_sizes hk hp hβ_thick hβ_thin hs_le hs_thin_succ
      h_cut_thick h_cut_thin_succ hG_pos hbK hW hWK⟩
  have h_exponent : 51 * κ ≤ 10 ^ 4 * (K + p.log (2 * (b + W))) := by lia
  exact h.isScaledCupCoboundary_of_cut_windows hη hW hU hU' h_sizes h_shift h_killing h_cut_before
    h_gap h_exponent c c'

end PairingSide

end SparseThickLetters

end PadicHodge.Lift.KummerChart
