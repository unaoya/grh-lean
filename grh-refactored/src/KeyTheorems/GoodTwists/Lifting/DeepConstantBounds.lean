module

public import KeyTheorems.GoodTwists.Lifting.DeepPoints

/-!
# Colength of constants with depth conditions

The module `deepConstants i t c` contains the constants over which there is a lift
at the letter `i` with pole order at most `-t` and depth `c`.

## Relation to the literature

Source: new. Colength of the constants with depth conditions, part of the local loss bound of this
proof.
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

section DeepConstants

variable {k : KummerChart Γ} {O : k.Coeffs}

/-- The constants below the points of the extension with a pole of order at most `-t` and depth `c`
at the letter `i`: the image under `S.localizedProjTrivial` of the elements of `S.deepElements i c`
that lie in the Kisin part with exponents `raisedOrdersAtZero t` (`t - u` at the level `0`, `-u`
beyond). -/
noncomputable def _root_.New.Lift.KummerChart.PairingSide.deepConstants (S : PairingSide O) (i : Letter) (t : ℤ) (c : ℕ → ℤ → ℤ) :
    Submodule ℤ_[p] (Ambient (k := k) (O := O) (L := S.trivialLattice)) :=
  (locKisinPart (S.extensionLattice.withOrders i (raisedOrdersAtZero t)) ⊓ S.deepElements i c).map
    S.localizedProjTrivial

/-- The depth used at a letter whose far window `-[b, b + W]` is negative, as a function of the
level `l` and the line `u`: the constant `b + W + a + η` at the level `0`, `W + 1 - u` at the level
`1` (plus `2a` on the low lines `|u| ≤ η`), and `-u` beyond. -/
def _root_.New.Lift.KummerChart.PairingSide.negativeWindowDepth (a η W b : ℕ) (l : ℕ) (u : ℤ) : ℤ :=
  if l = 0 then b + W + a + η
  else if l = 1 then W + 1 - u + (if |u| ≤ η then 2 * a else 0)
  else -u

/-- The depth used at a letter whose far window is `ε [b, b + W]`: it is
`raisedOrdersAtZero (2a + η)` if `ε = 1` and `negativeWindowDepth a η W b` if `ε = -1`. -/
def _root_.New.Lift.KummerChart.PairingSide.fewLowJumpsDepth (a η W b : ℕ) (ε : ℤˣ) : ℕ → ℤ → ℤ :=
  if ε = 1 then raisedOrdersAtZero (2 * a + η) else negativeWindowDepth a η W b

variable {S : k.PairingSide O} {i : k.Letter} {c : ℕ → ℤ → ℤ}

/-- A point lies in the Kisin part of `S.kerWithOrders i c` if and only if it has the exponents
`c` at the letter `i` and lies over `0`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.mem_locKisinPart_kerWithOrders_iff {x : S.extensionLattice.kisinLoc} :
    x ∈ locKisinPart (S.kerWithOrders i c) ↔
      (x : S.extensionLattice.Ambient) ∈ S.extensionLattice.withOrders i c ∧ S.projTrivial.wittMap x
        = 0 :=
  Iff.rfl

/-- A point `x` of `S.extensionLattice.kisinLoc` lies in `S.deepElements i c` if and only if two
things hold. First, `S.localizedProjTrivial x` lies in the range of `S.constantAt i`. Second, `x`
lies in `invariantsMod (S.extensionLattice.withOrders i c)`: for every `g` in `Γ'`, `g x - x` has
orders `c` at the letter `i`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.mem_deepElements_iff_mem_range_and_invariantsMod {x : S.extensionLattice.kisinLoc} :
    x ∈ S.deepElements i c ↔
      S.localizedProjTrivial x ∈ (S.constantAt i).range ∧
      (x : S.extensionLattice.Ambient) ∈ invariantsMod (S.extensionLattice.withOrders i c) :=
  Iff.rfl

/-- On an unramified chart, where `E = z + p`, the element `φ ^ a E` is congruent to `E ^ p ^ a`
modulo `p`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.natCast_dvd_frobE_zero_pow_sub_frobE (hk : k.IsUnramified) (a : ℕ) :
    (p : k.S) ∣ k.frobE 0 ^ p ^ a - k.frobE a := by
  obtain ⟨hE, -, -⟩ := hk
  simpa [k.dvd_iff_coe_dvd, val_frobE, hE, phi_pow_smul_z, ← sub_sub, dvd_sub_left] using
    sub_dvd_pow_sub_pow (k.z + p) k.z (p ^ a)

/-- Let `S` be a side on an unramified chart and `i` a letter, and suppose that no multiple of `p`
lies strictly between `c 0 v` and `c 0 v + N` for any `v`. Then some operator `A` of cost `0` on the
points of the extension (one with `A w - w` over the constant `0` and with orders `o` whenever `w`
has depth `o`) takes `S.deepElements i` for `c` raised by `1` at the level `0`, that is the
elements over constants at `i` of this depth, into those for `c` raised by `N` at the level `0`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_zero_mem_deepElements (hk : k.IsUnramified) {N : ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + N), ¬(p : ℤ) ∣ n) :
    ∃ A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc, S.IsOperatorOfCost 0 A ∧
      ∀ w ∈ S.deepElements i (raiseOrdersAt c 0),
        A w ∈ S.deepElements i fun (l : ℕ) (v : ℤ) ↦ c l v + if 0 = l then N else 0 := by
  let steps : Finset ℤ := (S.jumpSet i).biUnion fun v ↦ Ioo (c 0 v) (c 0 v + N)
  obtain ⟨A, h_reach, h_raise⟩ := S.exists_isOperatorOfCost_and_mem_deepElements
    (({0} : Finset ℕ).sigma fun _ ↦ steps)
  have h_cost : ∑ q ∈ ({0} : Finset ℕ).sigma fun _ ↦ steps, k.cost q.1 q.2 = 0 := by
    rw [sum_sigma, sum_singleton]
    refine sum_eq_zero fun n hn ↦ ?_
    obtain ⟨v, -, hn_mem⟩ := mem_biUnion.1 hn
    exact Nat.le_zero.1 (cost_le_of_isUnramified hk fun h ↦ absurd h (h_free v n hn_mem))
  refine ⟨A, by rwa [h_cost] at h_reach, fun w hw ↦ h_raise hw _ fun l v hv n hn_ge hn_lt ↦ ?_⟩
  obtain ⟨rfl, hn⟩ : l = 0 ∧ n ∈ Ioo (c l v) (c l v + N) := by grind [raiseOrdersAt]
  exact mem_sigma.2 ⟨mem_singleton_self 0, mem_biUnion.2 ⟨v, hv, hn⟩⟩

/-- Division by `p`. Suppose the chart is unramified, and no multiple of `p` lies strictly between
`c 0 v` and `c 0 v + p ^ a` for any `v`. Let `x` have depth `c`, and let `w` lie over `0` with
orders `c` raised by `1` at the level `0`. If `p • x - w` has the depth `raiseOrder c a u` (`c` with
the value `c a u` raised by `1`), then so has `x - m` for some `m` over `0` with orders `c`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.exists_sub_mem_deepElements_of_smul_sub_mem (hk : k.IsUnramified) {a : ℕ} {u : ℤ}
    {x w : S.extensionLattice.kisinLoc}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hx : x ∈ S.deepElements i c) (hw : w ∈ locKisinPart (S.kerWithOrders i (raiseOrdersAt c 0)))
    (h_deep : (p : ℤ_[p]) • x - w ∈ S.deepElements i (raiseOrder c a u)) :
    ∃ m ∈ locKisinPart (S.kerWithOrders i c),
      x - m ∈ S.deepElements i (raiseOrder c a u) := by
  -- Write `E = k.frobE 0`. An operator `A` of cost `0` gives `A w = E ^ p ^ a • w'`, where `w'`
  -- lies over `0` and has exponents `c`. As `E ^ p ^ a = k.frobE a + p r`, this gives
  -- `A w = k.frobE a • w' + p r w'`, and `A x - r w'` has the depth `raiseOrder c a u`.
  obtain ⟨A, h_reach, h_raise⟩ := exists_isOperatorOfCost_zero_mem_deepElements (S := S) (i := i) hk
    h_free
  have hw_deep : w ∈ S.deepElements i (raiseOrdersAt c 0) :=
    locKisinPart_kerWithOrders_le_deepElements hw
  have hAw : A w ∈ locKisinPart (S.kerWithOrders i (raiseOrdersAt c 0)) :=
    h_reach.apply_mem_of_kerWithOrders_le le_rfl hw hw_deep
  obtain ⟨hAw_exp, hAw_ker⟩ := mem_locKisinPart_kerWithOrders_iff.1 hAw
  obtain ⟨-, hAw_inv⟩ :
      A w ∈ S.deepElements i fun l v ↦ c l v + if 0 = l then (p ^ a : ℤ) else 0 := h_raise w hw_deep
  let w' : S.extensionLattice.kisinLoc :=
    ⟨k.frobEUnit 0 ^ (-p ^ a : ℤ) • (A w : S.extensionLattice.Ambient),
      frobEUnit_zpow_smul_mem_kisinLoc_iff.mpr (A w).prop⟩
  have hw'_exp : (w' : S.extensionLattice.Ambient) ∈ S.extensionLattice.withOrders i c := by
    refine frobEUnit_zpow_smul_mem_withOrders 0 (-p ^ a)
      (mem_withOrders_improvedOrders hAw_exp hAw_inv) fun l v _ ↦ ?_
    -- `0` is not among the steps, so the depth of `A w` gives it the same exponents.
    have h_zero : 0 ∉ Ioo (c 0 v) (c 0 v + p ^ a) := fun h ↦ h_free v 0 h (dvd_zero _)
    simp only [improvedOrders, raiseOrdersAt, mem_Ioo] at h_zero ⊢
    obtain rfl | hl := eq_or_ne 0 l <;> omega
  obtain ⟨r, hr⟩ : ∃ r : k.S, k.frobE 0 ^ p ^ a - k.frobE a = p * r :=
    natCast_dvd_frobE_zero_pow_sub_frobE hk a
  let m : S.extensionLattice.kisinLoc := r • w' - (A x - p ^ 0 • x)
  have hm : m ∈ locKisinPart (S.kerWithOrders i c) :=
    sub_mem ⟨smul_mem _ r.val hw'_exp, by simp [w', hAw_ker]⟩ (h_reach hx)
  obtain ⟨h_const, h_inv⟩ : x - m ∈ S.deepElements i c :=
    sub_mem hx (locKisinPart_kerWithOrders_le_deepElements hm)
  have hAw_eq : (A w : S.extensionLattice.Ambient) =
      k.frobE 0 ^ p ^ a • (w' : S.extensionLattice.Ambient) := by
    simp [w', smul_eq_val_smul, ← frobEUnit_pow_smul, ← zpow_natCast (k.frobEUnit 0)]
  have hAw_sub : (↑(A w - p • r • w') : S.extensionLattice.Ambient) =
      k.frobEUnit a ^ (1 : ℤ) • (w' : S.extensionLattice.Ambient) :=
    calc _ = (k.frobE a + p * r) • (w' : S.extensionLattice.Ambient) -
          ((p : k.S) * r) • (w' : S.extensionLattice.Ambient) := by
          rw [← eq_add_of_sub_eq' hr, ← hAw_eq]
          simp [smul_eq_val_smul, mul_smul, Nat.cast_smul_eq_nsmul, -map_smul]
      _ = k.frobEUnit a ^ (1 : ℤ) • (w' : S.extensionLattice.Ambient) := by
          simp [smul_eq_val_smul, add_smul, -map_smul]
  have h_smul_eq : p • (x - m) = A ((p : ℤ_[p]) • x - w) + (A w - p • r • w') := by
    simp only [m, Nat.cast_smul_eq_nsmul, map_sub, map_nsmul, pow_zero, one_smul, smul_sub]
    abel
  have h_smul_inv : (↑(p • (x - m)) : S.extensionLattice.Ambient) ∈
      invariantsMod (S.extensionLattice.withOrders i (raiseOrder c a u)) := by
    obtain ⟨-, h_deep_inv⟩ := h_reach.apply_mem_of_kerWithOrders_le
      locKisinPart_kerWithOrders_le_deepElements h_deep h_deep
    have h_le (l : ℕ) (v : ℤ) : raiseOrder c a u l v ≤ c l v + if a = l then 1 else 0 := by
      unfold raiseOrder
      lia
    rw [h_smul_eq, Submodule.coe_add, hAw_sub]
    exact add_mem h_deep_inv (smul_sub_mem_withOrders
      (frobEUnit_zpow_smul_mem_withOrders a 1 hw'_exp fun l v _ ↦ h_le l v))
  -- No `φ ^ l E` divides `p`, so the factor `p` can be cancelled.
  refine ⟨m, hm, mem_deepElements_iff_mem_range_and_invariantsMod.2 ⟨h_const, fun g ↦ ?_⟩⟩
  refine mem_withOrders_of_smul not_frobE_dvd_p (withOrders_le_kisinLocAinf (h_inv g)) ?_
  -- The action of `g` commutes with the multiplication by `p`.
  rw [Nat.cast_smul_eq_nsmul, smul_sub, ← smul_comm g, ← AddSubmonoidClass.coe_nsmul]
  exact h_smul_inv g

/-- There is an operator `A` on `S.extensionLattice.kisinLoc` whose cost is `k.cost a (c a u)`, the
cost of the step `(a, c a u)`. It maps `S.deepElements i c` into
`S.deepElements i (raiseOrder c a u)`, so it improves the depth from `c` to `raiseOrder c a u`,
which is `c` with the value `c a u` raised by `1`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.exists_isOperatorOfCost_mem_deepElements_raiseOrder (a : ℕ) (u : ℤ) :
    ∃ A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc,
      S.IsOperatorOfCost (k.cost a (c a u)) A ∧
      ∀ x ∈ S.deepElements i c, A x ∈ S.deepElements i (raiseOrder c a u) := by
  obtain ⟨A, h_reach, h_raise⟩ := S.exists_isOperatorOfCost_and_mem_deepElements {⟨a, c a u⟩}
  refine ⟨A, by simpa using h_reach, fun x hx ↦ h_raise hx _ fun l v _ n hn_ge hn_lt ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ : l = a ∧ v = u ∧ n = c l v := by grind [raiseOrder]
  exact mem_singleton_self _

/-- A primitive relation for one step. Let `S` be a side on an unramified chart `k` and `i` a
letter. Let `c a u < c a v` for the jumps `v < u` at `i.stepBack a`, and let no multiple of `p` lie
strictly between `c 0 v` and `c 0 v + p ^ a`. Take one more point `x j` of depth `c` than the
residue degree `k.f` times the multiplicity of the jump `u` there, such that each `p • x j` is the
sum of an element of depth `raiseOrder c a u` and one over `0` with orders `c`. Then a combination
of the `x j` with one coefficient equal to `1` is such a sum as well. -/
lemma _root_.New.Lift.KummerChart.PairingSide.exists_sum_smul_sub_mem_deepElements (hk : k.IsUnramified) {a : ℕ} {u : ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (h_ord : ∀ v ∈ S.jumpSet (i.stepBack a), v < u → c a u < c a v)
    (x : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1) → S.extensionLattice.kisinLoc)
    (hx : ∀ j : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1), x j ∈ S.deepElements i c)
    (h_split : ∀ j : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1),
      ∃ x' ∈ S.deepElements i (raiseOrder c a u),
        ∃ m ∈ locKisinPart (S.kerWithOrders i c), x' + m = (p : ℤ_[p]) • x j) :
    ∃ β : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1) → ℤ_[p],
      (∃ j : Fin (k.f * S.jumpMultiplicity (i.stepBack a) u + 1), β j = 1) ∧
      ∃ m ∈ locKisinPart (S.kerWithOrders i c),
        ∑ j, β j • x j - m ∈ S.deepElements i (raiseOrder c a u) := by
  -- Write `p • x j = x' j + m j`, where `m j` is the image of a vector `y j` of the sublattice. A
  -- primitive combination of the `y j` is `w + z`, where `w` has the orders `c` raised by `1` at
  -- the level `0` and `z` has the orders `raiseOrder c a u`. Then divide by `p`.
  choose x' hx' m hm h_split using h_split
  let y j := S.wittFst (m j)
  have hy_exp j := (wittFst_kerWithOrders_spec (hm j)).1
  have hy_incl j : S.inclKer.wittMap (y j) = m j :=
    (wittFst_kerWithOrders_spec (hm j)).2.1
  have hy_mem j := (wittFst_kerWithOrders_spec (hm j)).2.2
  obtain ⟨β, j, hβ_one, h_comb⟩ := exists_sum_smul_mem_locKisinPart_sup c hk a i le_rfl h_ord
    (fun j ↦ ⟨y j, hy_mem j (m j).prop⟩) hy_exp
  obtain ⟨w, hw, z, hz, h_wz⟩ := mem_sup.mp h_comb
  let w' : S.extensionLattice.kisinLoc :=
    ⟨S.inclKer.wittMap w, S.inclKer.wittMap_mem_kisinLoc w.prop⟩
  have hw' : w' ∈ locKisinPart (S.kerWithOrders i (raiseOrdersAt c 0)) :=
    ⟨S.inclKer.wittMap_mem_withOrders le_rfl hw, by simp [w']⟩
  have h_sum_deep : ∑ j, β j • x j ∈ S.deepElements i c := sum_smul_mem _ β fun j _ ↦ hx j
  have h_deep : (p : ℤ_[p]) • ∑ j, β j • x j - w' ∈ S.deepElements i (raiseOrder c a u) := by
    -- `p • ∑ j, β j • x j - w'` is the sum of `∑ j, β j • x' j` and the image of `z`.
    have h_sum : ∑ j, β j • (x' j : S.extensionLattice.Ambient) + S.inclKer.wittMap z ∈
        invariantsMod (S.extensionLattice.withOrders i (raiseOrder c a u)) :=
      (invariantsMod _).add_mem (sum_smul_mem _ β fun j _ ↦ (hx' j).2)
        (smul_sub_mem_withOrders (S.inclKer.wittMap_mem_withOrders le_rfl hz))
    refine ⟨sub_mem (smul_mem _ _ h_sum_deep.1) (locKisinPart_kerWithOrders_le_deepElements hw').1,
      ?_⟩
    -- The option makes the definitional steps explicit, which keeps the kernel check short.
    simpa -implicitDefEqProofs [w', eq_sub_of_add_eq' h_wz, smul_sum, smul_comm _ (β _),
      ← h_split, hy_incl, add_sub, sum_add_distrib] using h_sum
  exact ⟨β, ⟨j, hβ_one⟩, exists_sub_mem_deepElements_of_smul_sub_mem hk h_free h_sum_deep hw'
    h_deep⟩

/-- One step. Let `S` be a side on an unramified chart `k`, `i` a letter, and
`S.deepConstants i 0 c` the constants at `i` below elements of the extension without pole and of
depth `c`. Let `c l v ≥ -v` for the jumps `v` at `i.stepBack l`, let `c a u < c a v` for the jumps
`v < u` at `i.stepBack a`, and let no multiple of `p` lie strictly between `c 0 v` and
`c 0 v + p ^ a`. Raising `c a u` by `1` shrinks these constants by a module whose length
(`relLength`) is at most the cost `k.cost a (c a u) = v_p(c a u) + 3 a` of the step times the
residue degree `k.f` times the multiplicity of the jump `u` at `i.stepBack a`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_deepConstants_raiseOrder_le (hk : k.IsUnramified) {a : ℕ} {u : ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hc_ge : ∀ l : ℕ, ∀ v ∈ S.jumpSet (i.stepBack l), -v ≤ c l v)
    (h_ord : ∀ v ∈ S.jumpSet (i.stepBack a), v < u → c a u < c a v) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 (raiseOrder c a u)) ≤
      (k.cost a (c a u) * (k.f * S.jumpMultiplicity (i.stepBack a) u) : ℕ) := by
  -- Let `X o` be the points without pole of depth `o`, and `M` the points over `0` with exponents
  -- `c`. The quotient of `X c` by `X c_raised ⊔ M` is killed by `p` to the cost of the step, and
  -- any `k.f * S.jumpMultiplicity (i.stepBack a) u + 1` of its elements killed by `p` satisfy a
  -- primitive relation.
  let c_raised : ℕ → ℤ → ℤ := raiseOrder c a u
  let X (o : ℕ → ℤ → ℤ) : Submodule ℤ_[p] S.extensionLattice.kisinLoc :=
    locKisinPart (S.extensionLattice.withOrders i (raisedOrdersAtZero 0)) ⊓ S.deepElements i o
  let M : Submodule ℤ_[p] S.extensionLattice.kisinLoc := locKisinPart (S.kerWithOrders i c)
  have hM_no_pole : M ≤ locKisinPart (S.extensionLattice.withOrders i (raisedOrdersAtZero 0)) :=
    fun m ⟨hm, _⟩ ↦ mem_withOrders_of_le hm fun l v hv ↦ by
      simpa [raisedOrdersAtZero] using hc_ge l v hv
  -- `M` lies over the constant `0`, so it is enough to compare `X c` with `X c_raised ⊔ M`.
  have h_const : relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c_raised) ≤
      relLength (X c) (X c_raised ⊔ M) := by
    rw [deepConstants, deepConstants, ← relLength_comap, comap_map_eq]
    exact relLength_mono le_rfl (sup_le_sup_left (fun _ ⟨_, h_ker⟩ ↦ h_ker) _)
  refine h_const.trans (relLength_le_of_relations _ (fun x ⟨hx, hx_deep⟩ ↦ ?_) fun x hx ↦ ?_)
  · -- An operator `A` makes `x` deeper at the cost of the step, and `A x - p ^ cost • x ∈ M`.
    obtain ⟨A, h_reach, h_raise⟩ := exists_isOperatorOfCost_mem_deepElements_raiseOrder (S := S) a u
    have hAx : A x ∈ X c_raised := ⟨h_reach.apply_mem_of_kerWithOrders_le hM_no_pole hx hx_deep,
      h_raise x hx_deep⟩
    exact mem_sup.mpr ⟨A x, hAx, _, neg_mem (h_reach hx_deep), by simp⟩
  · have h_split : ∀ j, ∃ x' ∈ S.deepElements i c_raised, ∃ m ∈ M, x' + m = (p : ℤ_[p]) • x j :=
      fun j ↦ (mem_sup.mp (hx j).right).imp fun x' ⟨hx', h_rest⟩ ↦ ⟨hx'.right, h_rest⟩
    obtain ⟨β, ⟨j, hβ_one⟩, m, hm, h_sub⟩ :=
      exists_sum_smul_sub_mem_deepElements hk h_free h_ord x (fun j ↦ (mem_inf.1 (hx j).left).2) h_split
    have h_sub_mem : ∑ j, β j • x j - m ∈ X c_raised :=
      ⟨sub_mem (sum_smul_mem _ β fun j _ ↦ (mem_inf.1 (hx j).left).1) (hM_no_pole hm), h_sub⟩
    exact ⟨β, j, hβ_one, mem_sup.mpr ⟨_, h_sub_mem, m, hm, sub_add_cancel _ m⟩⟩

/-- Raising `c a u` by `1` removes the step `⟨u, c a u⟩` from the steps `⟨v, n⟩` with `v ∈ U` and
`c a v ≤ n < d v`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.sigma_Ico_raiseOrder (U : Finset ℤ) (a : ℕ) (u : ℤ) (d : ℤ → ℤ) :
    (U.sigma fun v : ℤ ↦ Ico (raiseOrder c a u a v) (d v)) =
      (U.sigma fun v : ℤ ↦ Ico (c a v) (d v)).erase ⟨u, c a u⟩ := by
  ext ⟨v, n⟩
  grind [raiseOrder]

/-- All steps at one level. Let `S` be a side on an unramified chart `k`, `i` a letter, and
`S.deepConstants i 0 c` the constants at `i` below elements of the extension without pole and of
depth `c`. Suppose no multiple of `p` lies strictly between `c 0 v` and `c 0 v + p ^ a`,
`c l u ≥ -u` on the jumps `u ∈ S.jumpSet (i.stepBack l)`, and `c' ≤ c` there for `l ≠ a`. If `c' a`
is antitone on the jumps at `i.stepBack a`, then the quotient of these constants by those of depth
`c'` has length at most the sum, over the steps `⟨u, n⟩` with `c a u ≤ n < c' a u`, of the cost
`k.cost a n = v_p(n) + 3 a` times the residue degree `k.f` times the multiplicity of the jump
`u`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_deepConstants_le_sum_cost (hk : k.IsUnramified) {a : ℕ} {c' : ℕ → ℤ → ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hc_ge : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), -u ≤ c l u)
    (hc'_le : ∀ l : ℕ, l ≠ a → ∀ u ∈ S.jumpSet (i.stepBack l), c' l u ≤ c l u)
    (h_anti : AntitoneOn (c' a) (S.jumpSet (i.stepBack a))) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
      (∑ s ∈ (S.jumpSet (i.stepBack a)).sigma fun u : ℤ ↦ Ico (c a u) (c' a u),
        k.cost a s.snd * (k.f * S.jumpMultiplicity (i.stepBack a) s.fst) : ℕ) := by
  -- Induct on the set of steps left, taking the first step on the least line that is not yet at
  -- its target.
  induction' h_steps : (S.jumpSet (i.stepBack a)).sigma fun u ↦ Ico (c a u) (c' a u)
    using eraseInduction with I ih generalizing c
  subst h_steps
  by_cases! h_left : ∀ v ∈ S.jumpSet (i.stepBack a), c' a v ≤ c a v
  · -- No step is left: the depth `c` implies the depth `c'`.
    have h_all_le : ∀ l : ℕ, ∀ v ∈ S.jumpSet (i.stepBack l), c' l v ≤ c l v := by
      intro l v hv
      obtain rfl | hl := eq_or_ne l a
      exacts [h_left v hv, hc'_le l hl v hv]
    have h_le : S.deepElements i c ≤ S.deepElements i c' :=
      fun x ⟨h_const, h_inv⟩ ↦ ⟨h_const, fun g ↦ mem_withOrders_of_le (h_inv g) h_all_le⟩
    exact (relLength_eq_zero.2 (map_mono (inf_le_inf_left _ h_le))).trans_le bot_le
  obtain ⟨u, ⟨hu, hu_lt⟩, h_min⟩ : ∃ u : ℤ, (u ∈ S.jumpSet (i.stepBack a) ∧ c a u < c' a u) ∧
      ∀ v ∈ S.jumpSet (i.stepBack a), c a v < c' a v → u ≤ v := by
    simpa using exists_min_image _ id (filter_nonempty_iff.2 h_left)
  have h_ord : ∀ v ∈ S.jumpSet (i.stepBack a), v < u → c a u < c a v := fun v hv hvu ↦
    calc c a u < c' a u := hu_lt
      _ ≤ c' a v := h_anti hv hu hvu.le
      _ ≤ c a v := not_lt.1 fun hv_lt ↦ (h_min v hv hv_lt).not_gt hvu
  have h_free_raised : ∀ v : ℤ, ∀ n ∈ Ioo (raiseOrder c a u 0 v)
      (raiseOrder c a u 0 v + p ^ a), ¬(p : ℤ) ∣ n := by
    obtain rfl | ha := eq_or_ne a 0
    · simp only [mem_Ioo, pow_zero]
      omega
    · simpa [raiseOrder, ha.symm] using h_free
  have h_le_raised (l : ℕ) (v : ℤ) : c l v ≤ raiseOrder c a u l v := by
    rw [raiseOrder]
    omega
  have h_mem : ⟨u, c a u⟩ ∈ (S.jumpSet (i.stepBack a)).sigma fun v ↦ Ico (c a v) (c' a v) :=
    mem_sigma.2 ⟨hu, left_mem_Ico.2 hu_lt⟩
  rw [← add_sum_erase _ _ h_mem]
  -- The raised depth still satisfies the hypotheses, and has one step less.
  exact relLength_trans (relLength_deepConstants_raiseOrder_le hk h_free hc_ge h_ord)
    (ih _ h_mem h_free_raised (fun l v hv ↦ (hc_ge l v hv).trans (h_le_raised l v))
      (fun l hl v hv ↦ (hc'_le l hl v hv).trans (h_le_raised l v))
      (sigma_Ico_raiseOrder _ a u (c' a)))

/-- Raising the depth at one level `a` costs bounded length. Let `S` be a side on an unramified
chart `k`, `i` a letter, and `S.deepConstants i 0 c` the constants at `i` below elements of the
extension without pole and of depth `c`. Let `n j` and `r j` bound the residue degree `k.f` times
the numbers of jumps at `j` in `[-η, η]` and of all jumps, counted with multiplicity. Suppose no
multiple of `p` lies strictly between `c 0 v` and `c 0 v + p ^ a`, that `c l u ≥ -u` on the jumps at
`i.stepBack l`, and that `c' ≤ c` there for `l ≠ a`. If `c' a` is antitone on the jumps at
`i.stepBack a`, and the costs `k.cost a y = v_p(y) + 3 a` of the steps `c a u ≤ y < c' a u` add up
to at most `costAll` (plus `costLow` when `|u| ≤ η`), then the quotient of the constants of depth
`c` by those of depth `c'` has length at most
`costAll * r (i.stepBack a) + costLow * n (i.stepBack a)`. -/
lemma _root_.New.Lift.KummerChart.PairingSide.relLength_deepConstants_le (c' : ℕ → ℤ → ℤ) (hk : k.IsUnramified) {η : ℕ} {n r : Letter → ℕ}
    (hn : ∀ j : Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
    (a costAll costLow : ℕ) (h_free : ∀ v : ℤ, ∀ y ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ y)
    (hc_ge : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), -u ≤ c l u)
    (hc'_le : ∀ l : ℕ, l ≠ a → ∀ u ∈ S.jumpSet (i.stepBack l), c' l u ≤ c l u)
    (h_anti : AntitoneOn (c' a) (S.jumpSet (i.stepBack a)))
    (h_cost : ∀ u ∈ S.jumpSet (i.stepBack a),
      ∑ y ∈ Ico (c a u) (c' a u), k.cost a y ≤
        costAll + if u ∈ Icc (-η : ℤ) η then costLow else 0) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
      (costAll * r (i.stepBack a) + costLow * n (i.stepBack a) : ℕ) := by
  -- Bound the sum over the steps line by line.
  set i' : Letter := i.stepBack a
  grw [relLength_deepConstants_le_sum_cost hk h_free hc_ge hc'_le h_anti, Nat.cast_le, sum_sigma]
  calc _ ≤ ∑ u ∈ S.jumpSet i',
          (costAll + if u ∈ Icc (-η : ℤ) η then costLow else 0) * (k.f * S.jumpMultiplicity i' u) :=
        sum_le_sum fun u hu ↦ by grw [← h_cost u hu, sum_mul]
    _ = costAll * ∑ u ∈ S.jumpSet i', k.f * S.jumpMultiplicity i' u +
          costLow * ∑ u ∈ S.jumpSet i' ∩ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i' u := by
        rw [mul_sum, mul_sum, ← sum_ite_mem, ← sum_add_distrib]
        simp only [add_mul, ite_mul, zero_mul]
    _ ≤ costAll * r i' + costLow * n i' := by grw [hr, inter_subset_right, hn]

end DeepConstants

end
end
end Lift
end GoodTwists

end FewLowJumps
