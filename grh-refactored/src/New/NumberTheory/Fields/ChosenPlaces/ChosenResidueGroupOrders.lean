module

public import Lib.Adelic.UnitaryArithmetic.CongruenceLevels
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import New.NumberTheory.Fields.WeilData
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily

/-!
# Chosen places and the product of residue group orders

The chosen places above each of the two primes have the same cardinality as the
infinite places. Their residue groups give the order bound used at the principal level.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The infinite places `D.Φ` of E are in bijection with the chosen places above the prime
p_i = `D.levelPrime i`. -/
lemma nonempty_infinitePlace_equiv_chosenPlace (i : Fin 2) : Nonempty (D.Φ ≃ D.ChosenPlace i) := by
  obtain ⟨h_norm, h_coprime⟩ := D.piM_mul_star_eq_levelPrime_mul_coprime i
  exact nonempty_infinitePlace_equiv_finPlace (levelPrime_modEq_one D i) h_norm h_coprime

/-- A chosen bijection from the infinite places of E to the chosen places above p_i. -/
def chosenEquiv : D.Φ ≃ D.ChosenPlace i := (nonempty_infinitePlace_equiv_chosenPlace i).some

/-- Starting at a specified place above `p_i`, the infinite places enumerate the chosen
places above `p_i` by selecting the prime in each conjugate pair containing `π_M`. -/
noncomputable def chosenEquivOfBase (w₀ : FinPlace D.E) (hw : ↑(D.levelPrime i) ∈ w₀.asIdeal) :
    D.Φ ≃ D.ChosenPlace i :=
  infinitePlaceEquivFinPlaceOfBase (D.levelPrime_modEq_one i)
    (D.piM_mul_star_eq_levelPrime_mul_coprime i).1
    (D.piM_mul_star_eq_levelPrime_mul_coprime i).2 w₀ hw

/-- The forward map chooses the member of the conjugate pair containing `π_M`. -/
lemma chosenEquivOfBase_apply_val (w₀ : FinPlace D.E) (hw : ↑(D.levelPrime i) ∈ w₀.asIdeal)
    (v : D.Φ) : ((chosenEquivOfBase i w₀ hw) v).val = conjugatePlaceContaining D.piM w₀ v := rfl

lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f := by
  obtain ⟨e⟩ := nonempty_infinitePlace_equiv_chosenPlace (D := D) i
  exact (card_congr e).symm

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a uniformiser at each place
that divides it. -/
lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) := by
  -- `w` lies above one of the two primes `p = D.levelPrime k`, and `D.piM * star D.piM` is `p`
  -- times a number prime to `p`.
  obtain ⟨k, -, hp_mem⟩ := (D.isChosen_iff (w := w)).1 hπ_mem
  obtain ⟨h_norm, h_coprime⟩ := D.piM_mul_star_eq_levelPrime_mul_coprime k
  exact intValuation_eq_of_mul_star (levelPrime_modEq_one D k) hp_mem h_norm h_coprime hπ_mem

/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`New.Data.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin (D.r * D.t)) (ResField (D.chosenPlace x)))
  deriving NeZero

/-- The norms `w.q` of the chosen places `w` above p₀ and p₁ have product M^f, where
M = `D.M` = p₀ p₁ and f = `D.f` is the number of infinite places of E. -/
lemma prod_q_chosenPlace : ∏ x : (i : Fin 2) × D.ChosenPlace i,
  (D.chosenPlace x).q = D.M ^ D.f := by
  -- There are `f` chosen places above p_i, each of norm p_i.
  have h_norm (i : Fin 2) (w : D.ChosenPlace i) : w.val.q = D.levelPrime i :=
    D.q_eq_levelPrime w.property.right
  simp [chosenPlace, Fintype.prod_sigma, h_norm, card_chosenPlace, Data.M, mul_pow]

/-- At a chosen place `w` above the prime p_i = `D.levelPrime i`, the group GL_l over the residue
field at `w` has the same order as GL_l over the field with p_i elements. -/
lemma card_GL_resField_eq_card_GL_zmod (w : D.ChosenPlace i) (l : ℕ) :
    Nat.card (GL (Fin l) (ResField w.val)) = Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) := by
  let e := D.levelPrimeResidueEquiv w.property.right
  exact Nat.card_congr (Units.mapEquiv e.symm.mapMatrix.toMulEquiv).toEquiv

variable (D) in
/-- The product of the groups GL_l(𝔽_w) over the chosen places w above p₀ and p₁ has order
∏_i |GL_l(𝔽_{p_i})|^f, where p_i = `D.levelPrime i` and f is the number of infinite places of E:
there are f chosen places above each p_i. -/
lemma card_pi_GL_chosenPlace (l : ℕ) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x))) =
      ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f :=
  calc Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x)))
      = ∏ i : Fin 2, ∏ w : D.ChosenPlace i, Nat.card (GL (Fin l) (ResField w.val)) :=
        Nat.card_pi.trans (Fintype.prod_sigma _)
    _ = ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f := by
        simp only [card_GL_resField_eq_card_GL_zmod, prod_const, card_univ, card_chosenPlace]

/-- Of a place `w` above the prime `D.levelPrime i` and its conjugate, exactly one is chosen. -/
lemma isChosen_star_iff {i : Fin 2} {w : FinPlace D.E} (hw : ↑(D.levelPrime i) ∈ w.asIdeal) :
    D.IsChosen (star w) ↔ ¬D.IsChosen w := by
  obtain ⟨h_norm, h_coprime⟩ := D.piM_mul_star_eq_levelPrime_mul_coprime i
  exact star_mem_iff_notMem (levelPrime_modEq_one D i) hw h_norm h_coprime

/-- For a finite index type `n` with at most `D.r * D.t` elements, the order of the product of the
groups `GL n (ResField w)`, over the chosen places w above `D.levelPrime 0` and `D.levelPrime 1`,
divides `D.chosenGroupOrder`. -/
lemma card_GL_dvd_chosenGroupOrder (hn : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x))) ∣
      D.chosenGroupOrder := by
  -- `g ↦ diag (g, 1)` embeds `GL n` in `GL (Fin (r * t))` at every chosen place.
  obtain ⟨u⟩ : Nonempty (n ↪ Fin (D.r * D.t)) := nonempty_of_card_le (by simpa)
  exact card_dvd_of_injective (.piMap fun _ ↦ extendGL u) (.piMap fun _ ↦ extendGL_injective u)

/-- The chosen places, indexed by the pairs (i, w) with w a chosen place above p_i, are pairwise
distinct, and none is the conjugate of one of them. -/
instance isConjApart_chosenPlace : IsConjApart D.chosenPlace where
  injective := by
    -- The norm of a chosen place above p_i is p_i, so the place determines `i`.
    rintro ⟨i, w, hw, hw_mem⟩ ⟨i', w', hw', hw'_mem⟩ (rfl : w = w')
    obtain rfl : i = i' :=
      D.levelPrime_injective ((D.q_eq_levelPrime hw_mem).symm.trans (D.q_eq_levelPrime hw'_mem))
    rfl
  star_ne := by
    -- The conjugate of a chosen place is not chosen.
    rintro ⟨i, w, hw, hw_mem⟩ ⟨i', w', hw', hw'_mem⟩ (rfl : star w = w')
    exact (D.isChosen_star_iff hw_mem).1 hw' hw

/-- The places `D.chosenPlace x`, for x = (i, w) with w a chosen place above p_i, are exactly the
chosen places. -/
lemma range_chosenPlace : Set.range D.chosenPlace = {w : FinPlace D.E | D.IsChosen w} := by
  ext w
  rw [Set.mem_ofPred, isChosen_iff]
  refine ⟨?_, fun ⟨i, hw⟩ ↦ ⟨⟨i, w, hw⟩, rfl⟩⟩
  rintro ⟨⟨i, w, hw⟩, rfl⟩
  exact ⟨i, hw⟩

/-! ### The residue characters, and size bounds -/

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) := by
  obtain ⟨i, -, hw_mem⟩ := D.isChosen_iff.1 hw
  exact fun hw_star ↦ (isChosen_star_iff hw_mem).1 hw_star hw

/-- The character `D.chiMLocal w` of the residue field at `w` is trivial unless `w` is chosen, and
then it has order `P.q₂ D.towerExp = (P.q₀ * P.d) ^ (D.towerExp + 6)`, which exceeds `8 * D.m`. For
an integer `n` with `n ≠ 0` and `|n| ≤ 8 * D.m`, where `D.m` is the number of lifts, its `n`-th
power is nontrivial exactly when `w` is chosen. -/
lemma chiMLocal_zpow_ne_one_iff_isChosen (n : ℤ) (hn_ne : n ≠ 0) (hn_le : n.natAbs ≤ 8 * D.m)
    (w : FinPlace D.E) : (D.chiMLocal ^ n) w ≠ 1 ↔ D.IsChosen w := by
  by_cases hw : D.IsChosen w
  · -- `D.chiMLocal w` has order `q₂`, a multiple of `q₁ d > 8 m ≥ |n|`.
    have h_size : 8 * D.m < P.q₁ D.towerExp * P.d := D.nat_lt_of_hasLogBound
    have h_not : ¬P.q₂ D.towerExp ∣ n.natAbs := fun h_dvd ↦
      Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 hn_ne) (hn_le.trans_lt h_size)
        (q₁_mul_d_dvd_q₂.trans h_dvd)
    have h_ne : D.chiMLocal w ^ n ≠ 1 := by
      rwa [Ne, ← orderOf_dvd_iff_zpow_eq_one, D.orderOf_chiMLocal hw, Int.natCast_dvd]
    exact iff_of_true h_ne hw
  · simp [hw]

variable (D) in
/-- The logarithm of `D.chosenGroupOrder` is at most `D.x ^ 32`, where `D.x = exp D.logX` is a scale
of the data `D`. -/
lemma log_chosenGroupOrder_le : log D.chosenGroupOrder ≤ D.x ^ 32 := by
  -- `GL n` over a field with `q` elements has at most `q ^ n²` elements.
  have h_order : D.chosenGroupOrder ≤ D.M ^ ((D.r * D.t) ^ 2 * D.f) :=
    calc _ = ∏ i : Fin 2, Nat.card (GL (Fin (D.r * D.t)) (ZMod (D.levelPrime i))) ^ D.f :=
          D.card_pi_GL_chosenPlace (D.r * D.t)
      _ ≤ ∏ i : Fin 2, (D.levelPrime i ^ (D.r * D.t) ^ 2) ^ D.f := by
          gcongr with i
          simpa using card_GL_le (n := Fin (D.r * D.t)) (ZMod (D.levelPrime i))
      _ = D.M ^ ((D.r * D.t) ^ 2 * D.f) := by
          simp only [← pow_mul, Fin.prod_univ_two, Data.M, mul_pow (D.levelPrime 0)]
  calc log D.chosenGroupOrder ≤ log (D.M ^ ((D.r * D.t) ^ 2 * D.f) : ℕ) :=
        log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 h_order)
    _ = (D.r * D.t) ^ 2 * D.f * log D.M := by simp
    _ ≤ exp (32 * D.logX) := D.le_of_hasLogBound
    _ = D.x ^ 32 := exp_nat_mul D.logX 32

/-- The bound `log chosenGroupOrder ≤ D.x ^ 32 = exp (32 * D.logX)`, as a logarithmic upper
bound. -/
instance : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) :=
  hasLogUpper_of_le_of_nonneg D.log_chosenGroupOrder_le (log_natCast_nonneg _)

end New.Data

end
