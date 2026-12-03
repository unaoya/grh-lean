module

public import NumberTheory.ClassField.Analytic.PrimeNumberTheorem.Primes
public import New.Setting.Data
public import New.NumberTheory.Levels.LevelN.LevelRange

/-!
# Sparse sets of infinite places from Behrend sets

The exponents lie on an integral sphere and are ordered by the base expansion.
The resulting powers specify infinite places of class `-1`. The estimates
bound the size of the set and exclude the prescribed three-term configurations.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters

@[expose] public section

namespace New

open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- A sphere is strictly convex: if three integer vectors of equal squared length satisfy
`(α + α') v = α u + α' w` with `α, α' > 0`, they are equal. -/
lemma eq_of_add_mul_eq_of_sum_sq_eq {ι : Type*} [Fintype ι] {α α' : ℕ} {u v w : ι → ℕ}
    (hα : 0 < α) (hα' : 0 < α') (h_coord : ∀ l : ι, ((α : ℤ) + α') * v l = α * u l + α' * w l)
    (huv_sq : ∑ l : ι, u l ^ 2 = ∑ l : ι, v l ^ 2)
    (hvw_sq : ∑ l : ι, v l ^ 2 = ∑ l : ι, w l ^ 2) : u = v ∧ v = w := by
  -- the three squared lengths agree, so `α α' ∑ (u l - w l) ^ 2 = 0`
  have h_sq : ∑ l, (α * α' : ℤ) * (u l - w l : ℤ) ^ 2 = 0 := by
    zify at huv_sq hvw_sq
    calc _ = ∑ l, ((α + α') * (α * (u l : ℤ) ^ 2 + α' * (w l : ℤ) ^ 2) -
            ((α + α') * v l) ^ 2) := sum_congr rfl fun l _ ↦ by grind [h_coord l]
      _ = 0 := by
          simp only [mul_pow, sum_sub_distrib, sum_add_distrib, ← mul_sum, huv_sq, ← hvw_sq]
          ring
  obtain rfl : u = w := funext fun l ↦ by
    simpa [hα.ne', hα'.ne', sub_eq_zero] using
      (sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 h_sq l (mem_univ l)
  have h_eq : u = v := funext fun l ↦ by nlinarith [h_coord l]
  exact ⟨h_eq, h_eq.symm⟩

/-- Largest index in a bounded search, returning zero if no index matches. -/
def lastIndex (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((range (N + 1)).filter P).sup id

private lemma lastIndex_spec {N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ i ≤ N, P i) : P (lastIndex N P) := by
  obtain ⟨i, hi, hp⟩ := h
  let S := (range (N + 1)).filter P
  have hs : S.Nonempty := ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), hp⟩⟩
  have hm : lastIndex N P ∈ S := by
    simpa only [Set.image_id, Finset.mem_coe, lastIndex, S] using (sup_mem_of_nonempty (f := id) hs)
  exact (mem_filter.1 hm).2

open scoped Classical in
/-- Squared radius of a sufficiently large sphere in the digit box. -/
noncomputable def behrendRadius (n H : ℕ) : ℕ :=
  lastIndex (n * (H - 1) ^ 2) fun k ↦ (H ^ n / (n * H ^ 2) : ℝ) ≤ #(sphere n H k)

/-- Integers whose digits lie on the specified sphere. -/
noncomputable def behrendExponents (n H L : ℕ) : Finset ℕ :=
  (sphere n H (behrendRadius n H)).image (map (L * H))

/-- If `0 < L` and `(L H) ^ n ≤ o`, the specified set `S = behrendExponents n H L` contains
at least `H ^ n / (n H ^ 2)` integers in `[0, o)`. A congruence `(α + α') e₂ ≡ α e₁ + α' e₃`
modulo `o`, with `e₁, e₂, e₃ ∈ S`, `α, α' > 0` and `α + α' ≤ L`, forces `e₁ = e₂ = e₃`. -/
lemma behrendExponents_spec {n H L o : ℕ} (hL : 0 < L) (ho : (L * H) ^ n ≤ o) :
    let S := behrendExponents n H L
    (∀ e ∈ S, e < o) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #S ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  -- Take the integers whose digits in base `L * H` form a vector on a large sphere in
  -- `{0, …, H - 1} ^ n`. A congruence between three of them is an equation between digit vectors,
  -- which makes one a mean of the other two; on a sphere this forces equality.
  let k := behrendRadius n H
  have hk : (H ^ n / (n * H ^ 2) : ℝ) ≤ #(sphere n H k) := by
    classical
    apply lastIndex_spec (P := fun j ↦ (H ^ n / (n * H ^ 2) : ℝ) ≤ #(sphere n H j)) (N := n * (H - 1) ^ 2)
    obtain ⟨j, hj, h_card⟩ := exists_large_sphere_aux n H
    refine ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hj), ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rcases H.eq_zero_or_pos with rfl | hH
    · simp
    have h_sq : (H - 1) ^ 2 < H ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have h_den : n * (H - 1) ^ 2 + 1 ≤ n * H ^ 2 :=
      Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left h_sq hn)
    calc (H ^ n / (n * H ^ 2) : ℝ) ≤ H ^ n / (↑(n * (H - 1) ^ 2 : ℕ) + 1) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast h_den)
      _ ≤ #(sphere n H j) := by simpa using h_card
  -- `map (L * H) v` is the number with digits `v` in base `L * H`
  have h_lt (v : Fin n → ℕ) (hv : ∀ l : Fin n, v l < L * H) : map (L * H) v < o :=
    calc ∑ l : Fin n, v l * (L * H) ^ (l : ℕ) < (L * H) ^ n :=
          (finFunctionFinEquiv fun l : Fin n ↦ ⟨v l, hv l⟩).isLt
      _ ≤ o := ho
  have h_sphere {v : Fin n → ℕ} :
      v ∈ sphere n H k ↔ (∀ l : Fin n, v l < H) ∧ ∑ l : Fin n, v l ^ 2 = k := by
    simp [sphere, Behrend.mem_box]
  have h_digit (v : Fin n → ℕ) (hv : v ∈ sphere n H k) (l : Fin n) : v l < L * H :=
    ((h_sphere.1 hv).1 l).trans_le (Nat.le_mul_of_pos_left H hL)
  dsimp only [behrendExponents]
  rw [show behrendRadius n H = k from rfl]
  refine ⟨forall_mem_image.2 fun v hv ↦ h_lt v (h_digit v hv),
    by simpa [card_image_of_injOn (map_injOn.mono h_digit)] using hk, ?_⟩
  simp only [forall_mem_image, h_sphere]
  rintro u ⟨hu, hu_sq⟩ v ⟨hv, hv_sq⟩ w ⟨hw, hw_sq⟩ α α' hα hα' h_sum h_cong
  -- both sides of the congruence have digits below `L * H`, so they are equal digit by digit
  have h_left (l : Fin n) : ((α + α') • v) l < L * H :=
    show (α + α') * v l < L * H by nlinarith [hv l]
  have h_right (l : Fin n) : (α • u + α' • w) l < L * H :=
    show α * u l + α' * w l < L * H by nlinarith [hu l, hw l]
  have h_mean : (α + α') • v = α • u + α' • w := by
    refine map_injOn h_left h_right (Nat.ModEq.eq_of_lt_of_lt ?_ (h_lt _ h_left) (h_lt _ h_right))
    simpa only [map_add, map_nsmul, smul_eq_mul] using h_cong
  exact (eq_of_add_mul_eq_of_sum_sq_eq hα hα' (fun l ↦ mod_cast congrFun h_mean l)
    (hu_sq.trans hv_sq.symm) (hv_sq.trans hw_sq.symm)).imp (congrArg _) (congrArg _)

open CyclotomicTower.Parameters in
/-- Two-adic exponent of the base conductor. -/
def _root_.CyclotomicTower.Parameters.baseTwoExponent (P : Parameters) : ℕ := P.q₀.factorization 2

open CyclotomicTower.Parameters in
/-- The infinite places `P.Φ s` of `E = P.E s` form the group `(ℤ/q₁)ˣ`, `q₁ = P.q₁ s`;
`P.placeOfInt s ν` is the place of the residue of an integer `ν` prime to `q₁`, and `P.placeClass`
reduces a place modulo a divisor of `q₁`. The place of `g = 1 + 3 l₀ q₀`, where `q₀ = P.q₀` and
`l₀ = 3 ^ (⌊log₃ s⌋ + 4)`, has order `2 ^ s` modulo some power `2 ^ (s + v)` that divides `q₁`. -/
lemma _root_.CyclotomicTower.Parameters.baseTwoExponent_spec (P : Parameters) (s : ℕ) :
    let v := P.baseTwoExponent
    (2 ^ (s + v) ∣ P.q₁ s) ∧ ∀ hv : 2 ^ (s + v) ∣ P.q₁ s,
      orderOf (P.placeClass hv (P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ))) = 2 ^ s := by
  -- Write `q₀ = 2 ^ v u` with `u` odd and `v ≥ 2`; then `g = 1 + 2 ^ v (3 l₀ u)`.
  obtain ⟨v, u, hu, hq₀⟩ : ∃ v u : ℕ, Odd u ∧ P.q₀ = 2 ^ v * u :=
    Nat.exists_eq_two_pow_mul_odd (ne P.q₀)
  have h_four : 2 ^ 2 ∣ 2 ^ v * u := (Nat.dvd_trans (by norm_num) P.dvd_q₀).trans hq₀.dvd
  have h_two_le : 2 ≤ v := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1
    ((hu.coprime_two_left.pow_left 2).dvd_of_dvd_mul_right h_four)
  set a : ℕ := 3 * l₀ s * u with ha
  have ha_odd : Odd a := by simp [ha, l₀, Nat.odd_mul, Nat.odd_pow_iff, hu, Nat.odd_iff.2]
  have h_order : orderOf (1 + 2 ^ v * (a : ℤ) : ZMod (2 ^ (s + v))) = 2 ^ s :=
    ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two v (by omega) (by omega) a
      (mod_cast ha_odd.not_two_dvd_nat) s
  have hval : P.baseTwoExponent = v := by
    rw [baseTwoExponent, hq₀, Nat.factorization_mul (pow_ne_zero _ (by decide)) hu.pos.ne']
    simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat]
  dsimp only
  rw [hval]
  refine ⟨⟨a, by grind [towerDeg_eq]⟩, fun _ ↦ ?_⟩
  rw [← orderOf_units, P.placeClass_placeOfInt (by simp [isCoprime_one_left]), ← h_order, hq₀, ha]
  push_cast
  ring_nf

open CyclotomicTower.Parameters in
/-- Let `y` be a place whose class modulo the part of `q₁` prime to the prime `ℓ` is `± ℓ ^ i`.
Then the square of its class modulo every divisor of `q₁` prime to `ℓ` is `ℓ ^ (2 i)`. -/
lemma _root_.CyclotomicTower.Parameters.placeClass_sq_eq (P : Parameters) {s ℓ i q : ℕ} (hℓ : ℓ.Prime) {y : P.Φ s} {ε : ℤˣ}
    (hy : (P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ) y).val = (ε : ℤ) * ℓ ^ i) (hq : q ∣ P.q₁ s)
    (h_coprime : ℓ.Coprime q) : (P.placeClass hq y).val ^ 2 = (ℓ : ZMod q) ^ (2 * i) := by
  have h_dvd : q ∣ ordCompl[ℓ] (P.q₁ s) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hq (hℓ.coprime_iff_not_dvd.1 h_coprime)
  have h_val : (P.placeClass hq y).val =
      ZMod.castHom h_dvd (ZMod q) (P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ) y).val := by
    rw [Parameters.placeClass, ← ZMod.unitsMap_comp h_dvd (Nat.ordCompl_dvd (P.q₁ s) ℓ)]
    simp [Parameters.placeClass, ZMod.unitsMap_def]
  rw [h_val, hy, map_mul, map_pow, map_intCast, map_natCast, mul_pow, ← Int.cast_pow,
    Int.isUnit_sq ε.isUnit, Int.cast_one, one_mul, ← pow_mul']

/-- In a commutative group, `(g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b` forces
`(a + b) e₂ ≡ a e₁ + b e₃` modulo the order of `g`. -/
lemma modEq_orderOf_of_div_pow_eq {G : Type*} [CommGroup G] {g : G} {e₁ e₂ e₃ a b : ℕ}
    (h_eq : (g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b) :
    (a + b) * e₂ ≡ a * e₁ + b * e₃ [MOD orderOf g] := by
  refine Nat.ModEq.add_right_cancel' (e₁ * b) (pow_eq_pow_iff_modEq.1 ?_)
  rw [div_pow, div_pow, div_eq_div_iff_mul_eq_mul] at h_eq
  calc g ^ ((a + b) * e₂ + e₁ * b) = g ^ (e₃ * b + e₁ * (a + b)) := by
        simpa only [← pow_mul, ← pow_add, mul_comm e₂] using h_eq
    _ = g ^ (a * e₁ + b * e₃ + e₁ * b) := by ring_nf

open CyclotomicTower.Parameters in
/-- Places obtained by applying the Behrend exponents to the chosen generator. -/
noncomputable def _root_.CyclotomicTower.Parameters.behrendPlaces (P : Parameters) (s n H : ℕ) : Finset (P.Φ s) :=
  let g := P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ)
  (behrendExponents n H (2 * l₀ s)).image fun e ↦ P.placeOfInt s (-1) * g ^ e

open CyclotomicTower.Parameters in
/-- If `(2 l₀ H) ^ n ≤ 2 ^ s` and `2 l₀ (L + 1) < 2 ^ s`, the set `P.behrendPlaces s n H`
has at least `H ^ n / (n H ^ 2)` places of class `-1` modulo `q₀`. It is sparse for primes `ℓ ≤ L`
because it has no places `σ, τ, ρ` with `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`,
modulo the part of `q₁` prime to `ℓ`. -/
lemma _root_.CyclotomicTower.Parameters.behrendPlaces_spec (P : Parameters) {s n H L : ℕ}
    (h_room : (2 * l₀ s * H) ^ n ≤ 2 ^ s) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    let T := P.behrendPlaces s n H
    (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #T ∧
      P.IsSparse s L T := by
  -- Take the places `-g ^ e`, with `g = 1 + 3 l₀ q₀` and `e` in Behrend's set to base `2 l₀ H`.
  -- For `ℓ = 2` these have no ratio `± ℓ ^ i` modulo `3 l₀`. For odd `ℓ`, three of them in a
  -- forbidden position give a congruence between their exponents, which Behrend's set allows only
  -- if they are equal; then `ℓ ^ (2 i) ≡ 1`, which is false as `ℓ` has a large order.
  let g : P.Φ s := P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ)
  let v := P.baseTwoExponent
  obtain ⟨hv, horder⟩ := P.baseTwoExponent_spec s
  have h_order_g := horder hv
  let ψ : P.Φ s →* (ZMod (2 ^ (s + v)))ˣ := P.placeClass hv
  -- Behrend's set `S` of exponents below the order of `ψ g`, for the weights up to `2 l₀`
  let S := behrendExponents n H (2 * l₀ s)
  obtain ⟨h_lt, h_card, h_free⟩ := behrendExponents_spec (n := n) (H := H) (L := 2 * l₀ s) (o := orderOf (ψ g))
    (by linarith [mul_lt_l₀ s]) (h_room.trans h_order_g.ge)
  -- the places `-g ^ e` are distinct modulo `2 ^ (s + v)`, and `≡ -1` modulo `3 l₀ q₀`
  let place (e : ℕ) : P.Φ s := P.placeOfInt s (-1) * g ^ e
  have h_inj : Set.InjOn place S := fun e he e' he' h ↦
    pow_injOn_Iio_orderOf (x := ψ g) (h_lt e he) (h_lt e' he')
      (by simpa only [map_pow] using congrArg ψ (mul_left_cancel h))
  have h_class {q : ℕ} (hq : q ∣ P.q₁ s) (hq' : q ∣ 3 * l₀ s * P.q₀) (e : ℕ) :
      P.placeClass hq (place e) = -1 := by
    rw [Units.ext_iff, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      P.placeClass_placeOfInt isCoprime_one_left.neg_left,
      P.placeClass_placeOfInt (by simp [isCoprime_one_left]), Int.cast_natCast, Nat.cast_succ,
      (ZMod.natCast_eq_zero_iff _ q).2 hq']
    simp
  change (∀ σ ∈ S.image place, _) ∧ (H ^ n / (n * H ^ 2) : ℝ) ≤ (#(S.image place) : ℝ) ∧ P.IsSparse s L (S.image place)
  refine ⟨forall_mem_image.2 fun e _ ↦ h_class _ (dvd_mul_left P.q₀ (3 * l₀ s)) e,
    by rwa [card_image_of_injOn h_inj], ?_⟩
  rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_ratio_i, h_ratio_j⟩
  obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hσ
  obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 hτ
  obtain ⟨e₃, he₃, rfl⟩ := mem_image.1 hρ
  obtain rfl | h_odd := hℓ.eq_two_or_odd'
  · -- `ℓ = 2`: modulo `3 l₀ = 3 ^ c` the ratio is `1`, so `4 ^ i ≡ 1`; but `4` has order `l₀ > i`
    set c : ℕ := Nat.log 3 s + 5
    have h_dvd : 3 ^ c ∣ P.q₁ s := Dvd.dvd.mul_left (dvd_mul_right ..) P.q₀
    have h_dvd' : 3 ^ c ∣ 3 * l₀ s * P.q₀ := ⟨P.q₀, by rw [l₀, ← pow_succ']⟩
    have h_four : (1 + 3 : ZMod (3 ^ c)) ^ i = 1 := by
      have h_sq := P.placeClass_sq_eq hℓ h_ratio_i h_dvd (.pow_right c (by norm_num))
      norm_num [map_div, h_class h_dvd h_dvd', pow_mul] at h_sq ⊢
      exact h_sq.symm
    have h_order : orderOf (1 + 3 : ZMod (3 ^ c)) = l₀ s :=
      ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) _
    linarith [orderOf_le_of_pow_eq_one hi h_four]
  · -- `ℓ` odd: modulo `2 ^ (s + v)`, the `2 j`-th power of the first ratio and the `2 i`-th
    -- power of the second are both `ℓ ^ (2 i j)`
    have h_coprime_two (k : ℕ) : ℓ.Coprime (2 ^ k) := .pow_right _ (by simpa using h_odd)
    have h_sq_i : (ψ (place e₂ / place e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * i) :=
      P.placeClass_sq_eq hℓ h_ratio_i hv (h_coprime_two _)
    have h_sq_j : (ψ (place e₃ / place e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * j) :=
      P.placeClass_sq_eq hℓ h_ratio_j hv (h_coprime_two _)
    have h_rel : ψ (place e₂ / place e₁) ^ (2 * j) = ψ (place e₃ / place e₁) ^ (2 * i) := by
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, pow_mul _ 2, h_sq_i, h_sq_j]
      ring
    -- compare exponents of `g`: `2 j e₂ ≡ 2 (j - i) e₁ + 2 i e₃`
    obtain ⟨a, ha, rfl⟩ : ∃ a > 0, a + i = j := ⟨j - i, by omega, by omega⟩
    have h_cong : (2 * a + 2 * i) * e₂ ≡ 2 * a * e₁ + 2 * i * e₃ [MOD orderOf (ψ g)] := by
      have h_ψ (e : ℕ) : ψ (place e / place e₁) = ψ g ^ e / ψ g ^ e₁ := by
        simp only [place, mul_div_mul_left_eq_div, map_div, map_pow]
      exact modEq_orderOf_of_div_pow_eq (by rwa [← h_ψ e₂, ← h_ψ e₃, ← mul_add])
    obtain ⟨rfl, -⟩ : e₁ = e₂ ∧ e₂ = e₃ :=
      h_free e₁ he₁ e₂ he₂ e₃ he₃ (2 * a) (2 * i) (by omega) (by omega) (by omega) h_cong
    -- so `2 ^ (s + 1) ∣ ℓ ^ (2 i) - 1`, and the order of `ℓ` is too large for that
    have h_pow : (ℓ : ZMod (2 ^ (s + 1))) ^ (2 * i) = 1 := by
      simpa using (P.placeClass_sq_eq hℓ h_ratio_i P.two_pow_dvd_q₁ (h_coprime_two _)).symm
    have h_order : 2 ^ s ≤ (ℓ + 1) * (2 * i) :=
      two_pow_le_of_pow_eq_one (q := ℓ) hℓ.one_lt (by omega) (by simpa using h_pow)
    have h_small : (ℓ + 1) * (2 * i) ≤ (L + 1) * (2 * l₀ s) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h_order, h_small, hL]

open scoped Classical in
/-- Dyadic exponent setting the side length of the digit box. -/
noncomputable def sparseBoxExponent (s n : ℕ) (W : ℝ) : ℕ :=
  lastIndex s fun k ↦ (2 ^ n : ℝ) ^ k ≤ 2 ^ s / W ∧ 2 ^ s / W < (2 ^ n : ℝ) ^ (k + 1)

open CyclotomicTower.Parameters in
/-- Sparse set at the specified weight scale. -/
noncomputable def _root_.CyclotomicTower.Parameters.sparsePlaces (P : Parameters) (s n : ℕ) (W : ℝ) : Finset (P.Φ s) :=
  P.behrendPlaces s n (2 ^ sparseBoxExponent s n W)

open CyclotomicTower.Parameters in
/-- **A large sparse set of places.** The infinite places `P.Φ s` of `E = P.E s` form the group
`(ℤ/q₁)ˣ`. Let `0 < n`, `1 ≤ W ≤ 2 ^ s ≤ W ^ n`, `(2 l₀) ^ n ≤ W`, `3 l₀ n 2 ^ n ≤ W ^ 3` and
`2 l₀ (L + 1) < 2 ^ s`. The set `P.sparsePlaces s n W` has at least `towerDeg s / W ^ 6` places
of class `-1` modulo `q₀` and is sparse for the primes `ℓ ≤ L`. It has no places `σ, τ, ρ` with
`τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`, modulo the part of `q₁` prime to `ℓ`. -/
lemma _root_.CyclotomicTower.Parameters.sparsePlaces_spec (P : Parameters) {s n L : ℕ} {W : ℝ} (hn : 0 < n) (hW : 1 ≤ W)
    (h_lower : W ≤ 2 ^ s) (h_upper : 2 ^ s ≤ W ^ n) (h_room : (2 * l₀ s) ^ n ≤ W)
    (h_count : 3 * l₀ s * n * 2 ^ n ≤ W ^ 3) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    let T := P.sparsePlaces s n W
    (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s L T := by
  have hW_pos : 0 < W := one_pos.trans_le hW
  -- the side `H = 2 ^ k` of Behrend's cube has `H ^ n ≤ 2 ^ s / W < (2 H) ^ n`, so `H ≤ W`
  let k := sparseBoxExponent s n W
  obtain ⟨hk_lower, hk_upper⟩ : (2 ^ n : ℝ) ^ k ≤ 2 ^ s / W ∧ 2 ^ s / W < (2 ^ n : ℝ) ^ (k + 1) := by
    classical
    apply lastIndex_spec (N := s) (P := fun j ↦ (2 ^ n : ℝ) ^ j ≤ 2 ^ s / W ∧ 2 ^ s / W < (2 ^ n : ℝ) ^ (j + 1))
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hW_pos).2 h_lower) (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn.ne')
    have hjle : (2 : ℝ) ^ j ≤ 2 ^ s := (pow_le_pow_left₀ (by norm_num)
      (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) hn.ne') j).trans (hj.trans (div_le_self (by positivity) hW))
    exact ⟨j, (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hjle, hj, hj'⟩
  rw [pow_right_comm, le_div_iff₀ hW_pos] at hk_lower
  rw [pow_right_comm, div_lt_iff₀ hW_pos, pow_succ', mul_pow] at hk_upper
  have hH : 2 ^ k ≤ W :=
    le_of_pow_le_pow_left₀ hn.ne' hW_pos.le (by grw [← h_upper, ← hk_lower, ← hW, mul_one])
  have h_fit : (2 * l₀ s * 2 ^ k) ^ n ≤ 2 ^ s := by
    rify
    grw [mul_pow _ (2 ^ k), h_room, ← hk_lower, mul_comm]
  let T := P.sparsePlaces s n W
  obtain ⟨h_class, h_card, h_sparse⟩ := P.behrendPlaces_spec h_fit hL
  refine ⟨h_class, ?_, h_sparse⟩
  push_cast at h_card
  calc (towerDeg s : ℝ) = 3 * l₀ s * 2 ^ s := by simp [towerDeg_eq]
    _ ≤ 3 * l₀ s * (2 ^ n * (2 ^ k) ^ n * W) := by grw [hk_upper]
    _ = (2 ^ k) ^ n / (n * (2 ^ k) ^ 2) * (3 * l₀ s * n * 2 ^ n * W * (2 ^ k) ^ 2) := by field
    _ ≤ #T * (W ^ 3 * W * W ^ 2) := by
      gcongr
      exact h_card
    _ = #T * W ^ 6 := by ring

end New
