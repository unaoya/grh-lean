module

public import KeyTheorems.HeckeColength.General.RootSubgroups
public import KeyTheorems.HeckeColength.Setting.TwistingData
public import Foundations.PowerSeries.NumberTheory.Polynomials.WeightedPolynomialFiltrations -- shake: keep

/-!
# Substitution data along a root

The two root coordinates determine the variables and their weights.

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open FormalSeries MatrixAlgebra SchurModule

@[expose] public section



namespace HeckeColength

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

/-! ### One root and one letter -/

section Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]
  (T : FrobeniusCycle N W R) {a a' : Fin k}

/-- A root `(a, a')` of `GL_k` and a letter `i`, the data at which a defect is measured. -/
structure FrobeniusCycle.RootAt (T : FrobeniusCycle N W R) (k : ℕ) where
  /-- The letter `i`. -/
  letter : ZMod N
  /-- The index `a`. -/
  fst : Fin k
  /-- The index `a'`. -/
  snd : Fin k
  /-- The two indices differ. -/
  ne : fst ≠ snd

namespace FrobeniusCycle.RootAt

variable {T} (D : T.RootAt k) {s : ZMod N} {z : Fin k × ZMod N}

/-- The variable `X_s`: index `a` at even and `a'` at odd letters `s`. -/
def varX (s : ZMod N) : Fin k × ZMod N := T.rootVar D.snd D.fst s

/-- The variable `Y_s`: index `a'` at even and `a` at odd letters `s`. -/
def varY (s : ZMod N) : Fin k × ZMod N := T.rootVar D.fst D.snd s

/-- The variables whose index is neither `a` nor `a'`. -/
def IsFixed (z : Fin k × ZMod N) : Prop := z.1 ≠ D.fst ∧ z.1 ≠ D.snd

/-- The permutation of the variables that swaps `X_s` and `Y_s` in each letter. -/
def swapVar (z : Fin k × ZMod N) : Fin k × ZMod N := (Equiv.swap D.fst D.snd z.1, z.2)

/-- The map of variables that sends `Y_i` to `X_i` and fixes the others. -/
def merge (z : Fin k × ZMod N) : Fin k × ZMod N :=
  if z = D.varY D.letter then D.varX D.letter else z

/-- The sign at `Y_s`: `-1` if `s` has the parity of `i = D.letter` and `1` otherwise. It is `0` at
the other variables. The parity of a letter is its mark `T.isEven` in the twisting data, which
alternates from `s` to `s + 1`. -/
def sign (z : Fin k × ZMod N) : ℤ :=
  if z = D.varY z.2 then if T.isEven z.2 = T.isEven D.letter then -1 else 1 else 0

/-- The number `q = P ^ N` of residue classes of `W`, as a constant whose casts `simp` keeps. -/
def card (_ : T.RootAt k) : ℕ := T.q

/-- The power `P_s = P ^ (s - i)`, with `s - i` read in `[0, N)`. -/
def frobPower (s : ZMod N) : ℕ := T.P ^ (s - D.letter).val

/-- The weights `q P_s` at `X_s` and `0` at the other variables, where `q = D.card` and
`P_s = D.frobPower s`. Under the hypotheses of `HasBoundedIncrements.weight_zeroOrder_mul_card_le`,
the weight of the exponent `α` bounds the degree in `t` of the auxiliary polynomial: the coefficient
`D.mergedCoeff α` after the substitution `D.mainSubst - D.crossSubst`, modulo `w ^ (l + 1)`. -/
def poleOrder (z : Fin k × ZMod N) : ℕ := if z = D.varX z.2 then D.card * D.frobPower z.2 else 0

/-- The weights `q = D.card` at `Y_i`, `P_s = D.frobPower s` at `Y_s` for `s ≠ i`, and `0` at the
other variables, where `i = D.letter`. Under the hypotheses of
`HasBoundedIncrements.weight_zeroOrder_mul_card_le`, the weight of the exponent `α` bounds from
below the order of vanishing of the auxiliary polynomial (see `poleOrder`) at the points
`t = ι_i(r)`, `r ∈ W`. -/
def zeroOrder (z : Fin k × ZMod N) : ℕ :=
  if z = D.varY z.2 then if z.2 = D.letter then D.card else D.frobPower z.2 else 0

/-- The sign of `Y_s` at both `X_s` and `Y_s` for `s ≠ i`, and `0` at the other variables. -/
def crossSign (z : Fin k × ZMod N) : R :=
  if z.2 = D.letter then 0 else D.sign z + D.sign (D.swapVar z)

lemma cast_card_pos [NeZero N] : (0 : ℝ) < D.card := by simpa [card] using one_pos.trans T.one_lt_q

@[simp] lemma varX_snd : (D.varX s).2 = s := rfl

@[simp] lemma varY_snd : (D.varY s).2 = s := rfl

@[simp] lemma varX_ne_varY (s t : ZMod N) : D.varX s ≠ D.varY t := by
  grind [varX, varY, rootVar, D.ne]

@[simp] lemma varY_ne_varX (s t : ZMod N) : D.varY s ≠ D.varX t := (D.varX_ne_varY t s).symm

@[simp] lemma varY_inj {t : ZMod N} : D.varY s = D.varY t ↔ s = t :=
  ⟨congrArg Prod.snd, congrArg D.varY⟩

@[simp] lemma swapVar_varX : D.swapVar (D.varX s) = D.varY s := by
  grind [swapVar, varX, varY, rootVar]

@[simp] lemma swapVar_varY : D.swapVar (D.varY s) = D.varX s := by
  grind [swapVar, varX, varY, rootVar]

/-- Every variable is `Y_i`, `X_i`, some `Y_s` or `X_s` with `s ≠ i`, or lies off the root. -/
lemma var_cases (z : Fin k × ZMod N) : z = D.varY D.letter ∨ z = D.varX D.letter ∨
    (∃ s : ZMod N, s ≠ D.letter ∧ (z = D.varY s ∨ z = D.varX s)) ∨ D.IsFixed z := by
  have h_letter : z = D.varY z.2 ∨ z = D.varX z.2 ∨ D.IsFixed z := by
    grind [varX, varY, rootVar, IsFixed]
  grind

@[simp] lemma sign_varX : D.sign (D.varX s) = 0 := by simp [sign]

@[simp] lemma sign_varY_letter : D.sign (D.varY D.letter) = -1 := by simp [sign]

lemma sign_varY_eq_one_or_neg_one (s : ZMod N) :
    D.sign (D.varY s) = 1 ∨ D.sign (D.varY s) = -1 := by
  grind [sign, varY_snd]

@[simp] lemma frobPower_letter : D.frobPower D.letter = 1 := by simp [frobPower]

@[simp] lemma merge_varX : D.merge (D.varX s) = D.varX s := by simp [merge]

@[simp] lemma merge_varY :
    D.merge (D.varY s) = if s = D.letter then D.varX D.letter else D.varY s := by simp [merge]

@[simp] lemma poleOrder_varX : D.poleOrder (D.varX s) = D.card * D.frobPower s := by
  simp [poleOrder]

@[simp] lemma poleOrder_varY : D.poleOrder (D.varY s) = 0 := by simp [poleOrder]

@[simp] lemma zeroOrder_varX : D.zeroOrder (D.varX s) = 0 := by simp [zeroOrder]

@[simp] lemma zeroOrder_varY :
    D.zeroOrder (D.varY s) = if s = D.letter then D.card else D.frobPower s := ite_eq_left rfl

@[simp] lemma crossSign_varX : D.crossSign (D.varX s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by simp [crossSign]

@[simp] lemma crossSign_varY : D.crossSign (D.varY s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by simp [crossSign]

namespace IsFixed

variable {D}

lemma ne_varX (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varX s := by grind [varX, rootVar, IsFixed]

lemma ne_varY (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varY s := by grind [varY, rootVar, IsFixed]

lemma swapVar_eq (hz : D.IsFixed z) : D.swapVar z = z := by grind [swapVar, IsFixed]

lemma merge_eq (hz : D.IsFixed z) : D.merge z = z := ite_eq_right (hz.ne_varY D.letter)

lemma sign_eq_zero (hz : D.IsFixed z) : D.sign z = 0 := ite_eq_right (hz.ne_varY z.2)

lemma poleOrder_eq_zero (hz : D.IsFixed z) : D.poleOrder z = 0 := ite_eq_right (hz.ne_varX z.2)

lemma zeroOrder_eq_zero (hz : D.IsFixed z) : D.zeroOrder z = 0 := ite_eq_right (hz.ne_varY z.2)

lemma crossSign_eq_zero (hz : D.IsFixed z) : D.crossSign z = 0 := by
  simp [crossSign, hz.swapVar_eq, hz.sign_eq_zero]

end IsFixed

end FrobeniusCycle.RootAt

end Root

namespace FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]

/-- Let `D` consist of two distinct indices `D.fst`, `D.snd` in `Fin k` and a letter. Let the
variable `z = (b, s)` lie off the root. Then the maps of variables `D.swapVar` and `D.merge` fix
`z`, and the signs `D.sign`, `D.crossSign` and the weights `D.poleOrder`, `D.zeroOrder` vanish at
`z`. -/
lemma IsFixed.swapVar_merge_eq_self_and_weights_eq_zero {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {z : Fin k × ZMod N} (hz : D.IsFixed z) :
    D.swapVar z = z ∧
    D.merge z = z ∧
    D.sign z = 0 ∧
    D.poleOrder z = 0 ∧
    D.zeroOrder z = 0 ∧
    D.crossSign z = 0 :=
  ⟨hz.swapVar_eq, hz.merge_eq, hz.sign_eq_zero, hz.poleOrder_eq_zero, hz.zeroOrder_eq_zero,
    hz.crossSign_eq_zero⟩

/-- The defect weight `T.defectWeight D.letter D.fst D.snd z` of a variable `z` equals
`(D.zeroOrder z - D.poleOrder z / q) / (q - 1)` with `q = D.card`. Summing, the defect of an
exponent is `(ν - ν') / (q - 1)`, where `ν` is its weight for `D.zeroOrder` and `q ν'` its weight
for `D.poleOrder`. -/
lemma defectWeight_eq [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    T.defectWeight D.letter D.fst D.snd z =
      (D.zeroOrder z - D.poleOrder z / D.card) / (D.card - 1) := by
  change ((if z = D.varY z.2 then (T.P : ℝ) ^ (1 + (z.2 - 1 - D.letter).val) else 0) -
    if z = D.varX z.2 then (T.P : ℝ) ^ (z.2 - D.letter).val else 0) / (D.card - 1) = _
  rw [ZMod.one_add_val_sub_one_sub, zeroOrder, poleOrder]
  congr 1
  split_ifs <;> simp [card, frobPower, T.prime.ne_zero]

/-- The matrix `!![0, 1; -1, x]` in the rows and columns `a`, `a'`, with `x = -r` if `i` is even and
`x = r` otherwise, written as a transposition times a transvection times the diagonal matrix with
`-1` at `a`. It relates the point at infinity of the projective line to the finite point with the
affine coordinate `ι_i(r)`. -/
def swapTransvection {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) : GL (Fin k) W :=
  .swap W D.fst D.snd * transvectionGL D.ne (if T.isEven D.letter then -r else r) *
    diagGL (Function.update 1 D.fst (-1))

/-- The sign `-1` at the variables with index `a`, and `1` at the other variables. -/
def moveSign {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) : ℤ :=
  if z.1 = D.fst then -1 else 1

/-- Let `T : FrobeniusCycle N W R` give each letter `s ∈ ℤ/N` a parity `T.isEven s`, and let
`D : T.RootAt k` consist of two distinct indices `a = D.fst`, `a' = D.snd` below `k` and a letter
`i = D.letter`. The matrix `D.swapTransvection r`, which is `!![0, 1; -1, x]` in the rows and
columns `a`, `a'` with `x = -r` for even `i` and `x = r` for odd `i`, lies in `SL₂(W)` placed there
(`rootSL`): its three factors, the transposition of `a` and `a'`, the transvection by `x` and the
diagonal matrix with `-1` at `a`, agree with the identity elsewhere and have determinants
`-1`, `1`, `-1`. -/
lemma swapTransvection_mem_rootSL {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) :
    D.swapTransvection r ∈ rootSL W D.fst D.snd := by
  refine ⟨mul_mem (mul_mem (fun i j hij ↦ ?_) fun i j hij ↦ ?_) fun i j hij ↦ ?_, Units.ext ?_⟩
  · have h_swap : Equiv.swap D.fst D.snd i = j ↔ i = j := by grind
    simp [swap, one_apply, h_swap]
  · have h_off : ¬(D.fst = i ∧ D.snd = j) := by grind
    simp [transvection, one_apply, Matrix.single, h_off]
  · obtain rfl | h_ne := eq_or_ne i j
    · simp [show i ≠ D.fst by tauto]
    · simp [h_ne]
  · change (D.swapTransvection r).val.det = 1
    have h_diag : (diagGL (Function.update 1 D.fst (-1)) : GL (Fin k) W).val.det = -1 := by
      simp [← Units.coe_prod, Finset.prod_update_of_mem]
    rw [swapTransvection, Units.val_mul, det_mul, h_diag]
    simp [swap, det_permutation, Equiv.Perm.sign_swap D.ne, transvectionGL,
      det_transvection_of_ne _ _ D.ne]

/-- The action of the matrix `D.swapTransvection r` on the variable `z = (b, s)` with index
`b : Fin k` and letter `s : ZMod N`. Let `a = D.fst` and `a' = D.snd`. The variable
`X_s = D.varX s` is `(a, s)` for even and `(a', s)` for odd `s`, and `Y_s = D.varY s` is the other
of the two; `D.swapVar` swaps them and fixes all other variables. Up to the sign `D.moveSign z`,
which is `-1` if `b = a` and `1` otherwise, the matrix sends `X_s` to `Y_s`, sends `Y_s` to
`X_s + ε_s ι_s(r) Y_s` and fixes the other variables. Here `ι_s = T.embedding s : W → R`, and
`ε_s = D.sign Y_s` is `-1` if `s` has the parity of the letter `D.letter` and `1` otherwise;
`D.sign` is `0` at the variables other than the `Y_s`. -/
lemma polyAction_swapTransvection_X [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W)
    (z : Fin k × ZMod N) :
    T.polyAction (D.swapTransvection r) (X z) =
      D.moveSign z • (X (D.swapVar z) + C (D.sign z * T.embedding z.2 r) * X (D.varY z.2)) := by
  set x : W := if T.isEven D.letter then -r else r with hx
  -- The diagonal factor is its own inverse transpose, so it gives the same sign at all letters.
  let d : GL (Fin k) W := diagGL (Function.update 1 D.fst (-1))
  have h_diag : T.polyAction d (X z) = D.moveSign z • X z := by
    rw [polyAction_X, letterMatrix_apply, ← map_inv, ← Function.update_inv, inv_one, inv_neg_one]
    simp [d, moveSign, diagonal_apply, Function.update_apply, apply_ite Units.val,
      apply_ite (T.embedding _), apply_ite C]
  -- Read the column of `z` in the matrix of the letter, for both parities of `z.2` and of
  -- `D.letter`.
  let M : Matrix (Fin k) (Fin k) W :=
    if T.isEven z.2 then transvection D.fst D.snd x else (transvection D.fst D.snd (-x))ᵀ
  have h_column : T.polyAction (.swap W D.fst D.snd * transvectionGL D.ne x) (X z) =
      ∑ b : Fin k, C (T.embedding z.2 (M b z.1)) * X (Equiv.swap D.fst D.snd b, z.2) := by
    simp [M, polyAction_X, letterMatrix_apply, transvectionGL, swap,
      GeneralLinearGroup.swap, Equiv.swap_apply_eq_iff]
  -- Off the diagonal, the column of `z` has only the entry `D.sign z * r`, in the row of `X_s`.
  have h_entry (b : Fin k) : M b z.1 =
      (if b = z.1 then 1 else 0) + if (b, z.2) = D.varX z.2 then D.sign z * r else 0 := by
    cases h_letter : T.isEven D.letter <;> cases h_z : T.isEven z.2 <;>
      simp [M, hx, h_letter, h_z, sign, varX, varY, rootVar, transvection, one_apply,
        Matrix.single, Prod.ext_iff, ← ite_and, and_comm, eq_comm]
  rw [swapTransvection, map_mul, AlgHom.mul_apply, h_diag, map_zsmul, h_column, ← swapVar_varX,
    swapVar,
    swapVar]
  simp [h_entry, Prod.ext_iff, add_mul, apply_ite (T.embedding _), apply_ite C,
    Finset.sum_add_distrib]

/-- The weights `c` of the variables rise from `X_s` to `Y_s` by an amount in `[1 / 2, 1]`. -/
def HasBoundedIncrements {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) :
    Prop :=
  ∀ s : ZMod N, c (D.varY s) - c (D.varX s) ∈ Set.Icc 2⁻¹ 1

/-- The slope `ρ = (c Y_i - c X_i) / q` of weights `c` of the variables, where `i = D.letter` and
`q = D.card`. The variable `t` of the auxiliary polynomial weighs `-ρ` in the expansion at infinity
and `ρ` in the expansion at a finite point, after the shift `t ↦ t + ι_i(r)`. -/
noncomputable def slope {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) : ℝ :=
  (c (D.varY D.letter) - c (D.varX D.letter)) / D.card

lemma card_mul_slope [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} :
    D.card * D.slope c = c (D.varY D.letter) - c (D.varX D.letter) :=
  mul_div_cancel₀ _ D.cast_card_pos.ne'

lemma HasBoundedIncrements.slope_pos [NeZero N] {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) : 0 < D.slope c :=
  div_pos (by linarith [(hc D.letter).1]) D.cast_card_pos

/-- If the steps of `c` lie in `[1 / 2, 1]`, then `P_s` times the slope is at most `1 / 5`, because
`5 P_s ≤ q`. -/
lemma HasBoundedIncrements.frobPower_mul_slope_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (s : ZMod N) :
    D.frobPower s * D.slope c ≤ 1 / 5 := by
  have h_power : (5 * D.frobPower s : ℝ) ≤ D.card := mod_cast T.five_mul_P_pow_le_q (s - D.letter)
  have h_step : D.card * D.slope c ≤ 1 := card_mul_slope.trans_le (hc D.letter).2
  nlinarith [hc.slope_pos]

/-- If the steps of `c` lie in `[1 / 2, 1]` and `s ≠ D.letter`, then `q P_s` times the slope is at
least `2`, because `P_s ≥ 5`. -/
lemma HasBoundedIncrements.two_le_card_mul_frobPower_mul_slope [NeZero N] {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {s : ZMod N} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    (hs : s ≠ D.letter) :
    2 ≤ D.card * D.frobPower s * D.slope c := by
  have h_power : (5 : ℝ) ≤ D.frobPower s :=
    mod_cast T.five_le_P.trans (le_self_pow (by simpa [sub_eq_zero]) _)
  have h_step : (2⁻¹ : ℝ) ≤ D.card * D.slope c := (hc D.letter).1.trans_eq card_mul_slope.symm
  nlinarith

end FrobeniusCycle.RootAt

end HeckeColength

end
