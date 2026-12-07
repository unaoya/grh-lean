module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound

/-! # LogBound -/

/-! ## 対数の大きさの道具 -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- A bound on the size of the real `F` on a logarithmic scale: the upper bound `|F| ≤ exp l` if `u`
is `true` (see `hasLogUpper_iff`), the lower bound `exp l ≤ F` if `u` is `false` (see
`hasLogLower_iff`). An instance for general `u` gives both bounds; the exponent `if u then a else b`
is `a` in the upper bound and `b` in the lower bound. The inequality does not depend on `D`; the
argument lets instances and default proofs use the data. -/
class HasLogBound (D : AdmissibleData P) (u : Bool) (F : ℝ) (l : outParam ℝ) where
  /-- The upper bound `|F| ≤ exp l` if `u` is `true`, the lower bound `exp l ≤ F` otherwise. -/
  out : if u then |F| ≤ exp l else exp l ≤ F

attribute [grind! .] le_constantBound

/-- The upper bound `|F| ≤ exp l`; see `hasLogUpper_iff`. -/
abbrev HasLogUpper : ℝ → outParam ℝ → Prop := D.HasLogBound true

/-- The lower bound `exp l ≤ F`; see `hasLogLower_iff`. -/
abbrev HasLogLower : ℝ → outParam ℝ → Prop := D.HasLogBound false

/-- `l` is an upper exponent of `F` if and only if `|F| ≤ exp l`. -/
lemma hasLogUpper_iff : D.HasLogUpper F l ↔ |F| ≤ exp l :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `l` is a lower exponent of `F` if and only if `exp l ≤ F`. -/
lemma hasLogLower_iff : D.HasLogLower F l ↔ exp l ≤ F :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- A number with a lower bound `exp l` is positive. -/
lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F :=
  (exp_pos l).trans_le (D.hasLogLower_iff.1 inferInstance)

section

variable {D}

/-- Let `G ≤ F ≤ H` with `exp l ≤ G` and `|H| ≤ exp l'`. The Boolean `u` selects the bound. If `u`
is `true` and `l' ≤ c`, then `c` is an upper exponent of `F`. If `u` is `false` and `c ≤ l`, then
`c` is a lower exponent of `F`. -/
lemma HasLogBound.of_mem_Icc {F l l' c : ℝ} {u : Bool} (G H : ℝ)
    [D.HasLogLower G l] [D.HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound D u F c := by
  obtain ⟨hG, hH⟩ : G ≤ F ∧ F ≤ H := h_mem
  have h_lower : exp l ≤ F := (D.hasLogLower_iff.1 inferInstance).trans hG
  have h_upper : F ≤ exp l' :=
    hH.trans ((le_abs_self H).trans (D.hasLogUpper_iff.1 inferInstance))
  cases u
  · exact D.hasLogLower_iff.2 ((exp_le_exp.2 h_exp).trans h_lower)
  · have h_abs : |F| = F := abs_of_pos ((exp_pos l).trans_le h_lower)
    exact D.hasLogUpper_iff.2 (h_abs.trans_le (h_upper.trans (exp_le_exp.2 h_exp)))

/-- Let `exp l ≤ F` and `|F| ≤ exp l'`. If `u` is `true` and `l' ≤ c`, then `|F| ≤ exp c`. If `u` is
`false` and `c ≤ l`, then `exp c ≤ F`. -/
lemma HasLogBound.of_lower_of_upper {F l l' c : ℝ} {u : Bool}
    [D.HasLogLower F l] [D.HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound D u F c :=
  .of_mem_Icc F F ⟨le_rfl, le_rfl⟩ h_exp

/-- A non-zero natural number `A` lies between `exp 0` and `exp A`. -/
instance (priority := low) hasLogBound_natCast [NeZero A] :
    HasLogBound D u A (if u then A else 0) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    simpa using NeZero.one_le (n := A)
  · refine D.hasLogUpper_iff.2 ?_
    have h_le : (A : ℝ) + 1 ≤ exp A := add_one_le_exp A
    rw [abs_of_nonneg A.cast_nonneg, ite_eq_left rfl]
    linarith

/-- A numeral `A ≥ 2` lies between `exp 0` and `exp A`. -/
instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (if u then ofNat(A) else 0) :=
  hasLogBound_natCast

/-- The exponent of `1` is `0`, in both directions. -/
instance : HasLogBound D u 1 0 := ⟨by cases u <;> simp⟩

/-- The exponent of `exp c` is `c`, in both directions. -/
instance : HasLogBound D u (Real.exp c) c := ⟨by cases u <;> simp⟩

variable [HasLogBound D u F l]

/-- Exponents are multiplied by `A` under taking `A`-th powers. -/
instance : HasLogBound D u (F ^ A) (A * l) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos l).le (D.hasLogLower_iff.1 inferInstance) A
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_nat_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg F) (D.hasLogUpper_iff.1 inferInstance) A

/-- Exponents are halved under taking square roots. -/
instance : HasLogBound D u √F (l / 2) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_half]
    exact sqrt_le_sqrt (D.hasLogLower_iff.1 inferInstance)
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_half, abs_of_nonneg (sqrt_nonneg F)]
    exact sqrt_le_sqrt ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

variable [HasLogBound D u G l']

/-- Exponents of the same kind add under products: if `l` is an exponent of `F` and `l'` one of `G`,
then `l + l'` is an exponent of `F * G`. -/
instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    rw [exp_add]
    exact mul_le_mul hF hG (exp_pos l').le ((exp_pos l).le.trans hF)
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    rw [exp_add, abs_mul]
    exact mul_le_mul hF hG (abs_nonneg G) (exp_pos l).le

/-- For sums, the larger of the two exponents is a lower exponent of `F + G`, and that exponent plus
`1` is an upper exponent of `F + G`. -/
instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + if u then 1 else 0) := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    simp only [Bool.false_eq_true, ite_false, add_zero]
    calc exp (max l l') = max (exp l) (exp l') := exp_monotone.map_max
      _ ≤ exp l + exp l' := max_le_add_of_nonneg (exp_pos l).le (exp_pos l').le
      _ ≤ F + G := add_le_add hF hG
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    simp only [ite_true]
    calc |F + G| ≤ |F| + |G| := abs_add_le F G
      _ ≤ exp (max l l') + exp (max l l') :=
        add_le_add (hF.trans (exp_le_exp.2 (le_max_left l l')))
          (hG.trans (exp_le_exp.2 (le_max_right l l')))
      _ = exp (max l l') * 2 := (mul_two _).symm
      _ ≤ exp (max l l') * exp 1 := by gcongr; exact exp_one_gt_two.le
      _ = exp (max l l' + 1) := (exp_add (max l l') 1).symm

/-- The negative of a lower exponent of `F` is an upper exponent of `F⁻¹`. -/
instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by
  refine D.hasLogUpper_iff.2 ?_
  rw [abs_of_pos (inv_pos.2 (HasLogBound.pos D)), exp_neg]
  exact inv_anti₀ (exp_pos l) (D.hasLogLower_iff.1 inferInstance)

/-- The negative of an upper exponent of a positive `F` is a lower exponent of `F⁻¹`. -/
instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by
  refine D.hasLogLower_iff.2 ?_
  rw [exp_neg]
  exact inv_anti₀ (HasLogBound.pos D) ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

/-- An exponent of `F` plus one of `G⁻¹` is one of `F / G`. -/
instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := hasLogBound_mul

/-- An exponent of the real product of `A` and `B` is one of the cast of `A * B`. -/
instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

/-- An exponent of the real sum of `A` and `B` is one of the cast of `A + B`. -/
instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

/-- An exponent of the real power `A ^ B` is one of the cast of `A ^ B`. -/
instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

/-- Let `l` be an exponent of `F` of kind `u` (the instance `HasLogBound D u F l` among the
variables) and `c` an upper exponent of `|F| + 1`. Then `⌈F⌉₊` has the upper exponent `c` if `u` is
`true`, and the lower exponent `l` otherwise. -/
instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (if u then c else l) := by
  grind [HasLogBound, one_le_cast, ceil_lt_add_one, le_ceil, ceil_eq_zero]

/-- If `|F| ≤ exp l` and `|G| ≤ F`, then `|G| ≤ exp l`: an upper exponent of `F` is one of `G`. -/
lemma hasLogUpper_of_abs_le [D.HasLogUpper F l] (hGF : |G| ≤ F) : D.HasLogUpper G l :=
  D.hasLogUpper_iff.2 (hGF.trans ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance)))

/-- If `|F| ≤ exp l` and `0 ≤ G ≤ F`, then `|G| ≤ exp l`: an upper exponent of `F` is one of
`G`. -/
lemma hasLogUpper_of_le_of_nonneg [D.HasLogUpper F l] (hGF : G ≤ F) (hG : 0 ≤ G) :
    D.HasLogUpper G l :=
  hasLogUpper_of_abs_le ((abs_of_nonneg hG).trans_le hGF)

/-- An upper exponent of `F` is one of `|F|`. -/
instance [D.HasLogUpper F l] : D.HasLogUpper |F| l := by grind [HasLogBound]

/-- The larger of the upper exponents of `F` and `G`, plus `1`, is an upper exponent of `F - G`. -/
instance [D.HasLogUpper F l] [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) :=
  hasLogUpper_of_abs_le (abs_sub F G)

end

/-- If `|A| ≤ exp l` and `B ≤ A` for natural numbers, then `|B| ≤ exp l`: an upper exponent of `A`
is one of every `B ≤ A`. -/
lemma hasLogUpper_of_le [D.HasLogUpper A l] (hBA : B ≤ A) : D.HasLogUpper B l :=
  hasLogUpper_of_le_of_nonneg (cast_le.2 hBA) B.cast_nonneg

/-- If `exp l' ≤ G ≤ F`, then `exp l' ≤ F`: a lower exponent of `G` is one of `F`. -/
lemma hasLogLower_of_le [D.HasLogLower G l'] (hGF : G ≤ F) : D.HasLogLower F l' :=
  D.hasLogLower_iff.2 ((D.hasLogLower_iff.1 inferInstance).trans hGF)

public meta section

/-- Compare logarithmic exponents using the scale inequalities of admissible data. -/
macro "compare_scale_exponents" data:ident : tactic =>
  `(tactic|
    (clear_aux_decl
     clear * - $data
     repeat clear ‹_›
     grind (splits := 99) [($data).scale_inequalities]))

end

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']

include D
/-- If `|F| ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F < G`. -/
protected lemma lt_of_hasLogBound
  (h_exp : l < l' := by compare_scale_exponents D) : F < G :=
  calc F ≤ |F| := le_abs_self F
    _ ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    _ < exp l' := exp_lt_exp.2 h_exp
    _ ≤ G := D.hasLogLower_iff.1 inferInstance

/-- If `|F| ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F ≤ G`. -/
protected lemma le_of_hasLogBound
  (h_exp : l < l' := by compare_scale_exponents D) : F ≤ G := (D.lt_of_hasLogBound h_exp).le

/-- If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A < B`. -/
lemma nat_lt_of_hasLogBound
  (h_exp : l < l' := by compare_scale_exponents D) : A < B := cast_lt.mp (D.lt_of_hasLogBound h_exp)

/-- If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. -/
lemma nat_le_of_hasLogBound
  (h_exp : l < l' := by compare_scale_exponents D) : A ≤ B := (D.nat_lt_of_hasLogBound h_exp).le

end

/-- `exp 0 ≤ π ≤ exp 4`. -/
instance : HasLogBound D u π (if u then 4 else 0) := by
  grind [two_le_pi, pi_le_four, HasLogBound, exp_zero, add_one_le_exp]

/-- If `l` is an upper exponent of `#S` and `l'` one of every term `v y`, then `l + l'` is an upper
exponent of `∑ y ∈ S, v y`. -/
instance {κ : Type*} {S : Finset κ} {v : κ → ℝ} [D.HasLogUpper #S l]
    [hv : ∀ y : κ, D.HasLogUpper (v y) l'] :
    D.HasLogUpper (∑ y ∈ S, v y) (l + l') := by
  -- compare with `#S * exp l'`
  have h_term : ∀ y ∈ S, |v y| ≤ exp l' := fun y _ ↦ D.hasLogUpper_iff.1 (hv y)
  have h_sum : |∑ y ∈ S, v y| ≤ #S * exp l' :=
    calc |∑ y ∈ S, v y| ≤ ∑ y ∈ S, |v y| := abs_sum_le_sum_abs v S
      _ ≤ ∑ _y ∈ S, exp l' := sum_le_sum h_term
      _ = #S * exp l' := by simp
  exact hasLogUpper_of_abs_le h_sum

/-- An upper exponent of `|log F| + |log G|` is one of `log (F * G)`, also if `F` or `G` is zero. -/
instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (Real.log (F * G)) l := by
  grind [HasLogBound, log_mul]

/-- An upper exponent of `A log F` is one of `log (F ^ A)`. -/
instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (Real.log (F ^ A)) l := by simpa

/-- An upper exponent of `A log A` is one of `log A!`. -/
instance [D.HasLogUpper (A * Real.log A) l] : D.HasLogUpper (Real.log A !) l := by
  have h_le : Real.log A ! ≤ Real.log (A ^ A) := by grw [factorial_le_pow, cast_pow]
  exact hasLogUpper_of_le_of_nonneg h_le (log_natCast_nonneg A !)

attribute [grind] AdmissibleData.TowerRanks.t
attribute [grind] AdmissibleData.TowerRanks.gap

end AdmissibleData

end
end

end Magnitudes
