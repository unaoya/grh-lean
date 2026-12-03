module

public import New.NumberTheory.Twists.TameCharacters

/-!
# Critical pairs and their lift ranks

A pair `(ν, z)` indexes a Hecke L-value at `z`. Its character has weight `-c` with
`z ≤ c τ ≤ 4 b` and is tamely ramified only at the chosen places. The row at `τ` has length
`c τ - z`. The lift rank condition is `card n = 2 * z` with `2 ≤ z`.

## Main definitions and results

* `New.Data.CriticalPair`, `New.Data.finite_criticalPair`: the finite set of pairs.
* `New.Data.CriticalPair.HasEmptyRow`, `New.Data.CriticalPair.IsMainPair`: the empty row and
  the conditions on a pair belonging to one step of the lift.
* `New.Data.quotientPair`, `New.Data.CriticalPair.lowerPoint`: the pair for a quotient of two
  lift characters and the pair at a lower point of the same character.

## Relation to the literature

See `New.ThetaLift.PairLifts.CriticalCharacterPairLift` for the theta lifts of the characters of pairs.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace New.Data.CriticalPair
end New.Data.CriticalPair

@[expose] public section

namespace New.Data

open Set NumberField Finset Fintype AutChar

variable {P : Parameters} (D : Data P)

/-- A pair: an integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c, with z ≤ c(v) ≤ 4b at
every infinite place v and tame part supported on the chosen places. Here t = `D.t` is the natural
number 5r, r the rank of the target, and b = `D.b` is the real scale b of the data, the weight at
the b-places.

The lower bounds `1 ≤ z` and `z ≤ c(v)`, and the support of the tame part, specify the
pair. The upper bounds `z ≤ t` and `c(v) ≤ 4b` restrict the range for the data `D`.
`finite_criticalPair` uses both upper bounds. The product bounds in `Determinant.Chain.Moduli`
and the logarithmic bound in `New.ThetaLift.PairLifts.AlgebraicPartIntegrality` use `z ≤ t`.
The proofs of these bounds travel with the index: the same values of this type index finite
products and are passed to the lift, and `lowerPoint` returns another index of the same type. -/
structure CriticalPair where
  /-- The character ν of `U(1)(𝔸)`, trivial on rational points. -/
  character : AutChar D.E
  /-- The function c: minus the weight of ν at each infinite place. -/
  negWeight : D.Φ → ℕ
  /-- The tame part ψ of ν: a character of the residue field at each finite place. -/
  tamePart : (w : NumberFields.FinPlace D.E) → MulChar (ResField w) ℂ
  /-- The integer of the pair, a lower bound for c. -/
  z : ℕ
  /-- ν has weight -c and tame part ψ. -/
  hasWeight : character.HasWeight (fun v : D.Φ ↦ -negWeight v) tamePart
  /-- The tame part is trivial off the chosen places. -/
  tamePart_eq_one (w : NumberFields.FinPlace D.E) (hw : ¬D.IsChosen w) : tamePart w = 1
  /-- `1 ≤ z ≤ t`. -/
  z_mem : z ∈ Set.Icc 1 D.t
  /-- c is at least `z` at every infinite place. -/
  le_negWeight (v : D.Φ) : z ≤ negWeight v
  /-- c is at most `4 b` at every infinite place. -/
  negWeight_le (v : D.Φ) : negWeight v ≤ 4 * D.b

end New.Data

/-!
## Finiteness of pairs

The type `New.Data.CriticalPair` is finite. The input is the finiteness of the set of characters of
a given weight and tame part (`ClassField.AutChar.finite_setOf_hasWeight`).
-/

section FinitePairs

open Set New AutChar Data CriticalPair

/-- There are finitely many pairs for the data `D`: an integer `z ∈ [1, t]` with a character of
`U(1)(𝔸)` of weight `-c`, `z ≤ c v ≤ 4 b`, whose tame part is trivial off the chosen places. -/
instance New.Data.finite_criticalPair {P : Parameters} {D : Data P} : Finite D.CriticalPair := by
  -- The weight, the integer `z` and the tame part range over finite sets, and there are finitely
  -- many characters of a given weight and tame part.
  let S : Finset (FinPlace D.E) := D.finite_isChosen.toFinset
  let data (p : D.CriticalPair) :
      Iic (fun _ : D.Φ ↦ ⌊4 * D.b⌋₊) × Icc 1 D.t × ∀ w : S, MulChar (ResField w.val) ℂ :=
    (⟨p.negWeight, fun v ↦ Nat.le_floor (p.negWeight_le v)⟩, ⟨p.z, p.z_mem⟩, S.restrict p.tamePart)
  have h_data {p q : D.CriticalPair} (h_eq : data p = data q) :
    p.negWeight = q.negWeight ∧ p.z = q.z ∧ p.tamePart = q.tamePart := by
    obtain ⟨hc, hz, hψ⟩ : p.negWeight = q.negWeight ∧ p.z = q.z ∧ S.restrict p.tamePart = S.restrict
      q.tamePart := by
      simpa [data, Subtype.ext_iff] using h_eq
    refine ⟨hc, hz, funext fun w ↦ ?_⟩
    by_cases hw : D.IsChosen w
    · exact congrFun hψ ⟨w, by simpa [S] using hw⟩
    · rw [p.tamePart_eq_one w hw, q.tamePart_eq_one w hw]
  rw [← finite_univ_iff]
  refine .of_finite_fibers data (toFinite _) ?_
  rintro _ ⟨p, -, rfl⟩
  refine .of_finite_image (f := CriticalPair.character)
    ((finite_setOf_hasWeight (fun v : D.Φ ↦ -p.negWeight v) p.tamePart).subset ?_) ?_
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    obtain ⟨hc, -, hψ⟩ := h_data hq
    rw [← hc, ← hψ]
    exact q.hasWeight
  · -- Two pairs with the same data and the same character agree; the other fields are proofs.
    rintro q ⟨-, hq⟩ q' ⟨-, hq'⟩ hν
    obtain ⟨hc, hz, hψ⟩ := h_data (hq.trans hq'.symm)
    cases q
    cases q'
    congr

end FinitePairs

namespace New.Data

open Set NumberField Finset Fintype

variable {P : Parameters} {D : Data P}

namespace CriticalPair

variable (p : D.CriticalPair) (n : Type) [Fintype n] [DecidableEq n]

/-- For the pair `p = (ν, z)`, the index set `n` has `2 z` elements, and `z ≥ 2`. -/
abbrev HasLiftRank : Prop := card n = 2 * p.z ∧ 2 ≤ p.z

/-- The pair `p = (ν, z)`, with `ν` of weight `-c`, has empty row: `c τ = z` at every infinite place
`τ`. The second condition, `p.HasLiftRank n`, says that the same index set `n` has `2 z`
elements and that `z ≥ 2`. The class sums and the point forms on `U(n)` take these
conditions together: they use the empty rows for the weight and the rank for the lift data. -/
abbrev HasEmptyRow : Prop := (∀ τ : D.Φ, p.negWeight τ = p.z) ∧ p.HasLiftRank n

/-- The sum `∑ τ, (c τ - z)` of the row lengths of the pair `p = (ν, z)` with `ν` of weight `-c`. It
is the total order of the derivatives in the lift. -/
@[simp] noncomputable abbrev rowLengthSum : ℕ := ∑ τ : D.Φ, (p.negWeight τ - p.z)

end CriticalPair

/-- An index type with `20 + (2 z - 20)` elements, so `2 z` for `z ≥ 10`: the basis of the
definite space `E ^ (2 z)` to which the character of a main pair is lifted, split into four blocks
of ranks `12`, `4`, `4` and `2 z - 20`. -/
abbrev RankOneIndex (z : ℕ) : Type := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)

/-- A pair `p = (ν, z)` is ramified if the tame part `ψ` of `ν`, a character `ψ_w` of the residue
field at each finite place `w` of `E`, is nontrivial exactly at the chosen places, those dividing
the integer `D.piM` of norm `p₀ p₁` of the imaginary quadratic field `K`. -/
def CriticalPair.IsRamified {D : Data P} (p : D.CriticalPair) : Prop :=
  ∀ w : FinPlace D.E, p.tamePart w ≠ 1 ↔ D.IsChosen w

/-- The pair `p = (ν, z)`, with `ν` of weight `-c`, is a main pair for `j`: the type
`RankOneIndex z` has `2 z` elements and `2 ≤ z` (`HasLiftRank`), `m < z ≤ r`, `1 ≤ j ≤ m`, the tame
part of `ν` is `D.chiMLocal ^ j`, and `w_j + r - t ≤ c ≤ w_j` at every infinite place. Here
`m = D.m` is the number of lifts, `r = D.r` the rank of the spaces `W_j` and `t = D.t = 5 r`;
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places, and
`w_j = D.liftWeight j` is minus the weight of the character of the `j`-th lift. -/
structure CriticalPair.IsMainPair {D : Data P} (p : D.CriticalPair) (j : ℕ) : Prop where
  /-- The type `RankOneIndex z` has `2 z` elements, and `2 ≤ z`. -/
  hasLiftRank : p.HasLiftRank (RankOneIndex p.z)
  /-- The point satisfies `m < z ≤ r`. -/
  z_mem : p.z ∈ Set.Ioc D.m D.r
  /-- The index satisfies `1 ≤ j ≤ m`. -/
  j_mem : j ∈ D.LiftIndex
  /-- The tame part of `ν` is `ω ^ j`, with `ω = D.chiMLocal`. -/
  tamePart_eq : p.tamePart = D.chiMLocal ^ (j : ℤ)
  /-- The upper bound `c ≤ w_j` at each infinite place. -/
  negWeight_le (v : D.Φ) : p.negWeight v ≤ D.liftWeight j v
  /-- The lower bound `w_j + r - t ≤ c` at each infinite place, written without subtraction. -/
  le_negWeight (v : D.Φ) : D.liftWeight j v + D.r ≤ p.negWeight v + D.t

/-- The pair with the same character as `p` and the point `max 1 (min z p.z)`; for `1 ≤ z ≤ p.z`
this is `z`. Clamping makes the definition total. -/
def CriticalPair.lowerPoint (p : D.CriticalPair) (z : ℕ) : CriticalPair D :=
  { p with
    z := 1 ⊔ z ⊓ p.z
    z_mem :=
      ⟨le_sup_left,
        sup_le (p.z_mem.left.trans p.z_mem.right) (inf_le_right.trans p.z_mem.right)⟩
    le_negWeight := fun v ↦ sup_le (p.z_mem.left.trans (p.le_negWeight v))
      (inf_le_right.trans (p.le_negWeight v)) }

/-- Lowering the evaluation point keeps the character. -/
lemma CriticalPair.lowerPoint_character (p : D.CriticalPair) (z : ℕ) :
    (p.lowerPoint z).character = p.character := rfl

/-- The new point is `z` clamped to the interval from `1` to `p.z`. -/
lemma CriticalPair.lowerPoint_z (p : D.CriticalPair) (z : ℕ) :
    (p.lowerPoint z).z = max 1 (min z p.z) := rfl

/-- Lowering to a point already in the interval gives exactly that point. -/
lemma CriticalPair.lowerPoint_z_of_mem (p : D.CriticalPair) {z : ℕ}
    (hz : z ∈ Set.Icc 1 p.z) : (p.lowerPoint z).z = z := by
  rw [p.lowerPoint_z, min_eq_left hz.2, max_eq_right hz.1]

variable (D) in
/-- The pair of the character `ν = (υ ^ (-Δ) χ) ^ n` and the integer `t`. Here
`υ = WeilData.upsilonU1` is the splitting character on the norm-one ideles, `Δ = D.gap`, and
`χ = D.chiM` has weight `0` and tame part `D.chiMLocal`, so `ν` has weight `-n Δ` and tame part
`D.chiMLocal ^ n`. As `D.untwistedLiftChar j = D.chiZero * (υ ^ (-Δ) χ) ^ j`, one has
`ν = D.untwistedLiftChar (i + n) / D.untwistedLiftChar i` for every `i`. -/
noncomputable def quotientPair (n : D.LiftIndex) : D.CriticalPair where
  character := (WeilData.upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ n.val
  negWeight (_ : D.Φ) := n.val * D.gap
  tamePart := D.chiMLocal ^ (n.val : ℤ)
  z := D.t
  hasWeight := by
    convert! ((WeilData.hasWeight_upsilonU1_zpow (-D.gap : ℤ)).mul D.chiM_hasWeight).zpow n.val <;>
      simp
  tamePart_eq_one w hw := by simp_all
  z_mem := ⟨D.nat_le_of_hasLogBound, le_rfl⟩
  le_negWeight _ := (D.nat_le_of_hasLogBound : D.t ≤ D.gap).trans (Nat.le_mul_of_pos_left _ n.2.1)
  negWeight_le _ := by
    grw [(Set.mem_Icc.1 n.2).2]
    exact D.le_of_hasLogBound

end New.Data
