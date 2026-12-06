module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

/-!
# Finite translations for gluing theta data

A gluing class supplies the residues of the pole column and its conjugate row for each pair of
successive lifts. These matrices define translations on the finite data of a single pair and a
tuple of translations for the chain.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Matrix Fintype Finset Space

open scoped TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
variable (n) in
/-- The finite adelic matrix whose last column is `-y / N` at the places of `P` and zero at the
other places, and whose other columns are zero. -/
def Seesaw.poleColumn (y : n' → P → ZMod N) : n' × (n ⊕ Unit) → 𝔸f E :=
  fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0

variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
omit [Fintype n'] [DecidableEq n'] [Fact N.Prime] in
/-- The last column of `poleColumn` is `-y / N`, and every other column is zero. -/
lemma Seesaw.poleColumn_eq (y : n' → P → ZMod N) :
    poleColumn n y = fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0 := rfl

variable (m) in
/-- The finite adelic matrix whose last row is the conjugate of `-y / N`, supported at the
conjugates of the places of `P`, and whose other rows are zero. -/
def Seesaw.poleRow (y : n' → P → ZMod N) : (m ⊕ Unit) × n' → 𝔸f E :=
  fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0

omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime]
  [Fintype m] [DecidableEq m] in
/-- The last row of `poleRow` is the conjugate of `-y / N`, and every other row is zero. -/
lemma Seesaw.poleRow_eq (y : n' → P → ZMod N) :
    poleRow m y = fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0 := rfl

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fact N.Prime] in
/-- The entries of `poleColumn n y` vanish at the places outside `P`. -/
lemma Seesaw.poleColumn_apply_eq_zero (y : n' → P → ZMod N) (k : n' × (n ⊕ Unit)) (w : FinPlace E)
    (hw : w ∉ P) : poleColumn n y k w = 0 := by
  simp [poleColumn_eq, apply_ite, ite_apply, hw]

omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime] [Fintype m] [DecidableEq m] in
/-- The entries of `poleRow m y` vanish at the places whose conjugate is outside `P`. -/
lemma Seesaw.poleRow_apply_eq_zero (y : n' → P → ZMod N) (k : (m ⊕ Unit) × n') (w : FinPlace E)
    (hw_star : star w ∉ P) : poleRow m y k w = 0 := by
  simp [poleRow_eq, apply_ite, ite_apply, hw_star]

open scoped Classical in
variable (n n' P N m) in
/-- For a double lift, the sum over the vectors `y / N` with at most simple poles at `P`, modulo
integral vectors, of the translation of the first datum by the last column `-y / N` and of the
second by the last row `-ȳ / N`. -/
def Seesaw.doubleLiftGluing : Module.End ℂ
    (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart ⊗[ℂ]
      ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :=
  ∑ y : n' → P → ZMod N,
    TensorProduct.map (heisenbergFinPart _ (poleColumn n y)) (heisenbergFinPart _ (poleRow m y))

end ThetaLift

namespace ThetaLift.Seesaw

open scoped TensorProduct

variable {E : Type} [Field E] [CMType E] [WeilData E]
  (I : ℕ → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (P : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime]

/-- Gluing on the finite tensor of the two maps along the pair with stages `2 * i`, `2 * i + 1`,
and `2 * i + 2` of a chain of standard Hermitian spaces. -/
def doubleLiftGluingAt (i : ℕ) : Module.End ℂ
    (((stdSpace E (I (2 * i) ⊕ Unit)).hom (stdSpace E (I (2 * i + 1) ⊕ Unit))).finitePart ⊗[ℂ]
      ((stdSpace E (I (2 * i + 1) ⊕ Unit)).hom (stdSpace E (I (2 * i + 2) ⊕ Unit))).finitePart) :=
  doubleLiftGluing (I (2 * i)) (I (2 * i + 1) ⊕ Unit) P N (I (2 * i + 2))

end ThetaLift.Seesaw

namespace ThetaLift.Seesaw

variable {E : Type} [Field E] [CMType E]
  (I : ℕ → Type) (P : Finset (FinPlace E)) (N m : ℕ)

/-- A gluing class assigns a residue to each middle basis index and gluing place in each pair
of successive theta lifts. -/
abbrev GluingClasses : Type :=
  ∀ i : Fin m, (I (2 * (i : ℕ) + 1) ⊕ Unit) → P → ZMod N

variable {P N m}

/-- The adelic translations of a gluing class. Each pair contributes its pole column and
conjugate pole row, with all translations beyond the last pair equal to zero. -/
noncomputable def gluingTuple (y : GluingClasses I P N m) :
    ∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E :=
  ∑ i : Fin m, (Pi.single (2 * (i : ℕ)) (poleColumn (I (2 * i)) (y i)) +
    Pi.single (2 * (i : ℕ) + 1) (poleRow (I (2 * i + 1 + 1)) (y i)))

/-- The first translation of a pair is its pole column. -/
lemma gluingTuple_two_mul (y : GluingClasses I P N m) (i : Fin m) :
    gluingTuple I y (2 * i) = poleColumn (I (2 * i)) (y i) := by
  rw [gluingTuple, Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    have h_ne : (i : ℕ) ≠ i' := by lia
    have h_odd : 2 * (i : ℕ) ≠ 2 * i' + 1 := by lia
    simp [h_ne, h_odd]

/-- The second translation of a pair is its conjugate pole row. -/
lemma gluingTuple_two_mul_add_one (y : GluingClasses I P N m) (i : Fin m) :
    gluingTuple I y (2 * i + 1) = poleRow (I (2 * i + 1 + 1)) (y i) := by
  rw [gluingTuple, Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    have h_ne : (i : ℕ) ≠ i' := by lia
    have h_even : 2 * (i : ℕ) + 1 ≠ 2 * i' := by lia
    simp [h_ne, h_even]

/-- Gluing translations vanish away from the gluing places and their conjugates. -/
lemma gluingTuple_apply_eq_zero_of_notMem (y : GluingClasses I P N m)
    (j : ℕ) (k : (I (j + 1) ⊕ Unit) × (I j ⊕ Unit)) (w : FinPlace E)
    (hw : w ∉ P) (hw_star : star w ∉ P) : gluingTuple I y j k w = 0 := by
  have h_single (l : ℕ) (z : (I (l + 1) ⊕ Unit) × (I l ⊕ Unit) → 𝔸f E)
      (hz : ∀ k', z k' w = 0) :
      (Pi.single l z : ∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) j k w = 0 := by
    obtain rfl | h_ne := eq_or_ne j l <;> simp [*]
  refine Finset.sum_induction _
    (fun z : ∀ l : ℕ, (I (l + 1) ⊕ Unit) × (I l ⊕ Unit) → 𝔸f E ↦ z j k w = 0)
    (by simp +contextual) (by simp) fun i _ ↦ ?_
  simp [h_single _ _ fun k' ↦ poleColumn_apply_eq_zero (y i) k' w hw,
    h_single _ _ fun k' ↦ poleRow_apply_eq_zero (y i) k' w hw_star]

variable (P N m) [NeZero N] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

open scoped Classical in
omit [CMType E] in
/-- Bound the number of gluing classes using a common upper bound for the ranks of the middle
spaces in the pairs. -/
lemma card_gluingClasses_le {r : ℕ}
    (h_rank : ∀ i : Fin m, Fintype.card (I (2 * (i : ℕ) + 1) ⊕ Unit) ≤ r) :
    Fintype.card (GluingClasses I P N m) ≤ N ^ (P.card * r * m) := by
  have h_pair (i : Fin m) :
      Fintype.card ((I (2 * (i : ℕ) + 1) ⊕ Unit) → P → ZMod N) ≤ N ^ (P.card * r) :=
    calc
      _ = N ^ (P.card * Fintype.card (I (2 * (i : ℕ) + 1) ⊕ Unit)) := by
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, pow_mul]
      _ ≤ N ^ (P.card * r) :=
        Nat.pow_le_pow_right NeZero.one_le (Nat.mul_le_mul_left _ (h_rank i))
  calc
    Fintype.card (GluingClasses I P N m) =
        ∏ i : Fin m, Fintype.card ((I (2 * (i : ℕ) + 1) ⊕ Unit) → P → ZMod N) := Fintype.card_pi
    _ ≤ (N ^ (P.card * r)) ^ m := by
      simpa using Finset.prod_le_pow_card .univ _ _ fun i _ ↦ h_pair i
    _ = N ^ (P.card * r * m) := (pow_mul N (P.card * r) m).symm

end ThetaLift.Seesaw

namespace ThetaLift.Seesaw

/-- A pole column integral over the gluing places and their conjugates has zero residue vector. -/
lemma eq_zero_of_poleColumn_mem_integralBox {E n n' : Type} [Field E] [CMType E]
    {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] (hP : IsSplitLevel P N)
    {y : n' → P → ZMod N}
    (hy : poleColumn n y ∈ integralBox (n' × (n ⊕ Unit)) (P : Set (FinPlace E)).conjClosure) :
    y = 0 := by
  funext k
  rw [Pi.zero_apply, ← hP.reduction.map_zero, eq_comm, hP.reduction_eq_iff]
  intro w
  have h_entry : Valued.v (poleColumn n y (k, Sum.inr ()) w) ≤ 1 :=
    idem_mul_mem_Ô.1 (mem_integralBox.1 hy (k, Sum.inr ())) w (.inl w.2)
  simpa [poleColumn_eq] using h_entry

end ThetaLift.Seesaw

namespace ThetaLift.Seesaw

open scoped TensorProduct
open TensorProduct UnitaryGroups.Space

variable {E n n' m : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m]
  {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]

open scoped Classical in
/-- For translations that vanish at the gluing places and their conjugates, gluing adds the pole
column and row to the two translations. -/
lemma doubleLiftGluing_heisenbergFinPart_of_disjointPlaces
    {x : n' × (n ⊕ Unit) → 𝔸f E} {y : (m ⊕ Unit) × n' → 𝔸f E}
    (hx : ∀ k w, w ∈ (P : Set (FinPlace E)).conjClosure → x k w = 0)
    (hy : ∀ k w, w ∈ (P : Set (FinPlace E)).conjClosure → y k w = 0)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart)
    (w : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :
    doubleLiftGluing n n' P N m
      (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).heisenbergFinPart x v ⊗ₜ
        ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).heisenbergFinPart y w) =
      ∑ z : n' → P → ZMod N,
        ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).heisenbergFinPart (poleColumn n z + x) v ⊗ₜ
          ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).heisenbergFinPart (poleRow m z + y) w := by
  classical
  simp only [doubleLiftGluing, LinearMap.sum_apply, map_tmul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [heisenbergFinPart_heisenbergFinPart_of_disjointPlaces
      (S := (P : Set (FinPlace E))) ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n'))
      (fun k u hu _ ↦ poleColumn_apply_eq_zero z k u hu) hx v,
    heisenbergFinPart_heisenbergFinPart_of_disjointPlaces
      (S := (P : Set (FinPlace E))) ((stdSpace E n').hom (stdSpace E (m ⊕ Unit)))
      (fun k u _ hu ↦ poleRow_apply_eq_zero z k u hu) hy w]

/-- Projecting both factors of the gluing of finite data fixed by the projections keeps exactly
the zero gluing class. -/
lemma vacuumProjFinPart_doubleLiftGluing (hP : IsSplitLevel P N)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart)
    (w : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart)
    (hv : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).vacuumProjFinPart P v = v)
    (hw : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).vacuumProjFinPart P w = w) :
    map (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).vacuumProjFinPart P)
      (((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).vacuumProjFinPart P)
      (doubleLiftGluing n n' P N m (v ⊗ₜ w)) = v ⊗ₜ w := by
  classical
  simp only [doubleLiftGluing, LinearMap.sum_apply, map_sum, map_tmul,
    ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).vacuumProjFinPart_heisenbergFinPart_of_fixed hv,
    ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).vacuumProjFinPart_heisenbergFinPart_of_fixed hw]
  rw [Fintype.sum_eq_single 0]
  · simp [poleColumn_eq, poleRow_eq, ← Pi.zero_def, residueOverN, heisenbergFinPart,
      LinearMap.restrict_apply, finHeisenbergOp, stdLattice.semichar]
  · exact fun y hy ↦ by simp [mt (eq_zero_of_poleColumn_mem_integralBox (n := n) hP) hy]

end ThetaLift.Seesaw

end
