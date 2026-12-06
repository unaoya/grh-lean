module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains

/-!
# Direct and glued data on matrices at split places
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace AutomorphicForm

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

variable [WeilData E]

namespace IsSplitLevel

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

/-- The character `ψ_N (y) = ψ (-y / N)` of the residues at `P`, where `ψ` is the additive character
`stdLattice.selfDualAddChar E` of the finite adeles and `y / N` is the adele `residueOverN y`. -/
def psiN (y : P → ZMod N) : ℂ := stdLattice.selfDualAddChar E (-residueOverN y)

/-- The last basis vector modulo `N`. -/
abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1

/-- An invertible matrix whose row and column at `i` are both `y`, when `y i` is a unit.
It is the elementary column update `updateCol 1 i y` times the row update
`updateRow 1 i (h.unit⁻¹.val • y)`. -/
def matrixWithRowCol {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (i : ι) (y : ι → R) (h : IsUnit (y i)) : GL ι R :=
  mk'' (updateCol 1 i y * updateRow 1 i (h.unit⁻¹.val • y))
    (by simp [← cramer_apply, ← cramer_transpose_apply, h])

/-- Both the row and the column at `i` of `matrixWithRowCol i y h` equal `y`. -/
lemma matrixWithRowCol_spec {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (i : ι) (y : ι → R) (h : IsUnit (y i)) :
    (matrixWithRowCol i y h).val.col i = y ∧ (matrixWithRowCol i y h).val.row i = y := by
  constructor
  · funext a
    simp only [matrixWithRowCol, val_mk'', col_apply, mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [updateCol_self, updateRow_self, Pi.smul_apply, smul_eq_mul,
        Units.inv_mul_of_eq h.unit_spec, mul_one]
    · intro j _ hj
      simp [one_apply, hj]
    · simp
  · funext a
    simp only [matrixWithRowCol, val_mk'', row_apply, mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [updateCol_self, updateRow_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        Units.mul_inv_of_eq h.unit_spec, one_mul]
    · intro j _ hj
      simp [updateCol_ne hj, one_apply, hj.symm]
    · simp

open scoped Classical in
/-- Use the given last row and column when the last entry is a unit. In the other cases the
matrix is the identity. -/
def matrixWithLastRowCol {R : Type*} [CommRing R] (y : n ⊕ Unit → R) : GL (n ⊕ Unit) R :=
  if h : IsUnit (y (.inr ())) then matrixWithRowCol (.inr ()) y h else 1

/-- When the last entry of `y` is a unit, both the last row and the last column equal `y`. -/
lemma matrixWithLastRowCol_spec {R : Type*} [CommRing R] (y : n ⊕ Unit → R)
    (h : IsUnit (y (.inr ()))) :
    (matrixWithLastRowCol y).val.col (.inr ()) = y ∧
    (matrixWithLastRowCol y).val.row (.inr ()) = y := by
  simpa [matrixWithLastRowCol, h] using matrixWithRowCol_spec (.inr ()) y h

/-- For `y` with unit last entry, an integral invertible matrix whose last column and last row are
both `y` modulo `N`. -/
def lastRowColGL (y : n ⊕ Unit → P → ZMod N) : GL (n ⊕ Unit) (O (F := LocProd P)) :=
  Λ.liftGL (matrixWithLastRowCol y)

section

omit [WeilData E]

/-- If the last entry of `y` is a unit, then `y` is both the last column and the last row of
`lastRowColGL y` modulo `N`. -/
lemma lastRowColGL_col_and_row {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    (reductionGL (Λ.lastRowColGL y)).val.col (.inr ()) = y ∧
      (reductionGL (Λ.lastRowColGL y)).val.row (.inr ()) = y := by
  simpa only [lastRowColGL, reductionGL_liftGL] using matrixWithLastRowCol_spec y hy

/-- If the last entry of `y` is a unit, then `lastRowColGL y` takes the last basis vector to `y`
modulo `N`. -/
lemma lastRowColGL_smul_lastBasisVector {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    reductionGL (Λ.lastRowColGL y) • lastBasisVector = y := by
  simpa [Units.smul_def] using (lastRowColGL_col_and_row hy).left

/-- If the last entry of `y` is a unit, then `lastRowColGL y`, acting on row vectors, takes the last
basis vector to `y` modulo `N`. -/
lemma lastBasisVector_vecMul_lastRowColGL {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    lastBasisVector ᵥ* (reductionGL (Λ.lastRowColGL y)).val = y := by
  simpa using (lastRowColGL_col_and_row hy).right

/-- The integral invertible matrices whose last column is the last basis vector modulo `N`: the
stabiliser of the standard lattice marked with that vector. -/
def mirabolic : Subgroup (GL (n ⊕ Unit) (LocProd P)) :=
  ((stabilizer (GL (n ⊕ Unit) (P → ZMod N)) (lastBasisVector : n ⊕ Unit → P → ZMod N)).comap
    Λ.reductionGL).map inclGL

/-- An integral invertible matrix that fixes the last basis vector modulo `N` lies in `mirabolic`,
and every element of `mirabolic` has this form. -/
lemma mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} :
    g ∈ Λ.mirabolic ↔ ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      Λ.reductionGL k • (lastBasisVector : n ⊕ Unit → P → ZMod N) = lastBasisVector ∧
      inclGL k = g :=
  Iff.rfl

/-- A function of matrices modulo `N`, as a function of integral matrices at `P`, extended by
zero. -/
@[simps! -isSimp] abbrev liftFn :
    (Matrix n' n (P → ZMod N) → ℂ) →ₗ[ℂ] Matrix n' n (LocProd P) → ℂ :=
  liftIntegralFn Λ.reduction

/-- Applying `liftFn` to `T ↦ f (reductionGL b * T * reductionGL a)` gives
`T ↦ liftFn f (inclGL b * T * inclGL a)`, for integral invertible matrices `a`, `b`. -/
lemma liftFn_comp_mul (f : Matrix n' n (P → ZMod N) → ℂ) (a : GL n (O (F := LocProd P)))
    (b : GL n' (O (F := LocProd P))) :
    (Λ.liftFn fun T : Matrix n' n (P → ZMod N) ↦
        f ((reductionGL b).val * T * (reductionGL a).val)) =
      fun T : Matrix n' n (LocProd P) ↦ Λ.liftFn f ((inclGL b).val * T * (inclGL a).val) :=
  funext fun _ ↦ (liftIntegralFn_mul Λ.reduction f a b).symm

/-- At an integral invertible matrix `k`, `liftFn f` (the function `f` of matrices modulo `N`, read
on matrices at `P`) takes the value of `f` at `reductionGL k`, i.e. `k` modulo `N`. -/
lemma liftFn_inclGL (f : Matrix n n (P → ZMod N) → ℂ) (k : GL n (O (F := LocProd P))) :
    Λ.liftFn f (inclGL k).val = f (reductionGL k).val :=
  dite_eq_left fun i j ↦ (k.val i j).property

end

/-- The indicator of the integral matrices whose last row is the last basis vector modulo `N`. -/
def lastRowDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
    if T (.inr ()) = lastBasisVector then 1 else 0

/-- The indicator of the integral matrices whose last column is `y` modulo `N`. -/
def lastColDatum (y : n' → P → ZMod N) : Matrix n' (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ if Tᵀ (.inr ()) = y then 1 else 0

/-- On integral matrices, `ψ_N` of the last row paired with `y`. -/
def charDatum (y : n → P → ZMod N) : Matrix (n' ⊕ Unit) n (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) n (P → ZMod N) ↦ psiN (T (.inr ()) ⬝ᵥ y)

/-- The direct datum: the indicator of the integral matrices whose last column is the last basis
vector modulo `N`. For marked lattices `(L, ε)`, `(L', ε')` it is `1[S L ⊆ L', S ε = ε']`. -/
abbrev directDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.lastColDatum lastBasisVector

/-- The mirror datum: `ψ_N` of the corner entry modulo `N` on integral matrices, zero elsewhere. For
marked lattices `(L, ε)`, `(L', ε')` it is `1[S L ⊆ L'⁺] ψ_N (u' (S ε))` in bases of `L` and
`L'⁺ = L' + 𝒪 ε' / N`, where `u'` is the last coordinate on `L'⁺` modulo `N`. -/
abbrev mirrorDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.charDatum lastBasisVector

/-- The glued datum of a double lift: on pairs of integral matrices, `ψ_N` of the corner entry of
the product `R T`. -/
def gluedDatum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) : ℂ :=
  Λ.liftFn (fun T' : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ Λ.charDatum (T'ᵀ (.inr ())) R) T

open scoped Classical in
omit [DecidableEq n] in
/-- The glued datum, sorted by the last column `y` of the first matrix modulo `N`: it is the sum of
the indicator `lastColDatum y` at `T` times the character `charDatum y` at `R`. -/
lemma gluedDatum_eq_sum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) :
    Λ.gluedDatum T R = ∑ y : n' → P → ZMod N, Λ.lastColDatum y T * Λ.charDatum y R := by
  simp only [gluedDatum, lastColDatum, liftFn_apply]
  split_ifs <;> simp

open scoped Classical in
/-- The vectors modulo `N` that are non-zero at every place of `P`. -/
def primitiveVectors (n : Type*) [Fintype n] [DecidableEq n] : Finset (n → P → ZMod N) :=
  {y : n → P → ZMod N | ∀ w : P, ∃ a : n, IsUnit (y a w)}

omit [CMType E] [WeilData E] [IsSplitLevel P N] in
/-- Membership in `primitiveVectors` means that at each place some coordinate is a unit. -/
lemma mem_primitiveVectors {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → P → ZMod N} :
    y ∈ primitiveVectors ι ↔ ∀ w : P, ∃ a : ι, IsUnit (y a w) := by
  simp [primitiveVectors]

/-! ## The direct datum in terms of valuations -/

omit [Fintype n] [WeilData E] in
/-- An integral vector is the last basis vector modulo `N` exactly if, at every place of `P`, `N`
divides its entries other than the last and the last entry minus one. -/
lemma reduction_comp_eq_lastBasisVector_iff {x : n ⊕ Unit → O (F := LocProd P)} :
    (fun j : n ⊕ Unit ↦ Λ.reduction (x j)) = lastBasisVector ↔
      (∀ (j : n) (w : P), v ((x (.inl j) : LocProd P) w) ≤ exp (-1)) ∧
        ∀ w : P, v ((x (.inr ()) : LocProd P) w - 1) ≤ exp (-1) := by
  simp [funext_iff (α := n ⊕ Unit), reduction_eq_zero_iff, reduction_eq_one_iff,
    Unique.forall_iff]

omit [DecidableEq n] [DecidableEq n'] [WeilData E] in
/-- Let `p` be a condition on matrices modulo `N`, and let `Q` be equivalent, when `T` is integral,
to `p` for the reduction of `T`. Then the lift of the indicator of `p` is `1` at `T` if `T` is
integral and `Q` holds, and `0` otherwise. -/
lemma liftFn_indicator_apply {p : Matrix n' n (P → ZMod N) → Prop} [DecidablePred p] {Q : Prop}
    [Decidable Q] (T : Matrix n' n (LocProd P))
    (hQ : ∀ hT : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P),
      p (of fun (i : n') (j : n) ↦ Λ.reduction ⟨T i j, hT i j⟩) ↔ Q) :
    Λ.liftFn (fun T' : Matrix n' n (P → ZMod N) ↦ if p T' then 1 else 0) T =
      if (∀ (i : n') (j : n) (w : P), v (T i j w) ≤ 1) ∧ Q then 1 else 0 := by
  classical
  simp only [liftFn_apply]
  by_cases h_int : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P)
  · simp [h_int, hQ h_int, fun i j ↦ mem_O_locProd.1 (h_int i j)]
  · rw [dite_eq_right h_int, ite_eq_right fun h ↦ h_int fun i j ↦ mem_O_locProd.2 (h.1 i j)]

open scoped Classical in
omit [DecidableEq n'] [WeilData E] in
/-- `lastRowDatum` in terms of valuations: it is the indicator of the matrices `T` with integral
entries whose last row is congruent to the last basis vector modulo the uniformiser `N`. -/
lemma lastRowDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.lastRowDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (j : n) (w : P), v (T (.inr ()) (.inl j) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 :=
  liftFn_indicator_apply T fun _ ↦ reduction_comp_eq_lastBasisVector_iff

open scoped Classical in
omit [DecidableEq n] [WeilData E] in
/-- `directDatum` in terms of valuations: it is the indicator of the matrices `T` with integral
entries whose last column is congruent to the last basis vector modulo the uniformiser `N`. -/
lemma directDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (i : n') (w : P), v (T (.inl i) (.inr ()) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 :=
  liftFn_indicator_apply T fun _ ↦ reduction_comp_eq_lastBasisVector_iff

omit [WeilData E] in
/-- The value of `lastRowDatum` at `D⁻¹ T D` equals `directDatum T` for
`D = diagNInv = diag (1, …, 1, N⁻¹)`: the last row condition on the conjugate is the last column
condition on `T`. -/
lemma lastRowDatum_conj_diagNInv (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    lastRowDatum ((Λ.diagNInv (n := n'))⁻¹.val * T * (Λ.diagNInv (n := n)).val) =
      directDatum T := by
  -- Conjugation multiplies the last row of `T` by `N` and the last column by `N⁻¹`, off the corner.
  set C := (Λ.diagNInv (n := n'))⁻¹.val * T * (Λ.diagNInv (n := n)).val with hC
  have h_block (i : n') (j : n) : C (.inl i) (.inl j) = T (.inl i) (.inl j) := by
    simp [hC, diagNInv, diagN, ← map_inv]
  have h_corner : C (.inr ()) (.inr ()) = T (.inr ()) (.inr ()) := by
    ext w : 1
    simp [hC, diagNInv, diagN, ← map_inv, ← div_eq_mul_inv,
      (NeZero.out : (N : LocField w.1) ≠ 0)]
  have h_row (j : n) (w : P) :
      v (C (.inr ()) (.inl j) w) = v (T (.inr ()) (.inl j) w) * exp (-1) := by
    simp [hC, diagNInv, diagN, ← map_inv, Λ.v_natCast, mul_comm]
  have h_col (i : n') (w : P) :
      v (C (.inl i) (.inr ()) w) ≤ 1 ↔ v (T (.inl i) (.inr ()) w) ≤ exp (-1) := by
    simp [hC, diagNInv, diagN, ← map_inv, Λ.v_natCast, ← div_eq_mul_inv, div_le_one₀]
  have hN : exp (-1 : ℤ) ≤ 1 := exp_le_exp.2 (by norm_num)
  simp only [lastRowDatum_apply, directDatum_apply, Sum.forall, Unique.forall_iff,
    PUnit.default_eq_unit, h_block, h_corner, h_row, h_col, exp_pos, mul_le_iff_le_one_left]
  -- Both sides say: `T` is integral, `N` divides its last column off the corner, and the corner is
  -- `1` modulo `N`. The remaining conditions follow from these because `N` is integral.
  grind [mul_le_one']

/-! ## The stabilisers fix the direct and the mirror datum -/

/-- Regard the entries of `g` and `g⁻¹` as elements of the integer ring. Including the resulting
invertible matrix back into the finite product of local fields gives `g`. -/
noncomputable def integralMatrixLift {g : GL n (LocProd P)} (hg : g ∈ intGL n O) :
    GL n (O (F := LocProd P)) :=
  intGL.map (RingHom.id _) ⟨g, hg⟩

omit [WeilData E] in
/-- Nonvanishing at a matrix and its inverse ensures integrality of both. -/
lemma mem_intGL_of_liftFn_ne {f : Matrix n n (P → ZMod N) → ℂ} {g : GL n (LocProd P)}
    (hg : Λ.liftFn f g ≠ 0) (hg_inv : Λ.liftFn f ↑g⁻¹ ≠ 0) : g ∈ intGL n O := by
  have h_int {T : Matrix n n (LocProd P)} (hT : Λ.liftFn f T ≠ 0) : ∀ i j : n, T i j ∈ O := by
    by_contra h
    simp [liftFn_apply, h] at hT
  exact mem_intGL.2 ⟨h_int hg, h_int hg_inv⟩

omit [WeilData E] in
/-- The entrywise lift reduces to a nonzero value and includes back to the original matrix. -/
lemma integralMatrixLift_spec {f : Matrix n n (P → ZMod N) → ℂ} {g : GL n (LocProd P)}
    (hg : Λ.liftFn f g ≠ 0) (hg_inv : Λ.liftFn f ↑g⁻¹ ≠ 0) :
    let k := integralMatrixLift (mem_intGL_of_liftFn_ne hg hg_inv)
    f (reductionGL k).val ≠ 0 ∧ inclGL k = g := by
  let k := integralMatrixLift (mem_intGL_of_liftFn_ne hg hg_inv)
  have hk : inclGL k = g := Units.ext rfl
  have hnonzero : Λ.liftFn f (inclGL k).val ≠ 0 := hk.symm ▸ hg
  exact ⟨(liftFn_inclGL f k) ▸ hnonzero, hk⟩

omit [WeilData E] in
/-- The direct datum does not vanish on `mirabolic`, the integral invertible matrices whose last
column is the last basis vector modulo `N`. -/
lemma directDatum_ne_zero_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    directDatum g.val ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := mem_mirabolic.1 hg
  have h_col : (reductionGL k).valᵀ (.inr ()) = lastBasisVector := by
    rwa [Units.smul_def, smul_eq_mulVec, mulVec_single_one] at hk
  rw [directDatum, lastColDatum, liftFn_inclGL, ite_eq_left h_col]
  exact one_ne_zero

omit [WeilData E] in
/-- Let `g` lie in `mirabolic`, that is, `g` is integral invertible with last column the last basis
vector modulo `N`. Then its conjugate `D⁻¹ g D` by `D = diagNInv = diag (1, …, 1, N⁻¹)` is an
integral invertible matrix whose last row is the last basis vector modulo `N`. -/
lemma conjugated_lastRowDatum_ne {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    lastRowDatum (Λ.diagNInv⁻¹ * g * Λ.diagNInv).val ≠ 0 ∧
    lastRowDatum (Λ.diagNInv⁻¹ * g * Λ.diagNInv)⁻¹.val ≠ 0 := by
  classical
  have h_conj {a : GL (n ⊕ Unit) (LocProd P)} (ha : a ∈ mirabolic) :
      lastRowDatum (Λ.diagNInv⁻¹ * a * Λ.diagNInv).val ≠ 0 := by
    rw [Units.val_mul, Units.val_mul, lastRowDatum_conj_diagNInv]
    exact directDatum_ne_zero_of_mem_mirabolic ha
  have h_conj_inv : lastRowDatum (Λ.diagNInv⁻¹ * g * Λ.diagNInv)⁻¹.val ≠ 0 := by
    simpa [mul_assoc] using h_conj (inv_mem hg)
  exact ⟨h_conj hg, h_conj_inv⟩

open scoped Classical in
/-- The integral matrix obtained from `diagNInv⁻¹ * g * diagNInv`. Its last row modulo `N` is the
last basis vector, and including it back gives that conjugate. -/
noncomputable def conjugatedMatrixLift {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    GL (n ⊕ Unit) (O (F := LocProd P)) :=
  integralMatrixLift (mem_intGL_of_liftFn_ne
    (f := fun T ↦ if T (.inr ()) = lastBasisVector then 1 else 0)
    (conjugated_lastRowDatum_ne hg).1 (conjugated_lastRowDatum_ne hg).2)

omit [WeilData E] in
/-- The conjugated integral matrix fixes the last row modulo the level. -/
lemma conjugatedMatrixLift_spec {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    let k := conjugatedMatrixLift hg
    (Λ.reductionGL k).val (.inr ()) = lastBasisVector ∧ inclGL k = Λ.diagNInv⁻¹ * g * Λ.diagNInv := by
  classical
  obtain ⟨hrow, hi⟩ := integralMatrixLift_spec
    (f := fun T ↦ if T (.inr ()) = lastBasisVector then 1 else 0)
    (conjugated_lastRowDatum_ne hg).1 (conjugated_lastRowDatum_ne hg).2
  exact ⟨(ite_ne_right_iff.mp hrow).1, hi⟩

omit [WeilData E] in
/-- Let `g` and `h` lie in `mirabolic`. Then `directDatum`, the indicator of the integral matrices
whose last column is the last basis vector modulo `N`, is invariant under `T ↦ h⁻¹ T g`. -/
lemma directDatum_mul_mul_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)}
    {h : GL (n' ⊕ Unit) (LocProd P)}
    (hg : g ∈ Λ.mirabolic) (hh : h ∈ Λ.mirabolic)
    (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum (h⁻¹.val * T * g.val) = Λ.directDatum T := by
  obtain ⟨a, ha_fix, rfl⟩ := mem_mirabolic.1 hg
  obtain ⟨b, hb_fix, hb⟩ := mem_mirabolic.1 (inv_mem hh)
  -- Write `g = a` and `h⁻¹ = b` with integral `a`, `b`. As these fix the last basis vector,
  -- `b T' a` has it as last column exactly if `T'` does.
  have h_col (T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val)ᵀ (.inr ()) = lastBasisVector ↔
        T'ᵀ (.inr ()) = lastBasisVector := by
    have h_last : ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val)ᵀ (.inr ()) =
        Λ.reductionGL b • (T' *ᵥ Λ.reductionGL a • lastBasisVector) := by
      simp only [Units.smul_def, smul_eq_mulVec, mulVec_mulVec, mulVec_single_one]
      rfl
    rw [h_last, ha_fix, mulVec_single_one]
    exact (MulAction.injective (Λ.reductionGL b)).eq_iff' hb_fix
  -- So the datum of `b T' a` modulo `N` is that of `T'`.
  rw [← hb]
  calc Λ.directDatum ((inclGL b).val * T * (inclGL a).val)
      = Λ.liftFn (fun T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
          if ((reductionGL b).val * T' * (reductionGL a).val)ᵀ (.inr ()) = lastBasisVector
          then 1 else 0) T := (congrFun (liftFn_comp_mul _ a b) T).symm
    _ = Λ.directDatum T := by simp only [h_col, directDatum, lastColDatum]

end IsSplitLevel

end

end AutomorphicForm

end
