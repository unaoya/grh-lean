module

public import KeyTheorems.HeckeColength.ElementaryDivisorTheorem
public import New.AutomorphicForm.SourceForms.Integrality
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import KeyTheorems.HeckeColength.General.HeckeEdges
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates

/-!
# Elementary divisor bound for the scaled Hecke operator via edges

Let `l` be a place of a marked set `Λ` above a prime `p`. This file carries the theorem on
elementary divisors, `HeckeColength.FrobeniusCycle.elementary_divisors`, for the edge Hecke operator over
to the normalised Hecke operator `AutomorphicForm.scaledSplitHeckeAtLevel` at `l`. It assumes a
Frobenius cycle that matches the places above `l`. The proof identifies the two operators in
four steps:
* The edges: the cosets of the Hecke operator at `l` are indexed by edges. An edge is determined
  by its origin and its basis change there, because the rational points act freely on the cosets
  of the level (`HeckeColength.Columns.HeckeEdges.eq_of_origin_eq_of_mem_parahoric`).
* The variables: at an a-place that induces `l` or its conjugate, an edge acts by letter matrices
  and powers of `p` (`New.Columns.kroneckerPi_symPowMatrix_eq_letterRep`).
* The weight space splits into monomials at these a-places and a factor on which the edges act
  integrally (`New.Columns.columnWeylEquiv_spec`, `New.Columns.columnIntegralSchur_spec`).
* The module: integral source forms are families of integral vectors indexed by the classes
  (`New.Columns.range_sourceFormOfValues`).

## Main definitions and results

* `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`: given a Frobenius cycle
  that matches the places above `l`, the operator is an edge Hecke operator, so the bound of the
  theorem holds for it.
* `HeckeColength.Columns.HeckeEdges.heckeSplit_apply_rep`: The Hecke operator as a sum over edges.

Notions from other files:
* `MatrixAlgebra.IsOntoUpToColength`: The endomorphism `y` keeps `M`, and for some natural number `i ≤ c` the
  sum `y (M) + p ^ j₀ • M` has index dividing `p ^ i` in `M` (in the sense of `MatrixAlgebra.ColengthDvd`):
  `y` is onto on `M` modulo `p ^ j₀` up to an index `p ^ i`.
* `New.Data.IsMarked`: a marked set `Λ` of primes of `E` is disjoint from its complex conjugate,
  each of its primes is induced by an a-place (an element of `D.aPlaces`), `p` is exceptional
  (`New.Data.IsExceptional`), and `p` is below `D.x₁` and not split in the imaginary quadratic
  field.
* `New.Data.IntegralSourceForm`: the module of the elements of `D.SourceForm` of gauge at most `1`.
* `HeckeColength.FrobeniusCycle`: ring maps `ι s : W → R` for `s` in `ℤ/N`, alternately even and odd, with
  `ι (s + 1) ≡ ι s ^ P` modulo `p`, where `P = p ^ frobExp` and the residue field of `W` has
  `P ^ N` elements.

## Relation to the literature

See `New.UpperBound.Divisibility.ExceptionalPrimes.MarkOperator` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace New.Columns
end New.Columns

@[expose] public section

open HeckeColength

noncomputable section TwistedHeckeType

namespace SchurModule

open Finset Matrix

/-- For a family of column counts, the local matrices at places with empty
weights do not affect the Schur matrix. -/
lemma schur_eq_of_eq_at_nonempty_columns
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {columns : J → ℕ → ℕ} (S : Finset J) (h_card : 1 < Fintype.card I)
    (h_empty : ∀ τ ∉ S, ∀ q : ℕ, 0 < q → q < Fintype.card I → columns τ q = 0)
    (A B : J → Matrix I I ℂ) (h_eq : ∀ τ ∈ S, A τ = B τ) :
    schur columns A = schur columns B := by
  have h_place (τ : J) :
      schur (fun _ : Unit ↦ columns τ) (fun _ ↦ A τ) =
        schur (fun _ : Unit ↦ columns τ) (fun _ ↦ B τ) := by
    by_cases hτ : τ ∈ S
    · rw [h_eq τ hτ]
    · have h_shape (q : ℕ) (hq : 0 < q) (hq' : q < Fintype.card I) :
          columns τ q = if q = 1 then (0 : ℕ) else 0 := by
        simpa only [ite_self] using h_empty τ hτ q hq hq'
      let ψ := oneRowMonomialEquiv (.refl I) h_card h_shape
      have h_const (Z : Matrix I I ℂ)
          (i j : WeylIndex I (fun _ : Unit ↦ columns τ)) :
          schur (fun _ : Unit ↦ columns τ) (fun _ ↦ Z) i j = symPowMatrix 0 0 (ψ j) (ψ i) := by
        simpa only [pow_zero, one_mul, zero_smul, ψ] using
          oneRowMonomialEquiv_spec (.refl I) h_card h_shape 0 Z i j
      exact Matrix.ext fun i j ↦ (h_const _ i j).trans (h_const _ i j).symm
  refine Matrix.ext fun i j ↦ ?_
  rw [schur_apply_eq_prod .refl, schur_apply_eq_prod .refl]
  simp only [h_place]

/-- The Schur matrix factors into a Kronecker product of symmetric powers at
the selected one-row places and a Schur matrix over the other places. -/
lemma schur_apply_eq_mul_kroneckerPi_of_oneRowPlaces
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {N k a : ℕ} [NeZero N] {Q : J → Prop} [DecidablePred Q]
    {columns : J → ℕ → ℕ} (q : I ≃ Fin k) (t : ZMod N ≃ Subtype Q)
    (h_card : 1 < Fintype.card I)
    (h_row : ∀ s : ZMod N, ∀ h : ℕ, 0 < h → h < Fintype.card I →
      columns (t s) h = if h = 1 then a else 0)
    (c : ZMod N → ℂ) (z : J → Matrix I I ℂ) (i j : WeylIndex I columns) :
    (∏ s : ZMod N, c s) ^ a * schur columns z i j =
      schur (fun τ : {τ : J // ¬Q τ} ↦ columns τ) (fun τ ↦ z τ) (fun τ ↦ i τ) (fun τ ↦ j τ) *
        kroneckerPi (fun s : ZMod N ↦ symPowMatrix a (c s • (z (t s))ᵀ.submatrix q.symm q.symm))
          (fun s ↦ oneRowMonomialEquiv q.symm h_card (h_row s) (fun _ ↦ j (t s)))
          (fun s ↦ oneRowMonomialEquiv q.symm h_card (h_row s) (fun _ ↦ i (t s))) := by
  have h_monomial (s : ZMod N) := oneRowMonomialEquiv_spec q.symm h_card (h_row s)
  rw [schur_apply_eq_prod .refl, schur_apply_eq_prod .refl,
    ← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, ← mul_assoc, ← prod_pow,
    ← prod_mul_distrib, mul_comm]
  simp only [h_monomial, kroneckerPi, of_apply]

/-- Below the initial column rank, the columns at height one account for the
whole weight. -/
lemma columnCountAt_eq_oneRow_at_initialColumnStage
    {k t gap firstWeight long u : ℕ} (hk : 0 < k)
    (hu : u < Fintype.card (ColumnBasisIndex (columnStageRank k t 0))) :
    columnCountAt k t gap firstWeight long u = if u = 1 then long else 0 := by
  have h_card : Fintype.card (ColumnBasisIndex (columnStageRank k t 0)) = k := by
    simpa only [columnStageRank, Nat.zero_mul, Nat.add_zero] using card_columnBasisIndex hk
  rw [h_card] at hu
  by_cases h_one : u = 1
  · rw [h_one, ite_eq_left rfl, columnCountAt_one]
  · rw [ite_eq_right h_one]
    exact columnCountAt_eq_zero_of_lt_rank k t gap firstWeight long h_one hu

/-- At the initial column stage, selected places with the same long row
give symmetric-power factors of the Schur matrix. -/
lemma schur_apply_eq_mul_kroneckerPi_of_initialColumnCounts
    {J : Type} [Fintype J] [DecidableEq J] {N k blockLength gap a : ℕ} [NeZero N]
    {Q : J → Prop} [DecidablePred Q]
    (q : ColumnBasisIndex (columnStageRank k blockLength 0) ≃ Fin k)
    (index : ZMod N ≃ Subtype Q) (hk : 1 < k) (firstWeight long : J → ℕ)
    (h_long : ∀ s : ZMod N, long (index s) = a) :
    let I := ColumnBasisIndex (columnStageRank k blockLength 0)
    let columns := columnCountsAt k blockLength gap firstWeight long
    let h_card : 1 < Fintype.card I := by
      simpa only [I, card_columnBasisIndex (Nat.zero_lt_of_lt hk), columnStageRank, Nat.zero_mul,
        Nat.add_zero] using hk
    let h_row : ∀ s : ZMod N, ∀ h : ℕ, 0 < h → h < Fintype.card I →
        columns (index s) h = if h = 1 then a else 0 := fun s h _ hh ↦ by
      simpa only [columns, columnCountsAt, h_long s] using
        columnCountAt_eq_oneRow_at_initialColumnStage
          (gap := gap) (firstWeight := firstWeight (index s)) (long := long (index s))
          (Nat.zero_lt_of_lt hk) hh
    ∀ (c : ZMod N → ℂ) (z : J → Matrix I I ℂ) (i j : WeylIndex I columns),
      (∏ s : ZMod N, c s) ^ a * schur columns z i j =
        schur (fun τ : {τ : J // ¬Q τ} ↦ columns τ) (fun τ ↦ z τ) (fun τ ↦ i τ) (fun τ ↦ j τ) *
          kroneckerPi
            (fun s : ZMod N ↦ symPowMatrix a (c s • (z (index s))ᵀ.submatrix q.symm q.symm))
            (fun s ↦ oneRowMonomialEquiv q.symm h_card (h_row s) (fun _ ↦ j (index s)))
            (fun s ↦ oneRowMonomialEquiv q.symm h_card (h_row s) (fun _ ↦ i (index s))) := by
  intro I columns h_card h_row c z i j
  exact schur_apply_eq_mul_kroneckerPi_of_oneRowPlaces q index h_card h_row c z i j

open HeckeColength.Columns in
/-- Over the `p`-integral ring, the Schur matrix of a rational matrix has an integral model
if that matrix is locally integral at the embeddings where the columns can be nonempty. -/
lemma exists_integralSchur_of_localIntGL_on_support
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype J] [DecidableEq J] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {κ : J → ℕ → ℕ} (S : Finset J) (h_rank : 1 < Fintype.card n)
    (h_empty : ∀ τ ∉ S, ∀ h : ℕ, 0 < h → h < Fintype.card n → κ τ h = 0)
    (emb : J → E →+* ℂ) (γ : GL n E)
    (h_integral : ∀ τ ∈ S, let v := placeOfEmb (ιₚ.comp (emb τ))
      localGL v γ ∈ localIntGL n v) :
    ∃ A : GL (WeylIndex n κ) embValRing,
      schur κ (fun τ ↦ γ.val.map (emb τ)) = A.val.map embValRing.subtype := by
  let g (τ : J) : GL n embValRing :=
    if hτ : τ ∈ S then
      let v := placeOfEmb (ιₚ.comp (emb τ))
      let toIntegral : valuationRingAt v →+* embValRing :=
        (emb τ).restrict _ _ fun _ ↦ (isEquiv_placeOfEmb _).le_one_iff_le_one.2
      intGL.map toIntegral ⟨γ, localGL_mem_localIntGL_iff.1 (h_integral τ hτ)⟩
    else 1
  let A : GL (WeylIndex n κ) embValRing :=
    (MonoidHom.toHomUnits (weylRep κ 0)) g
  have hA : A.val = schur κ (fun τ ↦ (g τ).val) := by
    simp [A, weylRep]
  refine ⟨A, ?_⟩
  rw [hA, ← schur_map .refl]
  apply schur_eq_of_eq_at_nonempty_columns S h_rank h_empty
  intro τ hτ
  simp only [g, dite_eq_left hτ]
  rfl

end SchurModule

namespace AutomorphicForm

open NumberField

/-- A map realizing all integral values at integral class representatives has image
equal to the integral lattice in the trivial-character level space. -/
theorem range_eq_integralFormAt_one_of_values
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K : Subgroup (Gf E n)} [IsLevel K]
    {r : StdClasses K → Gf E n}
    (hr : ∀ x, DoubleCoset.mk stdRatPoints K (r x) = x)
    (hr_int : ∀ x, r x ∈ integralAbove n p)
    (f : (StdClasses K → WeylIndex n κ → embValRing) →ₗ[embValRing]
      levelSpace (algFormRep κ e) K 1)
    (hf : ∀ F x, (f F).val.val (r x) = fun i ↦ (F x i : ℂ)) :
    f.range = (IntegralFormAt (levelSpace (algFormRep κ e) K 1) 1).comap
      ((levelSpace (algFormRep κ e) K 1).subtype.restrictScalars embValRing) := by
  have h_reps (g : Gf E n) : ∃ (x : StdClasses K) (η : U (stdSpace E n).J) (u : K),
      g = stdEmbFin η * r x * u := exists_eq_map_mul_rep_mul stdEmbFin K hr g
  have h_level (u : K) : (1 : Gf E n)⁻¹ * u.val * 1 ∈ integralAbove n p := by
    simpa only [inv_one, one_mul, mul_one] using
      (stdLevel_le_localLevel (IsLevel.le u.prop) : u.val ∈ integralAbove n p)
  have h_mem (φ : levelSpace (algFormRep κ e) K 1) :
      φ.val ∈ IntegralFormAt (levelSpace (algFormRep κ e) K 1) 1 ↔
        ∀ x i, ‖ιₚ (φ.val.val (r x) i)‖ ≤ 1 := by
    rw [mem_integralFormAt_iff_weylGauge_le_at_reps φ.prop 1 r h_reps h_level]
    simpa only [mul_one] using forall_congr' fun x ↦ weylGauge_le_one_iff
      (κ := κ) (e := e) (φ.val.val (r x)) (hr_int x)
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · rintro _ ⟨F, rfl⟩
    apply (h_mem (f F)).2
    intro x i
    rw [hf F x]
    exact (F x i).prop
  · let F : StdClasses K → WeylIndex n κ → embValRing :=
      fun x i ↦ ⟨φ.val.val (r x) i, (h_mem φ).1 hφ x i⟩
    exact ⟨F, levelSpace_ext_doubleCosets hr (hf F)⟩

end AutomorphicForm

namespace New.Columns
open HeckeColength.Columns

open Matrix Finset FrobeniusCycle Gf Data ComplexConjugate WithZero NumberField

/-! ### The variables -/

section Variables

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k N p r : ℕ}
  [Fact p.Prime] {l : FinPlace E} {O : ValuationSubring ℂ}

/-- The action on the variables of one letter `s`. Let `T` be a Frobenius cycle for `p` on the
valuation ring `W` of `l`: it assigns to each letter a ring map `T.embedding s` from `W` to `O` and
a parity. Let `T.embedding s` be the embedding `φ` if `s` is even and `φ ∘ conj` if `s` is odd. Let
`γ` be unitary with `γ⁻¹ = g d⁻¹ β`, where `g` and `β` lie in `GL_k(W)` and
`d = diag(p, …, p, 1, …, 1)` has `p` at the coordinates that `q` numbers below `r`. Here
`latticeGL q l` reads a matrix over `W` in the basis numbered by `q`, and the letter matrix of `g`
is `g` under `T.embedding s`, inverted and transposed for odd `s`. The variable `(i, s)` is deep if
`r ≤ i` for even `s` and if `i < r` for odd `s`; `T.deepIndicator r (i, s)` is `1` for deep
variables and `0` for the others. Apply `φ ∘ conj` to the entries of `γ`, transpose, and multiply by
`p` if `s` is even. The result is the letter matrix of `g`, times the diagonal matrix with `p` at
the deep variables and `1` elsewhere, times the letter matrix of `β`. -/
lemma smul_transpose_map_eq_letterMatrix (T : FrobeniusCycle N (valuationRingAt l) O)
    (hTp : T.p = p) (q : n ≃ Fin k) (s : ZMod N) (φ : E →+* ℂ)
    (hι : ∀ x : valuationRingAt l, T.embedding s x = (if T.isEven s then φ else φ.comp conj) x)
    {γ : U (stdSpace E n).J} {g β : GL (Fin k) (valuationRingAt l)}
    (hγ : (γ : GL n E)⁻¹ = latticeGL q l g * (blockScaling E q p r)⁻¹ * latticeGL q l β) :
    (if T.isEven s then (p : ℂ) else 1) •
        ((γ : GL n E).val.map (φ.comp conj))ᵀ.submatrix q.symm q.symm =
      (T.letterMatrix s g * diagonal (fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)) *
        T.letterMatrix s β).map O.subtype := by
  -- `F` applies the embedding of the letter to the entries of a matrix and numbers the coordinates.
  let ψ : E →+* ℂ := if T.isEven s then φ else φ.comp conj
  let F : Matrix n n E →+* Matrix (Fin k) (Fin k) ℂ :=
    (reindexRingEquiv ℂ q).toRingHom.comp ψ.mapMatrix
  have hF (x : GL (Fin k) (valuationRingAt l)) :
      F (latticeGL q l x).val = (x.val.map (T.embedding s)).map O.subtype :=
    Matrix.ext fun i j ↦ by simp [F, ψ, latticeGL_apply, hι]
  have hF_diagonal (v : n → E) : F (diagonal v) = diagonal fun i : Fin k ↦ ψ (v (q.symm i)) :=
    Matrix.ext fun i j ↦ by simp [F, diagonal_apply]
  rw [Matrix.map_mul, Matrix.map_mul]
  cases hs : T.isEven s
  · -- Odd letter: transpose `γ = β⁻¹ d g⁻¹`.
    have hγ_eq : γ.val = latticeGL q l β⁻¹ * blockScaling E q p r * latticeGL q l g⁻¹ := by
      simp [inv_eq_iff_eq_inv.1 hγ, mul_assoc]
    have hd : (F (blockScaling E q p r).val)ᵀ =
        (diagonal fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)).map O.subtype := by
      rw [coe_blockScaling, hF_diagonal, diagonal_transpose, diagonal_map (map_zero _)]
      congr with i
      by_cases hi : i < r <;> simp [deepIndicator, hs, hTp, hi]
    have h_letter (x : GL (Fin k) (valuationRingAt l)) :
        (F (latticeGL q l x⁻¹).val)ᵀ = (T.letterMatrix s x).map O.subtype := by
      simp [hF, letterMatrix, hs, transpose_map, -map_inv]
    calc _ = (F γ.val.val)ᵀ := Matrix.ext fun i j ↦ by simp [F, ψ, hs]
      _ = _ := by
          simp only [hγ_eq, Units.val_mul, map_mul, transpose_mul, hd, h_letter, Matrix.mul_assoc]
  · -- Even letter: `γ` is unitary, so its conjugate transpose is `γ⁻¹ = g d⁻¹ β`.
    have h_unitary : γ.val⁻¹.val = γ.val.valᴴ := U.inv_val_eq_conjTranspose γ
    have hd : (p : ℂ) • F (blockScaling E q p r)⁻¹.val =
        (diagonal fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)).map O.subtype := by
      rw [coe_blockScaling_inv, hF_diagonal, ← diagonal_smul, diagonal_map (map_zero _)]
      congr with i
      by_cases hi : i < r <;> simp [deepIndicator, hs, hTp, hi, ← not_lt, NeZero.ne p]
    have h_letter (x : GL (Fin k) (valuationRingAt l)) : F (latticeGL q l x).val =
        (T.letterMatrix s x).map O.subtype := by simp [hF, letterMatrix, hs]
    calc _ = (p : ℂ) • F γ.val⁻¹.val := by
          simp only [h_unitary, F, ψ, hs, ite_true]
          rfl
      _ = _ := by
          simp only [hγ, Units.val_mul, map_mul, ← hd, h_letter, Matrix.mul_smul, Matrix.smul_mul]

/-- Let `γ` be unitary with `γ⁻¹ = g d⁻¹ β` (`g`, `β` in `GL_k` over the valuation ring of `l`,
`d = diag(p, …, p, 1, …, 1)` with `r` entries `p`), and let the Frobenius cycle `T` embed that ring
by `φ s` at even letters `s` and by `φ s ∘ conj` at odd ones. Apply `φ s ∘ conj` to `γ`, transpose,
multiply by `p` for even `s`, and take the tensor product over `s` of the `a`-th symmetric powers.
The result is `T.letterRep a g * T.depthPower k a r * T.letterRep a β`. Here `T.letterRep a` is the
representation on the monomials, and `T.depthPower k a r` is the diagonal matrix whose entry at a
monomial is `p` to its total degree in the deep variables. -/
lemma kroneckerPi_symPowMatrix_eq_letterRep [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) O)
    (hTp : T.p = p) (q : n ≃ Fin k) (a : ℕ) (φ : ZMod N → E →+* ℂ)
    (hι : ∀ (s : ZMod N) (x : valuationRingAt l),
      T.embedding s x = (if T.isEven s then φ s else (φ s).comp conj) x)
    {γ : U (stdSpace E n).J} {g β : GL (Fin k) (valuationRingAt l)}
    (hγ : (γ : GL n E)⁻¹ = latticeGL q l g * (blockScaling E q p r)⁻¹ * latticeGL q l β) :
    (kroneckerPi fun s : ZMod N ↦ symPowMatrix a ((if T.isEven s then (p : ℂ) else 1) •
        ((γ : GL n E).val.map ((φ s).comp conj))ᵀ.submatrix q.symm q.symm)) =
      (T.letterRep a g * T.depthPower k a r * T.letterRep a β).map O.subtype := by
  -- Symmetric powers and tensor products are multiplicative.
  simp only [smul_transpose_map_eq_letterMatrix T hTp q _ _ (hι _) hγ, symPowMatrix_map,
    kroneckerPi_map, letterRep_apply, depthPower, diagonal_pow_depth, ← kroneckerPi_mul, ← map_mul]

end Variables

/-! ### Lattices at a finite place -/

/-- The number of coordinates of the first definite space exceeds one. -/
lemma columnWeylRank {P : Parameters} (D : Data P) : 1 < Fintype.card (D.X 0) := by
  have h_card : Fintype.card (D.X 0) = D.k := by simp [D.card_X 0]
  exact (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k).trans_eq h_card.symm

/-- The positive column heights below the rank of the first definite space are confined to one. -/
lemma columnWeightOneRow {P : Parameters} {D : Data P} {τ : D.Φ} {b : ℕ}
    (hb : (if τ ∈ D.aPlaces then D.a else 0) = b) :
    ∀ i > 0, i < Fintype.card (D.X 0) → (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ i = if i = 1 then b else 0 := by
  intro i _ hi
  simpa only [columnCountsAt, firstRowExcessAt, hb] using
    columnCountAt_eq_oneRow_at_initialColumnStage (t := D.t) (gap := D.gap)
      (firstWeight := D.liftWeight 1 τ) (long := firstRowExcessAt D.aPlaces D.a τ) D.k_pos hi

/-- The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials
in the numbering `q`. -/
noncomputable def schurMonomialEquiv {P : Parameters} {D : Data P} (q : D.X 0 ≃ Fin D.k)
    {τ : D.Φ} {b : ℕ} (hb : (if τ ∈ D.aPlaces then D.a else 0) = b) :
    WeylIndex (D.X 0) (fun _ : Unit ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ) ≃ Monomials (Fin D.k) b :=
  oneRowMonomialEquiv q.symm (columnWeylRank D) (columnWeightOneRow hb)

/-- Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices
at the remaining places. -/
noncomputable def columnWeylEquiv {P : Parameters} {D : Data P} {N : ℕ} [NeZero N]
    {Q : D.Φ → Prop} [DecidablePred Q] (q : D.X 0 ≃ Fin D.k) (t : ZMod N ≃ Subtype Q)
    (h_aPlace : ∀ s : ZMod N, (t s).val ∈ D.aPlaces) :
    WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) ≃
      Exponents N D.k D.a × WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ :=
  (Equiv.piEquivPiSubtypeProd Q _).trans
    ((t.piCongr fun s ↦ (schurMonomialEquiv q (ite_eq_left (h_aPlace s))).symm.trans
      (Equiv.piUnique _)).symm.prodCongr (Equiv.refl _))

/-- At an a-place, lift the given matrix to the valuation ring of the conjugate place
and embed its entries in the integral complex numbers. At other places use the identity
matrix, since the Schur weight has degree zero. -/
noncomputable def columnLocalMatrix {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Prop} {γ : GL (D.X 0) D.E}
    (hγ : ∀ τ ∈ D.aPlaces, S τ →
      localGL (star (inducedPlace τ)) γ ∈ localIntGL (D.X 0) (star (inducedPlace τ)))
    (τ : Subtype S) : GL (D.X 0) embValRing :=
  if hτ : τ.val ∈ D.aPlaces then
    let v : FinPlace D.E := placeOfEmb (weightEmbedding ιₚ τ.val)
    let ι : valuationRingAt v →+* embValRing :=
      ((Φ τ.val).comp conj).restrict _ _ fun _ ↦ (isEquiv_placeOfEmb _).le_one_iff_le_one.2
    have h_star : star (inducedPlace τ.val) = v := (placeOfEmb_comp_star _).symm
    intGL.map ι ⟨γ, localGL_mem_localIntGL_iff.1 (h_star ▸ hγ τ hτ τ.2)⟩
  else 1

/-- The integral Schur matrix on the chosen places is the untwisted Weyl representation
of their integral matrices. -/
noncomputable def columnIntegralSchur {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Prop} [DecidablePred S] {γ : GL (D.X 0) D.E}
    (hγ : ∀ τ ∈ D.aPlaces, S τ →
      localGL (star (inducedPlace τ)) γ ∈ localIntGL (D.X 0) (star (inducedPlace τ))) :
    GL (WeylIndex (D.X 0) fun τ : Subtype S ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ) embValRing :=
  (MonoidHom.toHomUnits (weylRep (fun τ : Subtype S ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ) 0)) (columnLocalMatrix hγ)

section Columns

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The source form with given values in `embValRing`, the `p`-integral complex numbers, at the
representatives `ρ x` of the classes. -/
def sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x) :
    (StdClasses (D.levelX 0) → WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → embValRing) →ₗ[embValRing]
      D.SourceForm :=
  let coordinates : D.SourceForm ≃ₗ[ℂ]
      (StdClasses (D.levelX 0) → WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) :=
    freeLevelEquiv stdEmbFin ((stdSpace D.E (D.X 0)).weightRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0)) 1
      D.classAut_levelX_zero_eq_bot hρ
  coordinates.symm.toLinearMap.restrictScalars _ ∘ₗ
    ((Algebra.linearMap embValRing ℂ).compLeft _).compLeft _

/-- The source form with values `F` takes the value `F x` at the representative of the class `x`. -/
lemma sourceFormOfValues_apply_rep {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (F : StdClasses (D.levelX 0) → WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → embValRing)
    (x : StdClasses (D.levelX 0)) :
    (sourceFormOfValues hρ F).val.val (ρ x) = fun i : WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) ↦
      (F x i : ℂ) :=
  congrFun ((freeLevelEquiv stdEmbFin
    ((stdSpace D.E (D.X 0)).weightRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0)) 1
    D.classAut_levelX_zero_eq_bot hρ).apply_symm_apply (fun c i ↦ (F c i : ℂ))) x

end Columns

/-! ### The bound for the scaled Hecke operator -/

open scoped Classical in
/-- The scaled operator on level forms is the edge Hecke operator in integral coordinates.
The selected weight factors give the letter matrices, and the remaining factors act through
the integral transition of each edge. -/
lemma isOntoUpToColength_scaledSplitHeckeAtLevel_of_edgeCoordinates
    {E n H : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype H] [DecidableEq H] {k N p r a : ℕ} [NeZero N]
    [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    {K : Subgroup (Gf E n)} [IsLevel K] {hl : l.IsSplit}
    (C : HeckeEdges k p r K hl) (hK : maxCompactAt n l ≤ K)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (hp_val : l.valuation E p = exp (-1))
    (T : FrobeniusCycle N (valuationRingAt l) embValRing)
    (hp_nonunit : ¬IsUnit (T.p : embValRing)) (hTp : T.p = p)
    (φ : ZMod N → E →+* ℂ)
    (hι : ∀ (i : ZMod N) (x : valuationRingAt l),
      T.embedding i x = (if T.isEven i then φ i else (φ i).comp conj) x)
    (κ : InfinitePlace E → ℕ → ℕ)
    (J : WeylIndex n κ ≃ Exponents N k a × H)
    (transition : ClassEdges K l k r → GL H embValRing)
    (h_schur : ∀ (e : ClassEdges K l k r) (i j : WeylIndex n κ),
      (∏ s : ZMod N, if T.isEven s then (p : ℂ) else 1) ^ a *
          schur κ (fun τ ↦ (C.rationalPart e).val.val.map ((Φ τ).comp conj)) i j =
        transition e (J i).2 (J j).2 *
          kroneckerPi (fun s : ZMod N ↦ symPowMatrix a
            ((if T.isEven s then (p : ℂ) else 1) •
              ((C.rationalPart e).val.val.map ((φ s).comp conj))ᵀ.submatrix
                C.numbering.symm C.numbering.symm)) (J j).1 (J i).1)
    (f : (StdClasses K → WeylIndex n κ → embValRing) →ₗ[embValRing]
      levelSpace (algFormRep κ 0) K)
    (h_eval : ∀ F x, (f F).val.val (C.rep x) = fun i ↦ (F x i : ℂ))
    {M : Submodule embValRing (levelSpace (algFormRep κ 0) K)} (h_range : f.range = M)
    {θ : ℝ} (h_size : T.IsLargeDegree k a r θ) (j₀ : ℕ) :
    IsOntoUpToColength (T.p : embValRing) M j₀
      (scaledSplitHeckeAtLevel (p := p) (algFormRep κ 0) K IsLevel.le hK
        hl r (a * #{i : ZMod N | T.isEven i}))
      ((3 * divisorConstant N T.P k a r + θ * j₀) *
        Module.finrank ℂ (levelSpace (algFormRep κ 0) K)) := by
  classical
  have hr : r < k := by linarith [h_size.block_pos, h_size.two_mul_block_le]
  have := T.finite_residueField
  have : Fintype (ParahoricCosets (valuationRingAt l) k r) := .ofFinite _
  let 𝓔 : EdgeCoordinates (valuationRingAt l) embValRing k r (StdClasses K) H :=
    { origin := C.origin
      originBasisChange := C.originBasisChange
      terminusBasisChange b := b.out⁻¹
      transition := transition
      mk_terminusBasisChange_inv b := by rw [inv_inv, QuotientGroup.out_eq']
      eq_of_origin_eq := C.eq_of_origin_eq_of_mem_parahoric hp_val hK h_free }
  let Y := scaledSplitHeckeAtLevel (p := p) (algFormRep κ 0) K IsLevel.le hK
    hl r (a * #{i : ZMod N | T.isEven i})
  have h_edge (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r)
      (i j : WeylIndex n κ) :
      (p : ℂ) ^ (a * #{i : ZMod N | T.isEven i}) *
          schur κ (fun τ ↦ (C.rationalPart (x, b)).val.val.map ((Φ τ).comp conj)) i j =
        𝓔.transition (x, b) (J i).2 (J j).2 *
          (T.letterRep a (𝓔.originBasisChange (x, b)) * T.depthPower k a r *
            T.letterRep a (𝓔.terminusBasisChange b)) (J j).1 (J i).1 := by
    rw [pow_mul', ← prod_const, prod_filter, h_schur,
      kroneckerPi_symPowMatrix_eq_letterRep T hTp C.numbering a φ hι
        (C.rationalPart_inv x b)]
    rfl
  have h_weight (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ) :
      (stdSpace E n).weightRep κ 0 γ v =
        schur κ (fun τ : InfinitePlace E ↦ (γ : GL n E).val.map ((Φ τ).comp conj)) *ᵥ v := by
    simp [stdSpace_weightRep_apply, weylRep]
  have h_lift : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator a J 𝓔 := by
    refine LinearMap.ext fun F ↦ levelSpace_ext_doubleCosets C.mk_rep fun x ↦ ?_
    simp only [LinearMap.comp_apply, Y, coe_scaledSplitHeckeAtLevel_apply,
      Submodule.coe_smul, Pi.smul_apply, C.heckeSplit_apply_rep hp_val hr hK (f F).2,
      h_eval, edgeHeckeOperator_apply]
    have h_origin : C.origin = 𝓔.origin := rfl
    ext i
    push_cast
    simp only [h_weight, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct,
      mul_sum, ← mul_assoc, h_edge, h_origin]
  have h_dim : (Module.finrank ℂ (levelSpace (algFormRep κ 0) K) : ℝ) =
      Nat.card (StdClasses K) * Nat.card (WeylIndex n κ) := by
    simp [Space.finrank_levelSpace_formTranslation (stdSpace E n) (κ, 0) 1 h_free]
  rw [h_dim, ← h_range]
  exact T.elementary_divisors hp_nonunit h_size J 𝓔 f h_lift j₀

open scoped Classical in
/-- A Frobenius cycle of one-row weights gives an upper bound
`(3 * divisorConstant + θ * j₀) * dim` on the truncated colength of the scaled Hecke operator.
The remaining nonempty weights read integral transition matrices away from the marked pair. -/
lemma isOntoUpToColength_scaledSplitHeckeAtLevel_of_oneRowCycle
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {k N p r a : ℕ} [NeZero N] [Fact p.Prime] [PadicPlace p]
    {l : FinPlace E} {K : Subgroup (Gf E n)} [IsLevel K]
    (hl : l.IsSplit) (hp_mem : (p : 𝓞 E) ∈ l.asIdeal) (hp_val : l.valuation E p = exp (-1))
    (hK : maxCompactAt n l ≤ K)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (q : n ≃ Fin k) (h_rank : 1 < Fintype.card n)
    {κ : InfinitePlace E → ℕ → ℕ} (A : Finset (InfinitePlace E))
    {Q : InfinitePlace E → Prop} (t : ZMod N ≃ Subtype Q)
    (h_row : ∀ i : ZMod N, ∀ h : ℕ, 0 < h → h < Fintype.card n →
      κ (t i) h = if h = 1 then a else 0)
    (h_empty : ∀ τ ∉ A, ∀ h : ℕ, 0 < h → h < Fintype.card n → κ τ h = 0)
    (h_away : ∀ τ ∈ A, ¬Q τ → let v := placeOfEmb (weightEmbedding ιₚ τ)
      v ≠ l ∧ star v ≠ l)
    (T : FrobeniusCycle N (valuationRingAt l) embValRing)
    (hp_nonunit : ¬IsUnit (T.p : embValRing)) (hTp : T.p = p)
    (hι : ∀ (i : ZMod N) (x : valuationRingAt l),
      T.embedding i x = (if T.isEven i then Φ (t i).val else (Φ (t i).val).comp conj) x)
    {θ : ℝ} (h_size : T.IsLargeDegree k a r θ) (j₀ : ℕ) :
    let S := levelSpace (algFormRep κ 0) K 1
    let M := (IntegralFormAt S 1).comap (S.subtype.restrictScalars embValRing)
    IsOntoUpToColength (p : embValRing) M j₀
      (scaledSplitHeckeAtLevel (p := p) (algFormRep κ 0) K IsLevel.le hK
        hl r (a * #{i : ZMod N | T.isEven i}))
      ((3 * divisorConstant N T.P k a r + θ * j₀) * Module.finrank ℂ S) := by
  intro S M
  obtain ⟨C⟩ := nonempty_heckeEdges r K hl q hp_mem
  let H := WeylIndex n fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ κ τ
  let J : WeylIndex n κ ≃ Exponents N k a × H :=
    (Equiv.piEquivPiSubtypeProd Q _).trans
      ((t.piCongr fun i ↦ (oneRowMonomialEquiv C.numbering.symm h_rank (h_row i)).symm.trans
        (Equiv.piUnique _)).symm.prodCongr (Equiv.refl _))
  let active : Finset {τ : InfinitePlace E // ¬Q τ} := univ.filter fun τ ↦ τ.val ∈ A
  have h_transition (edge : ClassEdges K l k r) :
      ∃ B : GL H embValRing,
        schur (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ κ τ)
          (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦
            (C.rationalPart edge).val.val.map ((Φ τ.val).comp conj)) = B.val.map embValRing.subtype := by
    refine SchurModule.exists_integralSchur_of_localIntGL_on_support active h_rank
      (fun τ hτ ↦ h_empty τ (fun h ↦ hτ (mem_filter.2 ⟨mem_univ _, h⟩)))
      (fun τ ↦ (Φ τ.val).comp conj) (C.rationalPart edge).val ?_
    intro τ hτ
    obtain ⟨h_ne, h_ne_star⟩ := h_away τ (mem_filter.1 hτ).2 τ.prop
    exact C.localGL_rationalPart_mem_localIntGL edge (natCast_mem_placeOfEmb _) h_ne h_ne_star
  choose B hB using h_transition
  let coordinates : S ≃ₗ[ℂ] (StdClasses K → WeylIndex n κ → ℂ) :=
    freeLevelEquiv stdEmbFin ((stdSpace E n).weightRep κ 0) 1 h_free C.mk_rep
  let F : (StdClasses K → WeylIndex n κ → embValRing) →ₗ[embValRing] S :=
    coordinates.symm.toLinearMap.restrictScalars _ ∘ₗ
      ((Algebra.linearMap embValRing ℂ).compLeft _).compLeft _
  have h_eval (G : StdClasses K → WeylIndex n κ → embValRing) (x : StdClasses K) :
      (F G).val.val (C.rep x) = fun i ↦ (G x i : ℂ) :=
    congrFun (coordinates.apply_symm_apply (fun c i ↦ (G c i : ℂ))) x
  have h_range : F.range = M :=
    AutomorphicForm.range_eq_integralFormAt_one_of_values C.mk_rep C.rep_mem_integralAbove F h_eval
  have h_result := isOntoUpToColength_scaledSplitHeckeAtLevel_of_edgeCoordinates C hK h_free hp_val
    T hp_nonunit hTp (fun i ↦ Φ (t i).val) hι κ J B (fun edge i j ↦ by
      have h_factor := SchurModule.schur_apply_eq_mul_kroneckerPi_of_oneRowPlaces C.numbering t
        h_rank h_row (fun x ↦ if T.isEven x then (p : ℂ) else 1)
        (fun τ ↦ (C.rationalPart edge).val.val.map ((Φ τ).comp conj)) i j
      rw [hB edge] at h_factor
      exact h_factor) F h_eval h_range h_size j₀
  simpa only [hTp] using h_result

/-! ## Standard data -/

section Columns

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Let `ρ` pick a matrix `ρ x` in each class `x`, a double coset for the rational points and the
level. The map `sourceFormOfValues hρ` sends a family of vectors over `embValRing` to the source
form with these values at the `ρ x`. If every `ρ x` is integral at the primes above `p`, then its
range is the module of integral source forms. -/
lemma range_sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (hρ_int : ∀ x : StdClasses (D.levelX 0), ρ x ∈ integralAbove (D.X 0) p) :
    (sourceFormOfValues hρ).range = D.IntegralSourceForm := by
  exact AutomorphicForm.range_eq_integralFormAt_one_of_values hρ hρ_int
    (sourceFormOfValues hρ) (sourceFormOfValues_apply_rep hρ)

end Columns

/-- In the coordinates of `columnWeylEquiv`, the Schur matrix factors as the transposed
symmetric powers at the selected places and the Schur matrix outside them. -/
lemma columnWeylEquiv_spec {P : Parameters} {D : Data P} {N : ℕ} [NeZero N]
    {Q : D.Φ → Prop} [DecidablePred Q] (q : D.X 0 ≃ Fin D.k) (t : ZMod N ≃ Subtype Q)
    (h_aPlace : ∀ s : ZMod N, (t s).val ∈ D.aPlaces)
    (c : ZMod N → ℂ) (z : D.Φ → Matrix (D.X 0) (D.X 0) ℂ)
    (i j : WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))) :
    let J := columnWeylEquiv q t h_aPlace
    (∏ s : ZMod N, c s) ^ D.a * schur (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) z i j =
      schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ) (fun τ : {τ : D.Φ // ¬Q τ} ↦ z τ)
          (J i).2 (J j).2 *
        kroneckerPi
          (fun s : ZMod N ↦ symPowMatrix D.a (c s • (z (t s))ᵀ.submatrix q.symm q.symm))
          (J j).1 (J i).1 := by
  exact SchurModule.schur_apply_eq_mul_kroneckerPi_of_initialColumnCounts
    (blockLength := D.t) (gap := D.gap) q t
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)
    (fun s ↦ ite_eq_left (h_aPlace s)) c z i j

/-- The entries of the integral Schur matrix agree with the Schur matrix over the complex numbers. -/
lemma columnIntegralSchur_spec {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Prop} [DecidablePred S] {γ : GL (D.X 0) D.E}
    (hγ : ∀ τ ∈ D.aPlaces, S τ →
      localGL (star (inducedPlace τ)) γ ∈ localIntGL (D.X 0) (star (inducedPlace τ))) :
    schur (fun τ : Subtype S ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ)
        (fun τ : Subtype S ↦ γ.val.map ((Φ τ.val).comp conj)) =
      (columnIntegralSchur hγ).val.map embValRing.subtype := by
  let places : Finset (Subtype S) := univ.filter fun τ ↦ τ.val ∈ D.aPlaces
  have h_val : (columnIntegralSchur hγ).val =
      schur (fun τ : Subtype S ↦ columnCountsAt D.k D.t D.gap (D.liftWeight 1)
        (firstRowExcessAt D.aPlaces D.a) τ) (fun τ ↦ (columnLocalMatrix hγ τ).val) := by
    simp [columnIntegralSchur, weylRep]
  rw [h_val, ← schur_map .refl]
  refine SchurModule.schur_eq_of_eq_at_nonempty_columns places (columnWeylRank D) ?_ _ _ ?_
  · intro τ hτ i hi hk
    have h_not : τ.val ∉ D.aPlaces := fun h ↦ hτ (by simp [places, h])
    simpa only [ite_self] using columnWeightOneRow (D := D) (τ := τ.val) (b := 0)
      (ite_eq_right h_not) i hi hk
  · intro τ hτ
    have h_mem := (mem_filter.1 hτ).2
    rw [columnLocalMatrix, dite_eq_left h_mem]
    rfl

/-- Let `Λ` be a marked set of primes above `p` and `l ∈ Λ`. Let `T` be a Frobenius cycle on the
valuation ring `W` of `l`: ring maps `T.embedding i` to `embValRing` for `i` modulo `N`, alternately
even and odd, each congruent modulo `p` to the `P`-th power of the one before, with
`P = p ^ T.frobExp` and `P ^ N` the size of the residue field. Assume that `T.p = p` is not a unit,
that `t` numbers the a-places that induce `l` or `star l`, that `T.embedding i` is the embedding
`Φ (t i)`, composed with conjugation unless `i` is even, and that `heckeScalingExponent l` is `a`
times the number of even letters. With `k = D.k`, `a = D.a` and `r` the least natural number with
`D.m ≤ p ^ r` (`D.ceilLogLifts p`), assume the size conditions `IsLargeDegree`: `0 < r`, `2 r ≤ k`,
`0 < θ ≤ 1`, `a ^ 4 ≤ q` and `(N k log q / θ) ^ 5 P ^ (3 r) ≤ a`, where `q = P ^ N`. Let `Y` be the
scaled Hecke operator at `l`. Then `Y` preserves the module `M` of integral source forms, and for
every natural `j₀` the index of `Y M + p ^ j₀ M` in `M` divides `p ^ e` for a natural
`e ≤ (3 c + θ j₀) * dim`. Here `c = divisorConstant N T.P k a r = N a (P ^ (-2 r) + r ^ 2 / (k P))`, and
`dim` is the complex dimension of `D.SourceForm`. -/
lemma isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E} {N : ℕ} {W : ValuationSubring D.E} {θ : ℝ}
    {Q : D.Φ → Prop} [NeZero N] (hΛ : D.IsMarked Λ) (hlΛ : l ∈ Λ)
    (hW : W = (l.valuation D.E).valuationSubring) (T : FrobeniusCycle N W embValRing)
    (hp_nonunit : ¬IsUnit (T.p : embValRing)) (hTp : T.p = p) (t : ZMod N ≃ Subtype Q)
    (hQ : ∀ σ : D.Φ, Q σ ↔ σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l))
    (hι : ∀ (i : ZMod N) (x : W),
      T.embedding i x = (if T.isEven i then Φ (t i).val else (Φ (t i)).comp conj) x)
    (h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i})
    (h_size : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) θ) (j₀ : ℕ) :
    IsOntoUpToColength (T.p : embValRing) D.IntegralSourceForm j₀
      (scaledSplitHeckeAtLevel (p := p)
        (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1)
          (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0))
        (D.levelX 0) IsLevel.le (maxCompactAt_le_of_prime_not_dvd_congruenceNorms
          (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
          (hΛ.not_dvd_M_mul_N).2.2 (hΛ.natCast_mem_asIdeal hlΛ) le_rfl)
        (hΛ.isSplit hlΛ) (D.ceilLogLifts p) (D.heckeScalingExponent l))
      ((3 * divisorConstant N T.P D.k D.a (D.ceilLogLifts p) + θ * j₀) * Module.finrank ℂ
        D.SourceForm) := by
  -- Evaluation at representatives of the classes turns integral source forms into families of
  -- integral vectors, and the scaled Hecke operator into the edge Hecke operator of the edges at
  -- `l`.
  classical
  subst hW
  set r : ℕ := D.ceilLogLifts p
  have hl : l.IsSplit := hΛ.isSplit hlΛ
  have hp_val : l.valuation D.E p = exp (-1) := hΛ.valuation_natCast_eq_exp_neg_one hlΛ
  have hK : maxCompactAt (D.X 0) l ≤ D.levelX 0 :=
    maxCompactAt_le_of_prime_not_dvd_congruenceNorms
      (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
      (hΛ.not_dvd_M_mul_N).2.2 (hΛ.natCast_mem_asIdeal hlΛ) le_rfl
  -- The edges, the splitting `J` of the weight space, and the integral matrices `m e` by which the
  -- rational parts of the edges act outside `Q`.
  have q : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0])
  obtain ⟨C⟩ : Nonempty (HeckeEdges D.k p r (D.levelX 0) hl) :=
    nonempty_heckeEdges r (D.levelX 0) hl q (hΛ.natCast_mem_asIdeal hlΛ)
  have h_aPlace (i : ZMod N) : (t i).val ∈ D.aPlaces := ((hQ (t i)).1 (t i).2).1
  let H : Type := WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) τ
  let J := columnWeylEquiv C.numbering t h_aPlace
  have hJ := columnWeylEquiv_spec C.numbering t h_aPlace
  have h_off (e : ClassEdges (D.levelX 0) l D.k r) (τ : D.Φ) (hτ : τ ∈ D.aPlaces)
      (hτQ : ¬Q τ) :
      localGL (star (inducedPlace τ)) (C.rationalPart e).val ∈
        localIntGL (D.X 0) (star (inducedPlace τ)) := by
    obtain ⟨h_ne, h_ne_star⟩ : inducedPlace τ ≠ l ∧ inducedPlace τ ≠ star l := by
      simpa [hQ, hτ] using hτQ
    exact C.localGL_rationalPart_mem_localIntGL e (by simpa using p_mem_inducedPlace τ)
      (star_involutive.eq_iff.not.2 h_ne_star) (by rwa [star_star])
  let m (e : ClassEdges (D.levelX 0) l D.k r) : GL H embValRing := columnIntegralSchur (h_off e)
  have hm (e : ClassEdges (D.levelX 0) l D.k r) := columnIntegralSchur_spec (h_off e)
  rw [h_exponent]
  refine isOntoUpToColength_scaledSplitHeckeAtLevel_of_edgeCoordinates C hK
    D.classAut_levelX_zero_eq_bot hp_val T hp_nonunit hTp
    (fun i ↦ Φ (t i).val) hι _ J m ?_ (sourceFormOfValues C.mk_rep)
    (sourceFormOfValues_apply_rep C.mk_rep) (range_sourceFormOfValues C.mk_rep C.rep_mem_integralAbove)
    h_size j₀
  intro e i j
  rw [hJ, hm]
  rfl

end New.Columns

end TwistedHeckeType
