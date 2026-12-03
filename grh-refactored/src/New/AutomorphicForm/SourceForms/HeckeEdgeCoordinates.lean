module

public import KeyTheorems.HeckeColength.ElementaryDivisorTheorem
public import New.AutomorphicForm.SourceForms.Integrality
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import KeyTheorems.HeckeColength.General.HeckeEdges

/-!
# Elementary divisor bound for the scaled Hecke operator via edges

Let `l` be a place of a marked set `Λ` above a prime `p`. This file carries the theorem on
elementary divisors, `HeckeColength.FrobeniusCycle.elementary_divisors`, for the edge Hecke operator over
to the normalised Hecke operator `New.Data.IsMarked.scaledHeckeOperator` at `l`. It assumes a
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
  exact D.one_lt_k.trans_eq h_card.symm

/-- The positive column heights below the rank of the first definite space are confined to one. -/
lemma columnWeightOneRow {P : Parameters} {D : Data P} {τ : D.Φ} {b : ℕ}
    (hb : (if τ ∈ D.aPlaces then D.a else 0) = b) :
    ∀ i > 0, i < Fintype.card (D.X 0) → D.columnCount τ i = if i = 1 then b else 0 := by
  intro i _ hi
  have h_card : Fintype.card (D.X 0) = D.k := by simp [D.card_X 0]
  rw [h_card] at hi
  by_cases hn : i = 1
  · rw [ite_eq_left hn, hn, D.columnCount_one]
    exact hb
  · rw [ite_eq_right hn]
    exact D.columnCount_eq_zero_of_lt_k τ hn hi

/-- The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials
in the numbering `q`. -/
noncomputable def schurMonomialEquiv {P : Parameters} {D : Data P} (q : D.X 0 ≃ Fin D.k)
    {τ : D.Φ} {b : ℕ} (hb : (if τ ∈ D.aPlaces then D.a else 0) = b) :
    WeylIndex (D.X 0) (fun _ : Unit ↦ D.columnCount τ) ≃ Monomials (Fin D.k) b :=
  oneRowMonomialEquiv q.symm (columnWeylRank D) (columnWeightOneRow hb)

/-- In the monomial coordinates, the scaled Schur matrix is the transpose of the symmetric
power of the scaled transposed matrix. -/
lemma schurMonomialEquiv_spec {P : Parameters} {D : Data P} (q : D.X 0 ≃ Fin D.k)
    {τ : D.Φ} {b : ℕ} (hb : (if τ ∈ D.aPlaces then D.a else 0) = b)
    (c : ℂ) (z : Matrix (D.X 0) (D.X 0) ℂ)
    (i j : WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount τ) :
    c ^ b * schur (fun _ : Unit ↦ D.columnCount τ) (fun _ : Unit ↦ z) i j =
      symPowMatrix b (c • zᵀ.submatrix q.symm q.symm)
        (schurMonomialEquiv q hb j) (schurMonomialEquiv q hb i) := by
  exact oneRowMonomialEquiv_spec q.symm (columnWeylRank D) (columnWeightOneRow hb) c z i j

/-- Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices
at the remaining places. -/
noncomputable def columnWeylEquiv {P : Parameters} {D : Data P} {N : ℕ} [NeZero N]
    {Q : D.Φ → Prop} [DecidablePred Q] (q : D.X 0 ≃ Fin D.k) (t : ZMod N ≃ Subtype Q)
    (h_aPlace : ∀ s : ZMod N, (t s).val ∈ D.aPlaces) :
    WeylIndex (D.X 0) D.columnCount ≃
      Exponents N D.k D.a × WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ :=
  (Equiv.piEquivPiSubtypeProd Q _).trans
    ((t.piCongr fun s ↦ (schurMonomialEquiv q (ite_eq_left (h_aPlace s))).symm.trans
      (Equiv.piUnique _)).symm.prodCongr (Equiv.refl _))

/-- In the coordinates of `columnWeylEquiv`, the Schur matrix factors as the transposed
symmetric powers at the selected places and the Schur matrix outside them. -/
lemma columnWeylEquiv_spec {P : Parameters} {D : Data P} {N : ℕ} [NeZero N]
    {Q : D.Φ → Prop} [DecidablePred Q] (q : D.X 0 ≃ Fin D.k) (t : ZMod N ≃ Subtype Q)
    (h_aPlace : ∀ s : ZMod N, (t s).val ∈ D.aPlaces)
    (c : ZMod N → ℂ) (z : D.Φ → Matrix (D.X 0) (D.X 0) ℂ)
    (i j : WeylIndex (D.X 0) D.columnCount) :
    let J := columnWeylEquiv q t h_aPlace
    (∏ s : ZMod N, c s) ^ D.a * schur D.columnCount z i j =
      schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ) (fun τ : {τ : D.Φ // ¬Q τ} ↦ z τ)
          (J i).2 (J j).2 *
        kroneckerPi
          (fun s : ZMod N ↦ symPowMatrix D.a (c s • (z (t s))ᵀ.submatrix q.symm q.symm))
          (J j).1 (J i).1 := by
  have hψ (s : ZMod N) := schurMonomialEquiv_spec q (ite_eq_left (h_aPlace s))
  have hJ_fst (i : WeylIndex (D.X 0) D.columnCount) (s : ZMod N) :
      ((columnWeylEquiv q t h_aPlace) i).1 s =
        schurMonomialEquiv q (ite_eq_left (h_aPlace s)) (fun _ ↦ i (t s)) := rfl
  have hJ_snd (i : WeylIndex (D.X 0) D.columnCount) (τ : {τ : D.Φ // ¬Q τ}) :
      ((columnWeylEquiv q t h_aPlace) i).2 τ = i τ := rfl
  change (∏ s : ZMod N, c s) ^ D.a * schur D.columnCount z i j = _
  -- Both Schur matrices are products over places; split the places into `Q` and the others.
  rw [schur_apply_eq_prod .refl, schur_apply_eq_prod .refl,
    ← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, ← mul_assoc, ← prod_pow,
    ← prod_mul_distrib, mul_comm]
  simp only [hψ, kroneckerPi, of_apply, hJ_fst, hJ_snd]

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
    GL (WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ) embValRing :=
  (MonoidHom.toHomUnits (weylRep (fun τ : Subtype S ↦ D.columnCount τ) 0)) (columnLocalMatrix hγ)

/-- The entries of the integral Schur matrix agree with the Schur matrix over the complex numbers. -/
lemma columnIntegralSchur_spec {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Prop} [DecidablePred S] {γ : GL (D.X 0) D.E}
    (hγ : ∀ τ ∈ D.aPlaces, S τ →
      localGL (star (inducedPlace τ)) γ ∈ localIntGL (D.X 0) (star (inducedPlace τ))) :
    schur (fun τ : Subtype S ↦ D.columnCount τ)
        (fun τ : Subtype S ↦ γ.val.map ((Φ τ.val).comp conj)) =
      (columnIntegralSchur hγ).val.map embValRing.subtype := by
  have h_place (τ : Subtype S) :
      schur (fun _ : Unit ↦ D.columnCount τ) (fun _ ↦ γ.val.map ((Φ τ.val).comp conj)) =
      schur (fun _ : Unit ↦ D.columnCount τ) (fun _ ↦ (columnLocalMatrix hγ τ).val.map
        embValRing.subtype) := by
    by_cases hτ : τ.val ∈ D.aPlaces
    · rw [columnLocalMatrix, dite_eq_left hτ]
      rfl
    · rw [columnLocalMatrix, dite_eq_right hτ]
      have q : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0])
      let ψ := schurMonomialEquiv q (b := 0) (ite_eq_right hτ)
      have hψ := schurMonomialEquiv_spec q (b := 0) (ite_eq_right hτ)
      have h_const (z : Matrix (D.X 0) (D.X 0) ℂ)
          (i j : WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount τ) :
          schur (fun _ : Unit ↦ D.columnCount τ) (fun _ ↦ z) i j =
            symPowMatrix 0 0 (ψ j) (ψ i) := by
        simpa only [pow_zero, one_mul, zero_smul, ψ] using hψ 0 z i j
      exact Matrix.ext fun i j ↦ (h_const _ i j).trans (h_const _ i j).symm
  have h_val : (columnIntegralSchur hγ).val =
      schur (fun τ : Subtype S ↦ D.columnCount τ) fun τ ↦ (columnLocalMatrix hγ τ).val := by
    change weylRep _ 0 (columnLocalMatrix hγ) = _
    simp [weylRep]
  rw [h_val, ← schur_map .refl]
  refine Matrix.ext fun i j ↦ ?_
  rw [schur_apply_eq_prod .refl, schur_apply_eq_prod .refl]
  simp only [h_place]

section Columns

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [Fact p.Prime] [PadicPlace p] in
/-- On the definite space `D.X 0` the weight `(D.columnCount, D.lastEntry 0)` has no determinant
twist, so `weightRep` sends `γ` to the Schur matrix `schur D.columnCount` of the matrices `γ` with
entries mapped by `Φ τ ∘ conj`, applied to `v`. -/
lemma weightRep_column_apply (γ : U (stdSpace D.E (D.X 0)).J)
    (v : WeylIndex (D.X 0) D.columnCount → ℂ) :
    (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) γ v =
      schur D.columnCount (fun τ : D.Φ ↦ (γ : GL (D.X 0) D.E).val.map ((Φ τ).comp conj)) *ᵥ v := by
  simp [stdSpace_weightRep_apply, weylRep, lastEntry]

/-- The source form with given values in `embValRing`, the `p`-integral complex numbers, at the
representatives `ρ x` of the classes. -/
def sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x) :
    (StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing) →ₗ[embValRing]
      D.SourceForm :=
  let coordinates : D.SourceForm ≃ₗ[ℂ]
      (StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → ℂ) :=
    freeLevelEquiv stdEmbFin ((stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0)) 1
      D.classAut_levelX_zero_eq_bot hρ
  coordinates.symm.toLinearMap.restrictScalars _ ∘ₗ
    ((Algebra.linearMap embValRing ℂ).compLeft _).compLeft _

/-- The source form with values `F` takes the value `F x` at the representative of the class `x`. -/
lemma sourceFormOfValues_apply_rep {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (F : StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing)
    (x : StdClasses (D.levelX 0)) :
    (sourceFormOfValues hρ F).val.val (ρ x) = fun i : WeylIndex (D.X 0) D.columnCount ↦
      (F x i : ℂ) :=
  congrFun ((freeLevelEquiv stdEmbFin
    ((stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0)) 1
    D.classAut_levelX_zero_eq_bot hρ).apply_symm_apply (fun c i ↦ (F c i : ℂ))) x

/-- Let `ρ` pick a matrix `ρ x` in each class `x`, a double coset for the rational points and the
level. The map `sourceFormOfValues hρ` sends a family of vectors over `embValRing` to the source
form with these values at the `ρ x`. If every `ρ x` is integral at the primes above `p`, then its
range is the module of integral source forms. -/
lemma range_sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (hρ_int : ∀ x : StdClasses (D.levelX 0), ρ x ∈ integralAbove (D.X 0) p) :
    (sourceFormOfValues hρ).range = D.IntegralSourceForm := by
  have h_mem (φ : D.SourceForm) : φ ∈ D.IntegralSourceForm ↔
      ∀ g : Gf D.E (D.X 0), weylGauge D.columnCount (D.lastEntry 0) g (φ.val.val g) ≤ 1 := by
    change φ.val ∈ D.SourceForm ∧ GaugeLe 1 1 φ.val ↔ _
    simp [GaugeLe]
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · -- The gauge of a source form at `η * ρ x * u` equals its gauge at `ρ x`.
    rintro _ ⟨F, rfl⟩
    refine (h_mem _).2 fun g ↦ ?_
    obtain ⟨x, η, u, rfl⟩ := exists_eq_map_mul_rep_mul _ _ hρ g
    rw [levelSpace_smoothFormRep_apply (sourceFormOfValues hρ F).2, MonoidHom.one_apply, one_smul,
      weylGauge_mul_of_mem_integralAbove _ (stdLevel_le_localLevel (IsLevel.le u.2)),
        weylGauge_embFin,
      weylGauge_le_one_iff _ (hρ_int x), sourceFormOfValues_apply_rep]
    exact fun i ↦ (F x i).2
  · let F (x : StdClasses (D.levelX 0)) (i : WeylIndex (D.X 0) D.columnCount) : embValRing :=
      ⟨φ.val.val (ρ x) i, (weylGauge_le_one_iff _ (hρ_int x)).1 ((h_mem φ).1 hφ (ρ x)) i⟩
    exact ⟨F, levelSpace_ext_doubleCosets hρ (sourceFormOfValues_apply_rep hρ F)⟩

end Columns

/-! ### The bound for the scaled Hecke operator -/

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
    IsOntoUpToColength (T.p : embValRing) D.IntegralSourceForm j₀ (hΛ.scaledHeckeOperator ⟨l, hlΛ⟩)
      ((3 * divisorConstant N T.P D.k D.a (D.ceilLogLifts p) + θ * j₀) * Module.finrank ℂ
        D.SourceForm) := by
  -- Evaluation at representatives of the classes turns integral source forms into families of
  -- integral vectors, and the scaled Hecke operator into the edge Hecke operator of the edges at
  -- `l`.
  classical
  subst hW
  set r : ℕ := D.ceilLogLifts p
  have hr : r < D.k := by linarith [h_size.block_pos, h_size.two_mul_block_le]
  have hl : l.IsSplit := hΛ.isSplit hlΛ
  have hp_val : l.valuation D.E p = exp (-1) := hΛ.valuation_natCast_eq_exp_neg_one hlΛ
  have hK : maxCompactAt (D.X 0) l ≤ D.levelX 0 := hΛ.maxCompactAt_le_levelX hlΛ
  have := T.finite_residueField
  have : Fintype (ParahoricCosets (valuationRingAt l) D.k r) := .ofFinite _
  -- The edges, the splitting `J` of the weight space, and the integral matrices `m e` by which the
  -- rational parts of the edges act outside `Q`.
  have q : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0])
  obtain ⟨C⟩ : Nonempty (HeckeEdges D.k p r (D.levelX 0) hl) :=
    nonempty_heckeEdges r (D.levelX 0) hl q (hΛ.natCast_mem_asIdeal hlΛ)
  have h_aPlace (i : ZMod N) : (t i).val ∈ D.aPlaces := ((hQ (t i)).1 (t i).2).1
  let H : Type := WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ
  let J := columnWeylEquiv C.numbering t h_aPlace
  have hJ := columnWeylEquiv_spec C.numbering t h_aPlace
  have h_off (e : ClassEdges (D.levelX 0) l D.k r) (τ : D.Φ) (hτ : τ ∈ D.aPlaces)
      (hτQ : ¬Q τ) :
      localGL (star (inducedPlace τ)) (C.rationalPart e).val ∈
        localIntGL (D.X 0) (star (inducedPlace τ)) := by
    obtain ⟨h_ne, h_ne_star⟩ : inducedPlace τ ≠ l ∧ inducedPlace τ ≠ star l := by
      simpa [hQ, hτ] using hτQ
    exact C.localGL_rationalPart_mem_localIntGL e (by simpa using D.p_mem_inducedPlace τ)
      (star_involutive.eq_iff.not.2 h_ne_star) (by rwa [star_star])
  let m (e : ClassEdges (D.levelX 0) l D.k r) : GL H embValRing := columnIntegralSchur (h_off e)
  have hm (e : ClassEdges (D.levelX 0) l D.k r) := columnIntegralSchur_spec (h_off e)
  let 𝓔 : EdgeCoordinates (valuationRingAt l) embValRing D.k r (StdClasses (D.levelX 0)) H :=
    { origin := C.origin
      originBasisChange := C.originBasisChange
      terminusBasisChange b := b.out⁻¹
      transition := m
      mk_terminusBasisChange_inv b := by rw [inv_inv, QuotientGroup.out_eq']
      eq_of_origin_eq := C.eq_of_origin_eq_of_mem_parahoric hp_val hK
        D.classAut_levelX_zero_eq_bot }
  let f : (StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing)
      →ₗ[embValRing] D.SourceForm := sourceFormOfValues C.mk_rep
  -- The matrix of a rational part on the weight space, times `p ^ heckeScalingExponent l`, is the
  -- term of its edge in the edge Hecke operator.
  have h_edge (x : StdClasses (D.levelX 0)) (b : ParahoricCosets (valuationRingAt l) D.k r)
      (i j : WeylIndex (D.X 0) D.columnCount) :
      (p : ℂ) ^ heckeScalingExponent l *
          schur D.columnCount (fun τ ↦ (C.rationalPart (x, b)).val.val.map ((Φ τ).comp conj)) i j =
        𝓔.transition (x, b) (J i).2 (J j).2 *
          (T.letterRep D.a (𝓔.originBasisChange (x, b)) * T.depthPower D.k D.a r *
            T.letterRep D.a (𝓔.terminusBasisChange b)) (J j).1 (J i).1 := by
    rw [h_exponent, pow_mul', ← prod_const, prod_filter, hJ, hm,
      kroneckerPi_symPowMatrix_eq_letterRep T hTp C.numbering D.a (fun i : ZMod N ↦ Φ (t i).val) hι
        (C.rationalPart_inv x b)]
    -- it remains to unfold the fields of `𝓔`
    rfl
  -- At the representative of `x` both operators are sums over the edges into `x`.
  have h_lift : hΛ.scaledHeckeOperator ⟨l, hlΛ⟩ ∘ₗ f = f ∘ₗ T.edgeHeckeOperator D.a J 𝓔 := by
    refine LinearMap.ext fun F ↦ levelSpace_ext_doubleCosets C.mk_rep fun x ↦ ?_
    change (p : ℂ) ^ heckeScalingExponent l •
        (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl r (f F).val).val (C.rep x) =
      (f (T.edgeHeckeOperator D.a J 𝓔 F)).val.val (C.rep x)
    have h_origin : C.origin = 𝓔.origin := rfl
    rw [C.heckeSplit_apply_rep hp_val hr hK (f F).2, sourceFormOfValues_apply_rep,
      edgeHeckeOperator_apply]
    -- In each coordinate, `h_edge` identifies the two matrix coefficients of every edge.
    ext i
    push_cast
    simp only [f, sourceFormOfValues_apply_rep, weightRep_column_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, mulVec, dotProduct, mul_sum, ← mul_assoc, h_edge, h_origin]
  have h_dim : (Module.finrank ℂ D.SourceForm : ℝ) =
      Nat.card (StdClasses (D.levelX 0)) * Nat.card (WeylIndex (D.X 0) D.columnCount) := by
    simp [Space.finrank_levelSpace_formTranslation (stdSpace D.E (D.X 0))
      (D.columnCount, D.lastEntry 0) 1 D.classAut_levelX_zero_eq_bot]
  rw [h_dim, ← range_sourceFormOfValues C.mk_rep C.rep_mem_integralAbove]
  exact T.elementary_divisors hp_nonunit h_size J 𝓔 f h_lift j₀

end New.Columns

end TwistedHeckeType
