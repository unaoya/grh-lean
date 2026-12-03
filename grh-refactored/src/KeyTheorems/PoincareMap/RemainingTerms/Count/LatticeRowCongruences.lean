module

public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralMatrixColumns
public import KeyTheorems.PoincareMap.RemainingTerms.Count.LatticeCosetAverages

/-!
# Counting rows with a specified congruence on a lattice

Use complementary columns in an integral basis to count rows whose
values on a lattice vanish modulo `piN`. The bound uses the lattice
index and the corank of the rational span.

## Relation to the literature

Source: new. Counting rows with a congruence on a lattice, part of the count of the remaining terms,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section CrudeLattices

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : BesselSeriesData E 𝔰}

/-! ### Forms and sublattices -/

variable (S) in
/-- The generalised index of `S.piN` is `N ^ f`, where `N = π π̄` and `f` is the number of
infinite places of `E`. -/
lemma genIndex_piN_eq_pow : genIndex S.piN.val = S.N ^ numInfPlaces E := by
  have h_sq : genIndex S.piN.1 ^ 2 = (S.N ^ numInfPlaces E) ^ 2 := by
    rw [← genIndex_natCast, ← S.piN_mul_star, map_mul, genIndex_star, sq]
  exact (pow_left_inj₀ (genIndex_pos _).le (by positivity) two_ne_zero).1 h_sq

omit [HasPrimitiveRoot5040 E] in
/-- A vector lies in `d Ô ^ ι` if and only if its multiple by `d⁻¹` is integral. -/
lemma mem_smul_intVectors_iff {ι : Type} {d : (𝔸f E)ˣ} {v : ι → 𝔸f E} :
    v ∈ d • intVectors (Ô E) ι ↔ d⁻¹ • v ∈ intVectors (Ô E) ι := by
  refine ⟨?_, fun hv ↦ ⟨d⁻¹ • v, hv, smul_inv_smul d v⟩⟩
  rintro ⟨w, hw : w ∈ intVectors (Ô E) ι, rfl⟩
  simpa [inv_smul_smul, ← Units.smul_def] using hw

omit [HasPrimitiveRoot5040 E] in
/-- Let `U` be invertible with `U` and `U⁻¹` integral, and let `m` be its first `r` columns
`firstCols e U`. Two forms `v`, `w` are congruent modulo `d` if their values on the other columns
of `U` are, and if their values on `m A`, divided by `d`, differ by a combination of the rows of
`A` with integral coefficients. -/
lemma sub_mem_smul_intVectors_of_values {π : Type} [Fintype π] [DecidableEq π] {r l : ℕ}
    {e : Fin r ⊕ Fin l ≃ π} {U : GL π (𝔸f E)} (hU : U ∈ intGL π (Ô E))
    {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ} {v w : π → 𝔸f E}
    (h_rows : d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val) ∈
      colLattice (Ô E) A.valᵀ)
    (h_rest : (fun i : Fin l ↦ (v ᵥ* U.val) (e (.inr i)) - (w ᵥ* U.val) (e (.inr i))) ∈
      d • intVectors (Ô E) (Fin l)) :
    v - w ∈ d • intVectors (Ô E) π := by
  obtain ⟨s, hs_int, hs : A.valᵀ *ᵥ s =
    d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val)⟩ := h_rows
  let z : π → 𝔸f E := d⁻¹ • (v - w)
  have h_first : z ᵥ* firstCols e U = s := by
    refine vecMul_injective_of_isUnit A.isUnit ?_
    show (z ᵥ* firstCols e U) ᵥ* A.val = s ᵥ* A.val
    rw [← mulVec_transpose A.val s, hs, vecMul_vecMul, smul_vecMul, sub_vecMul, smul_sub]
  have h_values : z ᵥ* U.val ∈ intVectors (Ô E) π := by
    intro p
    obtain ⟨i | i, rfl⟩ := e.surjective p
    · rw [show (z ᵥ* U.val) (e (.inl i)) = s i from congrFun h_first i]
      exact hs_int i
    · simpa only [z, smul_vecMul, sub_vecMul, Pi.smul_apply, Pi.sub_apply] using
        mem_smul_intVectors_iff.1 h_rest i
  refine mem_smul_intVectors_iff.2 ?_
  simpa only [mulVec_transpose, vecMul_vecMul, U.mul_inv, vecMul_one] using
    hU.isIntMatrix_inv.transpose.mulVec h_values

/-- **Few forms vanish on a sublattice.** Let the CM field `E` contain a primitive 5040th root of
unity. Let `m` be a basis of a primitive sublattice of rank `r` and corank `l` in `Ô ^ π`, and let
`L` be its sublattice with the basis `m A`. For `a` in a set `B` let `Y a` be integral linear forms
whose values on `L` are divisible by the integral idele `d` and which are pairwise incongruent
modulo `d`. Then `B` has at most `[det A] [d] ^ l` elements, where `[·]` is the generalised index
and `[det A]` is the index of `L` in the primitive sublattice. -/
lemma encard_le_of_vecMul_mem_smul {α π : Type} [Fintype π] {r l : ℕ} {B : Set α}
    (Y : α → π → 𝔸f E) {m : Matrix π (Fin r) (𝔸f E)} {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ}
    (hY : ∀ a ∈ B, Y a ∈ intVectors (Ô E) π) (hm : IsPrimitiveMatrix (Ô E) m)
    (h_rank : r + l = card π) (hA : IsIntMatrix (Ô E) A.val) (hd : d.val ∈ Ô E)
    (h_kills : ∀ a ∈ B, Y a ᵥ* (m * A.val) ∈ d • intVectors (Ô E) (Fin r))
    (h_incongruent : ∀ a ∈ B, ∀ b ∈ B, Y a - Y b ∈ d • intVectors (Ô E) π → a = b) :
    B.encard ≤ ENNReal.ofReal (genIndex A.val.det * genIndex d.val ^ l) := by
  classical
  -- Extend `m` to a basis `U` of `Ô ^ π`, and write the values of `Y a` on `m A` as `d W a`. The
  -- class of `W a` modulo the rows of `A` fixes the values on `m` modulo `d`, and the values on the
  -- other `l` basis vectors have `[d] ^ l` classes modulo `d`.
  let e : Fin r ⊕ Fin l ≃ π := equivOfCardEq (by simpa using h_rank)
  obtain ⟨U, hU, rfl⟩ : ∃ U ∈ intGL π (Ô E), m = firstCols e U :=
    ((ValuationPairOps.finAdele (E := E)).exists_firstCols_iff e).2 hm
  let W (a : α) : Fin r → 𝔸f E := d⁻¹ • Y a ᵥ* (firstCols e U * A.val)
  let rest (a : α) (i : Fin l) : 𝔸f E := (Y a ᵥ* U.val) (e (.inr i))
  have h_rest_int (a : α) (ha : a ∈ B) : rest a ∈ intVectors (Ô E) (Fin l) := fun i ↦ by
    simpa only [mulVec_transpose] using hU.isIntMatrix.transpose.mulVec (hY a ha) (e (.inr i))
  have hW_int (a : α) (ha : a ∈ B) : W a ∈ intVectors (Ô E) (Fin r) :=
    mem_smul_intVectors_iff.1 (h_kills a ha)
  have hA_pos : 0 < genIndex A.val.det := genIndex_pos A.det
  have h_index : (submoduleIndex (colLattice (Ô E) A.valᵀ) (intVectors (Ô E) (Fin r)) : ℝ) =
      genIndex A.val.det := by
    rw [← det_transpose]
    exact submoduleIndex_colLattice_intVectors (M := transposeGL A) hA.transpose
  have h_unique (a : α) (ha : a ∈ B) (b : α) (hb : b ∈ B)
      (h_rows : W a - W b ∈ colLattice (Ô E) A.valᵀ)
      (h_rest : rest a - rest b ∈ d • intVectors (Ô E) (Fin l)) : a = b :=
    h_incongruent a ha b hb (sub_mem_smul_intVectors_of_values hU h_rows h_rest)
  -- Sort the forms by the class of `W a`, and those in one such class by the class of `rest a`.
  have h_class (C : Set α) (hC : C ⊆ B)
      (h_rows : ∀ a ∈ C, ∀ b ∈ C, W a - W b ∈ colLattice (Ô E) A.valᵀ) :
      C.encard ≤ ENNReal.ofReal (genIndex d.val ^ l) := by
    refine (encard_le_of_congruenceClass_bound (fun a (_ : Unit) ↦ rest a) (submoduleIndex_smul_ne_zero hd)
      (fun a ha _ ↦ h_rest_int a (hC ha)) (x := 1) fun D hD _ _ h_rest ↦ ?_).trans_eq ?_
    · have h_single : D.encard ≤ 1 := Set.encard_le_one_iff.2 fun a b ha hb ↦
        h_unique a (hC (hD ha)) b (hC (hD hb)) (h_rows a (hD ha) b (hD hb)) (h_rest a ha b hb ())
      exact_mod_cast h_single
    · rw [submoduleIndex_smul_intVectors hd, card_unit, pow_one, mul_one, Fintype.card_fin]
  have h_finite : submoduleIndex (colLattice (Ô E) A.valᵀ) (intVectors (Ô E) (Fin r)) ≠ 0 :=
    mod_cast h_index.trans_ne hA_pos.ne'
  refine (encard_le_of_congruenceClass_bound (fun a (_ : Unit) ↦ W a) h_finite (fun a ha _ ↦ hW_int a ha)
    fun C hC _ _ h_rows ↦ h_class C hC fun a ha b hb ↦ h_rows a ha b hb ()).trans_eq ?_
  rw [h_index, card_unit, pow_one, ofReal_mul hA_pos.le]

/-- Let `E` contain a primitive 5040th root of unity, and let `S` be filling data over `E` with
prime `N = π π̄` and `π̄ = S.piN`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `𝔰.k₀` is
congruent to that of `1` modulo `π̄`. Let `y φ` be an element of each such coset `φ`,
let `V` have codimension `l`, and let `A` be invertible over the finite adeles, with integral
entries. Let `m = sublatticeBasis u.val.val_inv V` be the basis of the adelic points of `V` in
`u Ô ^ κ`. Then for at most `[det A] (N ^ f) ^ l` cosets `φ` the form "row `𝔰.k₀` of
`(y φ)⁻¹ u⁻¹`" vanishes modulo `π̄` on the lattice with basis `m A`. Here `[·]` is the generalised
index and `f` is the number of infinite places. -/
lemma encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ) {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {V : Submodule E (𝔰.κ → E)} {l : ℕ}
    (h_rank : finrank E V + l = 𝔰.k) {A : GL (Fin (finrank E V)) (𝔸f E)}
    (hA : IsIntMatrix (Ô E) A.val) :
    {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ)
        (colLattice (Ô E) ((sublatticeBasis u.val.val_inv V) * A.val))}.encard ≤
      ENNReal.ofReal (genIndex A.val.det * (S.N ^ numInfPlaces E) ^ l) := by
  -- Count the rows `k₀` of the `(y φ)⁻¹` modulo `piN`; congruent rows belong to one coset.
  let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis u.1.val_inv V)
  let B : Set S.LatticeStabilizerCoset :=
    {φ | S.RowVanishesModPiN u (y φ) (colLattice (Ô E) (m * A.1))}
  let row (φ : S.LatticeStabilizerCoset) : 𝔰.κ → 𝔸f E :=
    (((y φ)⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ).val.val 𝔰.k₀
  have h_kills (φ : S.LatticeStabilizerCoset) (hφ : φ ∈ B) : row φ ᵥ* (u.1.inv * m * A.1) ∈
      S.piN • intVectors (Ô E) (Fin (finrank E V)) := by
    have h_entry (i : Fin (finrank E V)) : ∃ a ∈ Ô E,
        S.piN * a = (row φ ᵥ* (u.1.inv * m * A.1)) i := by
      rw [Matrix.mul_assoc]
      obtain ⟨a, ha, h_value⟩ := mem_span_singleton_iff_exists_mul.1 (hφ _ (col_mem_colLattice i))
      exact ⟨a, ha, h_value.symm⟩
    choose a ha h_value using h_entry
    exact ⟨a, ha, funext h_value⟩
  have h_apart (φ : S.LatticeStabilizerCoset) (_ : φ ∈ B) (φ' : S.LatticeStabilizerCoset)
    (_ : φ' ∈ B)
      (h_congr : row φ - row φ' ∈ S.piN • intVectors (Ô E) 𝔰.κ) : φ = φ' := by
    obtain ⟨a, ha, h_value⟩ := h_congr
    rw [← hy φ, ← hy φ']
    refine QuotientGroup.eq.2 (inv_mul_mem_of_inverseRowsCongruent (colLattice_le fun i ↦ ?_))
    -- Entry `i` of the difference of the two rows is `π̄ a i`.
    exact mem_span_singleton_iff_exists_mul.2 ⟨a i, ha i, (congrFun h_value i).symm⟩
  rw [← S.genIndex_piN_eq_pow]
  exact encard_le_of_vecMul_mem_smul row (fun φ _ ↦ (y φ).2.isIntMatrix_inv 𝔰.k₀)
    (isPrimitiveMatrix_mul_sublatticeBasis u.1.val_inv V) h_rank hA S.piN_mem h_kills h_apart

/-- Let `E` contain a primitive 5040th root of unity, and let `S` be filling data over `E` with
prime `N = π π̄` and `π̄ = S.piN`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `𝔰.k₀` is
congruent to that of `1` modulo `π̄`. Let `y φ` be an element of each such coset `φ`, and let
`L ⊂ u Ô ^ κ` be a lattice of rank `r` and corank `l`. There is a subspace `V` of dimension `r` such
that `L` has a finite index `i` in the lattice `saturatedLattice` of adelic points of `V` in
`u Ô ^ κ`, `disc L` is `i` times the discriminant of that lattice, and for at most `i (N ^ f) ^ l`
of the `φ` the form "row `𝔰.k₀` of `(y φ)⁻¹ u⁻¹`" takes values divisible by `π̄` on `L`
(`RowVanishesModPiN`). -/
lemma rationalSpan_encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ) {r l : ℕ}
    (h_rank : r + l = 𝔰.k)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L) (h_le : L ≤ unimodularLattice u) :
    let V := rationalSpan L
    finrank E V = r ∧
    L ≤ saturatedLattice u.val.val_inv V ∧
    submoduleIndex L (saturatedLattice u.val.val_inv V) ≠ 0 ∧
    discriminant r L = sublatticeDiscriminant u.val.val_inv V *
      submoduleIndex L (saturatedLattice u.val.val_inv V) ∧
    {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard ≤ ENNReal.ofReal
      (submoduleIndex L (saturatedLattice u.val.val_inv V) * (S.N ^ numInfPlaces E) ^ l) := by
  let V := rationalSpan L
  obtain ⟨A, h_dim, hA, h_lattice, h_disc⟩ := hL.exists_sublatticeBasis_mul u.1.val_inv h_le
  let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis u.1.val_inv V)
  have hm : IsPrimitiveMatrix (Ô E) (u.1.inv * m) :=
    isPrimitiveMatrix_mul_sublatticeBasis u.1.val_inv V
  have h_inv : HasLeftInv m := by
    obtain ⟨p, -, hp⟩ := hm.right
    exact ⟨p * u.1.inv, by rw [Matrix.mul_assoc, hp]⟩
  have h_index : submoduleIndex (colLattice (Ô E) (m * A.1)) (saturatedLattice u.1.val_inv V) =
      genIndex A.1.det := submoduleIndex_colLattice_mul h_inv hA
  have h_eq : colLattice (Ô E) (m * A.val) = L := h_lattice
  rw [h_eq] at h_index
  refine ⟨h_dim, h_eq.ge.trans (colLattice_mul_le m hA),
    Nat.cast_ne_zero.1 (h_index.trans_ne (genIndex_pos A.det).ne'), by rw [h_index, h_disc], ?_⟩
  have h_rank' : finrank E V + l = 𝔰.k :=
    (congrArg (fun n : ℕ ↦ n + l) (show finrank E V = r from h_dim)).trans h_rank
  have h_forms : {φ : S.LatticeStabilizerCoset |
      S.RowVanishesModPiN u (y φ) (colLattice (Ô E) (m * A.val))}.encard ≤
      ENNReal.ofReal (genIndex A.val.det * (S.N ^ numInfPlaces E) ^ l) :=
    encard_rowVanishesModPiN_le u hy h_rank' hA
  rw [h_eq] at h_forms
  rw [h_index]
  exact h_forms

end Forms

end CrudeLattices

end PoincareMap.BesselSeriesData

end
