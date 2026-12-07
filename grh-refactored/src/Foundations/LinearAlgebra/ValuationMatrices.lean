module

public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteForm
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm

/-!
# Matrix factorizations over valuation domains

Hermite and Smith forms control direct summands, generators and divisibility of columns.
-/

open MatrixAlgebra

@[expose] public section

noncomputable section

namespace MatrixAlgebra

open MvPolynomial Matrix IsLocalRing Function Module Finset Fintype Kronecker Pointwise Submodule

/-! ### Linear algebra and divisibility -/

open scoped Classical in
/-- Elementary divisors of a matrix `J` over a valuation domain with at least as many rows as
columns, as witnessed by an embedding `ι` of the column indices in the row indices: there are an
invertible `P` and a matrix `Q` with a left inverse `R` such that column `i` of `J * P⁻¹` is `t i`
times column `i` of `Q`. -/
lemma exists_mul_inv_eq_mul_diagonal {O I I' : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [Fintype I] [DecidableEq I] [Fintype I'] (ι : I ↪ I') (J : Matrix I' I O) :
    ∃ (Q : Matrix I' I O) (R : Matrix I I' O) (P : GL I O) (t : I → O),
      R * Q = 1 ∧ J * P⁻¹.val = Q * diagonal t := by
  -- A Hermite form reduces `J` to a square matrix `D`, which has a Smith form.
  obtain ⟨U, -, D, -, hJ : J = U.val.submatrix id ι * D, -⟩ :=
    isValuationPair_top.hermite ι J
  obtain ⟨K, -, P, -, t, rfl : D = K.val * diagonal t * P.val⟩ :=
    isValuationPair_top.smith_normal_form D
  have hU : U⁻¹.val.submatrix ι id * U.val.submatrix id ι = 1 := by
    rw [← submatrix_mul U⁻¹.val U.val ι id ι bijective_id, U.inv_mul, submatrix_one_embedding]
  refine ⟨U.val.submatrix id ι * K.val, K⁻¹.val * U⁻¹.val.submatrix ι id, P, t, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ K.val, hU, Matrix.one_mul, K.inv_mul]
  · simp only [hJ, Matrix.mul_assoc, P.mul_inv, Matrix.mul_one]

/-- Vectors with dual rows are independent modulo the maximal ideal. Let the columns `j ∈ s` of `Q`
have dual rows in `R`, that is, column `j` of `R * Q` is the `j`-th unit vector. Suppose that for
each `x ∈ X` the block `i ↦ Q (x, i) j` of such a column reduces into the subspace `S` over the
residue field. Then `s` has at most `|X| dim S` elements. -/
lemma card_le_mul_finrank_of_dual_rows {O X I E : Type*} [CommRing O] [IsLocalRing O] [Fintype X]
    [Fintype I] [DecidableEq E] (Q : Matrix (X × I) E O) (R : Matrix E (X × I) O) {s : Finset E}
    {S : Submodule (ResidueField O) (I → ResidueField O)}
    (h_dual : ∀ j ∈ s, ∀ i : E, (R * Q) i j = if i = j then 1 else 0)
    (h_mem : ∀ j ∈ s, ∀ x : X, (fun i : I ↦ residue O (Q (x, i) j)) ∈ S) :
    #s ≤ Fintype.card X * finrank (ResidueField O) S := by
  let v (j : s) (x : X) : S := ⟨fun i ↦ residue O (Q (x, i) j), h_mem j (coe_mem j) x⟩
  have h_indep : LinearIndependent (ResidueField O) v := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have h_entry (y : X × I) : ∑ j : s, c j * residue O (Q y j) = 0 := by
      simpa [v] using congrArg (fun f : X → S ↦ S.subtype (f y.1) y.2) hc
    -- Pair the relation with row `i` of `R`: only the coefficient `c i` survives.
    calc c i = ∑ j : s, c j * residue O ((R * Q) i j) := by
          simp [h_dual, apply_ite (residue O)]
      _ = ∑ y : X × I, residue O (R i y) * ∑ j : s, c j * residue O (Q y j) := by
          simp only [Matrix.mul_apply, map_sum, map_mul, mul_sum, mul_left_comm]
          exact sum_comm
      _ = 0 := by simp only [h_entry, mul_zero, sum_const_zero]
  simpa [finrank_pi_fintype] using h_indep.fintype_card_le_finrank

/-- If every `t i` divides `w ^ x`, then their product divides `w ^ l`, where `l` counts the pairs
`(i, δ)` with `δ < x` such that `t i` does not divide `w ^ δ`. -/
lemma prod_dvd_pow_sum_card {O I : Type*} [CommRing O] [DecidableRel fun y z : O ↦ y ∣ z]
    [Fintype I] {t : I → O} {w : O} {x : ℕ} (ht : ∀ i : I, t i ∣ w ^ x) :
    ∏ i : I, t i ∣ w ^ ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by
  -- The least `l` with `t i ∣ w ^ l` is at most the number of `δ < x` with `¬t i ∣ w ^ δ`.
  have h_one (i : I) : t i ∣ w ^ #{δ ∈ range x | ¬t i ∣ w ^ δ} := by
    have h_ex : ∃ l : ℕ, t i ∣ w ^ l := ⟨x, ht i⟩
    have h_range : range (Nat.find h_ex) ⊆ {δ ∈ range x | ¬t i ∣ w ^ δ} := by
      simp only [subset_iff, mem_filter, Finset.mem_range]
      exact fun δ hδ ↦ ⟨hδ.trans_le (Nat.find_min' h_ex (ht i)), Nat.find_min h_ex hδ⟩
    refine (Nat.find_spec h_ex).trans (pow_dvd_pow w ?_)
    simpa only [Finset.card_range] using card_le_card h_range
  have h_count : ∑ i : I, #{δ ∈ range x | ¬t i ∣ w ^ δ} =
      ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by simp only [card_filter, sum_comm (s := range x)]
  rw [← h_count, ← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ ↦ h_one i

/-- Cancelling a power of `w ≠ 0` in a divisibility: if `w ^ m` divides `w ^ d * x`, then
`w ^ (m - d)` divides `x`, with truncated subtraction. -/
lemma pow_sub_dvd_of_pow_dvd_pow_mul {O : Type} [CommRing O] [IsDomain O] {w x : O} (hw : w ≠ 0)
    {m d : ℕ} (h_dvd : w ^ m ∣ w ^ d * x) : w ^ (m - d) ∣ x := by
  obtain hmd | hdm := le_total m d
  · simp [Nat.sub_eq_zero_of_le hmd]
  · rwa [← Nat.add_sub_cancel' hdm, pow_add, mul_dvd_mul_iff_left (pow_ne_zero d hw)] at h_dvd

/-- If `z` divides `c` times every entry of one column of an invertible matrix, it divides `c`.
It was `FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply`; the statement does not involve a Frobenius
cycle. -/
lemma dvd_of_forall_dvd_mul_inv_apply {O : Type} [CommRing O] {I : Type*} [Fintype I] [DecidableEq I] (P : GL I O)
    {z c : O} {i : I} (h_col : ∀ j : I, z ∣ c * P⁻¹.val j i) : z ∣ c := by
  have h_diag : ∑ j : I, P.val i j * (c * P⁻¹.val j i) = c := by
    simp only [mul_left_comm, ← mul_sum, ← Matrix.mul_apply, P.mul_inv, one_apply_eq, mul_one]
  rw [← h_diag]
  exact dvd_sum fun j _ ↦ (h_col j).mul_left _

/-! ### Linear algebra of a near inverse -/

/-- Let `O` be a valuation domain, let the matrix `Q` have the left inverse `R`, so that its image
is a direct summand of `O ^ K`, and let `A` be a matrix of the same shape as `Q`. There are an
invertible matrix `U` and scalars `t j` such that the images of `Q` and `A` span the same module as
the image of `Q` and the vectors `t j • U.col j`, and `R` kills the columns of `U` with
`t j ≠ 0`. -/
lemma exists_elementary_divisors_mod_summand {O E : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Fintype E] [DecidableEq E] {K : Type*} [Fintype K] [DecidableEq K]
    {Q : Matrix K E O} {R : Matrix E K O} (hR : R * Q = 1) (A : Matrix K E O) :
    ∃ (U : GL K O) (t : K → O),
      (∀ j : K, t j ≠ 0 → R *ᵥ U.val.col j = 0) ∧
      Q.mulVecLin.range ⊔ A.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : K ↦ t j • U.val.col j) := by
  -- `A - Q * R * A` is the part of `A` in the complement `ker R`. It has the same image as the
  -- square matrix `(A - Q * R * A) * R`, of which we take a Smith form.
  obtain ⟨U, -, P, -, t, h_smith : (A - Q * R * A) * R = U.val * diagonal t * P.val⟩ :=
    isValuationPair_top.smith_normal_form ((A - Q * R * A) * R)
  have h_left : U.val * diagonal t = (A - Q * R * A) * R * P⁻¹.val :=
    (P.mul_inv_eq_iff_eq_mul.2 h_smith).symm
  have h_right : A = Q * (R * A) + U.val * diagonal t * (P.val * Q) := by
    rw [← Matrix.mul_assoc _ P.val, ← h_smith, Matrix.mul_assoc _ R Q, hR, Matrix.mul_one,
      ← Matrix.mul_assoc, add_sub_cancel]
  have h_col (j : K) : t j • U.val.col j = (U.val * diagonal t) *ᵥ Pi.single j 1 := by
    simp [funext_iff, mul_comm]
  refine ⟨U, t, fun j hj ↦ ?_, le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)⟩
  · have h_zero : R * (U.val * diagonal t) = 0 := by
      simp [h_left, ← Matrix.mul_assoc, Matrix.mul_sub, hR]
    rw [← smul_eq_zero_iff_right hj, ← mulVec_smul, h_col, mulVec_mulVec, h_zero, zero_mulVec]
  · rintro _ ⟨η, rfl⟩
    have h_sum : (U.val * diagonal t * (P.val * Q)) *ᵥ η =
        ∑ j : K, ((P.val * Q) *ᵥ η) j • t j • U.val.col j := by
      rw [← mulVec_mulVec, mulVec_eq_sum]
      simp [funext_iff, mul_left_comm]
    rw [mulVecLin_apply, h_right, add_mulVec, h_sum, ← mulVec_mulVec]
    exact add_mem_sup ⟨_, rfl⟩ (Submodule.sum_mem _ fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩))
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    let η : E → O := (R * P⁻¹.val) *ᵥ Pi.single j 1
    have h_diff : t j • U.val.col j = A *ᵥ η - Q *ᵥ (R * A) *ᵥ η := by
      simp only [h_col, h_left, η, mulVec_mulVec, Matrix.sub_mul, sub_mulVec, Matrix.mul_assoc]
    exact Set.mem_of_eq_of_mem h_diff (sub_mem (mem_sup_right ⟨η, rfl⟩) (mem_sup_left ⟨_, rfl⟩))

section LinearAlgebra

variable {O X I E : Type*} [CommRing O]

variable (X) in
/-- The functions on `X × I` whose values `i ↦ φ (x, i)` lie in `C` for every `x`. -/
def valuedIn (C : Submodule O (I → O)) : Submodule O (X × I → O) :=
  ⨅ x : X, C.comap (LinearMap.funLeft O O (Prod.mk x))

lemma mem_valuedIn {C : Submodule O (I → O)} {φ : X × I → O} :
    φ ∈ valuedIn X C ↔ ∀ x : X, (fun i : I ↦ φ (x, i)) ∈ C := mem_iInf _

variable [IsDomain O] [ValuationRing O] [Fintype E] [DecidableEq E]

/-- Let `Q` have the left inverse `R`, and let `R` kill the columns `j ∈ J` of an invertible matrix
`U`. If the columns of `Q` and these columns of `U` have all their values in `S` modulo the maximal
ideal, then `#E + #J ≤ #X * dim S`, because they are independent modulo the maximal ideal. -/
lemma card_add_card_le_mul_finrank [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {Q : Matrix (X × I) E O} {R : Matrix E (X × I) O} {U : GL (X × I) O} {J : Finset (X × I)}
    {S : Submodule (ResidueField O) (I → ResidueField O)} (hR : R * Q = 1)
    (h_ker : ∀ j ∈ J, R *ᵥ U.val.col j = 0)
    (hQ : ∀ (j : E) (x : X), (fun i : I ↦ residue O (Q (x, i) j)) ∈ S)
    (hU : ∀ j ∈ J, ∀ x : X, (fun i : I ↦ residue O (U.val (x, i) j)) ∈ S) :
    Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S := by
  -- The rows of `R` and of `U⁻¹ - U⁻¹ * Q * R` are dual to these columns.
  have h_blocks : R.fromRows (U⁻¹.val - U⁻¹.val * Q * R) * Q.fromCols U.val =
      fromBlocks 1 (R * U.val) 0 (1 - U⁻¹.val * Q * (R * U.val)) := by
    simp [Matrix.sub_mul, Matrix.mul_assoc, hR]
  have hRU (i : E) {j : X × I} (hj : j ∈ J) : (R * U.val) i j = 0 := congrFun (h_ker j hj) i
  rw [← card_univ, ← card_disjSum]
  refine card_le_mul_finrank_of_dual_rows (Q.fromCols U.val)
    (R.fromRows (U⁻¹.val - U⁻¹.val * Q * R)) ?_ ?_
  · rw [h_blocks]
    rintro (j | j) hj (i | i)
    · simp [one_apply]
    · simp
    · simp [hRU i (inr_mem_disjSum.1 hj)]
    · simp [one_apply, mul_apply (N := R * U.val), hRU _ (inr_mem_disjSum.1 hj)]
  · rintro (j | j) hj
    exacts [hQ j, hU j (inr_mem_disjSum.1 hj)]

omit [DecidableEq E] [Fintype E] in
/-- If `u` is a multiple of `a * w` with `w` in the maximal ideal and `a • O ^ E` lies in
`G + u • O ^ E`, then `a • O ^ E` lies in `G`, by Nakayama's lemma. -/
lemma smul_top_le_of_le_sup_smul_top [Finite E] {a u w : O} {G : Submodule O (E → O)}
    (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤) :
    a • (⊤ : Submodule O (E → O)) ≤ G := by
  have h_small : u • ⊤ ≤ maximalIdeal O • a • (⊤ : Submodule O (E → O)) := by
    obtain ⟨v, rfl : u = a * w * v⟩ := hu
    rintro _ ⟨η, -, rfl⟩
    have h_assoc : (a * w * v) • η = w • a • v • η := by rw [mul_comm a w, mul_smul, mul_smul]
    exact Set.mem_of_eq_of_mem h_assoc (smul_mem_smul hw (smul_mem_pointwise_smul _ a ⊤ mem_top))
  exact le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top.map _)
    (maximalIdeal_le_jacobson ⊥) (h_le.trans (sup_le_sup_left h_small G))

open scoped Classical in
/-- Let `O` be a valuation domain. Let the matrix `Q` have the left inverse `R`, so that its columns
are a basis of a direct summand of `O ^ (X × I)`, and let `B` be a near inverse of `A`: `A * B ≡ a`
modulo `u`, where `u` is a multiple of `a` times a non-unit `w`. Let every vector `φ` in the images
of `Q` and `B` have all its values `φ (x, ·)` in `C`, and let `h` reduce into `S` modulo the maximal
ideal whenever `u • h ∈ C`. Then `a • O ^ E` lies in the span of the image of `A * Q` and of at most
`#X * dim S - #E` further vectors. -/
lemma exists_finset_card_le_smul_top_le_sup_span [Fintype X] [Fintype I]
    {Q B : Matrix (X × I) E O} {R A : Matrix E (X × I) O}
    {a u w : O} {C : Submodule O (I → O)} {S : Submodule (ResidueField O) (I → ResidueField O)}
    (hR : R * Q = 1) (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_near : ∀ i j : E, u ∣ (A * B - a • (1 : Matrix E E O)) i j)
    (hQ : Q.mulVecLin.range ≤ valuedIn X C) (hB : B.mulVecLin.range ≤ valuedIn X C)
    (hS : ∀ h : I → O, u • h ∈ C → (fun i : I ↦ residue O (h i)) ∈ S) :
    ∃ s : Finset (E → O),
      Fintype.card E + #s ≤ Fintype.card X * finrank (ResidueField O) S ∧
      a • (⊤ : Submodule O (E → O)) ≤ (A * Q).mulVecLin.range ⊔ span O (s : Set (E → O)) := by
  classical
  obtain ⟨U, t, h_ker : ∀ j : X × I, t j ≠ 0 → R *ᵥ U.val.col j = 0,
      h_span : Q.mulVecLin.range ⊔ B.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : X × I ↦ t j • U.val.col j)⟩ :=
    exists_elementary_divisors_mod_summand hR B
  -- The exceptional indices are those with `0 ≠ t j ∣ u`; at the others `u ∣ t j`.
  let J : Finset (X × I) := {j | t j ∣ u ∧ t j ≠ 0}
  have hJ {j : X × I} : j ∈ J ↔ t j ∣ u ∧ t j ≠ 0 := mem_filter_univ _
  have h_dvd (j : X × I) (hj : j ∉ J) : u ∣ t j := by
    grind [ValuationRing.dvd_total u (t j), dvd_zero]
  refine ⟨J.image (fun j ↦ A *ᵥ U.val.col j), ?_, ?_⟩
  · -- The columns of `Q` and the exceptional columns of `U` reduce into `S`.
    have h_reduce {φ : X × I → O} (hφ : u • φ ∈ valuedIn X C) (x : X) :
        (fun i : I ↦ residue O (φ (x, i))) ∈ S :=
      hS _ (mem_valuedIn.1 hφ x)
    have hQ_col (j : E) : u • Q.col j ∈ valuedIn X C :=
      smul_mem _ u (hQ ⟨Pi.single j 1, by simp⟩)
    have hU_col (j : X × I) (hj : j ∈ J) : u • U.val.col j ∈ valuedIn X C := by
      obtain ⟨⟨v, hv : u = t j * v⟩, -⟩ := hJ.1 hj
      have h_mem : t j • U.val.col j ∈ valuedIn X C :=
        (h_span.ge.trans (sup_le hQ hB)) (mem_sup_right (subset_span ⟨j, rfl⟩))
      rw [hv, mul_comm, mul_smul]
      exact smul_mem _ v h_mem
    have h_count : Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S :=
      card_add_card_le_mul_finrank hR (fun j hj ↦ h_ker j (hJ.1 hj).right)
        (fun j ↦ h_reduce (hQ_col j)) fun j hj ↦ h_reduce (hU_col j hj)
    exact (Nat.add_le_add_left card_image_le _).trans h_count
  · set G : Submodule O (E → O) :=
      (A * Q).mulVecLin.range ⊔ span O (J.image fun j ↦ A *ᵥ U.val.col j : Finset (E → O))
    -- Apply `A` to the module spanned by the images of `Q` and `B`.
    have h_map : Submodule.map A.mulVecLin (Q.mulVecLin.range ⊔ B.mulVecLin.range) ≤
        G ⊔ u • ⊤ := by
      rw [h_span, Submodule.map_sup, ← LinearMap.range_comp, ← mulVecLin_mul, map_span, sup_le_iff,
        span_le]
      refine ⟨le_sup_of_le_left le_sup_left, ?_⟩
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, map_smul, mulVecLin_apply]
      by_cases hj : j ∈ J
      · exact mem_sup_left (smul_mem _ _ (mem_sup_right (subset_span (mem_image_of_mem _ hj))))
      · obtain ⟨v, hv : t j = u * v⟩ := h_dvd j hj
        rw [hv, mul_smul]
        exact mem_sup_right (smul_mem_pointwise_smul _ u ⊤ mem_top)
    have h_mod : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤ := by
      rintro _ ⟨η, -, rfl⟩
      choose Y hY using h_near
      have h_matrix : u • of Y = A * B - a • (1 : Matrix E E O) :=
        Matrix.ext fun i j ↦ (hY i j).symm
      have h_eq : a • η = A *ᵥ B *ᵥ η - u • of Y *ᵥ η := by
        rw [mulVec_mulVec, ← smul_mulVec, ← sub_mulVec, h_matrix, sub_sub_cancel, smul_mulVec,
          one_mulVec]
      change a • η ∈ G ⊔ u • ⊤
      rw [h_eq]
      have h_image : A *ᵥ B *ᵥ η ∈ G ⊔ u • ⊤ :=
        h_map (mem_map_of_mem (mem_sup_right (LinearMap.mem_range_self _ η)))
      exact sub_mem h_image (mem_sup_right (smul_mem_pointwise_smul _ u ⊤ mem_top))
    exact smul_top_le_of_le_sup_smul_top hw hu h_mod

end LinearAlgebra

end MatrixAlgebra

end
