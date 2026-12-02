module

public import New.LowerBound.FalseLifts.HyperplaneSums -- shake: keep

/-!
# Finite adelic coverings and residue cosets

Finite covers by congruence cosets and expansions of compactly supported, locally constant data.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

section Covered

variable {E r n : Type} [Field E] [NumberField E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] {w : FinPlace E} {ι : r ↪ n} {chosen : Prop} {x : Matrix n r (LocField w)}

/-- Let `x'` be the square block of the rows `ι` of `x`, and `x''` the block of the other rows. The
matrix `x` has an integral block ratio if `x'` is invertible and `x'' x'⁻¹` is integral, and also
`≡ 0` modulo `w` if the proposition `chosen` holds. In the applications `chosen` says that `w` is a
chosen place. Here `v` is the valuation at `w`. -/
structure HasIntegralBlockRatio (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w)) :
  Prop where
  /-- The block `x'` is invertible. -/
  isUnit_det : IsUnit (x.submatrix ι id).det
  /-- The matrix `x'' x'⁻¹` is integral. -/
  valuation_le_one : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1
  /-- At a chosen place `x'' x'⁻¹` is `≡ 0` modulo `w`. -/
  valuation_lt_one : chosen → ∀ a : n, a ∉ Set.range ι → ∀ b : r,
    v ((x * (x.submatrix ι id)⁻¹) a b) < 1

/-- An integral row `l = (λ, λ')` with `λ x' + λ' x'' = 0`, with `λ ≢ 0` modulo `w`, and with
`λ' ≡ 0` modulo `w` unless `chosen` holds. Here `λ` and `x'` are the entries of `l` and the rows of
`x` indexed by `ι`, and `λ'` and `x''` are the others. -/
structure IsAnnihilatingRow (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w))
    (l : n → LocInt w) : Prop where
  /-- The row annihilates `x`. -/
  vecMul_eq_zero : (fun a : n ↦ (l a).val) ᵥ* x = 0
  /-- The part `λ` of the row is not zero modulo `w`. -/
  residue_ne_zero : (fun b : r ↦ residue (LocInt w) (l (ι b))) ≠ 0
  /-- At a place that is not chosen the part `λ'` of the row is zero modulo `w`. -/
  residue_eq_zero : ¬chosen → ∀ a : n, a ∉ Set.range ι → residue (LocInt w) (l a) = 0

omit [Fintype r] [DecidableEq r] [DecidableEq n] in
/-- Divide each entry of `μ` by the nonzero pivot `μ (ι b)`. The normalized entries are
integral because the pivot has greatest valuation. Formerly `maximalMinorAnnihilatingRow`,
this is the normalization used to turn a row in the kernel into an integral row. -/
noncomputable def normalizeRowByPivot {μ : n → LocField w} {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b))) (a : n) : LocInt w :=
  ⟨μ a / μ (ι b), by
    have h_pos : 0 < v (μ (ι b)) := (Valuation.pos_iff _).2 h_ne
    simp [mem_LocInt, div_le_one₀ h_pos, h_max]⟩

omit [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] in
/-- The normalized row over the local field has entry `μ a / μ (ι b)` in column `a`. -/
lemma normalizeRowByPivot_coe {μ : n → LocField w} {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b))) (a : n) :
    (normalizeRowByPivot h_ne h_max a).val = μ a / μ (ι b) :=
  rfl

omit [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] in
/-- Division by the pivot makes the entry in column `ι b` equal to one. -/
lemma normalizeRowByPivot_pivot {μ : n → LocField w} {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b))) :
    normalizeRowByPivot h_ne h_max (ι b) = 1 :=
  Subtype.ext ((normalizeRowByPivot_coe h_ne h_max (ι b)).trans (div_self h_ne))

omit [Fintype r] [DecidableEq r] [DecidableEq n] in
/-- If `μ` annihilates `x` then the row normalized at the pivot still annihilates `x`.
Its pivot entry is one. Entries outside `ι` have zero residue when their valuations are
strictly smaller than the pivot valuation, as required at places that are not chosen. -/
lemma normalizeRowByPivot_spec {μ : n → LocField w} (hμ : μ ᵥ* x = 0) {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b)))
    (h_lt : ¬chosen → ∀ a : n, a ∉ Set.range ι → v (μ a) < v (μ (ι b))) :
    let l := normalizeRowByPivot h_ne h_max
    IsAnnihilatingRow ι chosen x l := by
  intro l
  refine ⟨?_, fun h_zero ↦ ?_, fun h_not a ha ↦ ?_⟩
  · have h_row : (fun a : n ↦ (l a).val) = (μ (ι b))⁻¹ • μ := funext fun a ↦
      (normalizeRowByPivot_coe h_ne h_max a).trans (div_eq_inv_mul _ _)
    rw [h_row, smul_vecMul, hμ, smul_zero]
  · have h_one : l (ι b) = 1 := normalizeRowByPivot_pivot h_ne h_max
    simpa [h_one] using congrFun h_zero b
  · have h_pos : 0 < v (μ (ι b)) := (Valuation.pos_iff _).2 h_ne
    have h_small : v (l a).val < 1 := by
      simpa [l, normalizeRowByPivot_coe, div_lt_one₀ h_pos] using h_lt h_not a ha
    rw [← residueOrZero_coe, residueOrZero_eq_zero.2 h_small.ne]

/-- The first column of greatest valuation in the supplied order. -/
noncomputable def maximalValuationColumn (order : List r) (f : r → LocField w) (b₀ : r) : r :=
  (order.argmax fun b ↦ v (f b)).getD b₀

omit [Fintype r] [DecidableEq r] in
/-- With every column in the list, the selected column bounds all valuations. -/
lemma maximalValuationColumn_spec (order : List r) (horder : ∀ b : r, b ∈ order)
    (f : r → LocField w) (b₀ c : r) :
    v (f c) ≤ v (f (maximalValuationColumn order f b₀)) := by
  unfold maximalValuationColumn
  cases h : order.argmax (fun b ↦ v (f b)) with
  | none =>
      have h_empty := List.argmax_eq_none.1 h
      have h_mem := horder b₀
      simp [h_empty] at h_mem
  | some b =>
      exact List.le_of_mem_argmax (f := fun b : r ↦ v (f b)) (horder c) (by simp [h])

/-- The block-ratio row on the selected indices and minus one in the outside coordinate. -/
noncomputable def blockRatioAnnihilatingRow (ι : r ↪ n) (x : Matrix n r (LocField w)) (a : n) :
    n → LocField w :=
  inclMatrix (LocField w) ι *ᵥ (x * (x.submatrix ι id)⁻¹) a - Pi.single a 1

/-- The block-ratio row annihilates the matrix when its square minor is invertible. -/
lemma blockRatioAnnihilatingRow_spec (h_unit : IsUnit (x.submatrix ι id).det) (a : n) :
    blockRatioAnnihilatingRow ι x a ᵥ* x = 0 := by
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  have h_mul : y * x.submatrix ι id = x := nonsing_inv_mul_cancel_right _ x h_unit
  rw [blockRatioAnnihilatingRow, sub_vecMul, inclMatrix_mulVec_vecMul, single_one_vecMul, sub_eq_zero]
  exact congrFun h_mul a

/-- If the block `x'` of the rows `ι` of `x` is singular, then `x` has an annihilating row: an
integral row `l` with `l x = 0`, nonzero modulo `w` on `ι`, and zero modulo `w` outside `ι` unless
`chosen` holds. The integral row is obtained by dividing the kernel row by its pivot. -/
lemma exists_isAnnihilatingRow_of_det_eq_zero (h_det : (x.submatrix ι id).det = 0) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  -- Take the row `(λ, 0)` with `λ ≠ 0` and `λ x' = 0`, and an entry of `λ` of largest modulus.
  obtain ⟨lam, h_ne, h_ann⟩ : ∃ lam : r → LocField w, lam ≠ 0 ∧ lam ᵥ* x.submatrix ι id = 0 :=
    exists_vecMul_eq_zero_iff.2 h_det
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : r, lam b₀ ≠ 0 := Function.ne_iff.1 h_ne
  obtain ⟨order⟩ := Fintype.truncEquivFin r
  let columns := List.ofFn order.symm
  have h_cols (c : r) : c ∈ columns := (List.mem_ofFn' _ _).2 ⟨order c, order.symm_apply_apply c⟩
  let b := maximalValuationColumn columns lam b₀
  have h_max (c : r) : v (lam c) ≤ v (lam b) := maximalValuationColumn_spec columns h_cols lam b₀ c
  have h_pos : 0 < v (lam b) := ((Valuation.pos_iff _).2 hb₀).trans_le (h_max b₀)
  let μ : n → LocField w := inclMatrix (LocField w) ι *ᵥ lam
  have μ_apply (c : r) : μ (ι c) = lam c := inclMatrix_mulVec_apply_embedding ι lam c
  have μ_lt (a : n) (ha : a ∉ Set.range ι) : v (μ a) < v (μ (ι b)) := by
    simpa [μ_apply, μ, inclMatrix_mulVec_apply_of_notMem_range ι lam ha] using h_pos
  have h_nonzero : μ (ι b) ≠ 0 := by
    simpa only [μ_apply] using (Valuation.pos_iff _).1 h_pos
  have h_max_all (a : n) : v (μ a) ≤ v (μ (ι b)) := by
    obtain ⟨c, rfl⟩ | ha : a ∈ Set.range ι ∨ a ∉ Set.range ι := Classical.em _
    · simpa only [μ_apply] using h_max c
    · exact (μ_lt a ha).le
  have h_ann_row : μ ᵥ* x = 0 := by rw [inclMatrix_mulVec_vecMul, h_ann]
  exact ⟨normalizeRowByPivot h_nonzero h_max_all,
    normalizeRowByPivot_spec h_ann_row h_nonzero h_max_all (fun _ ↦ μ_lt)⟩

/-- Let the block `x'` of the rows `ι` of `x` be invertible, and let `x x'⁻¹` have, in a row `a`
outside `ι`, an entry of valuation `v ≥ 1` at `w`, and `v > 1` unless `chosen` holds. Then `x` has
an annihilating row: an integral row `l` with `l x = 0`, nonzero modulo `w` on `ι`, and zero modulo
`w` outside `ι` unless `chosen` holds. The integral row is obtained by dividing the kernel row by its pivot. -/
lemma exists_isAnnihilatingRow_of_one_le (h_unit : IsUnit (x.submatrix ι id).det) {a : n}
    (ha : a ∉ Set.range ι) {b₀ : r} (h_ge : 1 ≤ v ((x * (x.submatrix ι id)⁻¹) a b₀))
    (h_gt : ¬chosen → 1 < v ((x * (x.submatrix ι id)⁻¹) a b₀)) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  -- The row `a` of the matrix `(x'' x'⁻¹, -1)` annihilates `x`, and it has an entry of largest
  -- modulus in the first block.
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  obtain ⟨order⟩ := Fintype.truncEquivFin r
  let columns := List.ofFn order.symm
  have h_cols (c : r) : c ∈ columns := (List.mem_ofFn' _ _).2 ⟨order c, order.symm_apply_apply c⟩
  let b := maximalValuationColumn columns (y a) b₀
  have h_max (c : r) : v (y a c) ≤ v (y a b) :=
    maximalValuationColumn_spec columns h_cols (y a) b₀ c
  replace h_ge : 1 ≤ v (y a b) := h_ge.trans (h_max b₀)
  replace h_gt (h_not : ¬chosen) : 1 < v (y a b) := (h_gt h_not).trans_le (h_max b₀)
  let μ := blockRatioAnnihilatingRow ι x a
  have hμ : μ ᵥ* x = 0 := blockRatioAnnihilatingRow_spec h_unit a
  have μ_apply (c : r) : μ (ι c) = y a c := by
    have h_ne : ι c ≠ a := fun h ↦ ha ⟨c, h⟩
    simp [μ, blockRatioAnnihilatingRow, inclMatrix_mulVec_apply_embedding, h_ne, y]
  have μ_le (c : n) (hc : c ∉ Set.range ι) : v (μ c) ≤ 1 := by
    obtain rfl | h := eq_or_ne c a <;> simp [μ, blockRatioAnnihilatingRow, inclMatrix_mulVec_apply_of_notMem_range ι _ hc, *]
  have h_nonzero : μ (ι b) ≠ 0 := by
    simpa only [μ_apply] using (Valuation.pos_iff _).1 (zero_lt_one.trans_le h_ge)
  have h_max_all (c : n) : v (μ c) ≤ v (μ (ι b)) := by
    obtain ⟨d, rfl⟩ | hc : c ∈ Set.range ι ∨ c ∉ Set.range ι := Classical.em _
    · simpa only [μ_apply] using h_max d
    · simpa only [μ_apply] using (μ_le c hc).trans h_ge
  have h_lt (h_not : ¬chosen) (c : n) (hc : c ∉ Set.range ι) :
      v (μ c) < v (μ (ι b)) := by
    simpa only [μ_apply] using (μ_le c hc).trans_lt (h_gt h_not)
  exact ⟨normalizeRowByPivot h_nonzero h_max_all,
    normalizeRowByPivot_spec hμ h_nonzero h_max_all h_lt⟩

/-- **Points without an integral block ratio.** If `x` has no integral block ratio, there is an
integral row `(λ, λ')` with `λ x' + λ' x'' = 0`, `λ ≢ 0` modulo `w`, and `λ' ≡ 0` modulo `w` unless
`chosen` holds. -/
lemma exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio
    (hx : ¬HasIntegralBlockRatio ι chosen x) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  by_cases h_det : (x.submatrix ι id).det = 0
  · exact exists_isAnnihilatingRow_of_det_eq_zero h_det
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  by_cases! h_int : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v (y a b) ≤ 1
  · -- The matrix `x'' x'⁻¹` is integral, so `w` is chosen and some entry has modulus `≥ 1`.
    obtain ⟨h_chosen, a, ha, b, h_ge⟩ :
        chosen ∧ ∃ a : n, a ∉ Set.range ι ∧ ∃ b : r, 1 ≤ v (y a b) := by
      by_contra! h_small
      exact hx ⟨Ne.isUnit h_det, h_int, h_small⟩
    exact exists_isAnnihilatingRow_of_one_le (Ne.isUnit h_det) ha h_ge (absurd h_chosen)
  · obtain ⟨a, ha, b, h_gt⟩ := h_int
    exact exists_isAnnihilatingRow_of_one_le (Ne.isUnit h_det) ha h_gt.le fun _ ↦ h_gt

end Covered

open scoped Classical in
/-- Let `U 0 ≥ U 1 ≥ …` be subgroups, so that two cosets `x + U i` are nested or disjoint. A
function constant on the cosets `center x + U (i x)` for `x ∈ F` and vanishing off
their union lies in every subspace `P` that contains their indicators. -/
private lemma mem_of_nested_cosets_indexed {X ι : Type*} [AddCommGroup X] {U : ℕ → AddSubgroup X} (hU : Antitone U)
    (center : ι → X) (i : ι → ℕ) (P : Submodule ℂ (X → ℂ)) (F : Finset ι)
    (h_mem : ∀ x ∈ F, (fun y : X ↦ if y - center x ∈ U (i x) then (1 : ℂ) else 0) ∈ P) {Ψ : X → ℂ}
    (h_const : ∀ x ∈ F, ∀ y : X, y - center x ∈ U (i x) → Ψ y = Ψ (center x))
    (h_supp : ∀ y : X, Ψ y ≠ 0 → ∃ x ∈ F, y - center x ∈ U (i x)) : Ψ ∈ P := by
  -- Remove a largest coset `center a + U (i a)`; each of the others lies in it or is disjoint from it.
  induction F using Finset.induction_on_min_value i generalizing Ψ with
  | empty =>
    obtain rfl : Ψ = 0 := funext fun y ↦ by simpa using h_supp y
    exact P.zero_mem
  | insert a F _ h_min ih =>
    let C (y : X) : ℂ := if y - center a ∈ U (i a) then 1 else 0
    have h_rest : Ψ - Ψ (center a) • C ∈ P := by
      refine ih (fun x hx ↦ h_mem x (mem_insert_of_mem hx)) (fun x hx y hy ↦ ?_) fun y hy ↦ ?_
      · have h_diff : y - center x ∈ U (i a) := hU (h_min x hx) hy
        have h_iff : y - center a ∈ U (i a) ↔ center x - center a ∈ U (i a) := by
          rw [← sub_add_sub_cancel y (center x) (center a), add_mem_cancel_left h_diff]
        have hC_eq : C y = C (center x) := if_congr h_iff rfl rfl
        simp [hC_eq, h_const x (mem_insert_of_mem hx) y hy]
      · have h_out : y - center a ∉ U (i a) := fun h_in ↦ by
          simp [C, h_in, h_const a (mem_insert_self a F) y h_in] at hy
        have h_ne : Ψ y ≠ 0 := by simpa [C, h_out] using hy
        obtain ⟨x, hx, hxy⟩ : ∃ x ∈ insert a F, y - center x ∈ U (i x) := h_supp y h_ne
        have hxa : x ≠ a := fun h_eq ↦ h_out (by rwa [h_eq] at hxy)
        exact ⟨x, mem_of_mem_insert_of_ne hx hxa, hxy⟩
    rw [← sub_add_cancel Ψ (Ψ (center a) • C)]
    exact P.add_mem h_rest (P.smul_mem (Ψ (center a)) (h_mem a (mem_insert_self a F)))

open scoped Classical in
/-- Let `U 0 ≥ U 1 ≥ …` be subgroups, so that two cosets `x + U i` are nested or disjoint. A
function that is constant on finitely many such cosets `x + U (i x)`, `x ∈ F`, and vanishes off
their union lies in every subspace `P` that contains their indicators. -/
lemma mem_of_nested_cosets {X : Type*} [AddCommGroup X] {U : ℕ → AddSubgroup X} (hU : Antitone U)
    (i : X → ℕ) (P : Submodule ℂ (X → ℂ)) (F : Finset X)
    (h_mem : ∀ x ∈ F, (fun y : X ↦ if y - x ∈ U (i x) then (1 : ℂ) else 0) ∈ P) {Ψ : X → ℂ}
    (h_const : ∀ x ∈ F, ∀ y : X, y - x ∈ U (i x) → Ψ y = Ψ x)
    (h_supp : ∀ y : X, Ψ y ≠ 0 → ∃ x ∈ F, y - x ∈ U (i x)) : Ψ ∈ P :=
  mem_of_nested_cosets_indexed hU id i P F h_mem h_const h_supp

/-- Sum the distinct vectors in the orbit of `f` and divide by the cardinality of that orbit. -/
noncomputable def finiteOrbitMean {J V : Type*} [Group J] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ J V) {f : V} (hf : (Set.range fun h : J ↦ ρ h f).Finite) : V :=
  let T := hf.toFinset
  (#T : ℂ)⁻¹ • ∑ u ∈ T, u

/-- The mean of the finitely many translates of `f` is invariant under `J`. Every linear form
`L` with constant value `c` on those translates also has value `c` at their mean. -/
lemma finiteOrbitMean_spec {J V : Type*} [Group J] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ J V) {f : V} (h_fin : (Set.range fun h : J ↦ ρ h f).Finite) :
    (∀ h : J, ρ h (finiteOrbitMean ρ h_fin) = finiteOrbitMean ρ h_fin) ∧
      ∀ (L : V →ₗ[ℂ] ℂ) (c : ℂ), (∀ h : J, L (ρ h f) = c) → L (finiteOrbitMean ρ h_fin) = c := by
  let T : Finset V := h_fin.toFinset
  have mem_T {u : V} : u ∈ T ↔ ∃ h : J, ρ h f = u := h_fin.mem_toFinset
  have h_card : (#T : ℂ) ≠ 0 := mod_cast card_ne_zero.2 ⟨ρ 1 f, mem_T.2 ⟨1, rfl⟩⟩
  have h_maps (g : J) : ∀ u ∈ T, ρ g u ∈ T := by
    simpa [mem_T] using fun k : J ↦ ⟨g * k, by simp⟩
  rw [show finiteOrbitMean ρ h_fin = (#T : ℂ)⁻¹ • ∑ u ∈ T, u from rfl]
  refine ⟨fun h ↦ ?_, fun L c hL ↦ ?_⟩
  · -- `ρ h` permutes the translates, with inverse `ρ h⁻¹`.
    have h_perm : ∑ u ∈ T, ρ h u = ∑ u ∈ T, u :=
      sum_nbij' (ρ h) (ρ h⁻¹) (h_maps h) (h_maps h⁻¹) (by simp) (by simp) (by simp)
    rw [map_smul, map_sum, h_perm]
  · have h_term : ∀ u ∈ T, L u = c := by simpa [mem_T] using hL
    simp [map_sum, sum_eq_card_nsmul h_term, h_card]

section SmallCosets

variable {E m : Type} [Field E] [CMType E] {S : Set (FinPlace E)}

variable (E) in
/-- The finite idele `i!`. The quotient of each of these ideles by the one before is integral, and
they tend to `0` at every finite place, like the powers of a uniformiser at one place. -/
def factorialIdele (i : ℕ) : (𝔸f E)ˣ := (isUnit_natCast_finAdele (E := E) i.factorial_ne_zero).unit

variable (E) in
lemma val_factorialIdele (i : ℕ) : (factorialIdele E i : 𝔸f E) = i.factorial := rfl

variable (m S) in
/-- The finite adelic vectors `x` that are `≡ 0` modulo `i!` at the places of `S`, that is, such
that `(i!)⁻¹ x` lies in `integralBox m S`, the vectors integral at these places. -/
def factorialBox (i : ℕ) : AddSubgroup (m → 𝔸f E) :=
  (integralBox m S).comap (smulAddHom (𝔸f E) (m → 𝔸f E) (factorialIdele E i)⁻¹.val)

/-- A vector `x` is `≡ 0` modulo `i!` at `S` if and only if `(i!)⁻¹ x` lies in `integralBox m S`,
the group of the vectors that are integral at every place of `S`. -/
lemma mem_factorialBox {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ (factorialIdele E i)⁻¹.val • x ∈ integralBox m S := .rfl

/-- A vector is `≡ 0` modulo `i!` at `S` if and only if its part at `S` is `i!` times an element of
`stdLattice E m`, the vectors that are integral at every finite place; `idem S` is the adele that is
`1` at the places of `S` and `0` elsewhere. -/
lemma mem_factorialBox_iff_exists {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ ∃ y ∈ stdLattice E m, idem S • x = (i.factorial : 𝔸f E) • y := by
  let t : (𝔸f E)ˣ := factorialIdele E i
  have h_def : x ∈ factorialBox m S i ↔ idem S • t⁻¹.val • x ∈ stdLattice E m := mem_factorialBox
  rw [h_def, ← val_factorialIdele, smul_comm]
  refine ⟨fun h_mem ↦ ⟨t⁻¹.val • idem S • x, h_mem, by simp [smul_smul, t]⟩, ?_⟩
  rintro ⟨y, hy, h_eq⟩
  rwa [h_eq, smul_smul, t.inv_mul, one_smul]

lemma isOpen_factorialBox [Fintype m] (i : ℕ) : IsOpen (factorialBox m S i : Set (m → 𝔸f E)) :=
  (isOpen_integralBox (S := S)).preimage (continuous_const_smul (factorialIdele E i)⁻¹.val)

open scoped Classical in
/-- The function `cosetIndicator S (i!) x` is the indicator of the class of `x` modulo `i!` at the
places of `S`. -/
lemma cosetIndicator_factorialIdele (i : ℕ) (x : m → 𝔸f E) :
    cosetIndicator S (factorialIdele E i) x =
      fun y : m → 𝔸f E ↦ if y - x ∈ factorialBox m S i then 1 else 0 :=
  funext fun _ ↦ if_congr mem_factorialBox.symm rfl rfl

/-- The indicator of the class of `q` modulo `i!` at the places of `S` depends on `q` in a locally
constant way. -/
lemma isLocallyConstant_cosetIndicator_factorialIdele [Fintype m] (i : ℕ) :
    IsLocallyConstant fun q : m → 𝔸f E ↦ cosetIndicator S (factorialIdele E i) q := by
  classical
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q ↦ ?_
  have h_near : ∀ᶠ q' : m → 𝔸f E in nhds q, q' - q ∈ factorialBox m S i :=
    ((isOpen_factorialBox i).preimage (continuous_sub_right q)).mem_nhds (by simp)
  filter_upwards [h_near] with q' hq'
  have h_iff (y : m → 𝔸f E) : y - q' ∈ factorialBox m S i ↔ y - q ∈ factorialBox m S i := by
    rw [← sub_add_sub_cancel y q' q, add_mem_cancel_right hq']
  simp only [cosetIndicator_factorialIdele, h_iff]

/-- For `i ≤ j`, a vector that is `≡ 0` modulo `j!` at the places of `S` is `≡ 0` modulo `i!`. -/
lemma antitone_factorialBox : Antitone (factorialBox m S) := by
  intro i j hij x hx
  obtain ⟨y, hy, h_eq⟩ := mem_factorialBox_iff_exists.1 hx
  obtain ⟨c, hc⟩ : i.factorial ∣ j.factorial := Nat.factorial_dvd_factorial hij
  refine mem_factorialBox_iff_exists.2 ⟨c • y, nsmul_mem hy c, ?_⟩
  rw [h_eq, hc, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul _ c]

end SmallCosets

namespace IsSchwartzBruhat

variable {E m : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
  {S : Set (FinPlace E)} (Ψ : (m → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat S Ψ]

/-- Let `Ψ` be a Schwartz–Bruhat function of the components at `S`. For large `i` it is constant on
the class `x + factorialBox m S i` of `x` modulo `i!` at the places of `S`. -/
lemma eventually_const (x : m → 𝔸f E) :
    ∀ᶠ i : ℕ in atTop, ∀ y : m → 𝔸f E, y - x ∈ factorialBox m S i → Ψ y = Ψ x := by
  -- A multiple `N Ô^m` of the standard lattice lies in the neighbourhood of `0` on which
  -- `Ψ(· + idem S • x)` is constant, and `N ∣ i!` for `i ≥ N`.
  have h_nhds : {u : m → 𝔸f E | Ψ (u + idem S • x) = Ψ (0 + idem S • x)} ∈ nhds 0 :=
    (hΨ.comp_add (idem S • x)).locally_constant.eventually_eq 0
  let N := minimumCompactMultiplier E stdLattice.isCompact_stdLattice h_nhds
  obtain ⟨hN, h_small⟩ := minimumCompactMultiplier_spec E stdLattice.isCompact_stdLattice h_nhds
  filter_upwards [eventually_ge_atTop N] with i hi y hy
  obtain ⟨u, hu, h_eq⟩ : ∃ u ∈ stdLattice E m, idem S • (y - x) = (i.factorial : 𝔸f E) • u :=
    mem_factorialBox_iff_exists.1 hy
  obtain ⟨c, hc⟩ : N ∣ i.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hN) hi
  have h_sum : (N : 𝔸f E) • c • u + idem S • x = idem S • y := by
    rw [← Nat.cast_smul_eq_nsmul (𝔸f E), ← mul_smul, ← Nat.cast_mul, ← hc, ← h_eq, ← smul_add,
      sub_add_cancel]
  calc Ψ y = Ψ ((N : 𝔸f E) • c • u + idem S • x) := by rw [h_sum, hΨ.idem_smul]
    _ = Ψ (0 + idem S • x) := h_small (c • u) (nsmul_mem hu c)
    _ = Ψ x := by rw [zero_add, hΨ.idem_smul]

/-- Let `P` be a subspace of functions. If for each point `x` the indicator of the class of `x`
modulo the idele `i!` at the places of `S` lies in `P` for large `i`, then `P` contains every
Schwartz–Bruhat function `Ψ` of the components at `S`. -/
lemma mem_of_eventually_coset (P : Submodule ℂ ((m → 𝔸f E) → ℂ))
    (h_small : ∀ x : m → 𝔸f E, ∀ᶠ i : ℕ in atTop, cosetIndicator S (factorialIdele E i) x ∈ P) :
    Ψ ∈ P := by
  have h_level (x : m → 𝔸f E) : ∃ i : ℕ, cosetIndicator S (factorialIdele E i) x ∈ P ∧
      ∀ y : m → 𝔸f E, y - x ∈ factorialBox m S i → Ψ y = Ψ x :=
    ((h_small x).and (eventually_const Ψ x)).exists
  -- Index the cover by every center-level pair with both properties.
  let ι := {p : (m → 𝔸f E) × ℕ //
    cosetIndicator S (factorialIdele E p.2) p.1 ∈ P ∧
      ∀ y : m → 𝔸f E, y - p.1 ∈ factorialBox m S p.2 → Ψ y = Ψ p.1}
  obtain ⟨C, hC, h_supp⟩ :
      ∃ C : Set (m → 𝔸f E), IsCompact C ∧ ∀ y : m → 𝔸f E, Ψ y ≠ 0 → idem S • y ∈ C :=
    hΨ.compact_support
  let U (p : ι) : Set (m → 𝔸f E) := {y | y - p.val.1 ∈ factorialBox m S p.val.2}
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, C ⊆ ⋃ p ∈ F, U p :=
    hC.elim_finite_subcover U (fun p ↦ (isOpen_factorialBox p.val.2).preimage
      (continuous_sub_right p.val.1)) fun y _ ↦ by
        obtain ⟨i, hi⟩ := h_level y
        exact Set.mem_iUnion.2 ⟨⟨(y, i), hi⟩, by simp [U]⟩
  refine mem_of_nested_cosets_indexed antitone_factorialBox
    (fun p : ι ↦ p.val.1) (fun p : ι ↦ p.val.2) P F (fun p _ ↦ ?_)
      (fun p _ ↦ p.prop.2) fun y hy ↦ ?_
  · simpa only [cosetIndicator_factorialIdele] using p.prop.1
  obtain ⟨p, hp, hpy⟩ : ∃ p ∈ F, idem S • y ∈ U p := by simpa using hF (h_supp y hy)
  -- `y` and `idem S • y` have the same components at `S`.
  have h_idem : y - idem S • y ∈ factorialBox m S p.val.2 :=
    mem_factorialBox_iff_exists.2 ⟨0, zero_mem _, by simp [smul_sub, smul_smul, idem_mul_self]⟩
  exact ⟨p, hp, by simpa using add_mem h_idem hpy⟩

end IsSchwartzBruhat

end New

end
