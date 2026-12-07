module

public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteForm
public import Foundations.LinearAlgebra.General.LinearAlgebra.RelativeLength
public import Foundations.LinearAlgebra.NumberTheory.General.DiscreteValuationRingLength
import GaloisRepresentations.Selmer.General.Algebra.SharpMinors

/-!
# Colength of modules, and endomorphisms surjective up to a bounded colength

A substitute for the colength of one module in another, and the bookkeeping of such colengths under
images, preimages, sums of submodules and products of endomorphisms.

* `MatrixAlgebra.ColengthDvd`: every finite family in `M` is carried into `N` by a square matrix whose
  determinant divides `z`; read it as "the colength of `N` in `M` divides `z`" or, over a valuation
  ring, "`N` has colength at most `v(z)` in `M`". `N ≤ M` is not required.
* `MatrixAlgebra.ColengthDvd.comap`, `MatrixAlgebra.ColengthDvd.map`, `MatrixAlgebra.ColengthDvd.trans`, `MatrixAlgebra.ColengthDvd.comp`:
  it passes along linear maps, and the bounds multiply along chains and compositions.
* `MatrixAlgebra.IsOntoUpToColength`, `MatrixAlgebra.IsOntoUpToColength.prod`: endomorphisms that keep `M` and are onto
  modulo `p ^ n` up to a colength dividing `p ^ l` with `l ≤ c`; the bounds `c` add under products.
* `MatrixAlgebra.ColengthDvd.of_det_dvd`: over a valuation domain the image of a square matrix `A` has
  colength dividing every multiple of `det A`, by the Smith normal form.
* `MatrixAlgebra.ColengthDvd.relLength_le`, `MatrixAlgebra.IsOntoUpToColength.colengthExponent_spec`: over a discrete
  valuation ring `MatrixAlgebra.ColengthDvd` bounds a length.
-/

open MatrixAlgebra NumberFields Selmer

@[expose] public section

namespace MatrixAlgebra

open Matrix Submodule Finset Pointwise Module

variable {O U V ι : Type*} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O}

variable (M N z) in
/-- `MatrixAlgebra.ColengthDvd M N z`, for submodules `M`, `N` of `V` and `z : O`, is read as "the colength of
`N` in `M` divides `z`" (over a valuation ring: it is at most `v(z)`). It needs no bases and no
inclusion `N ≤ M`: for every finite family `Φ k` (`k : Fin n`) of vectors of `M` there is a square
matrix `m` indexed by `Fin n` with `det m ∣ z` such that all `∑ k, m i k • Φ k` lie in `N`. -/
def ColengthDvd : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → V), (∀ k : Fin n, Φ k ∈ M) → ∃ m : Matrix (Fin n) (Fin n) O,
    det m ∣ z ∧ ∀ i : Fin n, ∑ k : Fin n, m i k • Φ k ∈ N

lemma ColengthDvd.of_le (hMN : M ≤ N) : ColengthDvd M N z := fun _ _ hΦ ↦
  ⟨1, by simp, fun i ↦ by simpa [Matrix.one_apply] using hMN (hΦ i)⟩

lemma ColengthDvd.of_dvd (hMN : ColengthDvd M N z) (hz : z ∣ z') : ColengthDvd M N z' :=
  fun n Φ hΦ ↦ (hMN n Φ hΦ).imp fun _ ⟨h_det, h_mem⟩ ↦ ⟨h_det.trans hz, h_mem⟩

/-- Colength bounds multiply along chains. Let `M`, `N`, `P` be submodules of `V`, with no inclusion
assumed. If every finite family in `M` is carried into `N` by a square matrix whose determinant
divides `z` (this is `ColengthDvd M N z`), and likewise from `N` into `P` with `a`, then every
finite family in `M` is carried into `P` by a square matrix whose determinant divides `z * a`. -/
lemma ColengthDvd.trans (hMN : ColengthDvd M N z) (hNP : ColengthDvd N P a) :
    ColengthDvd M P (z * a) := by
  intro n Φ hΦ
  -- combine `Φ` by `m` into `N`, then combine the results by `m'` into `P`
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ hΦ
  obtain ⟨m', hm'_det, hm'_mem⟩ := hNP n (fun i : Fin n ↦ ∑ k, m i k • Φ k) hm_mem
  have h_assoc (i : Fin n) : ∑ k, (m' * m) i k • Φ k = ∑ j, m' i j • ∑ k, m j k • Φ k := by
    simpa [mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm
  refine ⟨m' * m, ?_, fun i ↦ by simpa only [h_assoc] using hm'_mem i⟩
  simpa [mul_comm z] using mul_dvd_mul hm'_det hm_det

/-- Colength bounds pull back along a linear map `f : U → V`. Let every finite family in `M` be
carried into `N` by a square matrix whose determinant divides `z` (this is `ColengthDvd M N z`). If
`M'`, `N'` are submodules of `U` such that `f (M') ⊆ M` and every `x ∈ M'` with `f x ∈ N` lies in
`N'`, then the same holds for `M'`, `N'` and `z`. -/
lemma ColengthDvd.comap (hMN : ColengthDvd M N z) (f : U →ₗ[O] V) (hM : M' ≤ M.comap f)
    (hN : ∀ x ∈ M', f x ∈ N → x ∈ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n (f ∘ Φ) fun k ↦ hM (hΦ k)
  exact ⟨m, hm_det, fun i ↦ hN _ (sum_smul_mem M' _ fun k _ ↦ hΦ k) (by simpa using hm_mem i)⟩

/-- Iterating an endomorphism which sends `P` into `N` pays for the colength of `P` in
`N` once more at each iteration. The initial lattice `M` can be any submodule of `N`. -/
lemma ColengthDvd.comap_pow (hNP : ColengthDvd N P z) (hMN : M ≤ N)
    (f : Module.End O V) (hf : P ≤ N.comap f) (i : ℕ) :
    ColengthDvd M (P.comap (f ^ i)) (z ^ (i + 1)) := by
  induction i with
  | zero =>
      rw [zero_add, pow_one, pow_zero]
      exact hNP.comap .id hMN fun _ _ hx ↦ hx
  | succ i ih =>
      rw [pow_succ z]
      refine ih.trans (hNP.comap _ (fun x hx ↦ ?_) fun _ _ hx ↦ hx)
      change (f ^ (i + 1)) x ∈ N
      rw [pow_succ', Module.End.mul_apply]
      exact hf hx

/-- Colength bounds push forward along a linear map `f : V → U`. Let every finite family in `M` be
carried into `N` by a square matrix whose determinant divides `z` (this is `ColengthDvd M N z`). If
`M'`, `N'` are submodules of `U` such that `M' ⊆ f (M) + N'` and `f (N) ⊆ N'`, then the same holds
for `M'`, `N'` and `z`. -/
lemma ColengthDvd.map (hMN : ColengthDvd M N z) (f : V →ₗ[O] U) (hM' : M' ≤ M.map f ⊔ N')
    (hN : N.map f ≤ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  -- Lift the image component. The residual is then determined by subtraction.
  have h_split (k : Fin n) : ∃ x ∈ M, Φ k - f x ∈ N' := by
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ M, ∃ y ∈ N', f x + y = Φ k := by
      simpa using mem_sup.1 (hM' (hΦ k))
    exact ⟨x, hx, by simpa [← hxy] using hy⟩
  choose x hx h_residual using h_split
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n x hx
  refine ⟨m, hm_det, fun i ↦ ?_⟩
  have h_sum : (∑ k, m i k • Φ k) =
      f (∑ k, m i k • x k) + ∑ k, m i k • (Φ k - f (x k)) := by
    rw [map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [map_smul, ← smul_add]
    simp
  rw [h_sum]
  exact add_mem (hN (mem_map_of_mem (hm_mem i))) (sum_smul_mem N' (m i) fun k _ ↦ h_residual k)

/-- Let `M`, `N` be submodules of `V` and let the endomorphism `f` keep `M`. If every finite family
in `M` is carried into `f (M) + a • M` by a square matrix whose determinant divides `z`, and into
`N + a • M` by one whose determinant divides `z'` (these are instances of `ColengthDvd`), then it is
carried into `f (N) + a • M` by one whose determinant divides `z * z'`. -/
lemma ColengthDvd.comp {f : V →ₗ[O] V} (hf_keep : M.map f ≤ M)
    (hf_onto : ColengthDvd M (M.map f ⊔ a • M) z) (hMN : ColengthDvd M (N ⊔ a • M) z') :
    ColengthDvd M (N.map f ⊔ a • M) (z * z') := by
  -- Push `hMN` forward by `f` and chain it after `hf_onto`; `f (a • M) ≤ a • M` because `f` keeps
  -- `M`.
  refine hf_onto.trans (hMN.map f (by order) ?_)
  grw [Submodule.map_sup, map_pointwise_smul, hf_keep]

/-! ### Endomorphisms that are onto up to a bounded colength -/

/-- The endomorphism `y` of `V` keeps `M` and is onto on `M` modulo `p ^ n` up to a colength
dividing `p ^ l`, for some natural number `l ≤ c`: every finite family in `M` is carried into
`y (M) + p ^ n • M` by a square matrix whose determinant divides `p ^ l` (see `ColengthDvd`). -/
def IsOntoUpToColength (p : O) (M : Submodule O V) (n : ℕ) (y : End O V) (c : ℝ) : Prop :=
  M.map y ≤ M ∧ ∃ l : ℕ, l ≤ c ∧ ColengthDvd M (M.map y ⊔ p ^ n • M) (p ^ l)

/-- An intertwining linear map carries the colength bound to the image of the submodule. -/
lemma IsOntoUpToColength.map_of_intertwines {n : ℕ} {y : End O V} {y' : End O U} {c : ℝ}
    (h : IsOntoUpToColength z M n y c) (f : V →ₗ[O] U)
    (h_comm : y' ∘ₗ f = f ∘ₗ y) :
    IsOntoUpToColength z (M.map f) n y' c := by
  obtain ⟨h_keep, l, hl, h_colength⟩ := h
  have h_image : (M.map y).map f = (M.map f).map y' := by
    rw [← Submodule.map_comp, ← Submodule.map_comp, h_comm]
  refine ⟨?_, l, hl, h_colength.map f (le_sup_of_le_left le_rfl) ?_⟩
  · rw [← h_image]
    exact Submodule.map_mono h_keep
  · rw [Submodule.map_sup, Submodule.map_pointwise_smul, h_image]

/-- The bounds on exponents add under products. Here `IsOntoUpToColength z M s y c` says that the
endomorphism `y` keeps the submodule `M` and that, for some natural number `j ≤ c`, every finite
family in `M` is carried into `y (M) + z ^ s • M` by a square matrix whose determinant divides
`z ^ j`. If each `T l`, `l` in the list `L`, satisfies this with bound `t l`, then the product of
the `T l` satisfies it with bound the sum of the `t l`. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum := by
  induction L with
  | nil =>
    simpa [IsOntoUpToColength, End.one_eq_id] using
      (ColengthDvd.of_le (z := 1) (le_refl M))
  | cons a L ih =>
    -- The product `T a ∘ ∏ L` keeps `M`, and the bounds multiply by `ColengthDvd.comp`.
    obtain ⟨ha_map, i, hi, ha⟩ := hT a List.mem_cons_self
    obtain ⟨hL_map, j, hj, hL⟩ := ih fun l hl ↦ hT l (List.mem_cons_of_mem a hl)
    rw [IsOntoUpToColength, List.map_cons, List.prod_cons, End.mul_eq_comp, map_comp]
    refine ⟨by grw [hL_map, ha_map], i + j, by simpa using add_le_add hi hj, ?_⟩
    simpa [pow_add] using ColengthDvd.comp ha_map ha hL

/-! ### The image of a square matrix over a valuation domain -/

/-- The row operation matrix scales row `p` by `a` and subtracts `c i` times row `p` from
each other row `i`. -/
private def colengthClearingMatrix {n : ℕ} (p : Fin n) (a : O) (c : Fin n → O) :
    Matrix (Fin n) (Fin n) O :=
  updateCol 1 p fun i ↦ if i = p then a else -c i

/-- Let `O` be a valuation domain, `M` a submodule of `V`, `f` a linear form on `V` and `a : O`. The
vectors of `M` on which `f` is divisible by `a` have colength dividing `a` in `M`, in the sense of
`ColengthDvd`: every finite family in `M` is carried into them by a square matrix whose determinant
divides `a`. -/
lemma colengthDvd_inf_comap_span [IsDomain O] [ValuationRing O] (M : Submodule O V) (f : V →ₗ[O] O)
    (a : O) : ColengthDvd M (M ⊓ Submodule.comap f (Ideal.span {a})) a := by
  intro n Φ hΦ
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨1, by simp, finZeroElim⟩
  -- Take a member `Φ p` whose value divides the others, subtract multiples of it to clear them,
  -- and multiply it by `a`.
  classical
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun k ↦ Ideal.span {f (Φ k)}) ⟨⟨0, hn⟩, mem_univ _⟩
  replace hp (k : Fin n) : f (Φ p) ∣ f (Φ k) :=
    Ideal.span_singleton_le_span_singleton.1 (hp k (mem_univ k))
  -- Divisibility supplies the multipliers over the valuation ring.
  choose c hc using hp
  let m := colengthClearingMatrix p a c
  have h_det : m.det = a := by simp [m, colengthClearingMatrix, ← cramer_apply, cramer_one]
  have h_comb (i : Fin n) : ∑ k, m i k • Φ k = if i = p then a • Φ p else Φ i - c i • Φ p := by
    obtain rfl | hip := eq_or_ne i p
    · rw [Fintype.sum_eq_single i] <;> simp +contextual [m, colengthClearingMatrix, eq_comm]
    · rw [Fintype.sum_eq_add i p hip] <;>
        simp +contextual [m, colengthClearingMatrix, hip, Ne.symm hip, sub_eq_add_neg, eq_comm]
  refine ⟨m, h_det.dvd, fun i ↦ ⟨sum_smul_mem M _ fun k _ ↦ hΦ k, ?_⟩⟩
  rw [h_comb]
  split_ifs <;> simp [Ideal.mem_span_singleton, hc i, mul_comm]

/-- Apply the colength bound to a matrix with supplied diagonal factors. -/
private lemma ColengthDvd.of_det_dvd_of_factors [IsDomain O] [ValuationRing O] [Fintype ι]
    [DecidableEq ι] (g g' : GL ι O) (d : ι → O) {L : Submodule O (ι → O)}
    (h_dvd : (g.val * diagonal d * g'.val).det ∣ z)
    (h_le : LinearMap.range (g.val * diagonal d * g'.val).mulVecLin ≤ L) :
    ColengthDvd (⊤ : Submodule O (ι → O)) L z := by
  -- Each constraint asks for divisibility of one coordinate in the basis given by `g`.
  let f (j : ι) : (ι → O) →ₗ[O] O := .proj j ∘ₗ g⁻¹.val.mulVecLin
  let S (s : Finset ι) : Submodule O (ι → O) := ⨅ j ∈ s, Submodule.comap (f j) (Ideal.span {d j})
  -- Each further coordinate costs `d j`.
  have h_chain (s : Finset ι) : ColengthDvd ⊤ (S s) (∏ j ∈ s, d j) := by
    induction s using Finset.induction with
    | empty => exact .of_le (by simp [S])
    | insert j s hj ih =>
      simpa only [S, Finset.iInf_insert, inf_comm, prod_insert hj, mul_comm] using
        ih.trans (colengthDvd_inf_comap_span _ (f j) (d j))
  -- The last module lies in the image of `A`.
  have h_image : S univ ≤ LinearMap.range (g.val * diagonal d * g'.val).mulVecLin := by
    intro x hx
    simp only [S, mem_iInf, mem_univ, forall_const] at hx
    let y := g⁻¹.val *ᵥ x
    have h_component (j : ι) : Pi.single j (y j) ∈ (diagonal d).mulVecLin.range := by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (hx j)
      have h_div : y j = d j * w := by simpa [f, y] using hw
      refine ⟨Pi.single j w, ?_⟩
      ext k
      by_cases h : k = j
      · subst k
        simp [mulVec_diagonal, h_div]
      · simp [mulVec_diagonal, h]
    have h_sum : ∑ j, Pi.single j (y j) = y := by
      ext k
      simp [Pi.single_apply]
    have hy : y ∈ (diagonal d).mulVecLin.range := by
      rw [← h_sum]
      exact sum_mem fun j _ ↦ h_component j
    obtain ⟨w, hw⟩ := hy
    have h_diag : diagonal d *ᵥ w = g⁻¹.val *ᵥ x := hw
    exact ⟨g'⁻¹.val *ᵥ w, by simp [mul_assoc, h_diag]⟩
  have h_prod : ∏ j, d j ∣ z := .trans (by simp) h_dvd
  simpa using ((h_chain univ).of_dvd h_prod).trans (of_le (z := 1) (h_image.trans h_le))

/-- Let `O` be a valuation domain and `A` a square matrix over `O` indexed by `ι` whose determinant
divides `z`. If the submodule `L` of `ι → O` contains the image of `A`, then `L` has colength
dividing `z` in the sense of `ColengthDvd`: every finite family in `ι → O` is carried into `L` by a
square matrix, of the size of the family, whose determinant divides `z`.

A consequence of the elementary divisor theorem (Smith normal form) over a valuation domain. -/
lemma ColengthDvd.of_det_dvd [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι O} {L : Submodule O (ι → O)} (h_dvd : A.det ∣ z)
    (h_le : LinearMap.range A.mulVecLin ≤ L) : ColengthDvd (⊤ : Submodule O (ι → O)) L z := by
  obtain ⟨g, -, g', -, d, rfl⟩ := isValuationPair_top.smith_normal_form A
  exact of_det_dvd_of_factors g g' d h_dvd h_le

/-- The colength of a diagonal image divides the product of its entries. -/
lemma ColengthDvd.of_diagonal [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι]
    (d : ι → O) : ColengthDvd (⊤ : Submodule O (ι → O))
      (LinearMap.range (diagonal d).mulVecLin) (∏ j, d j) := by
  refine of_det_dvd_of_factors 1 1 d (by simp [det_diagonal]) ?_
  simp

/-- Over a valuation domain `O`, the submodule `a • O ^ ι` of `O ^ ι` has colength dividing
`a ^ #ι` in the sense of `ColengthDvd`: every finite family in `O ^ ι` is carried into `a • O ^ ι`
by a square matrix whose determinant divides `a ^ #ι`. -/
lemma colengthDvd_top_smul_top [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι] (a : O) :
    ColengthDvd (⊤ : Submodule O (ι → O)) (a • ⊤) (a ^ Fintype.card ι) := by
  have h_le : LinearMap.range (diagonal fun _ : ι ↦ a).mulVecLin ≤ a • ⊤ := by
    rintro _ ⟨v, rfl⟩
    simpa [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using
      smul_mem_pointwise_smul v a ⊤ mem_top
  simpa using (ColengthDvd.of_diagonal (fun _ : ι ↦ a)).trans (ColengthDvd.of_le (z := 1) h_le)

/-- Over a valuation domain `O`, let `N` be a submodule of `V` and `s` a finite set of vectors. The
colength of `N + z • V` in `N + span s` divides `z ^ #s`, in the sense of `ColengthDvd`: every
finite family in `N + span s` is carried into `N + z • V` by a square matrix whose determinant
divides `z ^ #s`. -/
lemma colengthDvd_sup_span [IsDomain O] [ValuationRing O] (N : Submodule O V) (s : Finset V)
    (z : O) : ColengthDvd (N ⊔ span O (s : Set V)) (N ⊔ z • ⊤) (z ^ #s) := by
  -- Push the bound for `z • O ^ s` in `O ^ s` forward along the map to linear combinations of `s`.
  classical
  let comb : (s → O) →ₗ[O] V := Fintype.linearCombination O fun v : s ↦ (v : V)
  have h_range : Submodule.map comb ⊤ = span O s := by simp [comb, Fintype.range_linearCombination]
  have h_free : ColengthDvd (⊤ : Submodule O (s → O)) (z • ⊤) (z ^ #s) := by
    simpa using colengthDvd_top_smul_top (ι := s) z
  refine h_free.map comb (by order) ?_
  grw [map_pointwise_smul, le_top (a := Submodule.map comb ⊤), ← le_sup_right]

/-! ### Comparison with lengths -/

/-- Over a discrete valuation ring `O`, `ColengthDvd` bounds a length. Let `M`, `N` be submodules of
`V` with `M` finitely generated; `N` need not lie in `M`. If every finite family in `M` is carried
into `N` by a square matrix whose determinant divides `z`, then `relLength M N`, the length of
`M / (M ∩ N)`, is at most the length of `O / z`. -/
lemma ColengthDvd.relLength_le [IsDomain O] [IsDiscreteValuationRing O]
    (hMN : ColengthDvd M N z) (hM : M.FG) :
    relLength M N ≤ length O (O ⧸ Ideal.span {z}) := by
  obtain ⟨n, Φ, rfl⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ fun i ↦ subset_span ⟨i, rfl⟩
  -- Each row of the matrix is a relation on the images of the generators in `V ⧸ N`.
  let L := span O (Set.range m.row)
  let f : (Fin n → O) →ₗ[O] V ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination O Φ
  have h_rel : L ≤ f.ker := by
    apply span_le.2
    rintro _ ⟨i, rfl⟩
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Fintype.linearCombination_apply, mkQ_apply, Quotient.mk_eq_zero, Matrix.row_apply] using hm_mem i
  let g := L.liftQ f h_rel
  have h_image : g.range = (span O (Set.range Φ)).map N.mkQ := by
    rw [Submodule.range_liftQ, LinearMap.range_comp, Fintype.range_linearCombination]
  calc relLength (span O (Set.range Φ)) N
    _ = length O g.range := by rw [relLength_eq_length_map_mkQ, h_image]
    _ ≤ length O ((Fin n → O) ⧸ L) :=
      length_le_of_surjective g.rangeRestrict (LinearMap.range_eq_top.1 g.range_rangeRestrict)
    _ = IsDiscreteValuationRing.addVal O m.det := Selmer.length_quotient_span_row m
    _ ≤ IsDiscreteValuationRing.addVal O z := IsDiscreteValuationRing.addVal_le_iff_dvd.2 hm_det
    _ = length O (O ⧸ Ideal.span {z}) :=
      (Module.length_quotient_span_singleton_eq_addVal z).symm

/-- Largest natural exponent allowed by a real colength bound. -/
noncomputable def colengthExponent (c : ℝ) : ℕ := ⌊c⌋₊

/-- Let `M` be a finitely generated submodule of `V` over a discrete valuation ring `O`, and let
`IsOntoUpToColength p M n y c` hold: the endomorphism `y` keeps `M` and, for some natural number
`l ≤ c`, every finite family in `M` is carried into `y (M) + p ^ n • M` by a square matrix whose
determinant divides `p ^ l`. The natural exponent `⌊c⌋₊` is at most `c`, and the length
`relLength M (y (M) + p ^ n • M)` of `M / (y (M) + p ^ n • M)` is at most `⌊c⌋₊` times the
length of `O / p`. -/
lemma IsOntoUpToColength.colengthExponent_spec [IsDomain O] [IsDiscreteValuationRing O] {p : O}
    {n : ℕ} {y : End O V} {c : ℝ} (h_onto : IsOntoUpToColength p M n y c) (hM : M.FG) :
    (colengthExponent c : ℝ) ≤ c ∧ relLength M (M.map y ⊔ p ^ n • M) ≤ colengthExponent c * length O (O ⧸ Ideal.span {p}) := by
  obtain ⟨-, l, hl, h_colength⟩ := h_onto
  refine ⟨Nat.floor_le ((Nat.cast_nonneg l).trans hl), (h_colength.relLength_le hM).trans ?_⟩
  calc length O (O ⧸ Ideal.span {p ^ l}) = l * length O (O ⧸ Ideal.span {p}) := by
         simp [Module.length_quotient_span_singleton_eq_addVal]
       _ ≤ _ := by gcongr; exact Nat.le_floor hl

section MatrixProducts

variable {E : Type*} [IsDomain O] [ValuationRing O] [Fintype E] [DecidableEq E]

/-- The colengths add along a product. If `a • O ^ E` lies in the span of the image of `A` and of a
finite set `s`, then the colength of the image of `d' * A * d` plus `z • O ^ E` in `O ^ E` divides
`det d' * a ^ #E * det d * z ^ #s`. -/
lemma colengthDvd_mul_mul_of_smul_top_le (d' A d : Matrix E E O) {a : O} {s : Finset (E → O)}
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ A.mulVecLin.range ⊔ span O (s : Set (E → O))) (z : O) :
    ColengthDvd ⊤ ((d' * A * d).mulVecLin.range ⊔ z • ⊤)
      (d'.det * (a ^ Fintype.card E * (d.det * z ^ #s))) := by
  set G : Submodule O (E → O) := span O (s : Set (E → O))
  have h_det (B : Matrix E E O) : ColengthDvd ⊤ B.mulVecLin.range B.det :=
    .of_det_dvd dvd_rfl le_rfl
  have h_middle : ColengthDvd ⊤ (A.mulVecLin.range ⊔ G) (a ^ Fintype.card E) := by
    simpa only [mul_one] using (colengthDvd_top_smul_top a).trans (ColengthDvd.of_le (z := 1) h_le)
  have h_origin : ColengthDvd (A.mulVecLin.range ⊔ G) ((A * d).mulVecLin.range ⊔ G) d.det :=
    (h_det d).map A.mulVecLin (by simp [le_sup_of_le_right]) (by simp [LinearMap.range_comp])
  have h_chain : ColengthDvd ⊤ ((A * d).mulVecLin.range ⊔ z • ⊤)
      (a ^ Fintype.card E * (d.det * z ^ #s)) :=
    h_middle.trans (h_origin.trans (colengthDvd_sup_span _ s z))
  refine (h_det d').trans (h_chain.map d'.mulVecLin (by simp) ?_)
  rw [Submodule.map_sup, ← LinearMap.range_comp, ← mulVecLin_mul, map_pointwise_smul,
    Matrix.mul_assoc]
  exact sup_le_sup_left (smul_mono_right z le_top) _

end MatrixProducts

end MatrixAlgebra
