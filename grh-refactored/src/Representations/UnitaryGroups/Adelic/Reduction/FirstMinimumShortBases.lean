module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import NumberTheory.NumberFields.Adelic.Adeles.AdditiveStrongApproximation
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds

/-!
# Short bases from the first minimum

Transference constructs short bases from a lower bound on the first minimum.
It also gives the archimedean approximations used to obtain these bases.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

section ShortBasis

open NumberField Matrix Submodule Fintype Finset RealInnerProductSpace Prod

namespace UnitaryGroups.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

/-- Let `V` be a hermitian space over the CM field `E`, given by a matrix `V.J` over `E` and a point
`x`, and let `V.baseLattice = E^n ∩ x_f Ô^n` be the `y` with `x⁻¹ y` integral at the finite places.
Let `d` be in the different of `E` and `a ∈ E ^ n`. If the trace from `E` to `ℚ` of `ξᴴ V.J a` is an
integer for every `ξ` in `V.baseLattice`, then `d • a` lies in `V.baseLattice`. -/
lemma smul_mem_baseLattice_of_trace_int {d : 𝓞 E} (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    {a : n → E} (h_trace : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ) = k) :
    d.val • a ∈ V.baseLattice := by
  intro i
  change (V.vecAtPoint (d.val • a) i).2 ∈ Ô E
  -- The character `ψf` kills the pairing of `a` with every integral finite adelic vector `y`: the
  -- condition is closed, so the dense rational vectors suffice.
  have h_dense : DenseRange fun (ξ : n → E) (i : n) ↦ (V.vecAtPoint ξ i).2 := by
    have h_factor : (fun (ξ : n → E) (i : n) ↦ (V.vecAtPoint ξ i).2) =
        (fun y : n → 𝔸f E ↦ V.xFin⁻¹ • y) ∘ Pi.map fun _ : n ↦ algebraMap E (𝔸f E) := by
      funext ξ i
      -- `-coe_units_inv` keeps the inverse of the point in the form that `map_inv` produces.
      simp [-coe_units_inv, xFin, ← map_inv, mulVec, vecAtPoint, dotProduct, snd_sum,
        Units.smul_def]
    rw [h_factor]
    exact (MulAction.surjective V.xFin⁻¹).denseRange.comp
      (.piMap fun _ ↦ denseRange_algebraMap_finAdele) (by fun_prop)
  have h_char : ∀ y : n → 𝔸f E, (∀ i ∈ Set.univ, y i ∈ (Ô E : Set (𝔸f E))) →
      ψf E (star y ⬝ᵥ snd ∘ V.vecAtPoint a) = 1 := by
    refine isClosed_property h_dense
      (isClosed_imp (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ô)
        (isClosed_eq (by fun_prop) continuous_one)) fun ξ hξ ↦ ?_
    obtain ⟨k, hk⟩ := h_trace ξ fun j ↦ hξ j trivial
    have h_pair : (star fun j : n ↦ (V.vecAtPoint ξ j).2) ⬝ᵥ snd ∘ V.vecAtPoint a =
        algebraMap E (𝔸f E) (star ξ ⬝ᵥ V.J *ᵥ a) := by
      rw [← toAdele_apply_snd, ← stdForm_vecAtPoint]
      simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]
    rw [h_pair, ψf_coe]
    exact fourierChar_eq_one_iff.2 ⟨k, hk⟩
  -- So the finite part of each coordinate of `V.vecAtPoint a` lies in the inverse different.
  have h_inv_diff (u : 𝔸f E) (hu : u ∈ Ô E) : ψf E (u * (V.vecAtPoint a i).2) = 1 := by
    simpa using h_char (Pi.single i (star u)) (by simp [star_mem_Ô, hu, Pi.single_apply, apply_ite])
  simpa [↓map_smulₛₗ] using forall_ψf_mul_eq_one_iff.1 h_inv_diff d h_diff

/-- For `d` in `E` and a vector `x` of the archimedean coordinate space, the real inner product of
`x` with the coordinates of `(2 / d) ξ`, written with the components `(V.vecAtPoint ξ i).1 w` at the
infinite places `w` and the embeddings `Φ w` of `E`: the factor `1 / d` moves onto `x` as division
by the conjugate of `Φ w d`. -/
lemma inner_archCoords_two_div_smul (d : E) (x : EuclideanSpace ℂ (InfinitePlace E × n))
    (ξ : n → E) : ⟪x, V.archCoords ((2 / d) • ξ)⟫ = ∑ w : InfinitePlace E,
      2 * (∑ i : n, star ((V.vecAtPoint ξ i).1 w) * (x ⟨w, i⟩ / star (Φ w d))).re := by
  have h_term (z v e : ℂ) : ⟪z, 2 / e * v⟫ = 2 * (star v * (z / star e)).re := by
    simp [inner, div_eq_mul_inv]
    ring
  have h_smul : V.archCoords ((2 / d) • ξ) =
      WithLp.toLp 2 fun p : InfinitePlace E × n ↦ 2 / Φ p.1 d * (V.vecAtPoint ξ p.2).1 p.1 := by
    simp [archCoords, map_ofNat]
  simp only [h_smul, PiLp.inner_apply, sum_prod_type, h_term, mul_sum, Complex.re_sum]

/-- Let `V` be a hermitian space with a point, `d` a nonzero element of the different of `E`, and
`x` a nonzero vector of the Euclidean space indexed by the infinite places and `n`. Suppose the
real inner product of `x` with `V.archCoords ((2 / d) ξ)` is an integer for every `ξ` in
`V.baseLattice = E^n ∩ x_f Ô^n`. Here `V.archCoords` sends a vector to the archimedean components of
its image under the inverse of the point. Then `‖x‖ ≥ V.firstMinimum`, which is
`min(1, least length of a nonzero lattice vector)`. -/
lemma firstMinimum_le_norm_of_inner_int {d : 𝓞 E} (hd : d ≠ 0)
    (h_diff : d ∈ differentIdeal ℤ (𝓞 E)) {x : EuclideanSpace ℂ (InfinitePlace E × n)}
    (hx_ne : x ≠ 0)
    (h_int : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ = k) :
    V.firstMinimum ≤ ‖x‖ := by
  -- With `t = (x_V⁻¹)ᴴ (x / star d)` at the infinite places (x_V the point of `V`), pairing with
  -- `x` becomes a dot product with `t`. It will turn out that `t = J a` at the infinite places,
  -- with `d • a` in the lattice and as long as `x`.
  let t : n → 𝔸 E := V.x⁻¹.1ᴴ *ᵥ fun i : n ↦
    (fun w : InfinitePlace E ↦ x ⟨w, i⟩ / star (Φ w d), 0)
  have h_pair (ξ : n → E) :
      ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ =
        ∑ w : InfinitePlace E, 2 * ((star (toAdele ∘ ξ) ⬝ᵥ t).1 w).re := by
    rw [inner_archCoords_two_div_smul]
    simp [t, ↓← star_mulVec_dotProduct, vecAtPoint, dotProduct, fst_sum]
  -- Every rational vector has a multiple in the lattice, so the coordinates of `t` pair rationally
  -- with `E`. Hence they come from `E`: `t` is `V.J *ᵥ a` at the infinite places.
  have h_rat (i : n) (b : E) : ∃ q : ℚ, ∑ w : InfinitePlace E, 2 * (Φ w b * (t i).1 w).re = q := by
    obtain ⟨M, hM, h_mem⟩ := V.exists_smul_mem_baseLattice (Pi.single i (star b))
    obtain ⟨k, hk⟩ := h_int _ h_mem
    have h_eq : (M : ℝ) * ∑ w : InfinitePlace E, 2 * (Φ w b * (t i).1 w).re = k := by
      rw [smul_comm, map_nsmul, inner_smul_right_eq_smul, h_pair, nsmul_eq_mul] at hk
      simpa [dotProduct, Pi.single_apply, apply_ite] using hk
    exact ⟨k / M, by simp [← h_eq, hM]⟩
  choose c hc using fun i : n ↦ exists_eq_Φ_of_forall_sum_re_rat (h_rat i)
  obtain ⟨a, rfl⟩ : ∃ a : n → E, V.J *ᵥ a = c := mulVec_surjective_iff_isUnit.2 V.isUnit_J c
  -- Apply `(x_V)ᴴ` to `t = J a` at `w`: by `map_J` the sides agree up to the factor `d` and the
  -- signs `s`.
  have h_abs (w : InfinitePlace E) (i : n) :
      ‖x ⟨w, i⟩‖ = ‖Φ w d.val * (V.vecAtPoint a i).1 w‖ := by
    have h_left : ((V.x.1ᴴ *ᵥ t) i).1 w = x ⟨w, i⟩ / star (Φ w d) := by
      simp [t, ← conjTranspose_mul]
    have h_right : ((V.x.1ᴴ *ᵥ t) i).1 w = (s i : ℤ) * (V.vecAtPoint a i).1 w := by
      trans ((V.x.1ᴴ *ᵥ V.J.map toAdele *ᵥ toAdele ∘ a) i).1 w
      · simp [mulVec, hc, dotProduct, fst_sum]
      · simp [map_J, ← mul_assoc, ← conjTranspose_mul, ← (diagonal _).mulVec_mulVec, vecAtPoint,
          stdForm, mulVec_diagonal]
    rw [h_left, div_eq_iff (by simp [hd])] at h_right
    simp [h_right, abs_unit_intCast, mul_comm]
  have h_norm : ‖x‖ = ‖V.archCoords (d.val • a)‖ := by
    simp [PiLp.norm_eq_of_L2, archCoords, h_abs, -algebraMap_smul]
  rw [h_norm]
  refine V.firstMinimum_le (fun i ↦ ?_) fun h0 ↦ hx_ne (by simpa [h0] using h_norm)
  -- It remains to see that `d • a` is in the lattice, which holds as ξᴴJa has integral trace for
  -- ξ in the lattice.
  refine V.smul_mem_baseLattice_of_trace_int h_diff (fun ξ hξ ↦ ?_) i
  obtain ⟨k, hk⟩ := h_int ξ hξ
  refine ⟨k, ?_⟩
  calc (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ)
    _ = ∑ w : InfinitePlace E, 2 * (Φ w (star ξ ⬝ᵥ V.J *ᵥ a)).re := trace_eq_sum_Φ _
    _ = ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ := by simp [h_pair, hc, dotProduct, fst_sum]
    _ = k := hk

/-- The predicate tested on a rational lattice vector at the archimedean places. -/
def IsArchApproximation (d : 𝓞 E) (u : EuclideanSpace ℂ (InfinitePlace E × n))
    (a : n → E) : Prop :=
  a ∈ V.baseLattice ∧ ‖u - V.archCoords ((2 / d.val) • a)‖ ≤
    (2 * (Core.numInfPlaces E * Fintype.card n)) ^ 2 / V.firstMinimum

/-- Approximation by lattice vectors. Let `d` be a nonzero element of the different of `E`. Every
point `u` of the archimedean coordinate space lies within `(2 f n)² / λ` of the archimedean
coordinates of `(2 / d) a` for some `a` in the lattice `V.baseLattice`. Here `n` in the bound means
`Fintype.card n`, and `f` is the number of infinite places. `λ` is the first minimum
`V.firstMinimum` of `V`, cut off at `1`. -/
lemma exists_archApproximation {d : 𝓞 E} (hd : d ≠ 0) (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    (u : EuclideanSpace ℂ (InfinitePlace E × n)) :
    ∃ a, V.IsArchApproximation d u a := by
  -- Transference for `2 d⁻¹ L` in the coordinate space, of real dimension `2 f n`; a nonzero
  -- vector of its dual has length at least `V.firstMinimum`.
  let Λ : Submodule ℤ (EuclideanSpace ℂ (InfinitePlace E × n)) :=
    (V.baseLattice.map
      (.mk' (fun ξ : n → E ↦ V.archCoords ((2 / d.val) • ξ)) (by simp))).toIntSubmodule
  have h_dual (x : EuclideanSpace ℂ (InfinitePlace E × n))
      (hx : x ∈ LinearMap.BilinForm.dualSubmodule (innerₗ _) Λ) (hx_ne : x ≠ 0) :
      V.firstMinimum ≤ ‖x‖ :=
    V.firstMinimum_le_norm_of_inner_int hd h_diff hx_ne fun ξ hξ ↦
      let ⟨k, hk⟩ := hx _ ⟨ξ, hξ, rfl⟩
      ⟨k, by simpa using hk.symm⟩
  simpa [IsArchApproximation, Λ, ← mem_toAddSubgroup, finrank_real_of_complex] using
    weak_transference_covering_radius Λ V.firstMinimum_pos h_dual u

/-- A set `S` of rational vectors spans `E ^ n` over `E` if the archimedean coordinates
`V.archCoords ξ` (the components of `x⁻¹ ξ` at the infinite places, `x` the point of `V`) of its
members span their space over `ℝ`. -/
lemma span_eq_top_of_span_archCoords {S : Set (n → E)}
    (h_span : span ℝ (V.archCoords '' S) = ⊤) : span E S = ⊤ := by
  -- A linear form `φ` on `E ^ n` extends at a place `w` to a real linear map `ψ` on the
  -- coordinate space. If `φ` vanishes on `S`, then `ψ = 0`, so `φ = 0`.
  by_contra h_ne
  obtain ⟨φ, hφ_ne, hφ⟩ := (span E S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h_ne)
  let w : InfinitePlace E := Classical.arbitrary _
  let ψ : EuclideanSpace ℂ (InfinitePlace E × n) →ₗ[ℝ] ℂ :=
    { toFun u := ∑ i : n, (∑ j : n, (V.x.val i j).1 w * u (w, j)) * Φ w (φ (Pi.single i 1))
      map_add' u v := by simp [mul_add, add_mul, sum_add_distrib]
      map_smul' t u := by simp [mul_sum, sum_mul, mul_assoc, mul_left_comm] }
  have h_extend (ξ : n → E) : ψ (V.archCoords ξ) = Φ w (φ ξ) := by
    have h_frame (i : n) : ∑ j : n, (V.x.val i j).1 w * V.archCoords ξ (w, j) = Φ w (ξ i) := by
      simpa [mulVec, dotProduct, fst_sum, archCoords] using congrArg (fun v : n → 𝔸 E ↦ (v i).1 w)
        (show V.x.val *ᵥ V.vecAtPoint ξ = toAdele ∘ ξ by simp [vecAtPoint])
    have h_sum : φ ξ = ∑ i : n, ξ i * φ (Pi.single i 1) := by
      simpa using congrArg φ (pi_eq_sum_univ' ξ)
    simp [ψ, h_frame, h_sum]
  have hψ : ψ = 0 := LinearMap.ext_on h_span <| Set.forall_mem_image.2 fun ξ hξ ↦ by
    simp [h_extend, LinearMap.mem_ker.1 (hφ (subset_span hξ))]
  exact hφ_ne (LinearMap.ext fun ξ ↦ by simpa [hψ] using (h_extend ξ).symm)

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

instance : NeZero (differentIdeal ℤ (𝓞 E)).absNorm :=
  ⟨mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot⟩

variable (E n) in
/-- The constant `6 N (f n)²` in the bound for short bases, where `f` is the number of infinite
places of `E` and `n` is the rank. -/
noncomputable abbrev shortBasisConst (N : ℕ) : ℕ :=
  6 * N * (Core.numInfPlaces E * Fintype.card n) ^ 2

end

/-- Vectors within the short basis bound span the rational space. -/
lemma span_latticeBall_shortBasis (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    span E (V.latticeBall (shortBasisConst E n N / V.firstMinimum)) = ⊤ := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  let r : ℝ := (2 * (Core.numInfPlaces E * card n)) ^ 2 / V.firstMinimum
  have hr : 0 < r := div_pos (by positivity) V.firstMinimum_pos
  have h_scale (a : n → E) :
      V.archCoords ((2 / (N : 𝓞 E).val) • a) = (2 / N : ℝ) • V.archCoords a := by
    simp [div_eq_inv_mul, mul_smul, map_inv_natCast_smul _ E ℝ, two_smul]
  have hN : (0 : ℝ) < N := mod_cast NeZero.pos N
  have h_span : span ℝ {x ∈ (fun a : n → E ↦ (2 / N : ℝ) • V.archCoords a) '' V.baseLattice |
      ‖x‖ ≤ 3 * r} = ⊤ :=
    span_norm_le_eq_top_of_covering hr fun u ↦
      let ⟨a, h_a⟩ := V.exists_archApproximation NeZero.out h_diff u
      ⟨_, ⟨a, h_a.1, (h_scale a).symm⟩, h_a.2⟩
  refine V.span_eq_top_of_span_archCoords (top_unique (h_span.ge.trans (span_le.2 ?_)))
  rintro _ ⟨⟨a, ha, rfl⟩, h_short⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h_short
  refine smul_mem _ _ (subset_span ⟨a, ⟨ha, ?_⟩, rfl⟩)
  calc ‖V.archCoords a‖
    _ ≤ (2 / N : ℝ)⁻¹ * (3 * r) := (le_inv_mul_iff₀ (by positivity)).2 h_short
    _ = shortBasisConst E n N / V.firstMinimum := by
      simp [r, shortBasisConst]
      field

/-- Short bases. `V` is a hermitian space with a point: a matrix `J` over `E` and `x ∈ GL_n(𝔸)` with
`xᴴJx` equal to `diag(s)` at the infinite places and `1` at the finite places. Let `N ≠ 0` be a
natural number in the different of `E`. The lattice `V.baseLattice` contains a basis of `E ^ n`, the
columns of `Y`, whose vectors `y` have length `‖V.archCoords y‖` at most `6 N (f n)² / λ`. Here `n`
in the bound means `Fintype.card n`, `f` is the number of infinite places and `λ` the first minimum
of `V`, cut off at `1`. The constant `shortBasisConst E n N` is `N / 2` times the transference bound
`3 (2 f n)²` in real dimension `2 f n`.
The short vectors span the ambient space by `span_latticeBall_shortBasis`. -/
lemma exists_short_basis (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ V.latticeBall (shortBasisConst E n N / V.firstMinimum) := by
  exact exists_GL_col_mem_of_span _ (V.span_latticeBall_shortBasis h_diff).ge

/-- Short bases in the standard space `UnitaryGroups.stdSpace`, which has all signs `1` and so is definite.
Let `N ≠ 0` be a natural number in the different of `E` and `g` a finite adelic unitary matrix. Some
`Y` in `GL n E` has `g⁻¹ Y` integral (all entries in `Ô E`, `MatrixAlgebra.IsIntMatrix`) and entries of
absolute value at most `6 N (f n)²` at every complex embedding, where `f` is the number of infinite
places. -/
lemma exists_short_basis_stdSpace (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : Gf E n) :
    ∃ Y : GL n E,
      IsIntMatrix (Ô E)
        ((g⁻¹.val.val : Matrix n n (𝔸f E)) * Y.val.map (algebraMap E (𝔸f E))) ∧
      ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N := by
  -- Take a short basis at the point `(1, g)` of the standard space, which is definite.
  let P : Space E n (fun _ : n ↦ 1) := (stdSpace E n).move (1, g)
  obtain ⟨Y, hY⟩ : ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ P.latticeBall (shortBasisConst E n N / P.firstMinimum) :=
    P.exists_short_basis h_diff
  choose h_mem h_norm using hY
  refine ⟨Y, fun i j ↦ ?_, fun φ i j ↦ ?_⟩
  · -- An entry of `g⁻¹ Y` is a finite coordinate of a column of `Y` at the point `(1, g)`.
    have h_entry : (g⁻¹.val.val * Y.val.map (algebraMap E (𝔸f E))) i j =
        (P.vecAtPoint (Y.val.col j) i).2 := by
      simp [P, ↓vecAtPoint_move, Matrix.mul_apply, Matrix.mulVec, dotProduct, vecAtPoint, snd_sum]
    rw [h_entry]
    exact h_mem j i
  -- Here `1 ≤ firstMinimum`, and the norm of a column bounds its coordinate at the place of `φ`.
  have h_min : 1 ≤ P.firstMinimum := one_le_firstMinimum fun _ _ ↦ rfl
  have h_abs : ‖φ (Y i j)‖ = ‖P.archCoords (Y.val.col j) (.mk φ, i)‖ := by
    simp [P, archCoords, ↓vecAtPoint_move, Matrix.mulVec, dotProduct, ← InfinitePlace.apply,
      vecAtPoint, fst_sum, Matrix.one_apply]
  calc ‖φ (Y i j)‖
    _ ≤ ‖P.archCoords (Y.val.col j)‖ := h_abs.trans_le (PiLp.norm_apply_le _ _)
    _ ≤ shortBasisConst E n N / P.firstMinimum := h_norm j
    _ ≤ shortBasisConst E n N := div_le_self (Nat.cast_nonneg _) h_min

end UnitaryGroups.Space

end ShortBasis

end
