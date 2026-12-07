module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-!
# Lattice transference and archimedean height

The weak transference inequality bounds the covering radius. Archimedean coordinates
define the height and first minimum used for the lattices attached to unitary spaces.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

/-!
## Weak transference: Minkowski's bound and the covering radius

Geometry of numbers in a Euclidean space `E` of dimension `m`, for a subgroup `Λ` whose dual has no
nonzero vectors shorter than `ρ > 0`. This hypothesis forces `Λ` to span `E`, but `Λ` need not be
discrete.
-/

section Transference

open Module Submodule MeasureTheory LinearMap.BilinForm Matrix

namespace UnitaryGroups

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski's bound. If the nonzero vectors of the lattice spanned by a basis `b` of a Euclidean
space of dimension `m ≥ 1` have length at least `ρ > 0`, then its covolume `|det b|`, in the
coordinates of an orthonormal basis `o`, is at least `(ρ / √m) ^ m`. -/
lemma minkowski_pow_le_abs_det {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    {o : OrthonormalBasis (Fin m) ℝ E} {b : Basis (Fin m) ℝ E}
    (h_long : ∀ y ∈ span ℤ (Set.range b), y ≠ 0 → ρ ≤ ‖y‖) :
    (ρ / √m) ^ m ≤ |det (of fun i : Fin m ↦ o.repr (b i))| := by
  -- In the coordinates of `o`, the open cube of half-side `ρ / √m` (a ball for the sup norm) has no
  -- nonzero lattice point.
  let c : Basis (Fin m) ℝ (Fin m → ℝ) := b.map o.toBasis.equivFun
  have sup_norm_ge (x : E) (hx : x ∈ span ℤ (Set.range b)) (hx_ne : x ≠ 0) :
      ρ / √m ≤ ‖(o.repr x).ofLp‖ := by
    grw [h_long x hx hx_ne, ← o.repr.norm_map, PiLp.norm_eq_of_L2, norm_le_pi_norm]
    simp [field]
  have no_point : ¬∃ x : (span ℤ (Set.range c)).toAddSubgroup,
      x ≠ 0 ∧ (x : Fin m → ℝ) ∈ Metric.ball 0 (ρ / √m) := by
    simpa [c, ← ZSpan.map] using fun x hx_ne hx ↦ sup_norm_ge x hx hx_ne
  -- So by Minkowski's theorem its volume `(2 * ρ / √m) ^ m` is at most `2 ^ m` times the covolume.
  have : Countable (span ℤ (Set.range c)).toAddSubgroup := countable_of_Lindelof_of_discrete
  have vol_le : volume (Metric.ball (0 : Fin m → ℝ) (ρ / √m)) ≤
      volume (ZSpan.fundamentalDomain c) * 2 ^ finrank ℝ (Fin m → ℝ) :=
    not_lt.1 fun h_lt ↦ no_point <| exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' c volume) (by simp) (convex_ball 0 _) h_lt
  have vol_cube : volume (Metric.ball (0 : Fin m → ℝ) (ρ / √m)) =
      ENNReal.ofReal ((ρ / √m) ^ m) * 2 ^ m := by
    simp [Real.volume_pi_ball, hρ, hm, mul_pow, mul_comm]
  have covolume : volume (ZSpan.fundamentalDomain c) =
      ENNReal.ofReal |det (of fun i : Fin m ↦ o.repr (b i))| :=
    ZSpan.volume_fundamentalDomain c
  simpa [vol_cube, covolume, ENNReal.mul_le_mul_iff_left] using vol_le

/-- A subgroup `Λ` of a Euclidean space spans the space if the nonzero vectors of its dual (the `y`
with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least `ρ > 0`. -/
lemma span_eq_top_of_le_norm_dual (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) :
    span ℝ (Λ : Set E) = ⊤ := by
  -- The orthogonal complement lies in the dual, so it is discrete; being connected, it is zero.
  have h_mem (u : (span ℝ (Λ : Set E))ᗮ) : (u : E) ∈ dualSubmodule (innerₗ E) Λ :=
    fun y hy ↦ by simp [real_inner_comm, u.2 y (subset_span hy)]
  have : DiscreteTopology (span ℝ (Λ : Set E))ᗮ :=
    .of_forall_le_norm hρ fun u hu ↦ h_dual u (h_mem u) (by simpa using hu)
  exact orthogonal_eq_bot_iff.1 (subsingleton_iff_eq_bot.1 PreconnectedSpace.trivial_of_discrete)

/-- Weak transference. Let `Λ` be a subgroup of a Euclidean space of dimension `m ≥ 1`. If the
nonzero vectors of its dual (the `y` with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least
`ρ > 0`, then `Λ` has a nonzero vector of length less than `2 m / ρ`.

A consequence of Minkowski's convex body theorem. -/
lemma weak_transference (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (hm : 0 < finrank ℝ E) :
    ∃ b ∈ Λ, b ≠ 0 ∧ ‖b‖ < 2 * finrank ℝ E / ρ := by
  -- Otherwise `Λ` is a lattice, and Minkowski's bounds for `Λ` and its dual contradict each other.
  by_contra! h_long
  have h_pos : 0 < 2 * finrank ℝ E / ρ := by positivity
  have : DiscreteTopology Λ := .of_forall_le_norm h_pos fun u hu ↦ h_long u u.2 (by simpa using hu)
  have : IsZLattice ℝ Λ := ⟨span_eq_top_of_le_norm_dual Λ hρ h_dual⟩
  obtain ⟨b, rfl⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, span ℤ (Set.range b) = Λ :=
    ⟨_, (finBasisOfFinrankEq ℤ Λ (ZLattice.rank ℝ Λ)).ofZLatticeBasis_span ℝ⟩
  have h_nondeg : LinearMap.BilinForm.Nondegenerate (innerₗ E) := by
    simp +contextual [nondegenerate_iff', isSymm_inner]
  -- The dual basis `b'` spans the dual lattice.
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := dualBasis (innerₗ E) h_nondeg b
  rw [dualSubmodule_span_of_basis _ h_nondeg] at h_dual
  -- The covolumes of the lattice and of its dual have product 1, while the product of the two
  -- lower bounds `minkowski_pow_le_abs_det` is `2 ^ m`, `m` the dimension.
  let o : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let A : Matrix _ _ ℝ := of fun i j ↦ o.repr (b i) j
  let A' : Matrix _ _ ℝ := of fun i j ↦ o.repr (b' i) j
  have h_inverse : A * A'ᵀ = 1 := by
    ext i j
    calc (A * A'ᵀ) i j = innerₗ E (b' j) (b i) := by
          simp [A, A', mul_apply, ← o.repr.inner_map_map (b' j), PiLp.inner_apply,
            -LinearIsometryEquiv.inner_map_map]
      _ = (1 : Matrix _ _ ℝ) i j := by rw [apply_dualBasis_left h_nondeg b j i, one_apply]
  have det_mul_det : |det A'| * |det A| = 1 := by
    rw [← det_transpose, ← abs_mul, mul_comm, ← det_mul, h_inverse, det_one, abs_one]
  have two_pow_le : (ρ / √(finrank ℝ E) * (2 * finrank ℝ E / ρ / √(finrank ℝ E))) ^ finrank ℝ E
      ≤ 1 := by
    grw [mul_pow, minkowski_pow_le_abs_det hρ hm (o := o) (b := b') h_dual,
      minkowski_pow_le_abs_det h_pos hm (o := o) h_long, det_mul_det]
  have h_two : ρ / √(finrank ℝ E) * (2 * finrank ℝ E / ρ / √(finrank ℝ E)) = 2 := by simp [field]
  rw [h_two] at two_pow_le
  exact two_pow_le.not_gt (one_lt_pow₀ one_lt_two hm.ne')

/-- Round the remaining displacement along a supplied lattice vector after approximation in
its orthogonal complement. -/
noncomputable def coveringRadiusStep (u x b : E) : E :=
  x + round (inner ℝ b u / ‖b‖ ^ 2 - inner ℝ b x / ‖b‖ ^ 2) • b

/-- Rounding costs at most half the length of the supplied lattice vector. -/
lemma coveringRadiusStep_dist_le (u x b : E) :
    let t := inner ℝ b u / ‖b‖ ^ 2 - inner ℝ b x / ‖b‖ ^ 2
    ‖u - coveringRadiusStep u x b‖ ≤ ‖u - x - t • b‖ + 1 / 2 * ‖b‖ := by
  let t := inner ℝ b u / ‖b‖ ^ 2 - inner ℝ b x / ‖b‖ ^ 2
  change ‖u - (x + round t • b)‖ ≤ _
  calc ‖u - (x + round t • b)‖
    _ ≤ ‖u - x - t • b‖ + |t - round t| * ‖b‖ := by
      grw [← sub_sub, norm_sub_le_norm_sub_add_norm_sub _ (t • b), ← Int.cast_smul_eq_zsmul ℝ,
        ← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by grw [abs_sub_round]

/-- Covering radius. Let `Λ` be a subgroup of a Euclidean space of dimension `m`. If the nonzero
vectors of its dual (the `y` with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least `ρ > 0`, then
every vector `u` lies within distance `m ^ 2 / ρ` of some vector of `Λ`.

Known result: the Lagarias–Lenstra–Schnorr transference theorem for the covering radius of a
lattice against its dual's first minimum, here with a weaker constant. -/
lemma weak_transference_covering_radius (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ}
    (hρ : 0 < ρ) (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (u : E) :
    ∃ x ∈ Λ, ‖u - x‖ ≤ finrank ℝ E ^ 2 / ρ := by
  -- Induction on the dimension: each step along a short vector `b ∈ Λ` costs at most `‖b‖ / 2`.
  induction hn : finrank ℝ E generalizing E with
  | zero => exact ⟨0, zero_mem Λ, by simp [finrank_zero_iff_forall_zero.1 hn u]⟩
  | succ n ih =>
    obtain ⟨b, hb, hb_ne, norm_b⟩ := weak_transference Λ hρ h_dual (by lia)
    -- Project `Λ` and `u` to the hyperplane orthogonal to `b`. The dual of the image `Λ'` lies in
    -- the dual of `Λ`, so the induction hypothesis applies to it.
    let Λ' : Submodule ℤ (ℝ ∙ b)ᗮ :=
      Λ.map ((ℝ ∙ b)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
    have h_dual' (y : (ℝ ∙ b)ᗮ) (hy : y ∈ dualSubmodule (innerₗ _) Λ') (hy_ne : y ≠ 0) : ρ ≤ ‖y‖ :=
      h_dual y (fun z hz ↦ by simpa using hy _ ⟨z, hz, rfl⟩) (by simpa using hy_ne)
    have : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, norm_x⟩ :=
      ih Λ' h_dual' ((ℝ ∙ b)ᗮ.orthogonalProjectionOnto u) (finrank_orthogonal_span_singleton hb_ne)
    -- The projection of `u - x` is `u - x - t • b` for a real `t`; round `t` to an integer.
    let t : ℝ := inner ℝ b u / ‖b‖ ^ 2 - inner ℝ b x / ‖b‖ ^ 2
    have ht : ‖u - x - t • b‖ ≤ n ^ 2 / ρ := by
      simpa [t, starProjection_singleton, sub_sub_sub_comm u, ← sub_smul] using norm_x
    refine ⟨coveringRadiusStep u x b, add_mem hx (smul_mem _ _ hb), ?_⟩
    calc ‖u - coveringRadiusStep u x b‖
      _ ≤ ‖u - x - t • b‖ + 1 / 2 * ‖b‖ := coveringRadiusStep_dist_le u x b
      _ ≤ n ^ 2 / ρ + 1 / 2 * (2 * (n + 1 : ℕ) / ρ) := by grw [ht, norm_b, hn]
      _ ≤ (n + 1 : ℕ) ^ 2 / ρ := by
        field_simp
        push_cast
        linarith [n.cast_nonneg (α := ℝ)]

/-- Short vectors span. If every vector of a finite-dimensional Euclidean space lies within distance
`r > 0` of a set `S`, then the vectors of `S` of length at most `3 r` span the space. -/
lemma span_norm_le_eq_top_of_covering [Module.Finite ℝ E] {S : Set E} {r : ℝ} (hr : 0 < r)
    (h_cover : ∀ u : E, ∃ x ∈ S, ‖u - x‖ ≤ r) :
    span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} = ⊤ := by
  -- A vector `x` of `S` within `r` of a vector `u` of length `2 r` has length at most `3 r` and is
  -- not orthogonal to `u`. So no nonzero vector is orthogonal to all short vectors.
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  by_contra hy_ne
  let u : E := (2 * r / ‖y‖) • y
  have hu_norm : ‖u‖ = 2 * r := by simp [u, norm_smul, abs_of_pos hr, hy_ne]
  obtain ⟨x, hx_mem, hx_near⟩ := h_cover u
  have hx_norm : ‖x‖ ≤ 3 * r := by linarith [norm_sub_norm_le x u, norm_sub_rev x u]
  have hx_span : x ∈ span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} := subset_span ⟨hx_mem, hx_norm⟩
  have h_orth : inner ℝ u x = 0 := inner_left_of_mem_orthogonal hx_span (smul_mem _ _ hy)
  have h_sq : ‖u - x‖ ^ 2 ≤ r ^ 2 := by gcongr
  rw [norm_sub_sq_real, h_orth, hu_norm] at h_sq
  nlinarith [sq_nonneg ‖x‖]

end UnitaryGroups

end Transference

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `UnitaryGroups.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

section Height

open NumberField Matrix

namespace UnitaryGroups

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

/-- The dilations along the columns of `A` for the form `J` (implicit, read from the type of the
unitary group `U J`): the pairs `(g, c)` in `U J × Rˣ` such that `g` is the scalar `c` on the
columns of `A` and `wᴴ J g v = wᴴ J v` whenever `Aᴴ J v = 0` and `Aᴴ J w = 0`. The test objects `v`,
`w` are square matrices, standing for families of vectors orthogonal to the columns of `A`. -/
def dilationGroup {J : Matrix n n R} : Subgroup (U J × Rˣ) :=
  Subgroup.ofDiv
    {g : U J × Rˣ |
      ((g.1 : GL n R) : Matrix n n R) * A = g.2 • A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (((g.1 : GL n R) : Matrix n n R) * v)) = wᴴ * (J * v)}
    ⟨1, by simp⟩ <| by
      rintro ⟨g, c⟩ ⟨hg_scale, hg_form⟩ ⟨k, d⟩ ⟨hk_scale, hk_form⟩
      let M (u : U J) : Matrix n n R := (u : GL n R)
      have M_mul (u u' : U J) : M (u * u') = M u * M u' := rfl
      change M g * A = c • A at hg_scale
      change M k * A = d • A at hk_scale
      refine ⟨?_, fun v w hv hw ↦ ?_⟩
      · -- Multiply by the scalar `d` and use `k * A = d • A`.
        change M (g * k⁻¹) * A = (c * d⁻¹) • A
        rw [← smul_left_cancel_iff d, ← Matrix.mul_smul, ← hk_scale, ← Matrix.mul_assoc, ← M_mul,
          inv_mul_cancel_right, hg_scale, smul_smul, mul_comm c, mul_inv_cancel_left]
      · -- `k⁻¹ * v` is again orthogonal to `A`, because `k` preserves `J` and scales `A`.
        have h_cancel : M k * (M k⁻¹ * v) = v := by simp [M, ← mul_assoc]
        have h_orth : Aᴴ * (J * (M k⁻¹ * v)) = 0 := by
          -- Replace `Aᴴ * J` by `(k * A)ᴴ * J * k` and cancel.
          rw [← Matrix.mul_assoc, ← U.gram_invariant k A]
          simp [M, hk_scale, Matrix.mul_assoc, Units.smul_def, hv]
        -- So neither `k⁻¹` nor `g` changes the pairing with `w`.
        change wᴴ * (J * (M (g * k⁻¹) * v)) = wᴴ * (J * v)
        rw [M_mul, mul_assoc, hg_form _ w h_orth hw, ← hk_form _ w h_orth hw, h_cancel]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s)

/-- The additive map sending y ∈ E^n to the archimedean components of x⁻¹y (`V.vecAtPoint y`), with
x the point of V, as a vector in a Euclidean space indexed by the infinite places and `n`. Its norm
is the length of y. -/
def archCoords : (n → E) →+ EuclideanSpace ℂ (InfinitePlace E × n) :=
  AddMonoidHom.mk'
    (fun y : n → E ↦ WithLp.toLp 2 fun p : InfinitePlace E × n ↦ (V.vecAtPoint y p.2).1 p.1)
    (by aesop)

/-- The set of vectors `y` of the lattice `V.baseLattice` whose length `‖V.archCoords y‖` is at most
`r`. -/
abbrev latticeBall (r : ℝ) : Set (n → E) := {y ∈ V.baseLattice | ‖V.archCoords y‖ ≤ r}

/-- The first minimum cut off at 1: `λ = min(1, inf ‖y‖)`, where `y` runs over the nonzero vectors
of the lattice `V.baseLattice` and `‖y‖` is the norm of `V.archCoords y`. -/
def firstMinimum : ℝ :=
  sInf (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.baseLattice | y ≠ 0}))

/-- The height `ht(g) = 1 / λ`, with `λ` the first minimum cut off at 1 (`UnitaryGroups.Space.firstMinimum`)
of the moved space `V.move g`. -/
def height (g : G E s) : ℝ := (V.move g).firstMinimum⁻¹

/-- A function `F` on the adelic unitary group has moderate growth: `|F g| ≤ C * ht(g) ^ B` for all
`g`, for some real `C` and natural number `B`, where `ht` is the height `V.height`. -/
def IsModerate (F : G E s → ℂ) : Prop :=
  ∃ (C : ℝ) (B : ℕ), ∀ g : G E s, ‖F g‖ ≤ C * V.height g ^ B

/-- A function `F` on the adelic unitary group has rapid decay: `|F g| * ht(g) ^ B` is bounded for
every natural number `B`, where `ht` is the height `V.height`. -/
def IsRapid (F : G E s → ℂ) : Prop := ∀ B : ℕ, ∃ C : ℝ, ∀ g : G E s, ‖F g‖ * V.height g ^ B ≤ C

end Space

end UnitaryGroups

end Height

end
