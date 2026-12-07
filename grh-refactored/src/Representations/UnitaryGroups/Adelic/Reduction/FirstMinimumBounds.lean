module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums
public import NumberTheory.NumberFields.ClassField.Places.SUnitsAndClassNumber
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Bounds for the first minimum of adelic lattices

The adelic height and length comparisons give lower bounds for the first minimum.
For an orthogonal sum it is bounded below by the minimum of the two constituent bounds.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

namespace UnitaryGroups.Rows
end UnitaryGroups.Rows

@[expose] public section

noncomputable section

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`UnitaryGroups.Space`) with point `x` gives a lattice `UnitaryGroups.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`UnitaryGroups.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`UnitaryGroups.Space.vecAtPoint`) respectively.

* `UnitaryGroups.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`UnitaryGroups.Space.isIntegral_form`) that
  is small at every infinite place (`UnitaryGroups.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open EuclideanSpace Matrix Finset ComplexOrder Norms.L2Operator Prod

namespace UnitaryGroups.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-- At an infinite place `w`, the standard adelic form `stdForm E s` is the complex hermitian form
with the diagonal matrix `signMatrix s` of the signs `s`. Here `z.1 w` is the complex component at
`w` of an adele `z : 𝔸 E`. -/
lemma stdForm_dotProduct_fst (a b : n → 𝔸 E) (w : NumberField.InfinitePlace E) :
    (star a ⬝ᵥ stdForm E s *ᵥ b).1 w =
      star (fun i : n ↦ (a i).1 w) ⬝ᵥ signMatrix s *ᵥ fun i : n ↦ (b i).1 w := by
  simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, signMatrix]

/-- A rational vector `a` is zero if its adelic coordinates `V.vecAtPoint a = x⁻¹ a` (`x` the point
of `V`) vanish at one infinite place `w`; `z.1 w` is the component at `w` of an adele `z`. -/
lemma eq_zero_of_vecAtPoint_fst_eq_zero {a : n → E} {w : NumberField.InfinitePlace E}
    (h : (fun i : n ↦ (V.vecAtPoint a i).1 w) = 0) :
    a = 0 := by
  -- Multiply by the point `V.x`, which takes `V.vecAtPoint a` back to the rational vector `a`.
  have h_vec : V.x.val *ᵥ V.vecAtPoint a = toAdele ∘ a := by simp [vecAtPoint]
  ext i
  have h_place := congrArg (fun v : n → 𝔸 E ↦ (v i).1 w) h_vec
  simpa [mulVec, dotProduct, fst_sum, fun j ↦ congrFun h j] using h_place.symm

/-- Moving the point `x` of `V` to `x g`, for `g` in the adelic unitary group, multiplies the adelic
coordinates `x⁻¹ ξ` of a rational vector `ξ` by the matrix of `g⁻¹`. -/
lemma vecAtPoint_move (g : G E s) (ξ : n → E) :
    (V.move g).vecAtPoint ξ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint ξ := by
  change (g⁻¹.adeleMatrix * V.x⁻¹.val) *ᵥ (toAdele ∘ ξ) = g⁻¹.adeleMatrix *ᵥ V.x⁻¹.val *ᵥ
    (toAdele ∘ ξ)
  rw [mulVec_mulVec]

/-- For a rational isometry `γ` of `V` and `g` in `G`, the coordinates of `γ y` at `γ g` are the
coordinates of `y` at `g`. Here `γ` enters `G` as x⁻¹γx, with x the point of `V`
(`UnitaryGroups.Space.ratEmbed`), and the coordinates at `g` are those in the moved space `V.move g`. -/
lemma move_ratEmbed_mul_vecAtPoint_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y) =
      (V.move g).vecAtPoint y :=
  calc (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y)
    _ = (V.ratEmbed γ * g)⁻¹.adeleMatrix *ᵥ (V.ratEmbed γ).adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [vecAtPoint_move, ratEmbed_mulVec_vecAtPoint]
    _ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [mulVec_mulVec, ← G.adeleMatrix_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    _ = (V.move g).vecAtPoint y := (vecAtPoint_move g y).symm

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), and `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), we have L_{γg} = γ L_g. Here L_g = E^n ∩ x_f g_f Ô^n is the base lattice of the moved space
`V.move g`, and `γ` enters `G E s` as x⁻¹γx (`UnitaryGroups.Space.ratEmbed`). -/
lemma baseLattice_move_ratEmbed_mul (γ : U V.J) (g : G E s) :
    ((V.move (V.ratEmbed γ * g)).baseLattice : Set (n → E)) =
      (fun y : n → E ↦ (γ : Matrix n n E) *ᵥ y) '' (V.move g).baseLattice := by
  -- Membership of `γ y` on the left and of `y` on the right read the same coordinates.
  have h_mem_iff (y : n → E) :
      (γ : Matrix n n E) *ᵥ y ∈ (V.move (V.ratEmbed γ * g)).baseLattice ↔
        y ∈ (V.move g).baseLattice := by
    simp [baseLattice, move_ratEmbed_mul_vecAtPoint_mulVec]
  ext z
  refine ⟨fun hz ↦ ⟨((γ⁻¹ : U V.J) : Matrix n n E) *ᵥ z, ?_, by simp [mulVec_mulVec]⟩, ?_⟩
  · exact (h_mem_iff _).1 (by simpa [mulVec_mulVec] using hz)
  · rintro ⟨y, hy, rfl⟩
    exact (h_mem_iff y).2 hy

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), and `y` in E^n, we have ‖γy‖_{γg} = ‖y‖_g. Here ‖y‖_g is the norm of the archimedean
coordinates of `y` in the moved space `V.move g`, and `γ` enters `G E s` as x⁻¹γx
(`UnitaryGroups.Space.ratEmbed`), since x carries the form J to the standard one. -/
lemma norm_archCoords_move_ratEmbed_mul_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    ‖(V.move (V.ratEmbed γ * g)).archCoords ((γ : Matrix n n E) *ᵥ y)‖ =
      ‖(V.move g).archCoords y‖ := by
  simp [archCoords, move_ratEmbed_mul_vecAtPoint_mulVec]

/-- Every rational vector has a nonzero integer multiple in the lattice `V.baseLattice` of the
vectors whose adelic coordinates are integral at the finite places. -/
lemma exists_smul_mem_baseLattice (ξ : n → E) : ∃ N : ℕ, N ≠ 0 ∧ N • ξ ∈ V.baseLattice := by
  let x (i : n) := (V.vecAtPoint ξ i).2
  refine ⟨minimumCommonDenominator x, ?_⟩
  simpa [← nsmul_eq_mul, baseLattice, x] using minimumCommonDenominator_spec x

/-! ### The first minimum and comparison of lengths -/

/-- A number `l` is at most the first minimum of `V`, cut off at `1`, iff it is at most `1` and at
most the length `‖V.archCoords y‖` of every nonzero vector `y` of the lattice `V.baseLattice`. -/
lemma le_firstMinimum_iff {l : ℝ} :
    l ≤ V.firstMinimum ↔
      l ≤ 1 ∧ ∀ y : n → E, y ∈ V.baseLattice → y ≠ 0 → l ≤ ‖V.archCoords y‖ := by
  have h_bdd : BddBelow
      (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y | y ∈ V.baseLattice ∧ y ≠ 0})) :=
    BddBelow.insert 1 ⟨0, Set.forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩
  rw [firstMinimum, le_csInf_iff h_bdd (Set.insert_nonempty _ _)]
  simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_ofPred_eq, and_imp]

lemma firstMinimum_le {y : n → E} (hy : y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    V.firstMinimum ≤ ‖V.archCoords y‖ :=
  (le_firstMinimum_iff.mp le_rfl).2 y hy hy_ne

@[simp]
lemma firstMinimum_le_one : V.firstMinimum ≤ 1 := (le_firstMinimum_iff.mp le_rfl).1

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`. If `N * k` is integral at the finite places (`z.2` is the finite part of an adele `z`,
`Ô E` the ring of integral finite adeles) and `η` lies in the lattice of `W`, then `ξ` lies in the
lattice of `V`. -/
lemma mem_baseLattice_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ}
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η)
    (hk_int : ∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) (hη : η ∈ W.baseLattice) :
    ξ ∈ V.baseLattice := by
  -- A finite coordinate of `ξ` is a sum of products `(N * k i j) * (coordinate of η)` in `Ô E`.
  intro i
  have h_coord : (V.vecAtPoint ξ i).2 = ∑ j : m, N * (k i j).2 * (W.vecAtPoint η j).2 := by
    simp [h_crd, mulVec, dotProduct, mul_sum, mul_assoc, snd_sum]
  rw [h_coord]
  exact sum_mem fun j _ ↦ mul_mem (hk_int i j) (hη j)

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`, with `k` of operator norm at most `c` at each infinite place `w` (`z.1 w` is the
component at `w` of an adele `z`). Then the length `‖V.archCoords ξ‖` is at most `N * c` times the
length of `η` in `W`. -/
lemma norm_archCoords_le_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ} {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hk_norm Classical.ofNonempty)
  -- At each infinite place, `‖k v‖ ≤ ‖k‖ * ‖v‖` for the operator norm.
  have h_place (w : NumberField.InfinitePlace E) :
      ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2 ≤ N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
    let A : Matrix n m ℂ := k.map fun a : 𝔸 E ↦ a.1 w
    let v : EuclideanSpace ℂ m := .toLp 2 fun j ↦ (W.vecAtPoint η j).1 w
    calc ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2
      _ = N ^ 2 * ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 := by
        simp [A, v, h_crd, mulVec, norm_sq_eq, ← mul_sum, mul_pow, dotProduct, fst_sum]
      _ ≤ N ^ 2 * (c * ‖v‖) ^ 2 := by
        grw [← hk_norm w]
        gcongr
        exact l2_opNorm_mulVec A v
      _ = N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
        rw [mul_pow, norm_sq_eq, mul_assoc]
  -- Square both sides and sum over the places.
  refine le_of_sq_le_sq ?_ (by positivity)
  simpa [mul_pow, norm_sq_eq, Fintype.sum_prod_type, ← mul_sum, archCoords] using
    sum_le_sum fun w (_ : w ∈ univ) ↦ h_place w

/-- If the coordinates of `ξ` in `V` are `N • k` times those of `η` in `W`, with `k` of operator
norm at most `c` at each infinite place, then `ξ` is a lattice vector if `η` is one and `N * k` is
integral at the finite places, and the length of `ξ` is at most `N * c` times that of `η`. -/
lemma mem_and_norm_le_of_vecAtPoint [DecidableEq m] (ξ : n → E)
    {t : m → ℤˣ} (W : Space E m t) (η : m → E) (k : Matrix n m (𝔸 E)) (N : ℕ) {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ((∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) → η ∈ W.baseLattice → ξ ∈ V.baseLattice) ∧
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ :=
  ⟨mem_baseLattice_of_vecAtPoint_eq h_crd, norm_archCoords_le_of_vecAtPoint_eq hk_norm h_crd⟩

/-- Let Ω be a compact subset of G_f, the finite part of the adelic unitary group. There is a
natural number c ≠ 0 with the following property. For γ in the rational unitary group, g and g' in G
and a real R, suppose that g⁻¹γg' (γ embedded by `V.ratEmbed`) has finite part in Ω and operator
norm at most R at every infinite place. If y lies in the lattice of `V.move g'`, then cγy lies in
the lattice of `V.move g` and its length there is at most cR times the length of y in
`V.move g'`. -/
lemma exists_smul_mulVec_mem_latticeBall {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≠ (0 : ℕ), ∀ {γ : U V.J} {g g' : G E s} {R : ℝ},
      (g⁻¹ * V.ratEmbed γ * g').2 ∈ Ω →
      (∀ w : NumberField.InfinitePlace E,
        ‖(((g⁻¹ * V.ratEmbed γ * g').1 w).val.val : Matrix n n ℂ)‖ ≤ R) →
      ∀ y : n → E, y ∈ (V.move g').baseLattice →
        (c : E) • γ *ᵥ y ∈ (V.move g).latticeBall (c * R * ‖(V.move g').archCoords y‖) := by
  -- One integer `c` clears the denominators of all matrices in `Ω`.
  have h_compact := hΩ.image_of_continuous fun k : Gf E n ↦ (k.val.val : Matrix n n (𝔸f E))
  have h_nhds : (Ô E : Set (𝔸f E)).matrix ∈ nhds (0 : Matrix n n (𝔸f E)) :=
    isOpen_Ô.matrix.mem_nhds (Ô E).matrix.zero_mem
  let c := minimumCompactMultiplier E h_compact h_nhds
  obtain ⟨hc, h_integral⟩ := minimumCompactMultiplier_spec E h_compact h_nhds
  refine ⟨c, hc, fun {γ g g' R} h_mem h_norm y hy ↦ ?_⟩
  -- The matrix of `g⁻¹ γ g'` takes the coordinates of `y` at `g'` to those of `γ y` at `g`.
  have h_crd : (V.move g).vecAtPoint ((c : E) • γ *ᵥ y) =
      c • (g⁻¹ * V.ratEmbed γ * g').adeleMatrix *ᵥ (V.move g').vecAtPoint y := by
    simp [vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, ← G.adeleMatrix_mul, funext_iff]
  have h_entries : ∀ i j : n, (c : 𝔸f E) * ((g⁻¹ * V.ratEmbed γ * g').adeleMatrix i j).2 ∈ Ô E :=
    h_integral _ ⟨_, h_mem, rfl⟩
  exact ⟨mem_baseLattice_of_vecAtPoint_eq h_crd h_entries hy,
    norm_archCoords_le_of_vecAtPoint_eq (k := (g⁻¹ * V.ratEmbed γ * g').adeleMatrix) h_norm h_crd⟩

variable (V) in
/-- The hermitian form `V.J` takes algebraic integer values on pairs of vectors of the lattice
`V.baseLattice`. -/
lemma isIntegral_form {a b : n → E} (ha : a ∈ V.baseLattice) (hb : b ∈ V.baseLattice) :
    IsIntegral ℤ (star a ⬝ᵥ V.J *ᵥ b) := by
  -- The finite adelic image of the value is a sum of products of integral coordinates.
  have h_fin : (toAdele (star a ⬝ᵥ V.J *ᵥ b)).2 =
      ∑ i : n, star (V.vecAtPoint a i).2 * (V.vecAtPoint b i).2 := by
    rw [← stdForm_vecAtPoint]
    simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]
  rw [← algebraMap_mem_Ô, ← toAdele_apply_snd, h_fin]
  exact sum_mem fun i _ ↦ mul_mem (star_mem_Ô (ha i)) (hb i)

variable (V) in
/-- The coordinates of the rational vector `a` in the basis `V.x` at the infinite place `w`, as a
vector in the Euclidean space `ℂ^n`. -/
def coordsAt (w : NumberField.InfinitePlace E) (a : n → E) : EuclideanSpace ℂ n :=
  .toLp 2 fun i : n ↦ (V.vecAtPoint a i).1 w

variable (V) in
/-- The length of `a` at one infinite place, in the coordinates of `V`, is at most its length
`‖V.archCoords a‖` over all infinite places. -/
lemma norm_coordsAt_le (w : NumberField.InfinitePlace E) (a : n → E) :
    ‖V.coordsAt w a‖ ≤ ‖V.archCoords a‖ := by
  rw [norm_eq, norm_eq, Fintype.sum_prod_type]
  -- The summand at `w` is at most the sum over all infinite places.
  exact Real.sqrt_le_sqrt <| single_le_sum (f := fun v ↦ ∑ i : n, ‖V.archCoords a (v, i)‖ ^ 2)
    (fun v _ ↦ by positivity) (mem_univ w)

variable (V) in
/-- The Cauchy–Schwarz inequality for the form at one infinite place `w`: in the embedding `Φ w`,
the value of the hermitian form `V.J` on `a` and `b` has absolute value at most the product of the
lengths of `a` and `b` at `w`. -/
lemma norm_form_le (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
  -- At `w` the value is `∑ ± star (a i) * b i` in coordinates.
  have h_place : Φ w (star a ⬝ᵥ V.J *ᵥ b) =
      ∑ i : n, star (V.coordsAt w a i) * (((s i : ℤ) : ℂ) * V.coordsAt w b i) := by
    rw [← toAdele_apply_fst, ← stdForm_vecAtPoint]
    simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, coordsAt]
  calc ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖
    _ ≤ ∑ i : n, ‖V.coordsAt w a i‖ * ‖V.coordsAt w b i‖ := by
      rw [h_place]
      exact norm_sum_le_of_le _ fun i _ ↦ by simp [abs_unit_intCast]
    _ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
      rw [norm_eq, norm_eq]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable (V) in
/-- At each infinite place `w`, the value of the hermitian form `V.J` on `a` and `b`, embedded by
`Φ w`, has absolute value at most the product of the lengths of `a` and `b` over all infinite
places. -/
lemma norm_form_le_norm_archCoords_mul (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.archCoords a‖ * ‖V.archCoords b‖ := by
  grw [V.norm_form_le w a b, V.norm_coordsAt_le w a, V.norm_coordsAt_le w b]

/-- Two vectors of the lattice of `V` whose lengths have product less than `1` are orthogonal for
the hermitian form `V.J`. -/
lemma form_eq_zero_of_norm_mul_lt_one {a b : n → E} (ha : a ∈ V.baseLattice)
    (hb : b ∈ V.baseLattice) (h_short : ‖V.archCoords a‖ * ‖V.archCoords b‖ < 1) :
    star a ⬝ᵥ V.J *ᵥ b = 0 := by
  -- The value of the form is an algebraic integer whose conjugates have norm less than `1`.
  exact eq_zero_of_forall_norm_lt_one (V.isIntegral_form ha hb) fun w ↦
    (V.norm_form_le_norm_archCoords_mul w a b).trans_lt h_short

/-- A definite space has no nonzero isotropic vector. Let `V` be a hermitian space with a point over
the CM field `E`: a matrix `J = V.J` over `E` and an invertible adelic matrix `x` with `xᴴJx` equal
to `diag(s)` at the infinite places and `1` at the finite places, for signs `s i = ±1` indexed by
the finite type `n`. If all signs are equal and `ξ ∈ E^n` has `ξᴴJξ = 0`, then `ξ = 0`. -/
lemma eq_zero_of_isotropic_of_definite {s : n → ℤˣ} {V : Space E n s}
    (h_definite : ∀ i j : n, s i = s j) (ξ : n → E) (h_iso : star ξ ⬝ᵥ V.J *ᵥ ξ = 0) :
    ξ = 0 := by
  -- Let `v` be the coordinates `x⁻¹ξ` at an infinite place `w`. There the value of the form is
  -- `vᴴ diag(s) v`, which is `± vᴴ v` as all signs are equal.
  ext i
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  let v : n → ℂ := fun j : n ↦ (V.vecAtPoint ξ j).1 w
  have h_form : star v ⬝ᵥ signMatrix s *ᵥ v = 0 := by
    rw [← stdForm_dotProduct_fst, V.stdForm_vecAtPoint, h_iso]
    simp
  have h_sign : signMatrix s *ᵥ v = ((s i : ℤ) : ℂ) • v := by
    ext j
    simp [signMatrix, mulVec_diagonal, h_definite j i]
  have h_norm : star v ⬝ᵥ v = 0 := by
    rw [h_sign, dotProduct_smul] at h_form
    simpa using h_form
  have h_vec : v = 0 := dotProduct_star_self_eq_zero.1 h_norm
  exact congrFun (eq_zero_of_vecAtPoint_fst_eq_zero h_vec) i

/-! ### Lower bounds for the first minimum -/

/-- If all signs are equal, so that `V` is definite, then its first minimum is at least `1`: every
nonzero lattice vector has length at least `1`. -/
lemma one_le_firstMinimum (h_definite : ∀ i j : n, s i = s j) : 1 ≤ V.firstMinimum := by
  -- A lattice vector of length less than `1` is isotropic, hence zero.
  refine le_firstMinimum_iff.2 ⟨le_rfl, fun y hy hy_ne ↦ le_of_not_gt fun h_short ↦ ?_⟩
  have h_iso : star y ⬝ᵥ V.J *ᵥ y = 0 := form_eq_zero_of_norm_mul_lt_one hy hy
    ((mul_le_of_le_one_right (norm_nonneg _) h_short.le).trans_lt h_short)
  exact hy_ne (eq_zero_of_isotropic_of_definite h_definite y h_iso)

/-- Let `V` be a hermitian space with a point over the CM field `E`: a matrix `J` and an adelic `x`
with `xᴴJx = diag(s)` at the infinite places and `1` at the finite places. If all signs `s i` are
equal, so that `V` is definite, then for every `g` in the adelic unitary group `G E s` the moved
space `V.move g`, with point `xg`, has `firstMinimum` equal to `1`. Here `firstMinimum` is
`min(1, inf ‖y‖)`, with `y` running over the nonzero vectors of `baseLattice` and `‖y‖` the norm of
`archCoords y`. -/
lemma firstMinimum_move_eq_one (h_definite : ∀ i j : n, s i = s j) (g : G E s) :
    (V.move g).firstMinimum = 1 :=
  le_antisymm firstMinimum_le_one (one_le_firstMinimum h_definite)

variable (V) in
/-- The lattice of `V` is discrete: only finitely many of its vectors have length at most `r`. -/
lemma finite_latticeBall (r : ℝ) : (V.latticeBall r).Finite := by
  -- The coordinates of these vectors lie in a compact box, and `E ^ n` is discrete in `𝔸 ^ n`.
  let box : Set (n → 𝔸 E) := Set.univ.pi fun _ ↦ Metric.closedBall 0 r ×ˢ Ô E
  have h_box : IsCompact box :=
    isCompact_univ_pi fun _ ↦ (isCompact_closedBall 0 r).prod isCompact_Ô
  have h_finite : (V.vecAtPoint ⁻¹' box).Finite :=
    isCovolOneLattice_ratVectors.finite_preimage (h_box.preimage_smul V.x⁻¹)
  refine h_finite.subset fun y ⟨h_mem, h_le⟩ i _ ↦ ⟨?_, h_mem i⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonempty]
  exact fun w ↦ (PiLp.norm_apply_le (V.archCoords y) (w, i)).trans h_le

/-- A nonzero rational vector has positive length. -/
lemma norm_archCoords_pos {y : n → E} (hy_ne : y ≠ 0) : 0 < ‖V.archCoords y‖ := by
  refine norm_pos_iff.2 fun h_zero ↦ hy_ne ?_
  exact eq_zero_of_vecAtPoint_fst_eq_zero (w := Classical.ofNonempty)
    (funext fun i ↦ show V.archCoords y (Classical.ofNonempty, i) = 0 by simp [h_zero])

/-- The first minimum of `V`, cut off at `1`, is positive. -/
lemma firstMinimum_pos : 0 < V.firstMinimum := by
  -- By discreteness only finitely many lengths are at most `1`. Let `l` be the least of `1` and
  -- the nonzero ones among them.
  let S : Set ℝ := insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.latticeBall 1 | y ≠ 0})
  have hS : S.Finite := (((V.finite_latticeBall 1).sep _).image _).insert 1
  obtain ⟨l, hl_mem, hl_least⟩ := Set.exists_min_image S id hS (Set.insert_nonempty _ _)
  have hl_pos : 0 < l := by
    obtain rfl | ⟨y, ⟨-, hy_ne⟩, rfl⟩ := hl_mem
    exacts [one_pos, norm_archCoords_pos hy_ne]
  have hl_one : l ≤ 1 := hl_least 1 (Set.mem_insert _ _)
  refine hl_pos.trans_le (le_firstMinimum_iff.2 ⟨hl_one, fun y hy hy_ne ↦ ?_⟩)
  obtain h_short | h_long := le_total ‖V.archCoords y‖ 1
  · exact hl_least _ (Set.mem_insert_of_mem _ ⟨y, ⟨⟨hy, h_short⟩, hy_ne⟩, rfl⟩)
  · exact hl_one.trans h_long

end UnitaryGroups.Space

end FirstMinimum

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

section FirstMinimumSum

open Function Space EuclideanSpace

open MatrixAlgebra.Rows in
/-- The shortest vector length, cut off at 1 (`UnitaryGroups.Space.firstMinimum`), of the lattice of V ⊕ W
(`UnitaryGroups.Space.sum`) moved by the block sum `G.sum (g, h)` is at least the minimum of those of V moved
by g and W moved by h. -/
lemma UnitaryGroups.Rows.inf_le_firstMinimum_sum {E n n' : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {g : G E s}
    {h : G E s'} {V : Space E n s} {W : Space E n' s'} :
    (V.move g).firstMinimum ⊓ (W.move h).firstMinimum ≤
      ((V.sum W).move (G.sum (g, h))).firstMinimum := by
  refine le_firstMinimum_iff.2 ⟨by simp [firstMinimum_le_one], fun y hy hy₀ ↦ ?_⟩
  -- both components of `y` are lattice vectors, and their squared lengths add up
  obtain ⟨h_inl, h_inr⟩ :
      y ∘ .inl ∈ (V.move g).baseLattice ∧ y ∘ .inr ∈ (W.move h).baseLattice := by
    simpa [baseLattice, ↓vecAtPoint_move, vecAtPoint, sum, comp_def, ← map_inv,
      Matrix.fromBlocks_mulVec] using hy
  have h_sq : ‖((V.sum W).move (.sum (g, h))).archCoords y‖ ^ 2 =
      ‖(V.move g).archCoords (y ∘ .inl)‖ ^ 2 + ‖(W.move h).archCoords (y ∘ .inr)‖ ^ 2 := by
    simp [norm_sq_eq, archCoords, ↓vecAtPoint_move, vecAtPoint, sum, comp_def, ← map_inv,
      Fintype.sum_prod_type, Matrix.fromBlocks_mulVec, Finset.sum_add_distrib]
  -- one of the components is nonzero, and it is not longer than `y`
  obtain h_left | h_right := Sum.exists.1 (ne_iff.1 hy₀)
  · exact inf_le_left.trans <| (firstMinimum_le h_inl (ne_iff.2 h_left)).trans <|
      le_of_sq_le_sq (by simp [h_sq]) (norm_nonneg _)
  · exact inf_le_right.trans <| (firstMinimum_le h_inr (ne_iff.2 h_right)).trans <|
      le_of_sq_le_sq (by simp [h_sq]) (norm_nonneg _)

end FirstMinimumSum

end
