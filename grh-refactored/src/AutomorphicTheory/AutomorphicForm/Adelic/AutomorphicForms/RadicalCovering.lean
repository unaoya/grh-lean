module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.SemilocalProducts
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.UnipotentRadical
public import AutomorphicTheory.Weil.Construction.AdelicRepresentation
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.CuspFrames
public import Representations.UnitaryGroups.Adelic.Reduction.EffectiveAdelicApproximation
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Coverings by small elements of the unipotent radical

On the unipotent radical of the stabiliser of an isotropic subspace, the cusp frame gives a
covering by small adelic points. The matrix algebra of the radical is developed in
`AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.UnipotentRadical`.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.CuspFrame
end UnitaryGroups.Space.CuspFrame
namespace UnitaryGroups.Space.IsForm
end UnitaryGroups.Space.IsForm
namespace UnitaryGroups.Space.IsCuspidal
end UnitaryGroups.Space.IsCuspidal

@[expose] public section


namespace AutomorphicForm
open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G
open AutomorphicForm.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

/-- If `T` is integral at the finite places and of operator norm at most `δ / (6 M)` at the infinite
ones, with `0 < δ ≤ 1`, a point `x` with matrix `radicalElem (stdForm E s) (M • T)`, where
`radicalElem J T = 1 + 2 (T - Tᴴ - Tᴴ J T) J`, has real part within `δ` of `1` and finite part in
the principal level `M`. -/
private lemma dist_le_and_mem_principalLevel_of_adeleMatrix_eq {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) {T : Matrix n n (𝔸 E)} (hT : IsIntBounded (δ / 6 / M) T) {x : G E s}
    (hx : x.adeleMatrix = radicalElem (stdForm E s) (M • T)) :
    dist x.1 1 ≤ δ ∧ x.2 ∈ principalLevel n M := by
  -- We have `x - 1 = M • Z` with `Z` integral and of size `δ / M`.
  have s_small : IsIntBounded 1 (stdForm E s) := by
    simp [IsIntBounded, stdForm, pi_norm_le_iff_of_nonneg, abs_unit_intCast]
  let Z : Matrix n n (𝔸 E) := 2 • ((T - Tᴴ - Tᴴ * stdForm E s * M • T) * stdForm E s)
  have Z_small : IsIntBounded (δ / M) Z := by
    -- The sizes add up to `(2 * δ / 3 + δ ^ 2 / 18) / M`, and `δ ≤ 1`.
    refine ((((hT.sub hT.star).sub ((hT.star.mul s_small).mul (hT.nsmul M))).mul s_small).nsmul
      2).mono ?_
    field_simp
    push_cast
    linarith
  have hZ : x.adeleMatrix - 1 = M • Z := by
    simp [hx, Z, M.cast_comm, radicalElem, two_mul, mul_sub, sub_mul, add_mul, mul_assoc]
  have x_small : IsIntBounded δ (x.adeleMatrix - 1) := by
    simpa only [hZ, mul_div_cancel₀ δ (Nat.cast_ne_zero.2 hM)] using Z_small.nsmul M
  refine ⟨dist_pi_le_iff'.2 fun w ↦ ?_, mem_stdLevel.2 fun i j ↦ ?_,
    fun i j ↦ ⟨(Z i j).2, Z_small.1 i j, ?_⟩⟩
  · change dist (x.adeleMatrix.map (evalInf w)) 1 ≤ δ
    simpa [Matrix.map_sub, ← dist_eq_norm] using x_small.2 w
  · simpa [Matrix.one_apply, apply_ite Prod.snd] using add_mem x_small.1 (one_mem _) i j
  · simpa [Matrix.one_apply, apply_ite] using congrArg Prod.snd (congrFun₂ hZ i j)

/-- Every adelic matrix is near a rational matrix. If `N ≠ 0` lies in the different of `E`, there is
a rounding map `f : 𝔸 E → E` such that every matrix `c` differs from its entrywise rounding by a
matrix that is integral at the finite places and of operator norm at most `n² (2 r)² N` at the
infinite ones, `r` being the number of infinite places. -/
private lemma exists_isIntBounded_sub_map {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ f : 𝔸 E → E, ∀ c : Matrix n n (𝔸 E), IsIntBounded
      (card n * card n * ((2 * Core.numInfPlaces E) ^ 2 * N)) (c - c.map (toAdele ∘ f)) := by
  have h_near (c : 𝔸 E) : ∃ a : E, c.2 - algebraMap E (𝔸f E) a ∈ Ô E ∧ ∀ w : InfinitePlace E,
      ‖c.1 w - Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * ‖Φ w (N : 𝓞 E)‖ :=
    exists_principal_near_of_mem_differentIdeal NeZero.out hN_diff c.1 c.2
  choose f f_int f_near using h_near
  exact ⟨f, fun c ↦ ⟨fun i j ↦ f_int (c i j),
    fun w ↦ l2_opNorm_le_of_apply fun i j ↦ by simpa using f_near (c i j) w⟩⟩

open UnitaryGroups.Space in
/-- If `Y e + 2 M b Xᴴ J = 1` over `E`, so that the orthogonal of the columns of
`X` lies in the span of those of `Y`, the same relation holds for their images in the adelic frame
of `W`, in which the form is `stdForm E s`. -/
private lemma _root_.UnitaryGroups.Space.adelicCoords_mul_add_mul_eq_one (W : Space E n s) {X Y e b : Matrix n n E} {M : ℕ}
    (h_one : Y * e + algebraMap E (Matrix n n E) (2 * M) * b * (Xᴴ * W.J) = 1) :
    W.adelicCoords Y * (e.map toAdele * W.x.val) +
      2 * W.adelicCoords b * M * (W.adelicCoords X)ᴴ * stdForm E s = 1 := by
  -- Map the rational identity to the adeles and conjugate it by the point of `W`.
  simpa [Space.adelicCoords, M.cast_comm, W.map_J, Matrix.map_add, Matrix.map_natCast,
      diagonal_natCast, two_mul, mul_add, add_mul, mul_assoc]
    using congrArg (fun Z : Matrix n n E ↦ W.x⁻¹.val * Z.map toAdele * W.x.val) h_one

open UnitaryGroups.Space in
/-- The rational matrix `radicalElem W.J (P Xᴴ)`, read in the adelic frame of `W`, is the element
`radicalElem` for the standard form with the adelic coordinates of `P` and `X` as parameters. -/
private lemma _root_.UnitaryGroups.Space.map_radicalElem (W : Space E n s) (P X : Matrix n n E) :
    (radicalElem W.J (P * Xᴴ)).map toAdele =
      W.x.val * radicalElem (stdForm E s) (W.adelicCoords P * (W.adelicCoords X)ᴴ) * W.x⁻¹.val := by
  simp [Space.adelicCoords, radicalElem, W.map_J, Matrix.map_add, Matrix.map_sub, two_mul, mul_sub,
    mul_add, sub_mul, add_mul, mul_assoc]

open UnitaryGroups.Space in
/-- Let `p` and `a` be the adelic coordinates of rational matrices `P` and `X`. A point `x` with
matrix `radicalElem (stdForm E s) (p aᴴ)` is a rational point of `W`. -/
private lemma _root_.UnitaryGroups.Space.mem_Gamma_of_adeleMatrix_eq_radicalElem (W : Space E n s) (P X : Matrix n n E)
    {x : G E s}
    (hx : x.adeleMatrix = radicalElem (stdForm E s) (W.adelicCoords P * (W.adelicCoords X)ᴴ)) :
    x ∈ W.Γ :=
  W.mem_Gamma_iff_range.2 (mem_ratMatrices.1 ⟨_, (W.map_radicalElem P X).trans (by rw [hx])⟩)

open UnitaryGroups.Space in
/-- Reduction by a rational point. Let `Xᴴ J X = Xᴴ J Y = 0` and `Y e + 2 M b Xᴴ J = 1` over `E`,
so that the columns of `X` span an isotropic subspace `A` and those of `Y` span `A^⊥`, and let `a`,
`y` be the adelic coordinates of `X`, `Y`. Let `r` be any map from adelic to rational matrices (a
rounding). For `u` in the radical `N_A` there are adelic matrices `c`, `d` and a rational point `γ`
of `N_A` such that `γ u` is `radicalElem` of `M (y (c - r c) - a (d - r d)) aᴴ`. -/
private lemma _root_.UnitaryGroups.Space.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem (W : Space E n s)
    {X Y e b : Matrix n n E} {M : ℕ}
    (hX : Xᴴ * (W.J * X) = 0) (hXY : Xᴴ * (W.J * Y) = 0)
    (h_one : Y * e + algebraMap E (Matrix n n E) (2 * M) * b * (Xᴴ * W.J) = 1)
    (r : Matrix n n (𝔸 E) → Matrix n n E) {u : G E s} (hu : u ∈ W.radical X) :
    ∃ c d : Matrix n n (𝔸 E), ∃ γ ∈ W.Γ ⊓ W.radical X,
      (γ * u).adeleMatrix = radicalElem (stdForm E s)
      (M • ((W.adelicCoords Y * (c - (r c).map toAdele) -
        W.adelicCoords X * (d - (r d).map toAdele)) * (W.adelicCoords X)ᴴ)) := by
  obtain ⟨c, d, x, hx, hx_rad, hx_mul⟩ :=
    exists_radicalElem_mul_eq hu conjTranspose_stdForm isUnit_stdForm
    (W.adelicCoords b) M (fun c ↦ (r c).map toAdele) (Space.adelicCoords_gram_eq_zero hX)
    (Space.adelicCoords_gram_eq_zero hXY) (W.adelicCoords_mul_add_mul_eq_one h_one)
  obtain ⟨γ, rfl⟩ : ∃ γ : G E s, γ.toUnitary = x := toUnitary.surjective x
  -- The parameter of `γ` is rational.
  have h_param : W.adelicCoords ((X * r d - Y * r c) * M) =
      (W.adelicCoords X * (r d).map toAdele - W.adelicCoords Y * (r c).map toAdele) * M := by
    simp [Space.adelicCoords, Matrix.map_sub, Matrix.map_natCast, diagonal_natCast, mul_sub,
      sub_mul, mul_assoc]
  refine ⟨c, d, γ, ⟨W.mem_Gamma_of_adeleMatrix_eq_radicalElem _ X (by rwa [h_param]), hx_rad⟩, ?_⟩
  rwa [nsmul_eq_mul, ← mul_assoc, M.cast_comm, adeleMatrix_mul]

/-- The orthogonal correction uses half the supplied generalized inverse. -/
def halfGeneralizedInverse (σ : Matrix n n E) : Matrix n n E := (2⁻¹ : E) • σ

/-- The correction puts every resulting column in the orthogonal complement. -/
private lemma halfGeneralizedInverse_spec (J X σ : Matrix n n E)
    (h_inv : Xᴴ * J * (σ * (Xᴴ * J)) = Xᴴ * J) :
    Xᴴ * (J * (1 - 2 * halfGeneralizedInverse σ * (Xᴴ * J))) = 0 := by
  have h_half : 2 * halfGeneralizedInverse σ = σ := by
    norm_num [halfGeneralizedInverse, two_mul, ← add_smul]
  rw [h_half, ← mul_assoc, mul_sub, mul_one, h_inv, sub_self]

/-- Some matrix `b` over `E` makes the columns of `1 - 2 b Xᴴ J` orthogonal to those of `X` for `J`:
take `2 b` to be a generalised inverse of `Xᴴ J`. -/
private lemma exists_orthogonal_one_sub (J X : Matrix n n E) :
    ∃ b : Matrix n n E, Xᴴ * (J * (1 - 2 * b * (Xᴴ * J))) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_generalized_inverse (Xᴴ * J).toLin'
  have h_inv : Xᴴ * J * (σ.toMatrix' * (Xᴴ * J)) = Xᴴ * J := ext_iff_mulVec.2 fun v ↦ by
    simpa only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, toLin'_apply] using hσ v
  exact ⟨halfGeneralizedInverse σ.toMatrix', halfGeneralizedInverse_spec J X σ.toMatrix' h_inv⟩

open UnitaryGroups.Space in
/-- Let `A` be a rational isotropic subspace of the hermitian space `W`, spanned by the columns of
`X`. The group `Γ ∩ N_A` of rational points is cocompact in the adelic unipotent radical `N_A`.

A case of the compactness of `N(F) \ N(𝔸)` for a unipotent group `N` over a number field `F`. -/
theorem _root_.UnitaryGroups.Space.isCocompact_radical (W : Space E n s) {X : Matrix n n E} (hX : Xᴴ * (W.J * X) = 0) :
    (W.Γ.subgroupOf (W.radical X)).IsCocompact := by
  -- A point of the radical has two adelic matrices as parameters. A rational point of the radical
  -- moves both into a compact set `C`, because `E` is cocompact in its adeles. The parameters
  -- refer to `X` and to `Y = 1 - 2 b Xᴴ J`, whose columns span `A^⊥` when `2 b` is a generalised
  -- inverse of `Xᴴ J`.
  obtain ⟨b, hb⟩ := exists_orthogonal_one_sub W.J X
  let Y : Matrix n n E := 1 - 2 * b * (Xᴴ * W.J)
  have h_one : Y * 1 + algebraMap E (Matrix n n E) (2 * (1 : ℕ)) * b * (Xᴴ * W.J) = 1 := by
    rw [Nat.cast_one, mul_one, mul_one, map_ofNat, sub_add_cancel]
  let a : Matrix n n (𝔸 E) := W.adelicCoords X
  let y : Matrix n n (𝔸 E) := W.adelicCoords Y
  have a_iso : aᴴ * (stdForm E s * a) = 0 := Space.adelicCoords_gram_eq_zero hX
  have y_orth : aᴴ * (stdForm E s * y) = 0 := Space.adelicCoords_gram_eq_zero hb
  obtain ⟨C, hC, h_cover⟩ : ∃ C : Set (Matrix n n (𝔸 E)), IsCompact C ∧
      ∀ c : Matrix n n (𝔸 E), ∃ γ ∈ ratMatrices E n n, γ + c ∈ C :=
    IsCovolOneLattice.exists_compact_cover (ratMatrices E n n)
  have h_near (c : Matrix n n (𝔸 E)) : ∃ r : Matrix n n E, c - r.map toAdele ∈ C := by
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h_cover c
    exact ⟨-r, by simpa [Matrix.map_neg, add_comm] using hr⟩
  choose r hr using h_near
  -- The compact set is cut out by the image of `C × C` under the parametrisation `φ`.
  have h_orth (c d : Matrix n n (𝔸 E)) : aᴴ * (stdForm E s * (y * c - a * d)) = 0 := by
    simp [mul_sub, ← mul_assoc (stdForm E s), ← mul_assoc aᴴ _ c, ← mul_assoc aᴴ _ d, y_orth, a_iso]
  let φ (p : Matrix n n (𝔸 E) × Matrix n n (𝔸 E)) : G E s :=
    ofMatrix (radicalElem (stdForm E s) ((y * p.fst - a * p.snd) * aᴴ))
      (Reduction.gram_radicalElem conjTranspose_stdForm a_iso (h_orth p.fst p.snd))
  have hφ : Continuous φ := by
    simp only [G.continuous_iff, φ, adeleMatrix_ofMatrix, radicalElem]
    fun_prop
  refine ⟨Subtype.val ⁻¹' (φ '' C ×ˢ C), ((hC.prod hC).image hφ).preimage_val, fun u ↦ ?_⟩
  obtain ⟨c, d, γ, ⟨hγ_rat, hγ_rad⟩, hγu⟩ :=
    W.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem hX hb h_one r u.property
  have h_prod : φ (c - (r c).map toAdele, d - (r d).map toAdele) = γ * u :=
    ext_adeleMatrix (by rw [hγu, one_smul, adeleMatrix_ofMatrix])
  exact ⟨⟨γ, hγ_rad⟩, hγ_rat, _, ⟨hr c, hr d⟩, h_prod⟩

open UnitaryGroups.Space UnitaryGroups.Space.CuspFrame in
/-- Reduction in the radical of a cusp. Let `N ≠ 0` lie in the different of `E`, let `M ≠ 0` and
`0 < δ ≤ 1`, and let `κ = AutomorphicForm.cuspConst E n N = 8 f n · rd + 48 n⁶ f² N + 1` (`f` the number of
infinite places, `rd` the root discriminant of `E`). Let `A` be a cusp of `W` of size `δ / (M κ)`: a
nonzero rational isotropic subspace, spanned by the columns of `A.isotropicCols`, with `A` spanned
by lattice vectors of length at most `x` and `A^⊥` spanned by lattice vectors of length at most `y`,
where `x * y ≤ δ / (M κ)`. Then the radical `N_A` lies in `(Γ ∩ N_A) Z_δ K(M)`
(`UnitaryGroups.Space.RadicalCovered`), where `Γ` is the group of rational points of `W`, `Z_δ` is the real
ball of radius `δ` about `1`, and `K(M)` is the principal level `M`. -/
private lemma _root_.UnitaryGroups.Space.CuspFrame.radicalCovered {W : Space E n s} {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) (A : W.CuspFrame (δ / (M * cuspConst E n N))) :
    W.RadicalCovered A.isotropicCols δ (principalLevel n M) := by
  -- A rational point of the radical, with parameters near those of `u`, leaves only the small
  -- remainders as parameters of the product.
  intro u hu
  have hκ : 1 ≤ cuspConst E n N := one_le_cuspConst E n N
  obtain ⟨X, Y, lenX, lenY, hX_ne, hX, hXY, ⟨coeffY, coeffX, h_spans⟩, hX_col, hY_col, hlen_le,
    h_prod⟩ := A
  have hlenX : 0 ≤ lenX := (norm_nonneg _).trans (hX_col (Function.ne_iff.1 hX_ne).choose).2
  have hlenY : 0 ≤ lenY := hlenX.trans hlen_le
  obtain ⟨round, h_approx⟩ := exists_isIntBounded_sub_map (n := n) hN_diff
  -- Reduce `u` in the radical with the factor `M` in all parameters, so that the remainder is
  -- divisible by `M`; for this, write `coeffX` as a multiple of `2 * M`.
  obtain ⟨coeffX, rfl⟩ : ∃ b : Matrix n n E, coeffX = algebraMap E (Matrix n n E) (2 * M) * b :=
    (IsUnit.map _ (by simpa)).dvd
  obtain ⟨c, d, γ, hγ, hγu⟩ :=
    W.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem hX hXY h_spans (fun c ↦ c.map round) hu
  -- The remainder is small because `lenX * lenY` is: this uses the second summand of `cuspConst`.
  have T_small : IsIntBounded (δ / 6 / M) ((W.adelicCoords Y * (c - c.map (toAdele ∘ round)) -
      W.adelicCoords X * (d - d.map (toAdele ∘ round))) * (W.adelicCoords X)ᴴ) := by
    have X_small : IsIntBounded (card n * card n * lenX) (W.adelicCoords X) :=
      Space.isIntBounded_adelicCoords hX_col
    have Y_small : IsIntBounded (card n * card n * lenY) (W.adelicCoords Y) :=
      Space.isIntBounded_adelicCoords hY_col
    refine (((Y_small.mul (h_approx c)).sub (X_small.mul (h_approx d))).mul X_small.star).mono ?_
    have h_const : 48 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N ≤ cuspConst E n N :=
      le_add_of_nonneg_of_le (by positivity [rootDiscr_pos E]) (le_add_of_nonneg_right zero_le_one)
    calc _ = 4 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N * ((lenY + lenX) * lenX) := by ring
      _ ≤ 4 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N * ((lenY + lenY) * lenX) := by gcongr
      _ = 48 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N / 6 * (lenX * lenY) := by ring
      _ ≤ cuspConst E n N / 6 * (δ / (M * cuspConst E n N)) := by gcongr
      _ = δ / 6 / M := by field_simp
  exact ⟨γ, hγ, dist_le_and_mem_principalLevel_of_adeleMatrix_eq hM hδ_pos hδ_le T_small hγu⟩

open UnitaryGroups.Space in
/-- A point with a short vector lies high in a cusp. Let `N ≠ 0` lie in the different of `E`, let
`M ≠ 0` and `0 < δ ≤ 1`. Suppose the first minimum (cut off at 1) of the lattice of `W` is less than
`(δ / (M κ²))ⁿ`, where `κ = AutomorphicForm.cuspConst E n N`. Then there is a cusp `A` of size `δ` whose radical
`N_A` lies in `(Γ ∩ N_A) Z_δ J(M)`. Such a cusp is a nonzero rational isotropic subspace, spanned by
the columns of `A.isotropicCols`, with `A` and `A^⊥` spanned by lattice vectors of lengths at most
`a`, `b` where `a b ≤ δ`. Here `Γ` is the group of rational points of `W`, `Z_δ` is the real ball of
radius `δ` about `1` and `J(M)` is the principal level `M`. For `W = V.move g` this is the inclusion
`N_A g ⊆ (Γ ∩ N_A) g Z_δ J(M)`. -/
theorem _root_.UnitaryGroups.Space.exists_cuspFrame (W : Space E n s) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) (h_short : W.firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n) :
    ∃ A : W.CuspFrame δ, W.RadicalCovered A.isotropicCols δ (principalLevel n M) := by
  have hκ : 1 ≤ cuspConst E n N := one_le_cuspConst E n N
  have h_le : δ / (M * cuspConst E n N) ≤ δ :=
    div_le_self hδ_pos.le (one_le_mul_of_one_le_of_one_le (mod_cast hM.pos) hκ)
  have h_size : δ / (M * cuspConst E n N ^ 2) * cuspConst E n N = δ / (M * cuspConst E n N) := by
    field_simp
  obtain ⟨A⟩ : Nonempty (W.CuspFrame (δ / (M * cuspConst E n N))) := by
    rw [← h_size]
    exact W.nonempty_cuspFrame h_short hκ (by positivity) (h_size.trans_le (h_le.trans hδ_le))
      (le_add_of_nonneg_right (by positivity))
  exact ⟨{ A with length_mul_le := A.length_mul_le.trans h_le },
    A.radicalCovered hN_diff hM hδ_pos hδ_le⟩

end AutomorphicForm
