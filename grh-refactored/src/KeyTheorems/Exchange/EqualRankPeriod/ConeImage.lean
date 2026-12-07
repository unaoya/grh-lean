module

public import KeyTheorems.Exchange.Setup
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.SmoothWitt
public import KeyTheorems.Exchange.SiegelWeil.Tower.LargeSideConstantTerm
public import KeyTheorems.Exchange.Weil.LineSlices.TargetZeroTerm
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# The image of the cone integral

Let `W' = W ⊕ H` and `V' = V ⊕ H`, with adapted splittings and isotropic lines `A` and `B` in the
hyperbolic planes, and let the rank of `W` be even. For `0 < z`, every Schwartz vector `v` for
`(W, V)` has a Schwartz vector `v'` for `(W', V')` such that the cone integral of `v'` and `v` have
the same theta integrals on standard data (`exists_cone_preserving_ramifiedThetaIntegral`). Up to a positive factor
that is analytic in `z`, one `v'` serves for all `z > 0` (`exists_cone_scaling_ramifiedThetaIntegral`). The
slices of this `v'` along `A` (its values in the mixed model attached to `A`, as a function of a
vector of `V'` at the infinite places) are `β x • k x v^B`, where `v` is the zero term of `v^B`
along `Hom(W, B)`, `β` is a bump function near the vector `x_B` that spans `B`, and the smooth
family `k x` carries `x_B` to `x` for isotropic `x` in the support of `β`.

In the code `A` and `targetSplit` are the splittings of `W'` and `V'` that define the two lines, the adelic
vector `x_B` that spans `B` is `targetSplit.kAdelic`, and `lineVector targetSplit w` is its component at the infinite
place `w`. The word real refers to the components at the infinite places of `E`.

* `PairFock E s t` is the Fock space of the pair with signs `s` and `t`; a vector is Schwartz
  (`IsSchwartzVector`) if all its weighted norms are finite.
* `realPairWeil weilWeight weilWeight'` is the Weil representation of the real points `GInf` of the two unitary groups
  on this space, with `(x, y)` twisted by `det y ^ weilWeight * det x ^ (-weilWeight')`.
* A splitting is adapted (`IsBaseAdapted`) if its adelic frames are orthonormal at the infinite
  places and integral at the finite places.
* `cone A targetSplit μ z v'` is the integral of `coneIntegrand A targetSplit μ true z v'` over the pairs `(kCompact, a)` of a
  point of the maximal compact subgroup `maxCompact E t'` of `U(V')` and a family of non-zero
  complex numbers indexed by the infinite places.
* `ramifiedThetaIntegral W V 𝔠 v Φ` is the theta integral over `[U(V)]` of the datum with real part `v` and
  component `Φ` at the ramified places of `𝔠`, as a function on `U(W)`.
* A `SplitTameChar E μ` is a tamely ramified character of weight `μ`, all `μ w > 0`, of the norm-one
  adeles, with a non-empty set of ramified places that contains no conjugate of one of its places;
  so the ramified places are split over the totally real subfield.

## Relation to the literature

Source: new. Part of the proof of the exchange identity, shown for this proof. Related work is
listed in KeyTheorems.Exchange.ExchangeIdentity.

See `KeyTheorems.Exchange.ExchangeIdentity` for related work.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Weil

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix NumberField MeasureTheory Measure Fintype Fock Space Splitting WeilData ContDiff
  Norms.Elementwise
variable {E : Type} [Field E] [CMType E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (targetSplit : V'.Splitting V Unit)

/-- The component `lineVector targetSplit w` at an infinite place `w` of the vector `x_B` that spans the
isotropic line of the splitting `targetSplit` is non-zero. -/
lemma lineVector_ne_zero (w : InfinitePlace E) : lineVector targetSplit w ≠ 0 := by
  intro h_zero
  have h_dual : ((targetSplit.kCoord * targetSplit.kAdelic) () ()).1 w = 1 := by simp [targetSplit.coord_mul_frame]
  have h_entry (i : r') : (targetSplit.kAdelic i ()).1 w = 0 := congrFun h_zero i
  simp [mul_apply, Prod.fst_sum, h_entry] at h_dual

/-- The positive-definite coordinate norm squared of the nonzero line vector at `w` is positive. -/
lemma sum_norm_sq_lineVector_pos (w : InfinitePlace E) : 0 < ∑ i : r', ‖lineVector targetSplit w i‖ ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, lineVector targetSplit w i ≠ 0 := Function.ne_iff.1 (lineVector_ne_zero targetSplit w)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

/-- Let `targetSplit.kAdelic` be the adelic vector `x_B` that spans the isotropic line of the splitting `targetSplit`,
and `lineVector targetSplit w` its component at the infinite place `w`. This component is isotropic for the
Hermitian form with signs `t'`. -/
lemma lineVector_isotropic (w : InfinitePlace E) :
    star (lineVector targetSplit w) ⬝ᵥ signMatrix t' *ᵥ lineVector targetSplit w = 0 := by
  have h_gram : targetSplit.kAdelicᴴ * stdForm E t' * targetSplit.kAdelic = 0 := by
    simp [← lCoord.eq_1, targetSplit.coord_mul_frame]
  have h_real : (atRealPlace targetSplit.kAdelic w)ᴴ * signMatrix t' * atRealPlace targetSplit.kAdelic w = 0 := by
    simp [gram_atRealPlace, h_gram]
  simpa [mul_apply, dotProduct, mulVec, lineVector, signMatrix, diagonal, mul_assoc] using
    congrFun₂ h_real () ()

variable [WeilData E]

/-- The component at the infinite places of `kCompact` in the maximal compact subgroup of the
adelic unitary group for `t'`. It is the first projection from the product of the groups at the
infinite and finite places, with the product topology. -/
abbrev maxCompactInf (kCompact : maxCompact E t') : GInf E t' := (kCompact : G E t').1

/-- The slice coordinate at `(w, i, ())` of `kCompact⁻¹ x_B a` is the `i`-th coordinate of
the inverse maximal compact component at `w` acting on `a.val w • lineVector targetSplit w`.
Here `x_B` spans the isotropic line of `targetSplit`. Formerly `conePoint`. -/
def scaledIsotropicOrbitPoint (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : InfinitePlace E × r' × Unit → ℂ :=
  fun q ↦ ((↑(maxCompactInf p.1 q.1)⁻¹ : Matrix r' r' ℂ) *ᵥ p.2.val q.1 • lineVector targetSplit q.1) q.2.1

omit [WeilData E] in
/-- Let `lineVector targetSplit w` be the component at the infinite place `w` of the vector `x_B` that spans
the isotropic line of `targetSplit`. The coordinates of `scaledIsotropicOrbitPoint targetSplit (kCompact, a)` at `w` are those of
`kCompact⁻¹ x_B a`, that is of `a w • lineVector targetSplit w` multiplied by the inverse of `kCompact` at `w`.
Formerly `conePoint_apply`. -/
lemma scaledIsotropicOrbitPoint_apply (kCompact : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ) (w : InfinitePlace E)
    (i : r') : scaledIsotropicOrbitPoint targetSplit (kCompact, a) (w, i, ()) =
      ((↑(maxCompactInf kCompact w)⁻¹ : Matrix r' r' ℂ) *ᵥ a.val w • lineVector targetSplit w) i := rfl

omit [WeilData E] in
/-- The coordinates of the scaled isotropic orbit vary continuously. Formerly `continuous_conePoint`. -/
lemma continuous_scaledIsotropicOrbitPoint : Continuous (scaledIsotropicOrbitPoint targetSplit) := by
  refine continuous_pi fun q ↦ ?_
  have h_coord : Continuous fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦ p.2.val q.1 :=
    (continuous_apply q.1).comp Units.continuous_val.snd'
  simp only [scaledIsotropicOrbitPoint, mulVec, dotProduct, Pi.smul_apply]
  fun_prop

omit [WeilData E] in
/-- A point of the adelic maximal compact subgroup is a unitary matrix at each infinite place. -/
lemma maxCompact_fst_mem_maxCompactU (kCompact : maxCompact E t') (w : InfinitePlace E) :
    maxCompactInf kCompact w ∈ maxCompactU t' := (Subgroup.mem_prod.1 kCompact.property).1 w (Set.mem_univ w)

omit [WeilData E] in
/-- Let `x_B` be the vector that spans the isotropic line of the splitting `targetSplit` of `V'`, with
components `lineVector targetSplit w`, so that `scaledIsotropicOrbitPoint targetSplit (kCompact, a)` is `kCompact⁻¹ x_B a`. A point `kCompact` of the
maximal compact subgroup of `U(V')` keeps lengths: at each infinite place `w`, the squared length
of `kCompact⁻¹ x_B a` is `‖a w‖ ^ 2` times that of `x_B`.
Formerly `sum_norm_sq_conePoint`. -/
lemma sum_norm_sq_scaledIsotropicOrbitPoint (kCompact : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ)
    (w : InfinitePlace E) : ∑ i : r', ‖scaledIsotropicOrbitPoint targetSplit (kCompact, a) (w, i, ())‖ ^ 2 =
      ‖a.val w‖ ^ 2 * ∑ i : r', ‖lineVector targetSplit w i‖ ^ 2 := by
  let K : Matrix r' r' ℂ := ↑(maxCompactInf kCompact w)⁻¹
  let y : r' → ℂ := a.val w • lineVector targetSplit w
  have h_unitary : Kᴴ * K = 1 := by
    simpa [K] using mem_U.1 (inv_mem (maxCompact_fst_mem_maxCompactU kCompact w))
  have h_dot : star (K *ᵥ y) ⬝ᵥ K *ᵥ y = star y ⬝ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h_unitary, one_mulVec]
  calc ∑ i, ‖(K *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
        rwa [star_dotProduct_self_eq_sum, star_dotProduct_self_eq_sum, Complex.ofReal_inj] at h_dot
    _ = ‖a.val w‖ ^ 2 * ∑ i, ‖lineVector targetSplit w i‖ ^ 2 := by simp [y, Finset.mul_sum, mul_pow]

/-- Let `A` be an adapted splitting and `x_B = targetSplit.kAdelic` the adelic vector that spans the isotropic
line of `targetSplit`, with components `lineVector targetSplit w` at the infinite places. Here `realSlice A V'` sends a
vector for `(W', V')` to its value, a vector for `(W, V')`, at a given adelic vector of `V'` in the
mixed model attached to `A`. For `kCompact⁻¹ x_B a`, with `kCompact` replaced by its infinite component and `a`
extended by `0` at the finite places, this is the slice of that mixed model at the point
`scaledIsotropicOrbitPoint targetSplit (kCompact, a)`, the coordinates of `kCompact⁻¹ x_B a` at the infinite places.
Formerly `realSlice_eq_slice_conePoint`. -/
lemma realSlice_eq_slice_scaledIsotropicOrbitPoint [IsBaseAdapted A] (kCompact : maxCompact E t')
    (a : (InfinitePlace E → ℂ)ˣ) :
    realSlice A V'
        (G.adeleMatrix ((maxCompactInf kCompact, 1) : G E t')⁻¹ * (((a.val, 0) : 𝔸 E) • targetSplit.kAdelic)) =
      (isAdapted_homSource A V').mixedModel.slice (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) := by
  rw [realSlice]
  congr with q
  simp [scaledIsotropicOrbitPoint, matrixToVec, mul_apply, mulVec, dotProduct, lineVector, Prod.fst_sum,
    G.adeleMatrix_fst]

/-- If the first factor is compact and the support confines the squared norm of each unit
coordinate to a closed interval with positive lower endpoint, the function has compact support. -/
private lemma hasCompactSupport_of_unitCoordinates_mem_Icc
    {α ι : Type*} [TopologicalSpace α] [R1Space α] [CompactSpace α] {lower upper : ℝ}
    {ρ : α × (ι → ℂ)ˣ → ℝ} (h_lower : 0 < lower)
    (hρ : ∀ (k : α) (a : (ι → ℂ)ˣ), ρ (k, a) ≠ 0 →
      ∀ w : ι, ‖a.val w‖ ^ 2 ∈ Set.Icc lower upper) :
    HasCompactSupport ρ := by
  let annulus : Set ℂ := {c | ‖c‖ ^ 2 ∈ Set.Icc lower upper}
  have h_annulus : IsCompact annulus :=
    (isCompact_closedBall 0 (|upper| + 1)).of_isClosed_subset
      (isClosed_Icc.preimage (by fun_prop)) fun c hc ↦ mem_closedBall_zero_iff.2 (by
        have hc_upper : ‖c‖ ^ 2 ≤ upper := hc.2
        nlinarith [sq_nonneg (‖c‖ - 1), le_abs_self upper, abs_nonneg upper])
  have h_zero : 0 ∉ annulus := by simp [annulus, not_le.mpr h_lower]
  have h_units : Set.univ.pi (fun _ : ι ↦ annulus) ⊆ Set.range Units.val :=
    fun a ha ↦ Pi.isUnit_iff.2 fun w ↦ (ne_of_mem_of_not_mem (ha w trivial) h_zero).isUnit
  have h_val : Topology.IsInducing (Units.val : (ι → ℂ)ˣ → ι → ℂ) :=
    (Topology.IsInducing.piMap fun _ : ι ↦ Units.isEmbedding_val₀.toIsInducing).comp
      (ContinuousMulEquiv.piUnits (M := fun _ : ι ↦ ℂ)).toHomeomorph.isInducing
  have h_compact : IsCompact (Units.val ⁻¹' Set.univ.pi fun _ : ι ↦ annulus) :=
    h_val.isCompact_preimage' (isCompact_univ_pi fun _ ↦ h_annulus) h_units
  exact .of_support_subset_isCompact (isCompact_univ.prod h_compact)
    fun ⟨k, a⟩ h_ne ↦ ⟨Set.mem_univ k, fun w _ ↦ hρ k a h_ne w⟩

omit [WeilData E] in
/-- A function `ρ` of `(kCompact, a)`, with `kCompact` in `maxCompact E t'`, that vanishes unless
`1 / 2 ≤ ‖a w‖ ^ 2 ≤ 2` at every infinite place `w`, has compact support. The two radii specify
a closed annulus around squared norm `1`, bounded away from zero. These are convenient fixed
bounds for the bump and carry no character or rank normalization. -/
lemma hasCompactSupport_of_norm_sq_mem_Icc {ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ}
    (hρ : ∀ (kCompact : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), ρ (kCompact, a) ≠ 0 →
      ∀ w : InfinitePlace E, ‖a.val w‖ ^ 2 ∈ Set.Icc (2⁻¹ : ℝ) 2) :
    HasCompactSupport ρ :=
  hasCompactSupport_of_unitCoordinates_mem_Icc (by norm_num) hρ

/-- The cone density at `p = (kCompact, a)` weighted by the `z`-th power of the idele norm of `a`. -/
def coneMellinIntegrand (ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ) (z : ℝ)
    (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : ℝ :=
  ρ p * ideleAbs (realIdele p.2) ^ z

/-- Integrate `ρ (kCompact, a) * ideleAbs (realIdele a) ^ z` against the product Haar measure
on the maximal compact subgroup and the infinite-place units. -/
def coneMellin (ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ) (z : ℝ) : ℝ :=
  ∫ p, coneMellinIntegrand ρ z p ∂haar.prod haar

/-- A real function `ρ` of the pairs `p = (kCompact, a)` has a positive Mellin transform if for all real
`z` the integral of `ρ (kCompact, a) |a| ^ z` converges and is positive. Here `|a|` is the module of the
idele that is `a` at the infinite places and `1` elsewhere. -/
structure HasPosMellinTransform (ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ) : Prop where
  /-- The integral of `ρ (kCompact, a) |a| ^ z` converges. -/
  integrable (z : ℝ) : Integrable (coneMellinIntegrand ρ z) (haar.prod haar)
  /-- The Mellin integral at every real exponent is positive. -/
  integral_pos (z : ℝ) : 0 < coneMellin ρ z

omit [WeilData E] in
/-- Let `ρ` have a positive Mellin transform: for all real `z` the integral of `ρ (kCompact, a) |a| ^ z`
converges and is positive. Then `(kCompact, a) ↦ ρ (kCompact, a) |a| ^ (m / 2)` has one too: the factor shifts the
exponent by `m / 2`. -/
lemma HasPosMellinTransform.mul_sqrt_pow {ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ}
    (hρ : HasPosMellinTransform ρ) (m : ℕ) :
    HasPosMellinTransform fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦
      ρ p * √(ideleAbs (realIdele p.2)) ^ m := by
  have h_shift (z : ℝ) :
      coneMellinIntegrand (fun p ↦ ρ p * √(ideleAbs (realIdele p.2)) ^ m) z =
        coneMellinIntegrand ρ (m / 2 + z) := by
    funext p
    simp only [coneMellinIntegrand]
    rw [Real.rpow_add ideleAbs_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ideleAbs_pos.le,
      mul_assoc, one_div_mul_eq_div]
  exact ⟨fun z ↦ by simpa only [h_shift] using hρ.integrable (m / 2 + z),
    fun z ↦ by simpa only [coneMellin, h_shift] using hρ.integral_pos (m / 2 + z)⟩

omit [WeilData E] in
/-- Let `x_B` be the vector that spans the isotropic line of the splitting `targetSplit`, with components
`lineVector targetSplit w`, so that `scaledIsotropicOrbitPoint targetSplit (kCompact, a)` is `kCompact⁻¹ x_B a` for `kCompact` in the maximal compact
subgroup `maxCompact E t'` of `U(V')`. Let `β ≥ 0` be continuous, non-zero at `x_B`, and zero unless
the squared length at each infinite place is within a factor `2` of that of `x_B`. This chosen
shell contains `x_B` in its interior and makes the pullback compactly supported. Then for all real
`z` the integral of `β (kCompact⁻¹ x_B a) |a| ^ z` over the pairs `(kCompact, a)` converges and is positive.
Formerly `hasPosMellinTransform_comp_conePoint`. -/
lemma hasPosMellinTransform_comp_scaledIsotropicOrbitPoint {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ}
    (hβ : Continuous β) (hβ_nonneg : ∀ x : InfinitePlace E × r' × Unit → ℂ, 0 ≤ β x)
    (hβ_ne_zero : β (scaledIsotropicOrbitPoint targetSplit 1) ≠ 0)
    (hβ_shell : ∀ x : InfinitePlace E × r' × Unit → ℂ, β x ≠ 0 → ∀ w : InfinitePlace E,
      ∑ i : r', ‖x (w, i, ())‖ ^ 2 ∈ Set.Icc (2⁻¹ * ∑ i : r', ‖lineVector targetSplit w i‖ ^ 2)
        (2 * ∑ i : r', ‖lineVector targetSplit w i‖ ^ 2)) :
    HasPosMellinTransform (β ∘ scaledIsotropicOrbitPoint targetSplit) := by
  let ρ (z : ℝ) := coneMellinIntegrand (β ∘ scaledIsotropicOrbitPoint targetSplit) z
  have hρ_cont (z : ℝ) : Continuous (ρ z) := (hβ.comp (continuous_scaledIsotropicOrbitPoint targetSplit)).mul
    (continuous_ideleAbs_realIdele.snd'.rpow_const fun _ ↦ .inl ideleAbs_pos.ne')
  have hρ_supp (z : ℝ) : HasCompactSupport (ρ z) := by
    refine hasCompactSupport_of_norm_sq_mem_Icc fun kCompact a h_ne w ↦ ?_
    simpa only [sum_norm_sq_scaledIsotropicOrbitPoint, Set.mem_Icc,
      mul_le_mul_iff_left₀ (sum_norm_sq_lineVector_pos targetSplit w)] using
      hβ_shell (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) (left_ne_zero_of_mul h_ne) w
  refine ⟨fun z ↦ (hρ_cont z).integrable_of_hasCompactSupport (hρ_supp z), fun z ↦ ?_⟩
  exact (hρ_cont z).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (hρ_supp z)
    (fun _ ↦ mul_nonneg (hβ_nonneg _) (Real.rpow_nonneg ideleAbs_pos.le z))
    (by simpa [coneMellinIntegrand] using hβ_ne_zero)

omit [WeilData E] in
/-- Let the splitting `targetSplit` of `V'` define the isotropic line spanned by `x_B`, with components
`lineVector targetSplit w`, and write `scaledIsotropicOrbitPoint targetSplit (kCompact, a) = kCompact⁻¹ x_B a` for `kCompact` in the maximal compact subgroup
of the unitary group `U(V')`. There are a smooth compactly supported function `β` and a smooth
family `k x` of real points of `U(V')` such that `ρ (kCompact, a) = β (kCompact⁻¹ x_B a)` has a positive Mellin
transform and, for `x = kCompact⁻¹ x_B a` with `β x ≠ 0`, the point `kCompact * k x` multiplies `x_B` by `a` at
each infinite place. -/
lemma exists_hasPosMellinTransform_mulVec_eq_smul :
    ∃ (β : (InfinitePlace E × r' × Unit → ℂ) → ℝ)
      (k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'),
      ContDiff ℝ ∞ β ∧
      HasCompactSupport β ∧
      (∀ w : InfinitePlace E,
        ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ)) ∧
      HasPosMellinTransform (β ∘ scaledIsotropicOrbitPoint targetSplit) ∧
      ∀ (kCompact : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), β (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) ≠ 0 →
        ∀ w : InfinitePlace E,
          (↑(maxCompactInf kCompact w * k (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) w) : Matrix r' r' ℂ) *ᵥ lineVector targetSplit w =
            a.val w • lineVector targetSplit w := by
  -- Take the family place by place, and `β ≥ 0` supported where it carries `x_B` to `x` wherever
  -- `x` is isotropic and where the squared length at each place is within a factor `2` of that of
  -- `x_B`.
  let Carries (w : InfinitePlace E) (g : USign t') (y : r' → ℂ) : Prop :=
    star y ⬝ᵥ signMatrix t' *ᵥ y = 0 → (g : Matrix r' r' ℂ) *ᵥ lineVector targetSplit w = y
  have h_family (w : InfinitePlace E) : ∃ k : (r' → ℂ) → USign t',
      ContDiff ℝ ∞ (fun y ↦ (k y : Matrix r' r' ℂ)) ∧
        ∀ᶠ y in nhds (lineVector targetSplit w), Carries w (k y) y :=
    exists_contDiff_eventually_mulVec_eq (lineVector_ne_zero targetSplit w) (lineVector_isotropic targetSplit w)
  choose k hk h_near using h_family
  let x₀ (q : InfinitePlace E × r' × Unit) : ℂ := lineVector targetSplit q.1 q.2.1
  let col (w : InfinitePlace E) (x : InfinitePlace E × r' × Unit → ℂ) (i : r') : ℂ := x (w, i, ())
  let len (y : r' → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2
  let shell (w : InfinitePlace E) : Set ℝ :=
    Set.Icc (2⁻¹ * len (lineVector targetSplit w)) (2 * len (lineVector targetSplit w))
  have h_shell (w : InfinitePlace E) : ∀ᶠ y in nhds (lineVector targetSplit w), len y ∈ shell w :=
    have h_len : 0 < len (lineVector targetSplit w) := sum_norm_sq_lineVector_pos targetSplit w
    (by fun_prop : ContinuousAt len _) (Icc_mem_nhds (by linarith) (by linarith))
  let good : Set (InfinitePlace E × r' × Unit → ℂ) :=
    {x | ∀ w, Carries w (k w (col w x)) (col w x) ∧ len (col w x) ∈ shell w}
  have h_good : good ∈ nhds x₀ := Filter.eventually_all.2 fun w ↦
    (by fun_prop : ContinuousAt (col w) x₀).eventually ((h_near w).and (h_shell w))
  obtain ⟨β, hβ_good, hβ_supp, hβ, hβ_range, hβ_one⟩ :
      ∃ β : (InfinitePlace E × r' × Unit → ℂ) → ℝ, tsupport β ⊆ good ∧ HasCompactSupport β ∧
        ContDiff ℝ ∞ β ∧ Set.range β ⊆ Set.Icc 0 1 ∧ β x₀ = 1 :=
    exists_contDiff_tsupport_subset h_good
  have h_carry (x : InfinitePlace E × r' × Unit → ℂ) (hx : β x ≠ 0) (w : InfinitePlace E) :
      Carries w (k w (col w x)) (col w x) := (hβ_good (subset_closure hx) w).1
  have h_len (x : InfinitePlace E × r' × Unit → ℂ) (hx : β x ≠ 0) (w : InfinitePlace E) :
      len (col w x) ∈ shell w := (hβ_good (subset_closure hx) w).2
  have h_base : scaledIsotropicOrbitPoint targetSplit 1 = x₀ := funext fun q ↦ by simp [scaledIsotropicOrbitPoint, maxCompactInf, x₀]
  have h_mellin : HasPosMellinTransform (β ∘ scaledIsotropicOrbitPoint targetSplit) :=
    hasPosMellinTransform_comp_scaledIsotropicOrbitPoint targetSplit hβ.continuous (fun x ↦ (hβ_range ⟨x, rfl⟩).1)
      (by simp [h_base, hβ_one]) h_len
  refine ⟨β, fun x w ↦ k w (col w x), hβ, hβ_supp, fun w ↦ (hk w).comp (by fun_prop), h_mellin,
    fun kCompact a h_ne w ↦ ?_⟩
  -- The point `x = kCompact⁻¹ x_B a` is isotropic, so `k x` carries `x_B` to it.
  let κw : USign t' := maxCompactInf kCompact w
  let y : r' → ℂ := col w (scaledIsotropicOrbitPoint targetSplit (kCompact, a))
  have hy : y = (↑κw⁻¹ : Matrix r' r' ℂ) *ᵥ a.val w • lineVector targetSplit w :=
    funext (scaledIsotropicOrbitPoint_apply targetSplit kCompact a w)
  have h_back : (κw : Matrix r' r' ℂ) *ᵥ y = a.val w • lineVector targetSplit w := by
    rw [hy, mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]
  have h_iso : star y ⬝ᵥ signMatrix t' *ᵥ y = 0 := by
    rw [← mem_U.1 κw.prop, ← mulVec_mulVec, ← mulVec_mulVec, ← star_mulVec_dotProduct, h_back]
    simp [mulVec_smul, lineVector_isotropic targetSplit w]
  have h_image : (k w y : Matrix r' r' ℂ) *ᵥ lineVector targetSplit w = y := h_carry _ h_ne w h_iso
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, h_image, h_back]

/-- Form a slice section with density `β x • ∏ w, (k x w).det ^ weilWeight w` and real
linear action `pairHomInf (1, k x)`. The determinant factor gives the twisted Weil action
in `pairWeilSliceSection_spec`. -/
noncomputable def pairWeilSliceSection [IsBaseAdapted A] (weilWeight : InfinitePlace E → ℤ)
    (β : (InfinitePlace E × r' × Unit → ℂ) → ℝ)
    (k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t') (v : PairFock E s t') : PairFock E s' t' :=
  (isAdapted_homSource A V').mixedModel.sliceSection
    (fun x ↦ β x • ∏ w, (k x w : Matrix r' r' ℂ).det ^ weilWeight w)
    (fun x ↦ pairHomInf ((1 : GInf E s), k x)) v

/-- Smooth data give a Schwartz vector whose slice at `x` equals
`β x • realPairWeil weilWeight 0 (1, k x) v`. -/
lemma pairWeilSliceSection_spec [IsBaseAdapted A] (weilWeight : InfinitePlace E → ℤ)
    {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ_supp : HasCompactSupport β) {k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'}
    (hk : ∀ w : InfinitePlace E,
      ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ))
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    let v' := pairWeilSliceSection (V' := V') A weilWeight β k v
    IsSchwartzVector v' ∧ ∀ x : InfinitePlace E × r' × Unit → ℂ,
      (isAdapted_homSource A V').mixedModel.slice x v' = β x • realPairWeil weilWeight 0 (1, k x) v := by
  -- `realPairWeil` is `realWeil` times powers of the determinants, which are absorbed into `β`.
  have h_entry (w : InfinitePlace E) (i j : r') :
      ContDiff ℝ ∞ fun x ↦ (k x w : Matrix r' r' ℂ) i j := contDiff_pi.1 (contDiff_pi.1 (hk w) i) j
  have h_zpow (w : InfinitePlace E) :
      ContDiff ℝ ∞ fun x ↦ (k x w : Matrix r' r' ℂ).det ^ weilWeight w := by
    have h_det : ContDiff ℝ ∞ fun x ↦ (k x w : Matrix r' r' ℂ).det := by
      simp only [det_apply]
      fun_prop
    cases weilWeight w with
    | ofNat m => simpa using h_det.pow m
    | negSucc m =>
      simp only [zpow_negSucc]
      exact (h_det.pow (m + 1)).inv fun x ↦ pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
  have h_scalar : ContDiff ℝ ∞ fun x ↦ β x • ∏ w, (k x w : Matrix r' r' ℂ).det ^ weilWeight w :=
    hβ.smul (contDiff_prod fun w _ ↦ h_zpow w)
  have h_family : ContDiff ℝ ∞ fun x ↦ (pairHomInf ((1 : GInf E s), k x) :
      Matrix (InfinitePlace E × r' × n) (InfinitePlace E × r' × n) ℂ) := by
    refine contDiff_pi' fun ⟨w, i, a⟩ ↦ contDiff_pi' fun ⟨w', j, b⟩ ↦ ?_
    obtain rfl | h_ne := eq_or_ne w w'
    · simpa [pairHomInf, blockDiagonal_apply, pairHom, one_apply] using
        (h_entry w i j).mul (contDiff_const (c := (1 : Matrix n n ℂ) a b))
    · simp [pairHomInf, blockDiagonal_apply, h_ne, contDiff_const]
  obtain ⟨hv', h_slice⟩ :=
    (isAdapted_homSource A V').mixedModel.sliceSection_spec h_scalar
      hβ_supp.smul_right h_family hv
  exact ⟨hv', fun x ↦ (h_slice x).trans (by simp [realPairWeil_apply_apply, mul_smul])⟩

/-- Pull back `β` along the isotropic orbit and multiply by
`√(ideleAbs (realIdele a)) ^ rank` at `(kCompact, a)`. Formerly `coneDensity`. -/
def rankWeightedConeDensity (rank : ℕ) (β : (InfinitePlace E × r' × Unit → ℂ) → ℝ)
    (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : ℝ :=
  β (scaledIsotropicOrbitPoint targetSplit p) * √(ideleAbs (realIdele p.2)) ^ rank

/-- The theta integral `ramifiedThetaIntegral W V 𝔠 v Φ`, a function of a point `g` of `U(W)`, is the integral
over `[U(V)]` for the datum with real part `v` and component `Φ` at the ramified places of `𝔠`. It
does not change when a real point `h` of `U(V)` acts on `v` by the Weil representation twisted by
`det ^ rankTwistInverseWeight (card n) μ`, where `rankTwistInverseWeight (card n) μ w = ⌊#n / 2⌋ - μ w`. Here `𝔠` is a split tame
character: a tamely ramified character of weight `μ`, with all `μ w > 0`, of the norm-one adeles,
whose non-empty set `𝔠.ramifiedPlaces` of ramified places contains no conjugate of one of its
places, so that these places are split. `Φ` is a function on the matrices over the product of the
completions at these places. -/
lemma ramifiedThetaIntegral_realPairWeil (μ : InfinitePlace E → ℤ) (𝔠 : SplitTameChar E μ) (h : GInf E t)
    (v : PairFock E s t) (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) :
    ramifiedThetaIntegral W V 𝔠 (realPairWeil (rankTwistInverseWeight (card n) μ) 0 (1, h) v) Φ g = ramifiedThetaIntegral W V 𝔠 v Φ g := by
  let a : AutChar E := rankTwist 𝔠.character⁻¹ n
  let f : 𝒮 (W.hom V) := localDatum W V v Φ 𝔠.readsAt
  have h_move : thetaIntegral W V a a (pairWeil W V a a (1, h, 1) f) g =
      thetaIntegral W V a a f (g * 1) := thetaIntegral_pairWeil (1, h, 1) g
  simpa +unfoldPartialApp only [pairWeil_integrated_right, mul_one, ramifiedThetaIntegral, localDatum, a, f,
    rankTwistInverseWeight, Pi.neg_apply, sub_eq_add_neg] using h_move


/-- The cone section obtained from the zero-term section of `v` using the supplied density and
real unitary sections. -/
noncomputable def coneSliceSection [IsBaseAdapted A] [IsBaseAdapted targetSplit]
    (μ : InfinitePlace E → ℤ) (β : (InfinitePlace E × r' × Unit → ℂ) → ℝ)
    (k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t') (v : PairFock E s t) : PairFock E s' t' :=
  pairWeilSliceSection (V' := V') A (rankTwistInverseWeight (card n) μ) β k
    (targetZeroSection (W := W) targetSplit v)

/-- Smooth compactly supported slice data give a Schwartz vector. -/
lemma isSchwartzVector_coneSliceSection [IsBaseAdapted A] [IsBaseAdapted targetSplit]
    (μ : InfinitePlace E → ℤ) {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    {k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'}
    (hk : ∀ w : InfinitePlace E,
      ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ))
    {v : PairFock E s t} (hv : IsSchwartzVector v) :
    IsSchwartzVector (coneSliceSection A targetSplit μ β k v) :=
  (pairWeilSliceSection_spec (V' := V') A _ hβ hβ_supp hk
    (targetZeroSection_spec (W := W) targetSplit hv).1).1

/-- At a fixed cone point, integrate the cone kernel over the target quotient.
The real unitary translation supplied by the slice fixes the theta integral. -/
lemma integral_coneKernel_eq_smul_of_coneSliceSection [IsBaseAdapted A] [IsBaseAdapted targetSplit]
    (μ : InfinitePlace E → ℤ) {b : Type} (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    {k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'}
    (hk : ∀ w : InfinitePlace E,
      ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ))
    (h_line : ∀ (kCompact : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ),
      β (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) ≠ 0 → ∀ w : InfinitePlace E,
        (↑(maxCompactInf kCompact w * k (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) w) :
          Matrix r' r' ℂ) *ᵥ lineVector targetSplit w = a.val w • lineVector targetSplit w)
    {v : PairFock E s t} (hv : IsSchwartzVector v) (z : ℝ)
    (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) (𝔠 : SplitTameChar E μ)
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s) :
    ∫ h, coneKernel 𝔠 A targetSplit σ (coneSliceSection A targetSplit μ β k v) y g true z (h, p)
        ∂V.quotMeasure =
      (rankWeightedConeDensity targetSplit (card n) β p * ideleAbs (realIdele p.2) ^ z) •
        ramifiedThetaIntegral W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  let weilWeight : InfinitePlace E → ℤ := rankTwistInverseWeight (card n) μ
  let vB := targetZeroSection (W := W) targetSplit v
  obtain ⟨hvB, h_zeroTerm⟩ := targetZeroSection_spec (W := W) targetSplit hv
  let v' := pairWeilSliceSection (V' := V') A weilWeight β k vB
  obtain ⟨-, h_slice⟩ := pairWeilSliceSection_spec (V' := V') A weilWeight hβ hβ_supp hk hvB
  rcases p with ⟨kCompact, a⟩
  have h_integrand : ∃ h : GInf E t,
      coneIntegrand A targetSplit μ true z v' (kCompact, a) =
        (rankWeightedConeDensity targetSplit (card n) β (kCompact, a) * ideleAbs (realIdele a) ^ z) •
          realPairWeil weilWeight 0 (1, h) v := by
    let κInf : GInf E t' := maxCompactInf kCompact
    let x : InfinitePlace E × r' × Unit → ℂ := scaledIsotropicOrbitPoint targetSplit (kCompact, a)
    let N : ℝ := ideleAbs (realIdele a)
    let u (w : InfinitePlace E) : ℂ := a.val w / ‖a.val w‖
    have h_weight : targetWeight n' μ = fun w ↦ weilWeight w + 1 := by
      funext w
      simp only [targetWeight, weilWeight, rankTwistInverseWeight, Pi.neg_apply]
      have h_card := A.card_eq
      simp only [card_unit, mul_one] at h_card
      omega
    -- For `x = kCompact⁻¹ x_B a`, the line term is the zero term along `Hom(W, B)` of the slice of `kCompact v'`
    -- at `x_B a`, and this slice is `β x • kCompact k x vB`.
    have h_term : lineTermReal A targetSplit true a (realPairWeil (fun w ↦ weilWeight w + 1) 0 (1, κInf) v') =
        β x • realTargetZeroTerm W targetSplit (realPairWeil weilWeight 0 (1, κInf * k x) vB) := by
      rw [lineTermReal_true_eq_realTargetZeroTerm, realSlice_realPairWeil,
        realSlice_eq_slice_scaledIsotropicOrbitPoint,
        h_slice]
      simp only [ContinuousLinearMap.map_smul_of_tower, rep_apply_apply, Prod.mk_mul_mk, one_mul, x, vB]
    rw [coneIntegrand, h_weight, h_term]
    by_cases h_zero : β x = 0
    · have h_zero' : β (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) = 0 := h_zero
      exact ⟨1, by simp [rankWeightedConeDensity, h_zero, h_zero']⟩
    -- The point `kCompact k x` multiplies `x_B` by `a`, so under the zero term it acts through `U(V)`, with
    -- a power of `|a|` and a phase that cancels the one in the integrand.
    let h := realTargetLeviElement targetSplit (h_line kCompact a h_zero)
    have h_levi (v : PairFock E s t') :
        realTargetZeroTerm W targetSplit (realPairWeil weilWeight 0 (1, κInf * k x) v) =
          ((∏ w, u w ^ (-2 * μ w)) * √N ^ card n) •
            realPairWeil weilWeight 0 (1, h) (realTargetZeroTerm W targetSplit v) :=
      realTargetZeroTerm_realPairWeil targetSplit hn μ (h_line kCompact a h_zero) v
    have h_phase : (∏ w, u w ^ (2 * μ w)) * ∏ w, u w ^ (-2 * μ w) = 1 := by
      simp [u, Finset.prod_ne_zero_iff, zpow_ne_zero, piUnits_val_apply_ne_zero]
    have h_scalar : (∏ w, u w ^ (2 * μ w)) * (N ^ z : ℝ) * β x *
        ((∏ w, u w ^ (-2 * μ w)) * √N ^ card n) = (β x * √N ^ card n * N ^ z : ℝ) := by
      push_cast
      linear_combination (N ^ z : ℝ) * β x * √N ^ card n * h_phase
    refine ⟨h, ?_⟩
    rw [h_levi, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, h_scalar, h_zeroTerm]
    rfl
  obtain ⟨h, h_eq⟩ := h_integrand
  have h_section : coneSliceSection A targetSplit μ β k v = v' := rfl
  rw [h_section]
  simp only [coneKernel, h_eq, ContinuousLinearMap.map_smul_of_tower, integral_smul,
    integral_stdKernelForm]
  exact congrArg (_ • ·) (ramifiedThetaIntegral_realPairWeil μ 𝔠 h v
    (stdRowDatum σ 𝔠.semilocalChar y) g)

/-- For a supplied cone section, its theta integral is multiplied by the Mellin transform
of the induced density. -/
lemma ramifiedThetaIntegral_cone_eq_mul_of_coneSliceSection [IsBaseAdapted A] [IsBaseAdapted targetSplit]
    (μ : InfinitePlace E → ℤ) {b : Type} (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    {k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'}
    (hk : ∀ w : InfinitePlace E,
      ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ))
    (h_line : ∀ (kCompact : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ),
      β (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) ≠ 0 → ∀ w : InfinitePlace E,
        (↑(maxCompactInf kCompact w * k (scaledIsotropicOrbitPoint targetSplit (kCompact, a)) w) :
          Matrix r' r' ℂ) *ᵥ lineVector targetSplit w = a.val w • lineVector targetSplit w)
    {v : PairFock E s t} (hv : IsSchwartzVector v) {z : ℝ} (hz : 0 < z)
    (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s) :
    ramifiedThetaIntegral W V 𝔠
        (cone A targetSplit μ z (coneSliceSection A targetSplit μ β k v))
        (stdRowDatum σ 𝔠.semilocalChar y) g =
      coneMellin (rankWeightedConeDensity targetSplit (card n) β) z *
        ramifiedThetaIntegral W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  classical
  let : Fintype b := Fintype.ofInjective (σ ∘ Sum.inl)
    (σ.injective.comp Sum.inl_injective)
  let ρ := rankWeightedConeDensity targetSplit (card n) β
  let v' := coneSliceSection A targetSplit μ β k v
  have hv' : IsSchwartzVector v' :=
    isSchwartzVector_coneSliceSection A targetSplit μ hβ hβ_supp hk hv
  let Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ := stdRowDatum σ 𝔠.semilocalChar y
  have h_inner (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
      ∫ h, coneKernel 𝔠 A targetSplit σ v' y g true z (h, p) ∂V.quotMeasure =
        (ρ p * ideleAbs (realIdele p.2) ^ z) • ramifiedThetaIntegral W V 𝔠 v Φ g :=
    integral_coneKernel_eq_smul_of_coneSliceSection A targetSplit μ σ hn hβ hβ_supp hk
      h_line hv z p 𝔠 y g
  calc _ = ∫ p, coneKernel 𝔠 A targetSplit σ v' y g true z p ∂V.quotMeasure.prod (haar.prod haar) :=
      (integral_coneKernel A targetSplit y g true hv' hz).symm
    _ = ∫ p, (ρ p * ideleAbs (realIdele p.2) ^ z) • ramifiedThetaIntegral W V 𝔠 v Φ g ∂haar.prod haar := by
      rw [integral_prod_symm _ (integrable_coneKernel A targetSplit y g true hv' hz), funext h_inner]
    _ = (∫ p, ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar : ℝ) * ramifiedThetaIntegral W V 𝔠 v Φ g := by
      rw [integral_smul_const, Complex.real_smul]

/-- Let `A` and `targetSplit` be adapted splittings `W' = W ⊕ H` and `V' = V ⊕ H` with `H` a hyperbolic plane,
let the rank of `W` be even, and let `σ` identify `b ⊕ r` with the index set of `W`. There is a
positive analytic function `B` on the real line such that each Schwartz vector `v` for `(W, V)` has
a Schwartz vector `v'` for `(W', V')` with this property: for all `z > 0`, the theta integrals over
`[U(V)]` of `cone A targetSplit μ z v'` are `B z` times those of `v`. This holds at every adelic point `g` of
`U(W)`, for every character `𝔠` of weight `μ` (all `μ w > 0`) of the norm-one adeles that is tamely
ramified exactly at a non-empty set of split places, containing no place together with its
conjugate, and for every standard datum `stdRowDatum σ 𝔠.semilocalChar y` at these places. -/
theorem exists_cone_scaling_ramifiedThetaIntegral [IsBaseAdapted A] [IsBaseAdapted targetSplit]
    (μ : InfinitePlace E → ℤ) {b : Type} (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) :
    ∃ B : ℝ → ℝ, (∀ z : ℝ, 0 < B z) ∧ AnalyticOnNhd ℝ (fun z : ℝ ↦ (B z : ℂ)) Set.univ ∧
      ∀ v : PairFock E s t, IsSchwartzVector v → ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
        ∀ z > (0 : ℝ), ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
          (g : G E s),
          ramifiedThetaIntegral W V 𝔠 (cone A targetSplit μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
            B z * ramifiedThetaIntegral W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  obtain ⟨β, k, hβ, hβ_supp, hk, h_mellin, h_line⟩ :=
    exists_hasPosMellinTransform_mulVec_eq_smul targetSplit
  let ρ := rankWeightedConeDensity targetSplit (card n) β
  have hρ : HasPosMellinTransform ρ := h_mellin.mul_sqrt_pow (card n)
  refine ⟨coneMellin ρ, hρ.integral_pos,
    fun z _ ↦ ?_, fun v hv ↦ ?_⟩
  · -- A Mellin transform that converges for every exponent is analytic.
    have h_complex (x : ℝ) : Integrable
        (fun p ↦ (ρ p : ℂ) * (ideleAbs (realIdele p.2) ^ x : ℝ)) (haar.prod haar) :=
      mod_cast (hρ.integrable x).ofReal (𝕜 := ℂ)
    obtain ⟨-, -, h_strip⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
      (continuous_ideleAbs_realIdele.measurable.comp measurable_snd)
      (h_complex (z - 1)).hasFiniteIntegral (h_complex (z + 1))
    simpa only [coneMellin, coneMellinIntegrand, ← integral_complex_ofReal, Complex.ofReal_mul]
      using h_strip z (by simp)
  exact ⟨coneSliceSection A targetSplit μ β k v,
    isSchwartzVector_coneSliceSection A targetSplit μ hβ hβ_supp hk hv,
    fun _ hz 𝔠 y g ↦ ramifiedThetaIntegral_cone_eq_mul_of_coneSliceSection
      A targetSplit μ σ hn hβ hβ_supp hk h_line hv hz 𝔠 y g⟩

/-- Let the splittings `A` and `targetSplit` be adapted, the rank of `W` even and `0 < z`, and let `σ`
identify `b ⊕ r` with the index set of `W`. Each Schwartz vector `v` for `(W, V)` has a Schwartz
vector `v'` for `(W', V')` such that the cone integral `cone A targetSplit μ z v'` and `v` have the same theta
integrals over `[U(V)]`, at every adelic point `g` of `U(W)`. This holds for every split tame
character `𝔠` of weight `μ`, that is a character of the norm-one adeles, tamely ramified exactly at
a non-empty set of split places that contains no place together with its conjugate, and for every
standard datum `stdRowDatum σ 𝔠.semilocalChar y` at these places: the function that sends `x` to
`𝔠.semilocalChar⁻¹` of the determinant of the matrix with rows `y` and `x`, ordered by `σ`, if that
matrix is integrally invertible, and to zero otherwise. -/
theorem exists_cone_preserving_ramifiedThetaIntegral [IsBaseAdapted A] [IsBaseAdapted targetSplit] (μ : InfinitePlace E → ℤ)
    {b : Type} (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s t} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
      ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s),
        ramifiedThetaIntegral W V 𝔠 (cone A targetSplit μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
          ramifiedThetaIntegral W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Apply `exists_cone_scaling_ramifiedThetaIntegral` to `(B z)⁻¹ • v`.
  obtain ⟨B, hB, -, h_image⟩ := exists_cone_scaling_ramifiedThetaIntegral A targetSplit μ σ hn
  have hB_ne : (B z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hB z).ne'
  have h_schwartz : IsSchwartzVector ((B z : ℂ)⁻¹ • v) := fun N ↦ by
    simpa only [fockMoment_smul] using ENNReal.mul_ne_top enorm_ne_top (hv N)
  obtain ⟨v', hv', h_cone⟩ := h_image ((B z : ℂ)⁻¹ • v) h_schwartz
  refine ⟨v', hv', fun 𝔠 y g ↦ ?_⟩
  calc _ = B z * ramifiedThetaIntegral W V 𝔠 ((B z : ℂ)⁻¹ • v) (stdRowDatum σ 𝔠.semilocalChar y) g :=
         h_cone z hz 𝔠 y g
    _ = ramifiedThetaIntegral W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
      simp only [← integral_stdKernelForm, map_smul, smul_eq_mul, integral_const_mul,
        mul_inv_cancel_left₀ hB_ne]

end Exchange

end
