module

public import KeyTheorems.PoincareMap.Terms.Contributing.FrameFixers
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.EichlerIsometries

/-!
# Agreement of Bessel characters

Terms with different unipotent characters vanish. When the characters agree, a common frame vector propagates up the two flags and yields a norm-one pair.

For related work, see Friedberg, Poincaré series for GL(n), 1987.
Y. Liu, Relative trace formulae toward Bessel and Fourier–Jacobi periods, 2014.
Furusawa–Shalika, Central critical values of degree four L-functions for GSp(4), Mem. AMS 782, 2003.

## Relation to the literature

Source: new. Agreement of Bessel characters for the terms of the Poincaré map estimate, shown for
this proof; references in the file concern ingredients.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-! ## Terms that do not agree contribute `0` -/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling
open MulAction Matrix Fin Set MeasureTheory
open scoped Classical
open NumberField (InfinitePlace)

/-- Let `a x • x` be a chosen representative of the orbit of `x` under the group `H`. A sum over
`u : H` that is restricted to those `u` for which `u • x` is the representative is a sum over the
stabilizer of the representative, shifted by `a x`. -/
lemma tsum_indicator_smul_eq_tsum_stabilizer {H X : Type*} [Group H] [MulAction H X] {a : X → H}
    (ha : ∀ x : X, a x • x = (Quotient.mk (orbitRel H X) x).out) (f : X → H → ENNReal) (x : X) :
    ∑' u : H, {z : X | z = a z • z}.indicator 1 (u • x) * f (u • x) u =
      ∑' u : stabilizer H (a x • x), f (a x • x) (u * a x) := by
  have h_mem (u : H) : u • a x • x = a (u • a x • x) • u • a x • x ↔ u • a x • x = a x • x := by
    rw [ha (u • a x • x), ← mul_smul, Quotient.sound (s := orbitRel H X) (mem_orbit x _), ← ha]
  calc _ = ∑' u : H, {z : X | z = a z • z}.indicator 1 ((u * a x) • x) *
        f ((u * a x) • x) (u * a x) := ((Equiv.mulRight (a x)).tsum_eq _).symm
    _ = ∑' u : H, (stabilizer H (a x • x) : Set H).indicator
        (fun u : H ↦ f (a x • x) (u * a x)) u :=
      tsum_congr fun u ↦ by simp +contextual [indicator_apply, mul_smul, h_mem]
    _ = _ := (tsum_subtype _ _).symm

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- Let the characters of the rational element `γ` not agree (`¬S.UnipotentCharAgreesOnConjugateIntersection γ`): the character
`S.unipotentChar` takes different values on some rational `u`, `u'` in the Bessel unipotent group
`besselU` with `u γ = γ u'`. For `c` in `S.Classes`, the double cosets
`U(X₀)(E⁺) \ U(X₀)(𝔸_f) / sourceLevel`, `S.classUnipotent c` is a congruence subgroup of the
rational points of `besselU`. Let `Γ` be the stabilizer in it of the coset
`γ · S.classUnipotent c'`, mapped by `S.ratToInf` to the product over the infinite places of the
complex unitary group `𝔰.G₁`. Let `Γ` be discrete and `β` a cutoff for it. Then the kernel
`S.besselKernel side γ y = W(y) ⊗ W(γ⁻¹ y)^*` has integral `0` against `β`; here `W` is the Bessel
function or its cut, according to `side`. -/
lemma integral_besselKernel_eq_zero_of_not_unipotentCharAgreesOnConjugateIntersection {γ : S.G E} (side : FullOrCut)
    (hγ : ¬S.UnipotentCharAgreesOnConjugateIntersection γ) {c c' : S.Classes} {Γ : Subgroup (InfinitePlace E → 𝔰.G₁)}
    (hΓ : Γ = (stabilizer (S.classUnipotent c) (γ : S.G E ⧸ S.classUnipotent c')).map
      (S.ratToInf.domRestrict (S.classUnipotent c))) [DiscreteTopology Γ]
    {β : (InfinitePlace E → 𝔰.G₁) → ENNReal} (hβ : IsCutoff (H := Γ) Measure.count β) :
    ∫ y : InfinitePlace E → 𝔰.G₁, (β y).toReal • S.besselKernel side γ y = 0 := by
  -- The kernel is invariant under `Γ`, so this is its integral over the quotient by `Γ`; and some
  -- `u` twists the kernel by a scalar `≠ 1`.
  obtain ⟨u, hu, u', hu', h_comm, h_ne⟩ : ∃ u ∈ besselU, ∃ u' ∈ besselU, u * γ = γ * u' ∧
      S.unipotentChar (S.ratToFin u) ≠ S.unipotentChar (S.ratToFin u') := by
    simpa [UnipotentCharAgreesOnConjugateIntersection] using hγ
  have h_inv (g : Γ) (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel side γ (g • y) = S.besselKernel side γ y := by
    subst hΓ
    obtain ⟨_, k, hk, rfl⟩ := g
    have h_conj : γ⁻¹ * (k * γ) ∈ S.classUnipotent c' := QuotientGroup.eq.1 hk.symm
    have h_shift : S.besselFn side ((S.ratToInf γ)⁻¹ * (S.ratToInf k * y)) =
        S.besselFn side ((S.ratToInf γ)⁻¹ * y) := by
      simpa [mul_assoc] using besselFn_mul_of_mem_classUnipotent ⟨_, h_conj⟩ ((S.ratToInf γ)⁻¹ * y)
    simp [besselKernel, besselFn_mul_of_mem_classUnipotent k, h_shift]
  have h_twist (y : InfinitePlace E → 𝔰.G₁) : S.besselKernel side γ (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
    rw [← besselKernel_besselU_mul hu hu', mul_inv_eq_of_eq_mul h_comm]
  rw [← hβ.integral_orbitMeasure h_inv]
  exact integral_quotMeasure_eq_zero_of_twist volume (fun g hg ↦ h_inv ⟨g, hg⟩)
    continuous_besselKernel (by simp [unipotentChar]) (mt eq_of_inv_mul_eq_one h_ne) h_twist

private lemma mk_subgroup_mul_coset {G : Type*} [Group G] {H K : Subgroup G} (u : H) (g : G) :
    (QuotientGroup.mk ((u : G) * g) : G ⧸ K) = u • (QuotientGroup.mk g : G ⧸ K) := rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- Let `E` contain a primitive root of unity of order `5040`, let the filling data satisfy the
standing hypotheses `S.HasLevelAndSizeBounds`, and let `T` be a set of rational elements that is stable under
multiplication by the unipotent group `besselU` on both sides. Suppose that no `γ` in `T` has
agreeing characters: for each `γ` in `T` the character `S.unipotentChar` takes different values on
some rational `u`, `u'` in `besselU` with `u γ = γ u'`. Then `S.amplitudeSum side T c s c' = 0`.
This is the sum of the amplitudes of the `γ` in `T` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, where `h_c`, `h_c'` represent the classes `c`, `c'`. -/
lemma amplitudeSum_eq_zero_of_not_unipotentCharAgreesOnConjugateIntersection [HasPrimitiveRoot5040 E]
    [S.HasLevelAndSizeBounds] {side : FullOrCut} {T : Set (S.G E)}
    (hT : S.IsStable T) (h_not_agree : ∀ γ ∈ T, ¬S.UnipotentCharAgreesOnConjugateIntersection γ)
    (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) : S.amplitudeSum side T c s c' = 0 := by
  -- The sum may be computed with any weight of sum `1` on the orbits of
  -- `S.classUnipotent c × S.classUnipotent c'`. Take one adapted to the stabilizers of the cosets
  -- `γ · S.classUnipotent c'`; then the term of each `γ` is a multiple of an integral that
  -- vanishes. `φ x` is a cutoff for the stabilizer of the coset `x` acting at the infinite places.
  let Γ (x : S.G E ⧸ S.classUnipotent c') : Subgroup (InfinitePlace E → 𝔰.G₁) :=
    (stabilizer (S.classUnipotent c) x).map (S.ratToInf.domRestrict (S.classUnipotent c))
  have h_cutoff (x : S.G E ⧸ S.classUnipotent c') : ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      Measurable β ∧ (∀ y, ∑' u : stabilizer (S.classUnipotent c) x, β (S.ratToInf u * y) = 1) ∧
        DiscreteTopology (Γ x) ∧ IsCutoff (H := Γ x) Measure.count β :=
    S.exists_cutoff_classUnipotent (stabilizer (S.classUnipotent c) x)
  choose φ hφ_meas hφ_sum h_discrete hφ_cutoff using h_cutoff
  -- `a x • x` is a chosen representative of the orbit of the coset `x` under `S.classUnipotent c`.
  have h_rep (x : S.G E ⧸ S.classUnipotent c') : ∃ u : S.classUnipotent c,
      u • x = (Quotient.mk (orbitRel (S.classUnipotent c) (S.G E ⧸ S.classUnipotent c')) x).out :=
    Quotient.mk_out (s := orbitRel (S.classUnipotent c) (S.G E ⧸ S.classUnipotent c')) x
  choose a ha using h_rep
  let reps : Set (S.G E ⧸ S.classUnipotent c') := {x | x = a x • x}
  let wt (γ : S.G E) : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
    (S.classCutoff c' (S.ratToInf γ)⁻¹ * reps.indicator 1 γ) • φ γ
  have h_wt (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnipotent c × S.classUnipotent c',
        wt (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    let x : S.G E ⧸ S.classUnipotent c' := γ
    calc _ = ∑' u : S.classUnipotent c, reps.indicator 1 (u • x) * φ (u • x)
           (S.ratToInf u * y) := by
          simp [wt, x, tsum_classCutoff_eq_one, mk_subgroup_mul_coset, ENNReal.tsum_prod',
            ENNReal.tsum_mul_right]
      _ = ∑' u : stabilizer (S.classUnipotent c) (a x • x),
            φ (a x • x) (S.ratToInf (u * a x : S.classUnipotent c) * y) :=
          tsum_indicator_smul_eq_tsum_stabilizer ha (fun z u ↦ φ z (S.ratToInf u * y)) x
      _ = 1 := by
          simpa only [Subgroup.coe_mul, map_mul, mul_assoc]
            using hφ_sum (a x • x) (S.ratToInf (a x) * y)
  have h_wt_meas (γ : S.G E) : Measurable (wt γ) := (hφ_meas γ).const_smul _
  obtain ⟨h_hasSum, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := side) hT c s c' wt (fun γ _ ↦ h_wt γ) h_wt_meas
  refine h_hasSum.unique (hasSum_zero.congr_fun ?_)
  rintro ⟨γ, hγ, -⟩
  have h_zero : ∫ y : InfinitePlace E → 𝔰.G₁, (φ γ y).toReal • S.besselKernel side γ y = 0 :=
    integral_besselKernel_eq_zero_of_not_unipotentCharAgreesOnConjugateIntersection side (h_not_agree γ hγ) rfl (hφ_cutoff γ)
  simp [wt, mul_smul, integral_smul, h_zero]

end PoincareMap.BesselSeriesData

/-!
## Moving common vectors up the flags over `E`

Here `f = frameImage 1` is the frame `(e₁, …, e_ϱ, z)` and `γ f = frameImage γ` its image under the
rational element `γ`. The predicate `HasCommonFrameLeadingCoeffsAt γ` is `PairOccursInColumnsAt` for these two
matrices.
-/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling
open Matrix Fin Set
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {γ : S.G E}

/-- One step up the flags of the frame `f = (e₁, …, e_ϱ, z)`, the basis vectors at the indices
`𝔰.besselFrame`, and of its image `γ f`. Let the characters of the rational element `γ` agree:
`S.unipotentChar` takes equal values on rational `u`, `u'` in the unipotent group `besselU` with
`u γ = γ u'`. Suppose that `f x = γ f y` for coordinates `x`, `y` that vanish above `j` and equal
`μ`, `μ'` at `j`. Then `f x' = γ f y'` for some `x'`, `y'` that vanish above `j + 1` and equal `μ`,
`μ'` at `j + 1`. -/
lemma hasCommonFrameLeadingCoeffsAt_succ (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {μ μ' : E} (j : Fin 𝔰.ϱ)
    (h_occurs : HasCommonFrameLeadingCoeffsAt γ μ μ' j.castSucc) : HasCommonFrameLeadingCoeffsAt γ μ μ' j.succ := by
  obtain ⟨x, y, hxy, rfl, rfl, h_above⟩ := h_occurs
  have hx : ∀ b ≥ j.succ, x b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).1
  have hy : ∀ b ≥ j.succ, y b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).2
  -- It suffices that every form `m` that kills `f b` and `γ f b` for `b ≤ j` takes the same value
  -- on `μ f (j + 1)` and `μ' γ f (j + 1)`. These values are sums over the shifted coordinates.
  refine pairOccursInColumnsAt_of_forall_mul_vecMul_eq fun m hm hm' ↦ ?_
  rw [← dotProduct_cons_zero_init hm hx, ← dotProduct_cons_zero_init hm' hy]
  -- Two elements of `E` are equal once `ψf` agrees on all their multiples by `t : E`.
  refine (algebraMap E (𝔸f E)).injective (eq_of_forall_ψf_mul_eq
    (denseRange_algebraMap_finAdele.eq fun t ↦ ?_))
  -- `v` represents the form `m ᵥ* γ`, so `γ *ᵥ v` represents `m`.
  let v := hermitianRowVector S.ratGram (m ᵥ* γ)
  have hv : star v ᵥ* S.ratGram = m ᵥ* γ := hermitianRowVector_spec S.ratGram (m ᵥ* γ)
  have hγv : star (γ *ᵥ v) ᵥ* S.ratGram = m ᵥ* 1 := by
    rw [star_mulVec, vecMul_vecMul, ← U.form_mul_inv_eq, ← vecMul_vecMul, hv]
    simp
  -- The Eichler maps `u` along `r • x` and `w` along `r • y` lie in `besselU`; the factor `r`
  -- cancels the constants in the character. As `x`, `y` give the same vector, `u * γ = γ * w`.
  let r : E := S.M * S.deltaE * -t
  let u : S.G E := frameEichler (v := γ *ᵥ v) j.succ x r hx (fun b hb ↦ by
    rw [hγv]
    exact hm b hb)
  obtain ⟨hu, hu_sum, hu_eichler⟩ := frameEichler_spec j.succ x r hγv hx hm
  let w : S.G E := frameEichler (v := v) j.succ y r hy (fun b hb ↦ by
    rw [hv]
    exact hm' b hb)
  obtain ⟨hw, hw_sum, hw_eichler⟩ := frameEichler_spec j.succ y r hv hy hm'
  change u.val.val = _ at hu_eichler
  change w.val.val = _ at hw_eichler
  have h_comm : u * γ = γ * w := by
    ext : 2
    simp [hu_eichler, hw_eichler, hxy, ext_iff_mulVec, U.form_mulVec_mulVec, ← mulVec_mulVec,
      frameImage_mulVec γ.val.val, eichlerMap_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
  -- So the agreement of the characters at `u` and `w` is the claim.
  have coeHom_apply (c : Circle) : Circle.coeHom c = c := rfl
  have h_char (z : S.G E) (d : E) (hz : simpleRootSum z = r * d) :
      S.unipotentChar (S.ratToFin z) = ψf E (algebraMap E (𝔸f E) t * algebraMap E (𝔸f E) d) := by
    simp [hz, r, unipotentChar, ideleM, selfDualChar, ratToFin, simpleRootSum_adelicToFin,
      ← map_mul, mul_assoc, Nat.Prime.ne_zero, coeHom_apply]
  exact Circle.ext ((h_char u _ hu_sum).symm.trans
    ((h_agree u hu w hw h_comm).trans (h_char w _ hw_sum)))

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, they are the coefficients of a common vector at every index
`l ≥ j`. -/
lemma UnipotentCharAgreesOnConjugateIntersection.hasCommonFrameLeadingCoeffsAt_mono
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {μ μ' : E}
    {j l : Fin (𝔰.ϱ + 1)} (h_occurs : HasCommonFrameLeadingCoeffsAt γ μ μ' j) (hjl : j ≤ l) :
    HasCommonFrameLeadingCoeffsAt γ μ μ' l :=
  PairOccursInColumnsAt.of_le (hasCommonFrameLeadingCoeffsAt_succ h_agree) h_occurs hjl

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, then `μ μ̄ = μ' μ̄'`. -/
lemma UnipotentCharAgreesOnConjugateIntersection.mul_star_eq_of_hasCommonFrameLeadingCoeffsAt
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {μ μ' : E}
    {j : Fin (𝔰.ϱ + 1)} (h_occurs : HasCommonFrameLeadingCoeffsAt γ μ μ' j) :
    μ * star μ = μ' * star μ' := by
  -- The vector at the last index has norm `-N μ μ̄` in one frame and `-N μ' μ̄'` in the other.
  obtain ⟨x, y, hxy, rfl, rfl, -⟩ : HasCommonFrameLeadingCoeffsAt γ μ μ' 𝔰.top :=
    h_agree.hasCommonFrameLeadingCoeffsAt_mono h_occurs j.le_last
  rw [mul_comm, star_mul_last_eq_of_frameImage_eq hxy, mul_comm]

/-- Let the characters of `γ` agree, and let a common vector, with coordinates `x` in the frame `f`
and `y` in `γ f`, have the top index `j` (the least index above which `x` and `y` vanish). Then
`x j` and `y j` have the same norm. -/
lemma UnipotentCharAgreesOnConjugateIntersection.mul_star_eq_of_isLastSupportIndexOfPair
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y)
    (h_top : IsLastSupportIndexOfPair x y j) : x j * star (x j) = y j * star (y j) :=
  h_agree.mul_star_eq_of_hasCommonFrameLeadingCoeffsAt ⟨x, y, hxy, rfl, rfl, h_top.1⟩

/-- Let `γ` satisfy `S.UnipotentCharAgreesOnConjugateIntersection γ`. Let `x ≠ 0` and `y` be the coordinates of one vector in the
frames `frameImage 1` and `frameImage γ`, with top index `j`. Then `x j * star (x j) ≠ 0`. -/
lemma UnipotentCharAgreesOnConjugateIntersection.mul_star_ne_zero_of_isLastSupportIndexOfPair
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsLastSupportIndexOfPair x y j) : x j * star (x j) ≠ 0 := by
  obtain hxj | hyj : x j ≠ 0 ∨ y j ≠ 0 := h_top.ne_zero_or_ne_zero hx
  · exact mul_ne_zero hxj (star_ne_zero.2 hxj)
  · rw [h_agree.mul_star_eq_of_isLastSupportIndexOfPair hxy h_top]
    exact mul_ne_zero hyj (star_ne_zero.2 hyj)

end PoincareMap.BesselSeriesData

/-! ## The cell rank of a term whose characters agree -/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling
open Matrix Fin Set
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {γ : S.G E}

/-- Let the characters of `γ` agree, and let `j` be the least index from which on one pair `(ζ, 1)`
with `ζ ζ̄ = 1` occurs as the coefficients of a common vector at all indices. Then a nonzero common
vector, with coordinates `x` in the frame `f` and `y` in `γ f`, has nonzero coordinates in both
frames at some index `l ≥ j`. -/
lemma UnipotentCharAgreesOnConjugateIntersection.lastNonzeroIndexOfPair_common
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {j : ℕ}
    (h_least : IsLeast {i : ℕ | HasNormOneCommonFrameTail i γ} j) {x y : Fin (𝔰.ϱ + 1) → E}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) :
    let l := lastNonzeroIndexOfPair x y
    j ≤ l.val ∧ x l ≠ 0 ∧ y l ≠ 0 := by
  -- Let `l` be the top index of the vector. Scale the pair at `l` to `(ζ, 1)`; it occurs at all
  -- higher indices.
  let l := lastNonzeroIndexOfPair x y
  have h_top : IsLastSupportIndexOfPair x y l := lastNonzeroIndexOfPair_spec x y
  have h_norm : x l * star (x l) = y l * star (y l) := h_agree.mul_star_eq_of_isLastSupportIndexOfPair hxy h_top
  have h_ne : x l * star (x l) ≠ 0 := h_agree.mul_star_ne_zero_of_isLastSupportIndexOfPair hxy hx h_top
  have hyl : y l ≠ 0 := left_ne_zero_of_mul (h_norm.symm.trans_ne h_ne)
  let ζ : E := (y l)⁻¹ * x l
  have h_pair : HasCommonFrameLeadingCoeffsAt γ ζ 1 l :=
    ⟨(y l)⁻¹ • x, (y l)⁻¹ • y, by rw [mulVec_smul, mulVec_smul, hxy], rfl,
      inv_mul_cancel₀ hyl, fun b hb ↦ by simp [h_top.1 b hb]⟩
  have hζ : ζ * star ζ = 1 := by simpa using h_agree.mul_star_eq_of_hasCommonFrameLeadingCoeffsAt h_pair
  have h_from : HasNormOneCommonFrameTail l.val γ :=
    ⟨ζ, hζ, fun _ ha ↦ h_agree.hasCommonFrameLeadingCoeffsAt_mono h_pair ha⟩
  exact ⟨h_least.2 h_from, left_ne_zero_of_mul h_ne, hyl⟩

/-- Let the characters of `γ` agree: `S.unipotentChar` takes equal values on rational unipotent `u`,
`u'` with `u γ = γ u'`. Let `f = (e₁, …, e_ϱ, z)` be the frame. Let `j` be the least index such that
one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs as the coefficients of a vector common to the flags of `f`
and of `γ f` at all indices from `j` on. The matrix `S.frameProducts γ` has the entries
`h(f_a, γ f_b)`, where `h` is the hermitian form of the space, with Gram matrix `S.ratGram`. If
`j ≤ 𝔰.ϱ`, the leading minor of order `j` of this matrix is nonzero. -/
lemma UnipotentCharAgreesOnConjugateIntersection.leadingMinor_ne_zero
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) {j : Fin (𝔰.ϱ + 2)}
    (h_least : IsLeast {i : ℕ | HasNormOneCommonFrameTail i γ} j.val) (hj : j.val ≤ 𝔰.ϱ) :
    leadingMinor (S.frameProducts γ) j ≠ 0 := by
  -- Otherwise some `y ≠ 0` vanishes from `j` on and is killed by the first `j` rows.
  intro h_det
  obtain ⟨y, hy_ne, hy⟩ : ∃ y ≠ 0, paddedLeadingRows j (S.frameProducts γ) *ᵥ y = 0 :=
    exists_mulVec_eq_zero_iff.2 (det_paddedLeadingRows.trans h_det)
  have h_rows (a : Fin (𝔰.ϱ + 1)) (ha : a.val < j.val) : (S.frameProducts γ *ᵥ y) a = 0 := by
    simpa [paddedLeadingRows, ha, mulVec, dotProduct] using congrFun hy a
  have h_above (a : Fin (𝔰.ϱ + 1)) (ha : j.val ≤ a.val) : y a = 0 := by
    simpa [paddedLeadingRows, ha.not_gt, mulVec, dotProduct] using congrFun hy a
  -- The remaining rows kill `y` too. For any `w`, some vector shared by `f` and `γ⁻¹ f` has the
  -- coordinates `star w` from `j` on; its pairing with `y` is a multiple of `y 𝔰.top = 0`.
  have h_products : S.frameProducts γ *ᵥ y = 0 := by
    refine dotProduct_eq_zero _ fun w ↦ ?_
    obtain ⟨Y, X, hX, hYX⟩ := exists_frameImage_eq_of_hasNormOneCommonFrameTail h_least.1.inv (star w)
    have h_pair : star X ⬝ᵥ S.frameProducts γ *ᵥ y = -(S.N * star (Y 𝔰.top) * y 𝔰.top) := by
      simpa [star_mulVec_dotProduct] using
        congrArg (star · ⬝ᵥ y) (frameProducts_mulVec_of_frameImage_eq hYX)
    rw [h_above 𝔰.top hj, mul_zero, neg_zero] at h_pair
    rw [← h_pair, dotProduct_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ha | ha := lt_or_ge a.val j.val
    · simp [h_rows a ha]
    · simp [hX a ha]
  -- So `γ f y` lies in the span of the frame `f`, although `y` vanishes from `j` on.
  let x := standardFrameCoordsOfMovedFrame γ y
  have hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y := standardFrameCoordsOfMovedFrame_spec h_products
  have hx : x ≠ 0 := by
    intro hx
    exact hy_ne (frameImage_mulVec_eq_zero_iff.1 (by simpa [hx] using hxy.symm))
  let l := lastNonzeroIndexOfPair x y
  obtain ⟨hl, -, hyl⟩ := h_agree.lastNonzeroIndexOfPair_common h_least hxy hx
  exact hyl (h_above l hl)

/-- The least index from which the two frame flags share a norm-one pair at every level. -/
noncomputable def firstNormOnePairIndex (γ : S.G E) : Fin (𝔰.ϱ + 2) :=
  letI := Classical.propDecidable
  let h_empty : HasNormOneCommonFrameTail (𝔰.ϱ + 1) γ :=
    ⟨1, by simp, fun a ha ↦ absurd a.isLt ha.not_gt⟩
  let h_exists : ∃ j : ℕ, HasNormOneCommonFrameTail j γ := ⟨_, h_empty⟩
  ⟨Nat.find h_exists, (Nat.find_le h_empty).trans_lt (Nat.lt_succ_self (𝔰.ϱ + 1))⟩

/-- Let the characters of `γ` agree, and let `S.termDisc γ = 0`, which says that the spans of the
frame `f` and of `γ f` share a nonzero vector. Then `γ` has a cell rank `j`. That is, for one `ζ`
with `ζ ζ̄ = 1` the flags of `f` and of `γ f` share a vector with coefficients `ζ`, `1` at each
index from `j` on; the leading minor of order `j` of the matrix `S.frameProducts γ` of hermitian
products `h(f_a, γ f_b)` is nonzero; and `j ≤ ϱ`. -/
lemma UnipotentCharAgreesOnConjugateIntersection.firstNormOnePairIndex_spec
    (h_agree : S.UnipotentCharAgreesOnConjugateIntersection γ) (h_disc : S.termDisc γ = 0) :
    S.HasCellRank (firstNormOnePairIndex γ) γ := by
  classical
  -- Take the least index `j` from which a norm-one pair occurs; the condition from `ϱ + 1` on is
  -- empty, as no index reaches it.
  have h_empty : HasNormOneCommonFrameTail (𝔰.ϱ + 1) γ :=
    ⟨1, by simp, fun a ha ↦ absurd a.isLt ha.not_gt⟩
  let j := firstNormOnePairIndex γ
  have h_least : IsLeast {i : ℕ | HasNormOneCommonFrameTail i γ} j.val := by
    change IsLeast _ (Nat.find (show ∃ i : ℕ, HasNormOneCommonFrameTail i γ from ⟨_, h_empty⟩))
    exact Nat.isLeast_find ⟨_, h_empty⟩
  -- The two frames share a nonzero vector, so `j ≤ ϱ`.
  obtain ⟨x, y, hy, hxy⟩ := termDisc_eq_zero_iff_exists.1 h_disc
  have hx : x ≠ 0 := fun h ↦ hy (frameImage_mulVec_eq_zero_iff.1 (by rw [← hxy, h, mulVec_zero]))
  let l := lastNonzeroIndexOfPair x y
  obtain ⟨hl, -⟩ := h_agree.lastNonzeroIndexOfPair_common h_least hxy hx
  have hj : j.val ≤ 𝔰.ϱ := hl.trans l.is_le
  refine ⟨h_least.1, h_agree.leadingMinor_ne_zero h_least hj, ?_⟩
  change 𝔰.ϱ < j.val ↔ S.termDisc γ ≠ 0
  simp [hj, h_disc]

end PoincareMap.BesselSeriesData

end
