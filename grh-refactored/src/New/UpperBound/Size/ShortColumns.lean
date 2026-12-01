module

public import Lib.CM.FormalGroup.PrimeNotation
public import New.NumberTheory.Size.LocalPrimeSums
public import New.AutomorphicForm.ShortForms
public import New.AutomorphicForm.RamifiedSourceForms.RamificationProjection

/-!
# Short spanning forms and upper-bound exponents

The local exponents record the contribution of good primes and the loss from collisions. Bounds on the ramifying operator and its kernel control a short spanning family for ramified source forms.
-/

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P) (p : ℕ)

/-- The divisibility asked of the chain of m lifts at p: gain(p) = m(∑_τ s_p(a, τ) + k F(p)). The
sum runs over the a-places τ (`New.Data.aPlaces`, the infinite places of class 1 modulo q₀), s_p is
`New.Data.localPrimeSum` p and F(p) is `New.Data.localPrimeSumTotal` p. -/
def gain : ℝ := D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in the quadratic field of the character χ_K = `New.chiK`. -/
abbrev IsSmallNonsplit : Prop := p < D.x₁ ∧ chiK P.d p ≠ 1

/-- The number m of lifts divides p − 1 (truncated at 0) or p + 1; for a prime p, this says
p ≡ ±1 modulo m. -/
def IsPlusMinusOneModLifts : Prop := D.m ∣ p - 1 ∨ D.m ∣ p + 1

open scoped Classical in
/-- The unit of the allowed losses at a non-split p < x₁: f a (log b)²/p, times m if p ≡ ±1 modulo
m. -/
def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

/-- The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1). -/
def ceilLogLifts : ℕ := p.clog D.m

/-- The natural number ν_p = 𝔯f(n_m + 𝔯), with 𝔯 = `New.Data.ceilLogLifts` p and f the number of
infinite places of E. Here n_j = k + j(t + 1) (`New.Data.n`) is the rank of the space X_j of stage
j, and m is the number of lifts. -/
def transferExponent : ℕ := D.ceilLogLifts p * D.f * (D.n D.m + D.ceilLogLifts p)

/-- The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E. -/
def collisionExponent : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

/-- The order o₀ in (ℤ/q₀)^× of the class of the infinite place named by −p
(`New.Data.placeOfInt`). The places form the group (ℤ/q₁)^×, where q₁ = q₀ · `New.towerDeg` s and
s = `D.towerExp`, and `New.Parameters.placeClass` reduces modulo the divisor q₀ of q₁. For p prime
to q₀, o₀ is the order of −p in (ℤ/q₀)^×. -/
def o₀ : ℕ := orderOf (P.placeClass ⟨towerDeg D.towerExp, rfl⟩ (D.placeOfInt (-p)))

/-- p is exceptional if χ_K(p) = −1, p is not ±1 modulo the number m of lifts, and the order
o₀ = `New.Data.o₀` p is odd and at most 𝔯 = `New.Data.ceilLogLifts` p. Then, for e = o₀, the
infinite place named by −p^e is an a-place. -/
def IsExceptional : Prop :=
  chiK P.d p = -1 ∧ ¬D.IsPlusMinusOneModLifts p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogLifts p

/-- A collision outside ev: e lies in I_p = `New.positivePartnerExponents`, and both τ and its
product with the place named by −p^e are a-places not in ev. -/
def IsCollision (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces \ ev

open scoped Classical in
/-- The sum of a/p^e over all pairs (τ, e) that are collisions outside ev
(`New.Data.IsCollision`). -/
def collisionSum (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

end New.Data

namespace New

open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- Let G_f = `Gf E n` be the unitary group of the form ∑ xᵢx̄ᵢ over the finite adeles of the CM
field E, and φ an algebraic form on G_f of weight (κ, e): at the infinite place τ the Young diagram
has κ τ h columns of height h, and e τ is the power of the determinant. Let φ be B-short, and let
k ∈ G_f have integral entries (`New.stdLevel`). Then φ minus its right translate by k is
4B-short. -/
lemma IsShort.sub_translate {B : ℝ} {k : Gf E n} {φ : AlgForm n κ e} (hφ : IsShort B φ)
    (hk : k ∈ stdLevel E n) :
    IsShort (4 * B) (φ - algFormRep κ e k φ) := by
  obtain ⟨h_int, h_norm⟩ := hφ
  refine ⟨fun p _ _ ↦ ?_, fun σ g ↦ ?_⟩
  · -- The integral forms are a module, and the gauge is unchanged under g ↦ g * k.
    have translate_int : GaugeLe 1 1 (algFormRep κ e k φ) :=
      fun g ↦ by simpa [weylGauge_mul_of_mem_integralAbove, stdLevel_le_localLevel hk] using h_int p
                   (g * k)
    have h_sub : φ - algFormRep κ e k φ ∈ IntegralFormAt (p := p) ⊤ 1 :=
      sub_mem (Submodule.mem_inf.2 ⟨mem_top, h_int p⟩)
        (Submodule.mem_inf.2 ⟨mem_top, translate_int⟩)
    exact (Submodule.mem_inf.1 h_sub).2
  · -- Parallelogram law: `‖a - b‖² = 2 ‖a‖² + 2 ‖b‖² - ‖a + b‖² ≤ 4 B`.
    have parallelogram :
        weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) + weylNormSq (σ ∘ (φ.val g + φ.val (g * k))) =
          2 * weylNormSq (σ ∘ φ.val g) + 2 * weylNormSq (σ ∘ φ.val (g * k)) := by
      simp [weylNormSq, mulVec_sub, mulVec_add]
      ring
    change weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) ≤ 4 * B
    linarith [h_norm σ g, h_norm σ (g * k), weylNormSq_nonneg (σ ∘ (φ.val g + φ.val (g * k)))]

/-- Sum of the first `r` geometric sums in the operator. -/
noncomputable def orbitPartialSums {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (r : ℕ) : Module.End ℂ V :=
  ∑ i ∈ range r, ∑ k ∈ range i, T ^ k

/-- A primitive for the cyclic difference `1 - T` on mean-zero vectors. -/
noncomputable def orbitPrimitive {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (r : ℕ) (φ : V) : V := (r : ℂ)⁻¹ • orbitPartialSums T r φ

/-- Let `T` be an endomorphism of a complex vector space with `T ^ r = 1`, where `r ≠ 0`. The
vectors `T ^ i φ`, `0 ≤ i < r`, have sum `0` if and only if `φ = ψ - T ψ` for the explicit
primitive `ψ`. -/
lemma orbitPrimitive_spec {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {r : ℕ} (hr : (r : ℂ) ≠ 0) (hT : T ^ r = 1) (φ : V) :
    ∑ i ∈ range r, (T ^ i) φ = 0 ↔ φ = orbitPrimitive T r φ - T (orbitPrimitive T r φ) := by
  rw [← LinearMap.sum_apply]
  constructor
  · intro h_sum
    -- The operator `r - ∑ T ^ i` is the scalar `r` on `φ`, and `1 - T` divides it.
    let S := orbitPartialSums T r
    have hS : ∑ i ∈ range r, (1 - T ^ i) = (1 - T) * S := by
      unfold S orbitPartialSums
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_neg_geom_sum T i).symm
    have h_scalar : (r : ℂ) • φ = S φ - T (S φ) :=
      calc
        (r : ℂ) • φ = (∑ i ∈ range r, (1 - T ^ i)) φ := by simp [h_sum, Nat.cast_smul_eq_nsmul]
        _ = S φ - T (S φ) := by simp [hS]
    change φ = (r : ℂ)⁻¹ • S φ - T ((r : ℂ)⁻¹ • S φ)
    rw [map_smul, ← smul_sub, ← h_scalar, inv_smul_smul₀ hr]
  · intro heq
    let ψ := orbitPrimitive T r φ
    calc
      (∑ i ∈ range r, T ^ i) φ = (∑ i ∈ range r, T ^ i) (ψ - T ψ) := congrArg _ heq
      _ = ((∑ i ∈ range r, T ^ i) * (1 - T)) ψ := by simp
      _ = 0 := by rw [geom_sum_mul_neg, hT, sub_self, LinearMap.zero_apply]

/-- If a set `S` spans a vector space and an endomorphism `f` with image `W` maps `S` into `T`,
then the elements of `W` that lie in `T` span `W`. -/
lemma span_setOf_mem_eq_top_of_eq_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {W : Submodule ℂ V} (hW : W = f.range) {S T : Set V}
    (hS : span ℂ S = ⊤) (h_maps : Set.MapsTo f S T) :
    span ℂ {φ : W | φ.val ∈ T} = ⊤ := by
  subst hW
  have h_image : span ℂ (f.rangeRestrict '' S) = ⊤ := by
    rw [span_image, hS, Submodule.map_top, LinearMap.range_rangeRestrict]
  refine eq_top_mono (span_mono ?_) h_image
  rintro _ ⟨φ, hφ, rfl⟩
  exact h_maps hφ

namespace Data

open Representation Module Valued Subgroup

/-- Cyclic primitive of a form at the chosen scaling generator. -/
noncomputable def scalingPrimitive {P : Parameters} (D : Data P) {j : ℕ} (w : D.piNPlaces)
    (φ : D.LevelFormX j) :
    D.LevelFormX j :=
  orbitPrimitive (algFormCentralRep (D.scalingGenerator w)) (D.N - 1) φ

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, prime `N = D.N` and
integer `π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The finite adelic
unitary group of `X_j` acts by right translation (`algFormRep`) on the algebraic forms whose weight
at each infinite place `τ` has `D.columnCount τ h` columns of height `h` and last entry
`D.lastEntry j τ`. Let `φ` lie in the subspace (`levelSpace`) fixed by the level `D.levelX j`. The
finite idele `z_w = D.scalingGenerator w` is `1` off `w` and its conjugate, has order `N - 1` modulo
`w`, and acts through its scalar matrix (`scalarFin`). The translates of `φ` by `z_w ^ i`,
`0 ≤ i < N - 1`, have sum `0` if and only if `φ = ψ - z_w ψ` for a form `ψ` of the same weight and
level. -/
theorem scalingPrimitive_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (φ : D.LevelFormX j) :
    ∑ i ∈ range (D.N - 1), algFormRep D.columnCount (D.lastEntry j)
        (scalarFin (D.X j) (D.scalingGenerator w) ^ i) φ.val = 0 ↔
      φ.val = (D.scalingPrimitive w φ).val - algFormRep D.columnCount (D.lastEntry j)
          (scalarFin (D.X j) (D.scalingGenerator w)) (D.scalingPrimitive w φ).val := by
  -- The operator `T` of `z_w` on the forms of this level has `T ^ (N - 1) = 1`.
  let T : End ℂ (D.LevelFormX j) :=
    algFormCentralRep (D.scalingGenerator w)
  have h_iff := orbitPrimitive_spec (T := T) D.cast_N_sub_one_ne_zero
    (D.algFormCentralRep_scalingGenerator_pow w) φ
  simpa only [scalingPrimitive, T, Subtype.ext_iff, Submodule.coe_sum, Submodule.coe_sub,
    Submodule.coe_zero, ← map_pow, coe_algFormCentralRep_apply] using h_iff

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
The source forms `D.SourceForm` are the algebraic forms on the unitary group of `X_0`, of the weight
of `X_0`, fixed by the level `D.levelX 0`. For a prime `u` dividing `π` the chosen scaling
`z_u = D.scalingGenerator u` acts on them by right translation by its scalar matrix. Let `φ` be a
ramified source form: for each `u` its translates by `z_u ^ i`, `0 ≤ i < N - 1`, have sum `0`. Then
for each prime `w` dividing `π` there is a source form `ψ` with `φ = ψ - z_w ψ`. -/
lemma scalingPrimitive_spec {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {φ : D.SourceForm} (hφ : φ ∈ D.RamifiedSourceForm) :
    φ.val = (D.scalingPrimitive w φ).val - algFormRep D.columnCount (D.lastEntry 0)
        (scalarFin (D.X 0) (D.scalingGenerator w)) (D.scalingPrimitive w φ).val := by
  have h_sum : (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
    (Submodule.mem_iInf _).1 (D.ramifiedSourceForm_eq_iInf_ker ▸ hφ) w
  refine (D.scalingPrimitive_iff w φ).1 ?_
  simpa only [Subtype.ext_iff, LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_zero,
    ← map_pow, coe_centralRep_apply] using h_sum

/-- At each infinite place `τ`, the sum over heights `h` below the rank of `X_0` of
`h * D.columnCount τ h` is at most `a = D.a`. Here `D.columnCount τ h` counts the columns of height
`h` in the Young diagram of the weight of `D`. So that diagram has at most `a` boxes in those
columns. -/
lemma sum_height_mul_columnCount_le {P : Parameters} (D : Data P) (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card (D.X 0)), h * D.columnCount τ h ≤ D.a := by
  -- The rank is `k`, and below height `k` only columns of height `1` occur, at most `a` of them.
  have h_zero (h : ℕ) (h_lt : h ∈ range D.k) (h_ne : h ≠ 1) : h * D.columnCount τ h = 0 := by
    grind [columnCount]
  rw [card_X, Data.n_apply_zero, sum_eq_ite 1 h_zero]
  grind [columnCount]

/-- If the source form `φ` is `B`-short, then `D.ramifyingOp s φ`, its image under the product of
the operators `1 - z_w` over `w ∈ s`, with `z_w = D.scalingGenerator w` acting by its scalar matrix,
is `4 ^ #s * B`-short. -/
lemma isShort_ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) {B : ℝ}
    {φ : D.SourceForm} (hφ : IsShort B φ.val) :
    IsShort (4 ^ #s * B) (D.ramifyingOp s φ).val := by
  induction s using cons_induction with
  | empty => simpa [ramifyingOp_empty] using hφ
  | cons w s hw ih =>
    rw [card_cons, pow_succ', mul_assoc]
    simpa [ramifyingOp_cons, coe_centralRep_apply] using
      ih.sub_translate (mem_of_le_of_mem inf_le_left
        (D.scalarFin_scalingGenerator_mem_maxCompactAt w (D.X 0)))

/-- For admissible data `D` (`New.Data`), let `f = D.f` be the number of infinite places of the
field `D.E`, let `x` and `b` be the scales of `D` and `a = x b`, so that
`D.errorUnit = f a (log b)³`. The source forms are spanned by those that are `B`-short for
`B = exp D.errorUnit / 4 ^ f`: their values are `p`-adically integral for every `p`, and all
conjugates of the values have squared norm at most `B`. -/
lemma span_isShort_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.SourceForm | IsShort (D.errorUnit.exp / 4 ^ D.f) φ.val} = ⊤ := by
  have h_boxes : boxes D.columnCount (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦ D.sum_height_mul_columnCount_le τ
  -- The base in `h_bound` is `shortBasisConst` for the rank `D.k` of `X_0` and the natural number
  -- `D.q₁ * P.d`, which lies in the different of `E`; `D.errorUnit` bounds its logarithm.
  have h_const : (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) =
      6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 := by
    simp
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.errorUnit.exp :=
    Real.le_exp_of_log_le D.le_of_hasLogBound
  have h_rank : Fintype.card (D.X 0) = D.k := by rw [card_X, Data.n_apply_zero]
  refine New.span_isShort_eq_top D.classAut_levelX_zero_eq_bot P.conductor_mem_differentIdeal
    (Nat.add_le_add_left h_boxes _) ?_
  rw [le_div_iff₀' (by positivity), h_const, h_rank]
  exact h_bound

/-- The ramified source forms `D.RamifiedSourceForm` are spanned by those that are `B`-short for
`B = exp D.errorUnit`: their values are `p`-adically integral for every `p`, and all conjugates of
the values have squared norm at most `B`. -/
lemma span_isShort_ramifiedSourceForm_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.RamifiedSourceForm | IsShort D.errorUnit.exp (φ : D.SourceForm).val} = ⊤ := by
  -- The `Z`-short source forms span, and `∏ (1 - z_w)` makes them `4 ^ f Z`-short.
  let Z : ℝ := D.errorUnit.exp / 4 ^ D.f
  have h_maps : Set.MapsTo (D.ramifyingOp univ) {φ : D.SourceForm | IsShort Z φ.val}
      {φ : D.SourceForm | IsShort D.errorUnit.exp φ.val} := by
    intro φ hφ
    simpa [Z, card_piNPlaces, mul_div_cancel₀] using D.isShort_ramifyingOp univ hφ
  exact span_setOf_mem_eq_top_of_eq_range D.ramifiedSourceForm_eq_range D.span_isShort_eq_top
    h_maps

end Data

end New

end
