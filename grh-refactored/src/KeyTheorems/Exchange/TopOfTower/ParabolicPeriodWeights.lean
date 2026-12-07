module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaTerms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Weights for parabolic theta periods

The infinite determinant separates from its finite part. The determinant factors and the
finite-level cutoff define the weights in the real period identity.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil CyclotomicTower

@[expose] public section

namespace Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix WeilData MeasureTheory SemilocalField Fintype Space Splitting RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- The determinant of `B` read at the infinite places. -/
noncomputable def infiniteDet (B : GL b (𝔸 E)) : (NumberField.InfinitePlace E → ℂ)ˣ :=
  B.det.map (MonoidHom.fst (NumberField.InfinitePlace E → ℂ) (𝔸f E))

omit [WeilData E] in
/-- The component of `infiniteDet B` at `w` is the determinant of the component of `B` at `w`. -/
lemma infiniteDet_apply (B : GL b (𝔸 E)) (w : NumberField.InfinitePlace E) :
    (infiniteDet B).val w = (atRealPlace B.val w).det :=
  (evalInf w).map_det B.val

omit [WeilData E] in
/-- The determinant of an adelic matrix `B` is the product of its part at the infinite places and
the determinant of the finite part `x` of `B`. -/
lemma det_eq_realIdele_mul_finIdeleIncl {B : GL b (𝔸 E)} {x : GL b (𝔸f E)}
    (hx : B.val.map Prod.snd = x.val) : B.det = realIdele (infiniteDet B) * finIdeleIncl x.det := by
  ext : 2
  · simp [infiniteDet]
  · simpa [← hx] using (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).map_det B.val

/-- The identity of periods over `[U W₁]` for a tame character `𝔠` of weight `μ` (an integer for
each infinite place) and real data `v` of `(X, V' ⊕ W₁)` and `v'` of `(X, V')`, with weight function
`ρ` and period `I₀`. For each real point `h` there are real points `p₁` in `U V'` and `p₂` in
`U W₁` with the following property for all invertible `B`, characters `β`, vectors `f`, matrices `x`
and points `g`, `y`. Put `p = (p₁ ⊕ p₂) h`. Take the slice of `v` at `p⁻¹ (B, 0)` and move it
by `p` in the real Weil representation `realPairWeil`, in which `p` acts by its Fock operator times
`∏_w det ^ (⌊n / 2⌋ - μ w)`. Integrate over `u ∈ [U W₁]` its theta functional for the vector
`f ⊠ (χ⁻¹ ∘ det)` at `(x, 0)` and `(g, y ⊕ u)`, with characters `rankCharacter` and `rankCharacter β`. The result is
`ρ h * I₀ / (ν(z / z̄) |z|^(n/2))` times the theta functional for `f` at `x` and `(g, y)`, with
characters `rankCharacter` and `β`, of the slice of `v'` at `B`. Here `z` is the idele equal to `det B` at the
infinite places and to `1` at the finite places, `ν` is `𝔠.character`, `n` is the rank of `W₁`, and
`rankCharacter = rankTwist ν⁻¹ n` is `ν⁻¹ υ ^ ⌊n / 2⌋` with `υ` the splitting character of the Weil data. -/
def IsPeriodIdentity (v : PairFock E r (t' ⊕ᵥ s)) (v' : PairFock E r t')
    (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (I₀ : ℂ) : Prop :=
  let rankCharacter : AutChar E := rankTwist 𝔠.character⁻¹ n
  ∀ h : GInf E (t' ⊕ᵥ s), ∃ p : GInf E t' × GInf E s,
    let p' : GInf E (t' ⊕ᵥ s) := (fun w ↦ U.sum (signMatrix_sum t' s) (p.1 w, p.2 w)) * h
    ∀ (B : GL b (𝔸 E)) (β : AutChar E) (f : 𝒮 (W₁.hom V')) (x : Matrix b n (𝔸 E)) (g : G E s)
      (y : G E t'),
      ∫ u : G E s, thetaOnRealData W₁ (V'.sum W₁) rankCharacter (rankCharacter * β)
          (Space.boxProd (homSigns_sum_target signs_comp_refl) f
            (namedVector W₁ W₁ (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt))
          (fromRows x 0) (g, G.sum (y, u))
          (realPairWeil (rankTwistInverseWeight (card n) μ) 0
            (1, p') (realSlice D (V'.sum W₁)
              (G.adeleMatrix (p', 1)⁻¹ * fromRows B.val (0 : Matrix n b (𝔸 E))) v))
          ∂W₁.quotMeasure =
        ρ h * I₀ / (𝔠.character.baseChange.val (realIdele (infiniteDet B)) *
            √(ideleAbs (realIdele (infiniteDet B))) ^ card n) *
          thetaOnRealData W₁ V' rankCharacter β f x (g, y) (realSlice D V' B v')

/-- `thetaOnRealData` is homogeneous in the vector `F`. -/
lemma thetaOnRealData_smul (α γ : AutChar E) (κ : ℂ) (F : 𝒮 (W₁.hom V)) (x : Matrix a n (𝔸 E))
    (p : G E s × G E t) (φ : PairFock E s t) :
    thetaOnRealData W₁ V α γ (κ • F) x p φ = κ * thetaOnRealData W₁ V α γ F x p φ := by
  simp [thetaOnRealData]

/-- Let `𝔠` be a tame character of weight `μ`, `ν = 𝔠.character` and `υ` the splitting character of
the Weil data; write `n` also for the rank of `W₁`. The functional `thetaOnRealData` sends a real
datum `φ` in the Fock space `PairFock` of `(W₁, V)` to `θ(ϱ(x) ω(g, k) (φ ⊗ F))`. Here `θ` is the
theta distribution, `ϱ` the Heisenberg translation by `x`, and `ω` the Weil representation of the
pair with characters `rankTwist 𝔠.character⁻¹ n = ν⁻¹ υ ^ ⌊n / 2⌋` and `γ`. For `w ∈ GInf`, a point
of the unitary group at the infinite places, let `(w, 1)` be the point of `G E t` equal to `w` at
the infinite places and to `1` at the finite places. Multiplying `k` on the right by `(w, 1)` has
the same effect as moving `φ` by `w` in the real Weil representation `realPairWeil`. There `w` acts
by its Fock operator times `∏_τ det (w τ) ^ (⌊n / 2⌋ - μ τ)`. -/
lemma thetaOnRealData_mul_real (γ : AutChar E) (F : 𝒮 (W₁.hom V)) (x : Matrix a n (𝔸 E))
    (g : G E s) (k : G E t) (w : GInf E t) (φ : PairFock E s t) :
    thetaOnRealData W₁ V (rankTwist 𝔠.character⁻¹ n) γ F x (g, k * (w, 1)) φ =
      thetaOnRealData W₁ V (rankTwist 𝔠.character⁻¹ n) γ F x (g, k)
        (realPairWeil (rankTwistInverseWeight (card n) μ) 0 (1, w) φ) := by
  have h_split : ((g, k * (w, 1)) : G E s × G E t) = (g, k) * (1, w, 1) := by simp
  simp only [h_split, thetaOnRealData, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ← rep_apply_apply, pairWeil_integrated_right]
  rfl

omit [WeilData E] in
/-- The inverse of `(y ⊕ y') k` maps the columns `(Y, 0)` to `k⁻¹ (y⁻¹ Y, 0)`. -/
lemma adeleMatrix_inv_sum_mul_mul_fromRows (y : G E t') (y' : G E s) (k : G E (t' ⊕ᵥ s))
    (Y : Matrix b b (𝔸 E)) :
    (G.sum (y, y') * k)⁻¹.adeleMatrix * fromRows Y (0 : Matrix n b (𝔸 E)) =
      k⁻¹.adeleMatrix * fromRows (y⁻¹.adeleMatrix * Y) (0 : Matrix n b (𝔸 E)) := by
  simp [← map_inv, Matrix.mul_assoc, fromBlocks_mul_fromRows]

open scoped Classical in
/-- Keep the real weight `ρ g.1` when a block diagonal left translate of the finite part `g.2`
belongs to `stdLevel E (b ⊕ n)`. Set the weight to zero off that orbit. Its real part is
nonnegative if `ρ` is, and is nonzero near the identity if `ρ` is. -/
noncomputable def finiteLevelPeriodWeight (ρ : GInf E (t' ⊕ᵥ s) → ℝ)
    (g : G E (t' ⊕ᵥ s)) : ℂ :=
  if ∃ u₀ : Gf E b × Gf E n,
      U.blockSumOne u₀ * g.2 ∈ stdLevel E (b ⊕ n) then ρ g.1 else 0

omit [WeilData E] in
open scoped Classical in
/-- The cutoff is the finite level condition on the second component of the adelic point. -/
lemma finiteLevelPeriodWeight_apply (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (g : G E (t' ⊕ᵥ s)) :
    finiteLevelPeriodWeight ρ g =
      if ∃ u₀ : Gf E b × Gf E n,
          U.blockSumOne u₀ * g.2 ∈ stdLevel E (b ⊕ n) then (ρ g.1 : ℂ) else 0 := rfl

omit [WeilData E] in
/-- If the real weight is invariant under a block translation, its finite level cutoff is too. -/
lemma finiteLevelPeriodWeight_sum_mul_eq (ρ : GInf E (t' ⊕ᵥ s) → ℝ)
    (a : G E t' × G E s) (g : G E (t' ⊕ᵥ s))
    (hρ : ρ (G.sum a * g).1 = ρ g.1) :
    finiteLevelPeriodWeight ρ (G.sum a * g) = finiteLevelPeriodWeight ρ g := by
  classical
  let v : Gf E b × Gf E n := (a.1.2, a.2.2)
  have h_snd : (G.sum a * g).2 = U.blockSumOne v * g.2 := rfl
  have h_cutoff :
      (∃ u : Gf E b × Gf E n, U.blockSumOne u * (G.sum a * g).2 ∈ stdLevel E (b ⊕ n)) ↔
        ∃ u : Gf E b × Gf E n, U.blockSumOne u * g.2 ∈ stdLevel E (b ⊕ n) := by
    rw [h_snd]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u * v, by simpa only [map_mul, mul_assoc] using hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u * v⁻¹, by simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hu⟩
  simp only [finiteLevelPeriodWeight_apply, h_cutoff, hρ]

omit [WeilData E] in
/-- The real part of the cutoff weight inherits nonnegativity from the real weight. -/
lemma finiteLevelPeriodWeight_re_nonneg {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ : 0 ≤ ρ)
    (g : G E (t' ⊕ᵥ s)) : 0 ≤ (finiteLevelPeriodWeight ρ g).re := by
  classical
  rw [finiteLevelPeriodWeight_apply, apply_ite Complex.re]
  simpa using ite_nonneg (hρ g.1) le_rfl

omit [WeilData E] in
/-- Near the adelic identity the finite component lies in the standard level, so nonvanishing
of the real weight near the identity is preserved by the cutoff. -/
lemma finiteLevelPeriodWeight_re_ne_near_one {ρ : GInf E (t' ⊕ᵥ s) → ℝ}
    (hρ : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0) :
    ∀ᶠ g : G E (t' ⊕ᵥ s) in nhds 1, (finiteLevelPeriodWeight ρ g).re ≠ 0 := by
  classical
  refine (hρ.prod_nhds (isOpen_stdLevel.mem_nhds (one_mem _))).mono
    fun g ⟨hg_inf, hg_fin⟩ ↦ ?_
  rw [finiteLevelPeriodWeight_apply, ite_eq_left ⟨1, by rwa [map_one, one_mul]⟩]
  simpa using hg_inf

/-- The determinant of the basis of the column-side partner rescaled by the standard idele. -/
noncomputable def scaledPartnerDeterminant (V' : Space E b t') : (𝔸 E)ˣ :=
  (scaleIdele E • V'.x).det

/-- The scaled determinant in the chosen basis of the column-side partner. -/
lemma scaledPartnerDeterminant_eq :
    scaledPartnerDeterminant V' = (scaleIdele E • V'.x).det := rfl

variable {X} in
/-- The ratio of the large and small vacuum factors, multiplied by the absolute value of the scaled
partner determinant to the half-rank of `W₁`. -/
noncomputable def periodVacuumFactor (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (V' : Space E b t') : ℂ :=
  (vacuumFactor (isAdapted_homSource D (V'.sum W₁)) : ℂ) /
    (vacuumFactor (isAdapted_homSource D V') : ℂ) *
    (√(ideleAbs (scaledPartnerDeterminant V')) : ℂ) ^ card n

variable {X} in
/-- The vacuum factor for a period comparison in the two adapted spaces. -/
lemma periodVacuumFactor_eq :
    periodVacuumFactor D V' = (vacuumFactor (isAdapted_homSource D (V'.sum W₁)) : ℂ) /
      (vacuumFactor (isAdapted_homSource D V') : ℂ) *
      (√(ideleAbs (scaledPartnerDeterminant V')) : ℂ) ^ card n := rfl

end Exchange
