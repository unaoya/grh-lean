module

public import AutomorphicTheory.Weil.Construction.RealThetaFunctions
public import AutomorphicTheory.Weil.MixedModel.IsotropicSplitting
public import AutomorphicTheory.ThetaFunction.Shimura.ComplexTheta.AppellHumbertData
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# The real vacuum in a mixed Schrödinger model

For a mixed Schrödinger model `T`, the value `T x (ω(g) P f)` of the projected
Weil datum is a Gaussian in the real variable `x` when `g` is adapted to the
splitting. The map `T 0 ∘ ω(g)` gives a bounded map on the real Fock space.

## Main definitions and results

* `UnitaryGroups.Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw`: in a mixed Schrödinger model `T`,
  the value `T x (ω(g) P f)` is a Gaussian in the real point `x`, for `P` the real vacuum projection
  and `g` adapted to the splitting.
* `UnitaryGroups.Space.Splitting.IsAdapted.fockSlice_spec`: `T 0 ∘ ω(g)` acts on the
  real part by a bounded map of Fock spaces. Here `V.integrated v f`, written v ⊗ f, gives `f` the
  real part `v`, and `V.projReal` is the case of the real vacuum.

Notions from other files:
* `UnitaryGroups.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `Weil.realVec`: the additive map from ℂ^{places × n} to 𝔸^n that multiplies the coordinates at τ by
  (2π Im τȷ)^(−1/2) and puts zero at the finite places.
* `Analysis.Fock.realVac`: the function on ℂ^ι sending x to exp(−|x|²/2).
* `UnitaryGroups.Space.Splitting.IsMixedLaw`: the law of a mixed Schrödinger model `T x : 𝒮 V → 𝒮 V₀`,
  `x ∈ 𝔸ᵖ`: for `y = l a + ι w + k b`, `T x (ϱ y f)` is `β (2 x + a) b` times `ϱ w (T (x + a) f)`.

## Relation to the literature

Known; see `AutomorphicTheory.Weil.Fock.OscillatorPair` and `AutomorphicTheory.Weil.MixedModel.ZeroTerm` for sources.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

/-!
## The real vacuum in a mixed Schrödinger model

A splitting `D` (`UnitaryGroups.Space.Splitting`) writes `V` as `l Eᵖ ⊕ ι V₀ ⊕ k Eᵖ` with `l`, `k` isotropic
and dual. Only the infinite places are treated. The last three results concern an element `g` of
`G E s` adapted to some `t` in `GL_p(𝔸)` (`UnitaryGroups.Space.Splitting.IsAdapted`): the matrix
`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` has orthonormal columns at the infinite places and integral finite entries.
-/

namespace Weil
end Weil
namespace UnitaryGroups.Space
open Weil
namespace Splitting

open NumberField Matrix Fock Exchange Prod Complex Fintype ComplexOrder MeasureTheory Heisenberg Rep
  IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n n₀ p : Type _} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
  (L : 𝒮 V →L[ℂ] 𝒮 V₀) (A : Matrix n p (𝔸 E)) {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}

/-- The archimedean part of an adelic matrix A as one complex matrix, block diagonal over the
infinite places, whose block at τ is the τ-component of A. -/
noncomputable def realMatrix {E : Type _} [Field E] [NumberField E] (A : Matrix n p (𝔸 E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × p) ℂ :=
  (blockDiagonal (A.map <| evalInf ·)).submatrix Prod.swap Prod.swap

/-- In the coordinates of the orthogonal sum of `s` and `s₀` (`Weil.Fock.realCoordSum`, whose `equiv`
joins a pair into one function on places × (n ⊕ n₀); `⊕ᵥ` joins two vectors likewise), `realVec` of
a pair is the pair of the `realVec`s. -/
lemma realVec_realCoordSum (x : (InfinitePlace E × n → ℂ) × (InfinitePlace E × n₀ → ℂ)) :
    realVec
        ((realCoordSum (realSigns_comp_split (E := E) (signs_comp_refl (t := s ⊕ᵥ s₀)))).equiv x) =
      realVec x.fst ⊕ᵥ realVec x.snd := by
  simp only [realCoordSum]
  funext i
  rcases i with i | i <;> rfl

omit [Fintype n] [DecidableEq n] [DecidableEq p] in
/-- Acting by `realMatrix A` in Fock's coordinates is acting by `A` on real adelic vectors. -/
lemma realVec_realMatrix_mulVec (y : InfinitePlace E × p → ℂ) :
    realVec (realMatrix A *ᵥ y) = A *ᵥ realVec y := by
  ext i
  · simp [realVec, realMatrix, mulVec_eq_sum, mul_assoc, fst_sum, blockDiagonal, sum_prod_type]
  · simp [realVec, realMatrix, mulVec_eq_sum, snd_sum, blockDiagonal, sum_prod_type]

omit [WeilData E] [DecidableEq n] [Fintype p] in
/-- If `A` has orthonormal columns at the infinite places (and integral finite entries), then
`realMatrix A` has orthonormal columns. -/
lemma conjTranspose_realMatrix_mul_self (hA : IsOrthoIntegral A) :
    (realMatrix A)ᴴ * realMatrix A = 1 := by
  -- `realMatrix A` reorders a block diagonal matrix; by `h_orth` each block, the component of
  -- `A` at an infinite place, has orthonormal columns.
  obtain ⟨h_orth, -⟩ := hA
  rw [realMatrix, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Prod.swap_bijective,
    blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp [h_orth, ← Pi.one_def, submatrix_one _ Prod.swap_injective]

/-- For a splitting of V over V₀, write y = la + ιw + kb and y' = la' + ιw' + kb'. Then
β(y,y') = ψ(½ȷ(a'*b + b'*a)) β₀(w,w'), with β₀ the bicharacter for the signs of V₀. -/
lemma beta_eq_coords (y y' : n → 𝔸 E) :
    (adelicHeisenberg E s).β y y' =
      (adelicHeisenberg E 1).β (D.kCoord *ᵥ y) (D.lCoord *ᵥ y') *
        (adelicHeisenberg E 1).β (D.lCoord *ᵥ y) (D.kCoord *ᵥ y') *
        (adelicHeisenberg E s₀).β (D.iCoord *ᵥ y) (D.iCoord *ᵥ y') := by
  -- Split `y` along `k`, `ι`, `l` and pair each part with `y'`.
  rw [← one_mulVec y, ← D.sum_frame_mul_coord_eq_one]
  simp [star_mulVec_dotProduct, conjTranspose_coord, field, Matrix.mul_assoc, mul_add,
    adelicHeisenberg, add_mulVec, mulVec_add, AddChar.map_add_eq_mul]

/-- If a bounded map `L : 𝒮 V → 𝒮 V₀` is (a) invariant under the Heisenberg operators along `k`
and (b) intertwines those of `V₀`, then the family `x ↦ L ϱ(l x)` obeys the law of a mixed
model. -/
lemma isMixedLaw_comp_rho
    (hk : ∀ (b : p → 𝔸 E) (f : 𝒮 V), L (V.ϱ (D.kAdelic *ᵥ b) f) = L f)
    (hi : ∀ (w : n₀ → 𝔸 E) (f : 𝒮 V), L (V.ϱ (D.iAdelic *ᵥ w) f) = V₀.ϱ w (L f)) :
    D.IsMixedLaw fun x : p → 𝔸 E ↦ L ∘L V.ϱ (D.lAdelic *ᵥ x) := by
  intro x y f
  -- Split y = k b + ι w + l a. By `hk` the left side may be preceded by ϱ(-k b), and by `hi` the
  -- operator ϱ(w) on the right moves inside L as ϱ(ι w).
  have h_split : y = (D.kAdelic * D.kCoord + D.iAdelic * D.iCoord + D.lAdelic * D.lCoord) *ᵥ y := by
    rw [D.sum_frame_mul_coord_eq_one, one_mulVec]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hk (D.kCoord *ᵥ -y), ← hi, h_split]
  -- Both sides are now multiples of L ϱ(l x + ι w + l a) f, and by `beta_eq_coords` the scalars
  -- agree.
  have h_vec :
      -((D.kAdelic * D.kCoord) *ᵥ y) + (D.lAdelic *ᵥ x + ((D.kAdelic * D.kCoord) *ᵥ y +
          (D.iAdelic * D.iCoord) *ᵥ y + (D.lAdelic * D.lCoord) *ᵥ y)) =
        (D.iAdelic * D.iCoord) *ᵥ y + (D.lAdelic *ᵥ x + (D.lAdelic * D.lCoord) *ᵥ y) := by
    abel
  simp [D.beta_eq_coords, mulVec_neg, add_left, smul_smul, add_mulVec, mulVec_add, mul, h_vec]

/-- The Gaussian integral along the isotropic frame `k`. With e(y) = exp(−|y|²/2) and β the
bicharacter of `realHeisenberg 1` on ℂ^ι, the integral of β(2x + c, b) e(c) e(b) over b is
exp(−|x|²) e(x + c)² 2^|ι|. -/
lemma integral_beta_mul_realVac {ι : Type*} [Fintype ι] [DecidableEq ι] (x c : ι → ℂ) :
    ∫ b : ι → ℂ, (realHeisenberg 1).β (x + (x + c)) b * (realVac c * realVac b) ∂normalizedVolume ι
      = exp (-(star x ⬝ᵥ x)) * (realVac (x + c) ^ 2 * 2 ^ Fintype.card ι) := by
  set y : ι → ℂ := x + (x + c) with hy
  -- The integral of exp(-(b + y)*(b - y) / 2) over b, by a shift in `integral_gauss`.
  have h_gauss :
      ∫ b : ι → ℂ, exp (-(2⁻¹ * (star b ⬝ᵥ b + star y ⬝ᵥ b - (star b ⬝ᵥ y + star y ⬝ᵥ y))))
        ∂normalizedVolume ι = 2 ^ Fintype.card ι := by
    simpa using (integral_add_right_eq_self _ y).trans
      (integral_gauss (A := scalar ι 2⁻¹) (by simp [IsAccretive, add_pos]) (y + y))
  have h_square (b : ι → ℂ) :
      (realHeisenberg 1).β y b * (realVac c * realVac b) = realVac c * realVac y *
        exp (-(2⁻¹ * (star b ⬝ᵥ b + star y ⬝ᵥ b - (star b ⬝ᵥ y + star y ⬝ᵥ y)))) := by
    have h_β : (realHeisenberg 1).β y b = exp ((star b ⬝ᵥ y - star y ⬝ᵥ b) / 2) := by
      simp [realHeisenberg]
    simp only [h_β, realVac, ← exp_add]
    congr 1
    ring
  -- The parallelogram identity |c|² + |2x + c|² = 2|x|² + 2|x + c|².
  have h_parallelogram : realVac c * realVac y = exp (-(star x ⬝ᵥ x)) * realVac (x + c) ^ 2 := by
    simp only [hy, realVac, sq, ← exp_add, star_add, add_dotProduct, dotProduct_add]
    congr 1
    ring
  simp_rw [h_square, integral_const_mul, h_gauss, h_parallelogram, mul_assoc]

/-- The real vacuum is a Gaussian in the mixed model. Let `T` obey the law of a mixed model
(`IsMixedLaw`) for the splitting `D`, and let `g` be adapted to `t` (`IsAdapted`). With `P`, `P₀`
the real vacuum projections of `V`, `V₀`, we have
`T x (ω(g) P f) = exp(−|a|²) P₀ (T 0 (ω(g) P f))` at the point `x = (t⁻¹)ᴴ (realVec a)`. -/
lemma IsAdapted.omega_projReal_of_isMixedLaw (hT : D.IsMixedLaw T) {g : G E s}
    {t : GL p (𝔸 E)} (hg : D.IsAdapted g t) (a : InfinitePlace E × p → ℂ) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ realVec a) (V.ω g (V.projReal f)) =
      exp (-(Star.star a ⬝ᵥ a)) • V₀.projReal (T 0 (V.ω g (V.projReal f))) := by
  -- Write P f = ∫ e(y) ϱ(y) f dy, e the Gaussian, in the coordinates y = (c, b, w) of the adapted
  -- frame. Under T the b-integral is a Gaussian integral and the w-integral is P₀. This gives
  -- T((t⁻¹)ᴴ realVec x) ω(g) P f = exp(-|x|²) C with C independent of x; compare with x = 0.
  have h_orth : (realMatrix (D.frameAt g t))ᴴ * realMatrix (D.frameAt g t) = 1 :=
    conjTranspose_realMatrix_mul_self _ hg
  have h_orth' : realMatrix (D.frameAt g t) * (realMatrix (D.frameAt g t))ᴴ = 1 := by
    simp +arith [D.card_eq, h_orth, mul_eq_one_comm_of_card_eq]
  -- The frame is a unitary matrix, so it keeps the Gaussian and hence (`measurePreserving_equiv`)
  -- the measure.
  have h_vac (y : InfinitePlace E × ((p ⊕ p) ⊕ n₀) → ℂ) :
      realVac (realMatrix (D.frameAt g t) *ᵥ y) = realVac y := by
    simp [realVac, star_mulVec_dotProduct, h_orth]
  have h_frame : MeasurePreserving (realMatrix (D.frameAt g t) *ᵥ ·) (normalizedVolume _)
      (normalizedVolume _) :=
    measurePreserving_equiv (realHeisenberg 1) (realHeisenberg 1)
      (φ := {toLin'OfInv h_orth h_orth' with}) h_vac
  -- Splitting the coordinates as ((c, b), w), and then as (c, b), preserves the measure too.
  let outer : (realHeisenberg (realSigns E ((1 : p ⊕ p → ℤˣ) ⊕ᵥ s₀))).OrthogonalSum
      (realHeisenberg (realSigns E (1 : p ⊕ p → ℤˣ))) (realHeisenberg (realSigns E s₀)) realVac :=
    realCoordSum (realSigns_comp_split signs_comp_refl)
  let inner : (realHeisenberg (realSigns E ((1 : p → ℤˣ) ⊕ᵥ (1 : p → ℤˣ)))).OrthogonalSum
      (realHeisenberg (realSigns E (1 : p → ℤˣ))) (realHeisenberg (realSigns E (1 : p → ℤˣ)))
        realVac :=
    realCoordSum (realSigns_comp_split signs_comp_refl)
  let coord (c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      InfinitePlace E × n → ℂ :=
    realMatrix (D.frameAt g t) *ᵥ outer.equiv (inner.equiv (c, b), w)
  have h_fubini (F : (InfinitePlace E × n → ℂ) → 𝒮 V₀) (hF : Integrable F (normalizedVolume _)) :
      ∫ y, F y ∂normalizedVolume _ =
        ∫ c, ∫ b, ∫ w, F (coord c b w) ∂normalizedVolume _ ∂normalizedVolume _ ∂normalizedVolume
          _ := by
    obtain ⟨h_int, h_outer⟩ := (h_frame.comp outer.measurePreserving_equiv).fubini hF
    exact h_outer.symm.trans
      (inner.measurePreserving_equiv.integral_integral_comp h_int.integral_prod_left).symm
  -- The character of the law at real vectors is the real bicharacter.
  have h_char (y b : InfinitePlace E × p → ℂ) :
      (adelicHeisenberg E 1).β (realVec y) (realVec b) = (realHeisenberg 1).β y b := by
    simpa [realHeisenberg, signMatrix, adelicHeisenberg] using
      (adelicSum E (n := p) 1).beta_equiv (y, 0) (b, 0)
  let N (x : InfinitePlace E × p → ℂ) : 𝒮 V →L[ℂ] 𝒮 V₀ := T (t.val⁻¹ᴴ *ᵥ realVec x) ∘L V.ω g
  -- The law of T in the coordinates (c, b, w).
  have h_law (x c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      N x (V.ϱ (realVec (coord c b w)) f) =
        (realHeisenberg 1).β (x + (x + c)) b • V₀.ϱ (realVec w) (N (x + c) f) := by
    rw [← h_char]
    simp [hT, N, coord, outer, inner, realVec_realMatrix_mulVec, frameAt, ← g.adeleMatrix.mul_assoc,
      adelicHeisenberg, ← G.adeleMatrix_mul, star_mulVec_dotProduct, ← conjTranspose_mul, mul_add,
      realVec_realCoordSum, omega_rho, mulVec_add, AddChar.map_add_eq_mul]
  have h_vac_coord (c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      realVac (coord c b w) = realVac c * realVac b * realVac w := by
    simp only [coord, h_vac, OrthogonalSum.vac_equiv]
  -- The main formula, after any bounded operator M.
  have key (x : InfinitePlace E × p → ℂ) (M : 𝒮 V₀ →L[ℂ] 𝒮 V₀) :
      M (N x (V.projReal f)) = exp (-(star x ⬝ᵥ x)) •
        ∫ c, (realVac c ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) •
          M (V₀.projReal (N c f)) ∂normalizedVolume _ := by
    have h_int : Integrable (fun y ↦ realVac y • M (N x (V.ϱ (realVec y) f)))
        (normalizedVolume _) :=
      (Fock.vacVector (ε := realSigns E s)).integrable.smul_bdd (‖M ∘L N x‖ * ‖f‖) (by fun_prop)
        (.of_forall fun y ↦ by simpa [Rep.norm_map] using (M ∘L N x).le_opNorm (V.ϱ (realVec y) f))
    -- The w-integral is the projection on the real vacuum of `V₀`.
    have h_proj (u : 𝒮 V₀) :
        ∫ w, realVac w • M (V₀.ϱ (realVec w) u) ∂normalizedVolume _ = M (V₀.projReal u) :=
      (V₀.map_integrated_eq_integral_realVec Fock.vacVector u M).symm
    calc M (N x (V.projReal f))
        = ∫ y, realVac y • M (N x (V.ϱ (realVec y) f)) ∂normalizedVolume _ :=
          V.map_integrated_eq_integral_realVec Fock.vacVector f (M ∘L N x)
      _ = ∫ c, ∫ b, ∫ w, ((realHeisenberg 1).β (x + (x + c)) b * (realVac c * realVac b)) •
            realVac w • M (V₀.ϱ (realVec w) (N (x + c) f))
            ∂normalizedVolume _ ∂normalizedVolume _ ∂normalizedVolume _ := by
          simp only [h_fubini _ h_int, h_law, h_vac_coord, map_smul, smul_smul, mul_comm, mul_assoc]
      _ = ∫ c, exp (-(star x ⬝ᵥ x)) •
            (realVac (x + c) ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) •
              M (V₀.projReal (N (x + c) f)) ∂normalizedVolume _ := by
          simp only [integral_smul, h_proj, integral_smul_const, integral_beta_mul_realVac,
            mul_smul (exp _)]
      _ = _ := by
          rw [integral_smul]
          exact congrArg _ (integral_add_left_eq_self (fun c ↦
            (realVac c ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) • M (V₀.projReal (N c f))) x)
  -- At x = 0 the formula with M = P₀ identifies the integral with P₀ T₀ ω(g) P f.
  have h_zero : V₀.projReal (T 0 (V.ω g (V.projReal f))) =
      ∫ c, (realVac c ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) •
        V₀.projReal (N c f) ∂normalizedVolume _ := by
    simpa [realVac, N] using key 0 V₀.projReal
  rw [h_zero]
  exact key a 1

/-- The coordinate of the translated real vector along the dual isotropic frame. -/
noncomputable def fockSliceDualCoord (D : V.Splitting V₀ p) (g : G E s) (t : GL p (𝔸 E))
    (y : InfinitePlace E × n → ℂ) : InfinitePlace E × p → ℂ :=
  realMatrix (t.valᴴ * D.lCoord * g.adeleMatrix) *ᵥ y

/-- The bicharacter of the two isotropic coordinates in the mixed model. -/
noncomputable def fockSlicePhase (D : V.Splitting V₀ p) (g : G E s)
    (y : InfinitePlace E × n → ℂ) : ℂ :=
  (adelicHeisenberg E 1).β ((D.lCoord * g.adeleMatrix) *ᵥ realVec y)
    ((D.kCoord * g.adeleMatrix) *ᵥ realVec y)

/-- The translated vacuum in the mixed model is a phase times a Gaussian times a translated
vacuum in the residual space. -/
noncomputable def fockSliceKernel (D : V.Splitting V₀ p) (g : G E s) (t : GL p (𝔸 E))
    (y : InfinitePlace E × n → ℂ) : fockSpace (realSigns E s₀) :=
  let a := D.fockSliceDualCoord g t y
  (D.fockSlicePhase g y * exp (-(star a ⬝ᵥ a))) •
    realHeisenbergOp (realMatrix (D.iCoord * g.adeleMatrix) *ᵥ y) Fock.vacVector

/-- Integrate the translated vacuum to obtain the real slice operator. -/
noncomputable def fockSlice (D : V.Splitting V₀ p) (g : G E s) (t : GL p (𝔸 E)) :
    fockSpace (realSigns E s) →L[ℂ] fockSpace (realSigns E s₀) :=
  liftIntegral (D.fockSliceKernel g t)

/-- An adapted real slice evaluates the mixed law on integrated vectors. -/
lemma IsAdapted.fockSlice_spec (hT : D.IsMixedLaw T) {g : G E s}
    {t : GL p (𝔸 E)} (hg : D.IsAdapted g t)
    (v : fockSpace (realSigns E s)) (f : 𝒮 V) :
    T 0 (V.ω g (V.integrated v f)) =
      V₀.integrated (D.fockSlice g t v) (T 0 (V.ω g (V.projReal f))) := by
  let a := D.fockSliceDualCoord g t
  let χ := D.fockSlicePhase g
  let K := D.fockSliceKernel g t
  have h_vec (M : Matrix p n (𝔸 E)) :
      Continuous fun y : InfinitePlace E × n → ℂ ↦ M *ᵥ realVec y := by fun_prop
  have hχ_cont : Continuous χ := (adelicHeisenberg E 1).cont.comp₂ (h_vec _) (h_vec _)
  have hK_cont : Continuous K := by
    change Continuous fun y ↦ (χ y * exp (-(star (a y) ⬝ᵥ a y))) •
      realHeisenbergOp (realMatrix (D.iCoord * g.adeleMatrix) *ᵥ y) Fock.vacVector
    unfold a fockSliceDualCoord
    fun_prop
  have hK_bdd (y : InfinitePlace E × n → ℂ) :
      ‖K y‖ ≤ ‖(Fock.vacVector : fockSpace (realSigns E s₀))‖ := by
    -- `χ y` has modulus one, the Heisenberg operator is isometric and the Gaussian is at most 1.
    have h_gauss_le : Real.exp (-(star (a y) ⬝ᵥ a y).re) ≤ 1 := by
      grw [← norm_sq_le_re_star_dotProduct_self, ← sq_nonneg]
      simp
    simpa [K, fockSliceKernel, fockSlicePhase, a, norm_smul, norm_exp, norm_eq_one, Rep.norm_map] using
      mul_le_of_le_one_left (norm_nonneg _) h_gauss_le
  -- `liftIntegral_spec` gives a bounded `L` with `M ∘ L = N` once `M (K y) = N (ρ(y) vacuum)` for all
  -- `y`.
  have hL := liftIntegral_spec (H := realHeisenberg (realSigns E s)) (Y := 𝒮 V₀) hK_cont hK_bdd
  set u : 𝒮 V := V.ω g (V.projReal f)
  have h_translate (y : InfinitePlace E × n → ℂ) :
      V₀.integrated (K y) (T 0 u) =
        T 0 (V.ω g (V.integrated (realHeisenbergOp y Fock.vacVector) f)) := by
    let c : p → 𝔸 E := (D.lCoord * g.adeleMatrix) *ᵥ realVec y
    let w : n₀ → 𝔸 E := (D.iCoord * g.adeleMatrix) *ᵥ realVec y
    have h_gauss : T c u = exp (-(star (a y) ⬝ᵥ a y)) • V₀.projReal (T 0 u) := by
      rw [← hg.omega_projReal_of_isMixedLaw hT (a y) f]
      simp [u, a, fockSliceDualCoord, c, realVec_realMatrix_mulVec, ← Matrix.mul_assoc, ← conjTranspose_mul]
    calc V₀.integrated (K y) (T 0 u)
        = χ y • V₀.ϱ w (exp (-(star (a y) ⬝ᵥ a y)) • V₀.projReal (T 0 u)) := by
          simp [K, fockSliceKernel, χ, a, w, realVec_realMatrix_mulVec, integrated_realHeisenbergOp, smul_smul]
      _ = T 0 (V.ϱ (g.adeleMatrix *ᵥ realVec y) u) := by simp [hT, ← h_gauss, χ, fockSlicePhase, c, w]
      _ = T 0 (V.ω g (V.integrated (realHeisenbergOp y Fock.vacVector) f)) := by
          rw [integrated_realHeisenbergOp, omega_rho]
  exact (hL (V₀.integrated.flip (T 0 u)) (T 0 ∘L V.ω g ∘L V.integrated.flip f) h_translate v).symm

/-- Correct the real slice on the vacuum line by a rank-one operator. -/
noncomputable def vacuumPreservingFockSlice (D : V.Splitting V₀ p) (g : G E s) (t : GL p (𝔸 E)) :
    fockSpace (realSigns E s) →L[ℂ] fockSpace (realSigns E s₀) :=
  letI : IsBoundedSMul ℂ (fockSpace (realSigns E s₀)) := NormedSpace.toIsBoundedSMul
  letI : ContinuousSMul ℂ (fockSpace (realSigns E s₀)) := IsBoundedSMul.continuousSMul
  D.fockSlice g t +
    (fockInner (Fock.vacVector : fockSpace (realSigns E s))).smulRight
      (Fock.vacVector - D.fockSlice g t Fock.vacVector)

/-- The rank-one correction vanishes after integrating against the residual vector. -/
lemma IsAdapted.vacuumPreservingFockSlice_spec (hT : D.IsMixedLaw T) {g : G E s}
    {t : GL p (𝔸 E)} (hg : D.IsAdapted g t)
    (v : fockSpace (realSigns E s)) (f : 𝒮 V) :
    T 0 (V.ω g (V.integrated v f)) =
      V₀.integrated (D.vacuumPreservingFockSlice g t v) (T 0 (V.ω g (V.projReal f))) := by
  let u := T 0 (V.ω g (V.projReal f))
  have h_fix : V₀.projReal u = u := by
    simpa [u] using (hg.omega_projReal_of_isMixedLaw hT 0 f).symm
  have h_L : V₀.integrated (D.fockSlice g t Fock.vacVector) u = u :=
    (hg.fockSlice_spec hT Fock.vacVector f).symm
  have h_vac : V₀.integrated Fock.vacVector u = u := h_fix
  rw [hg.fockSlice_spec hT v f]
  change V₀.integrated (D.fockSlice g t v) u =
    V₀.integrated (D.vacuumPreservingFockSlice g t v) u
  simp [vacuumPreservingFockSlice, h_vac, h_L]

end Splitting
end UnitaryGroups.Space
namespace Weil
end Weil
