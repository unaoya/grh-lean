module

public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.MarkedOrbits.MarkedPairs
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.AnalyticThetaFamilies

/-!
# Positive period maps on the ball

Establish positivity of the Riemann form and construct the family of reflections on the ball.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The period families here are described in a ball chart.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-!
## The ball chart of moduli points with a given frame

A point `Existence.Variety.ModuliPoint` is a triple (x, ℓ, P): an adelic frame x, a line in ℂⁿ, recorded
as the reflection ℓ that fixes it, and vectors P_i in (E ⊗ ℝ)ⁿ. For fixed x the frame determines a
form β, and the lines that occur are those positive for H = Φ_{v₀}(β); they form a ball in ℂ^(n−1).
-/

section BallModel

open Topology Matrix Polynomial ComplexOrder Complex LinearMap Real Fintype Finset

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety UnitaryGroups.Variety

section PeriodsOnTheBall

variable (E : Type)
  {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n] [DecidableEq n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) (H : Matrix n n ℂ)

/-- For a continuous linear isomorphism e : ℂⁿ ≃ ℂ × ℂ^(n−1) and a complex matrix H, the map,
ℂ-linear in q = (q₁, q') and ℝ-linear in w, with value ((e⁻¹q)ᵀHw₀, q₁y₂ − y₁q', (q₁w_v)_{v≠v₀}),
where w₀ = w_{v₀} and (y₁, y₂) = e(w̄₀). -/
def ballPeriod : ℂ × BallBase n →ₗ[ℂ] RealVectors E n →ₗ[ℝ] BallFibre E n := by
  apply mk₂' ℂ ℝ fun q w ↦
    ((e.symm q ⬝ᵥ H *ᵥ (w · v₀)) • (1, 0) + q.1 • e (star (w · v₀)) - (e (star (w · v₀))).1 • q,
      fun v ↦ q.1 • (w · v))
  -- additive and homogeneous in `q` (over ℂ) and in `w` (over ℝ), coordinate by coordinate
  all_goals
    intros
    ext <;> simp [-smul_eq_mul, ← Pi.smul_def, smul_smul, ← Pi.add_def, mulVec_add,
      ← Complex.coe_smul, mulVec_smul] <;> ring

/-- The set of b in ℂ^(n−1) such that x = e⁻¹(1, b) in ℂⁿ is positive for H, that is, Re ∑ x_i
H_ij conj(x_j) > 0. -/
abbrev positiveBall : Set (BallBase n) :=
  {b : BallBase n | 0 < (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))).re}

/-- The matrix of w ↦ 2(uᴴHw)/(uᴴHu)·u − w; if uᴴHu ≠ 0 it fixes u and is −1 on the w with
uᴴHw = 0. -/
abbrev formReflection (u : n → ℂ) : Matrix n n ℂ :=
  vecMulVec u ((2 / star u ⬝ᵥ H *ᵥ u) • star u ᵥ* H) - 1

end PeriodsOnTheBall

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

/-- If H is Hermitian, J is a reflection (J = u wᵀ − 1 for vectors u, w with w ⬝ᵥ u = 2) and HJ is
positive definite, then J is the reflection for the form H in a vector u with uᴴHu > 0. -/
lemma exists_eq_formReflection [DecidableEq n]
    (hH : H.IsHermitian) {J : Matrix n n ℂ} (hHJ : (H * J).PosDef)
    (hJ : IsReflection J) : ∃ u : n → ℂ, 0 < star u ⬝ᵥ H *ᵥ u ∧ J = formReflection H u := by
  -- Put `H(a, b) = star a ⬝ᵥ H *ᵥ b` and write `J = u wᵀ - 1` with `w ⬝ᵥ u = 2`, so that
  -- `J u = u`. Positivity of `H * J` at `u` gives `H(u, u) > 0`, and its symmetry determines
  -- `w`: `w ⬝ᵥ x = 2 H(u, x) / H(u, u)`.
  obtain ⟨u, w, hwu, rfl⟩ := hJ
  have h_fix : (vecMulVec u w - 1) *ᵥ u = u := by simp [hwu, two_smul, sub_mulVec, vecMulVec_mulVec]
  have h_u_ne : u ≠ 0 := by aesop
  have h_pos : 0 < star u ⬝ᵥ H *ᵥ u := by
    simpa only [← mulVec_mulVec, h_fix] using hHJ.dotProduct_mulVec_pos h_u_ne
  -- As `H` and `H * J` are Hermitian, `H(u, x) = H(u, J x) = (w ⬝ᵥ x) H(u, u) - H(u, x)`.
  have h_symm (x : n → ℂ) : star u ⬝ᵥ H *ᵥ x = w ⬝ᵥ x * star u ⬝ᵥ H *ᵥ u - star u ⬝ᵥ H *ᵥ x := by
    simpa [h_fix, star_dotProduct_mulVec_comm hH, ← mulVec_mulVec, sub_mulVec, vecMulVec_mulVec,
      mulVec_sub,
      mulVec_smul] using star_dotProduct_mulVec_comm hHJ.1 x u
  have h_w : w = (2 / star u ⬝ᵥ H *ᵥ u) • star u ᵥ* H := dotProduct_eq _ _ fun x ↦ by
    grind [smul_dotProduct, dotProduct_mulVec, smul_eq_mul]
  exact ⟨u, h_pos, by rw [h_w]⟩

/-- Write `H(a, c) = star a ⬝ᵥ H *ᵥ c`. Let `H` be Hermitian, negative definite on the
hyperplane `(e (star y)).1 = 0` and positive at `star x`, `x = e.symm (1, b)`. Then
`re H(y, y) < 2 re (s * H(star x, y))` for `y ≠ 0`, where `s = (e (star y)).1`. -/
lemma re_form_lt_of_mem_positiveBall (hH : H.IsHermitian)
    (hneg : ∀ y ≠ (0 : n → ℂ), (e (star y)).1 = 0 → star y ⬝ᵥ H *ᵥ y < 0) {b : BallBase n}
    (hb : b ∈ positiveBall e H) {y : n → ℂ} (hy : y ≠ 0) :
    (star y ⬝ᵥ H *ᵥ y).re < 2 * ((e (star y)).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ y)).re := by
  set s : ℂ := (e (star y)).1 with hs
  set x : n → ℂ := e.symm (1, b) with hx
  -- The vector `y' = y - star (s • x)` lies in the hyperplane, so `re H(y', y') < 0` if `y' ≠ 0`;
  -- if `y' = 0` then `s ≠ 0`, and the right side below is positive.
  let y' : n → ℂ := y - star (s • x)
  have y'_lt : (star y' ⬝ᵥ H *ᵥ y').re < normSq s * (x ⬝ᵥ H *ᵥ star x).re := by
    by_cases h : y' = 0
    · have h_s_ne : s ≠ 0 := fun hs₀ ↦ hy (by simpa [y', hs₀] using h)
      simpa [h] using mul_pos (normSq_pos.mpr h_s_ne) hb
    · have h_neg : star y' ⬝ᵥ H *ᵥ y' < 0 := hneg y' h (by simp [y', hx, ← hs])
      exact (Complex.lt_def.1 h_neg).left.trans_le (mul_nonneg s.normSq_nonneg hb.le)
  have h_expand :
      (star y' ⬝ᵥ H *ᵥ y').re =
        (star y ⬝ᵥ H *ᵥ y).re - 2 * (s * (x ⬝ᵥ H *ᵥ y)).re + normSq s * (x ⬝ᵥ H *ᵥ star x).re := by
    simp [y', normSq, ← star_dotProduct_mulVec_comm hH (star x), mulVec_sub, mulVec_smul]
    ring
  linarith

/-- The form at the infinite place v from which `exists_form_along_ballPeriod` builds its form: the
map (w, p) ↦ 2π Im Φ_v(ξ) · F_v(w, p), ℝ-linear in w ∈ (E ⊗ ℝ)ⁿ and ℂ-linear in p ∈ `BallFibre`,
where F_{v₀}(w, p) = (e(w̄_{v₀}))₁ p₁₁ − (e⁻¹(p₁ − p₁₁ (1, 0)))ᵀ H w_{v₀}, p₁ ∈ ℂ × ℂ^(n−1) being
the first component of p and p₁₁ its first coordinate, and F_v(w, p) = w̄_vᵀ Φ_v(β) p₂(v) for v ≠
v₀. -/
private def ballFormAt (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E)
    (v : NumberField.InfinitePlace E) :
    RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index →ₗ[ℂ] ℂ := by
  apply mk₂' ℝ ℂ fun w p ↦ 2 * π * (Φ v D.ξ).im *
    if h : v = v₀ then
      (e (star (w · v))).1 * p.1.1 - e.symm (p.1 - p.1.1 • (1, 0)) ⬝ᵥ H *ᵥ (w · v)
    else star (w · v) ⬝ᵥ β.map (Φ v) *ᵥ p.2 ⟨v, h⟩
  -- additive and homogeneous in `w` (over ℝ) and in `p` (over ℂ), in each of the two cases
  all_goals as_aux_lemma =>
    intros
    split <;> simp [-smul_eq_mul, -Prod.smul_mk, ← Pi.add_def, mulVec_add, ← Complex.coe_smul,
      ← Pi.smul_def, mulVec_smul, smul_smul] <;> ring

/-- The value of `ballFormAt e H β v` at w = y on the periods P_b z = `ballPeriod E e H (1, b) z`:
2π Im Φ_v(ξ) times, at v = v₀, s_y H(x, z) + s_z H(x, y) − H(z̄, y), where y and z stand for
y_{v₀} and z_{v₀}, x = e⁻¹(1, b), s_y = (e(ȳ_{v₀}))₁ and H(a, c) = aᵀ H c; and times
ȳ_vᵀ Φ_v(β) z_v at v ≠ v₀. -/
private lemma ballFormAt_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E) (b : BallBase D.Index)
    (v : NumberField.InfinitePlace E) (y z : RealVectors E D.Index) :
    ballFormAt e H β v y (ballPeriod E e H (1, b) z) = 2 * π * (Φ v D.ξ).im *
      if v = v₀ then
        (e (star (y · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (z · v)) +
          (e (star (z · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (y · v)) - star (z · v) ⬝ᵥ H *ᵥ (y · v)
      else star (y · v) ⬝ᵥ β.map (Φ v) *ᵥ (z · v) := by
  by_cases h : v = v₀
  · simp [ballFormAt, ballPeriod, h, -smul_eq_mul, -mul_eq_mul_left_iff, -Prod.smul_mk]
    ring
  · simp [ballFormAt, ballPeriod, h, -smul_eq_mul, -mul_eq_mul_left_iff, -Prod.smul_mk]

/-- Riemann relations along the periods. Assume `IsSignedFrameFor g ℓ β`: `g` is a frame for `β`,
`β` is positive definite at every place `w ≠ v₀`, and `Φ v₀ β * ℓ` is positive definite. Let
H = Φ_{v₀}(β) be negative definite on the y ≠ 0 with `(e (star y)).1 = 0`. Write
P_b = `ballPeriod E e H (1, b)` for the period map at b ∈ ℂ^(n−1). Then some A(w, p), ℝ-linear in
w ∈ (E ⊗ ℝ)ⁿ and ℂ-linear in p ∈ `BallFibre E D.Index`, has: (a) Re A(w, P_b w) > 0 for b in
`positiveBall e H`, w ≠ 0; (b) A(y, P_b z) − A(z, P_b y) = 2πi · `polarisationForm D β` y z, which
equals 2πi ∑_v 2 Re(Φ_v(ξ) z̄_vᵀ Φ_v(β) y_v), for all b; (c) A(c y, P_b z) = A(y, P_b (c̄ z)) for c
in E acting through the CM embedding. -/
lemma exists_form_along_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ}
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).1 = 0 → star y ⬝ᵥ H *ᵥ y < 0)
    {ℓ : Matrix D.Index D.Index ℂ} {g : GL D.Index (𝔸f E)} {β : Matrix D.Index D.Index E}
    (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) :
    ∃ A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ,
      (∀ b ∈ positiveBall e H, ∀ w ≠ (0 : RealVectors E D.Index),
        0 < (A w (ballPeriod E e H (1, b) w)).re) ∧
      (∀ (b : BallBase D.Index) (y z : RealVectors E D.Index),
        A y (ballPeriod E e H (1, b) z) - A z (ballPeriod E e H (1, b) y) =
          2 * π * Complex.I * polarisationForm D β y z) ∧
      ∀ (b : BallBase D.Index) (c : E) (y z : RealVectors E D.Index),
        A (cmEmbedding c • y) (ballPeriod E e H (1, b) z) =
          A y (ballPeriod E e H (1, b) (cmEmbedding (star c) • z)) := by
  -- Take `A = ∑ v, f v` with `f = ballFormAt e H β`. At `v ≠ v₀` the term `f v` is a positive
  -- multiple of the Hermitian form of `β`; at `v₀` it is chosen so that `f_P` below holds.
  let f (v : NumberField.InfinitePlace E) :
      RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index →ₗ[ℂ] ℂ :=
    ballFormAt e H β v
  let A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ :=
    (restrictScalars ℝ toContinuousLinearMap.toLinearMap ∘ₗ ∑ v, f v).toContinuousLinearMap
  have h_A (y : RealVectors E D.Index) (p : BallFibre E D.Index) : A y p = ∑ v, f v y p := by
    simp [A]
  let P (b : BallBase D.Index) : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index :=
    ballPeriod E e H (1, b)
  have f_P (b : BallBase D.Index) (v : NumberField.InfinitePlace E) (y z : RealVectors E D.Index) :
      f v y (P b z) = 2 * π * (Φ v D.ξ).im *
      if v = v₀ then
        (e (star (y · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (z · v)) +
          (e (star (z · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (y · v)) - star (z · v) ⬝ᵥ H *ᵥ (y · v)
      else star (y · v) ⬝ᵥ β.map (Φ v) *ᵥ (z · v) :=
    ballFormAt_ballPeriod e H β b v y z
  obtain ⟨h_frame, h_posDef⟩ : IsFrameFor β g ∧
      ∀ v : NumberField.InfinitePlace E, (β.map (Φ v) * if v = v₀ then ℓ else 1).PosDef := hβ
  have h_herm_H : H.IsHermitian := by
    rw [← hH]
    exact h_frame.isHermitian_map
  refine ⟨A, fun b hb w hw ↦ ?_, fun b y z ↦ ?_, fun b c y z ↦ ?_⟩
  · -- The real part of the term at `v` is positive if `w` does not vanish at `v`, and the term is
    -- zero otherwise.
    have term_pos (v : NumberField.InfinitePlace E) (hv : (w · v) ≠ 0) :
        0 < (f v w (P b w)).re := by
      by_cases h : v = v₀
      · subst h
        simpa [f_P, pi_pos, two_mul, PEL.xi_im_pos_and_re_eq_zero] using
          re_form_lt_of_mem_positiveBall e h_herm_H hneg hb hv
      · simpa [f_P, h, pi_pos, PEL.xi_im_pos_and_re_eq_zero] using
          (h_posDef v).re_dotProduct_pos hv
    have term_nonneg (v : NumberField.InfinitePlace E) : 0 ≤ (f v w (P b w)).re := by
      by_cases hv : (w · v) = 0
      · simp [f, ballFormAt, hv]
      · exact (term_pos v hv).le
    -- `w ≠ 0` does not vanish at some place, where its term is positive.
    obtain ⟨v, hv⟩ : ∃ v : NumberField.InfinitePlace E, (w · v) ≠ 0 :=
      Function.ne_iff.1 (mt transpose_eq_zero.1 hw)
    rw [h_A, Complex.re_sum]
    exact sum_pos' (fun u _ ↦ term_nonneg u) ⟨v, mem_univ v, term_pos v hv⟩
  · -- Place by place: the terms with `e.symm (1, b)` are symmetric in `y`, `z` and cancel;
    -- `star a - a` is left, for `a` the Hermitian form at `v`, and `Φ v D.ξ` is purely imaginary.
    have term (v : NumberField.InfinitePlace E) :
        f v y (P b z) - f v z (P b y) = 2 * π * Complex.I *
          (2 * (Φ v D.ξ * star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v)).re : ℝ) := by
      set a : ℂ := star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v) with ha
      have diff : f v y (P b z) - f v z (P b y) = 2 * π * (Φ v D.ξ).im * (star a - a) := by
        rw [f_P, f_P, ha, star_dotProduct_mulVec_comm h_frame.isHermitian_map]
        split_ifs with h
        · rw [h, hH]
          ring
        · ring
      simp [diff, Complex.ext_iff, PEL.xi_im_pos_and_re_eq_zero]
      ring
    rw [h_A, h_A, ← sum_sub_distrib, sum_congr rfl fun v _ ↦ term v]
    simp [polarisationForm, mul_sum]
  · -- Each term of `f_P` is linear in one of `y`, `z` and antilinear in the other.
    rw [h_A, h_A]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [f_P, f_P]
    by_cases h_v : v = v₀ <;> simp [h_v, -smul_eq_mul, ← Pi.smul_def, mulVec_smul]

/-- A nonempty set `S` is the range of a map `r` that fixes every point of `S`. -/
lemma _root_.Set.Nonempty.exists_retraction {α : Type*} {S : Set α} (hS : S.Nonempty) :
    ∃ r : α → α, (∀ b : α, r b ∈ S) ∧ ∀ b ∈ S, r b = b := by
  classical
  obtain ⟨b₀, hb₀⟩ := hS
  exact ⟨fun b ↦ if b ∈ S then b else b₀, fun b ↦ by grind, fun b hb ↦ ite_eq_left hb⟩

/-- A real linear map `P` from (E ⊗ ℝ)ⁿ to the fibre `Existence.Variety.BallFibre` is injective if a form
`A` has Re A(w, P w) > 0 for every w ≠ 0. -/
private lemma injective_of_re_pos {P : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index}
    {A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ}
    (hA : ∀ w ≠ 0, 0 < (A w (P w)).re) : Function.Injective P := by
  refine (injective_iff_map_eq_zero P).2 fun w hw ↦ by_contra fun hw_ne ↦ ?_
  simpa [hw] using hA w hw_ne

/-- If a form `A` has Re A(w, P w) > 0 for every w ≠ 0 and the real isomorphism `Q` agrees with
`P`, then the form B = A ∘ Q⁻¹ on the fibre has Re B(u, u) > 0 for every u ≠ 0. -/
private lemma re_comp_symm_apply_self_pos {P : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index}
    {Q : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index}
    (hQ : ∀ w : RealVectors E D.Index, Q w = P w)
    {A : RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ}
    (hA : ∀ w ≠ 0, 0 < (A w (P w)).re) :
    ∀ u ≠ 0, 0 < ((A ∘L Q.symm) u u).re := by
  intro u hu
  simpa [← hQ] using hA (Q.symm u) (by simpa using hu)

/-- The period b ↦ `ballPeriod E e H (1, b) w` is affine in b; its derivative is v ↦
`ballPeriod E e H (0, v) w`. -/
private lemma hasFDerivAt_ballPeriod (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (w : RealVectors E D.Index) (b : BallBase D.Index) :
    HasFDerivAt (fun b' : BallBase D.Index ↦ ballPeriod E e H (1, b') w)
      (((ballPeriod E e H).flip w).toContinuousLinearMap ∘L .inr ℂ ℂ (BallBase D.Index)) b :=
  (ContinuousLinearMap.hasFDerivAt ((ballPeriod E e H).flip w).toContinuousLinearMap).comp b
    (hasFDerivAt_prodMk_right (1 : ℂ) b)

/-- The real vector spaces (E ⊗ ℝ)ⁿ and `Existence.Variety.BallFibre E D.Index` have the same
dimension. -/
lemma finrank_realVectors_eq_finrank_ballFibre :
    Module.finrank ℝ (RealVectors E D.Index) = Module.finrank ℝ (BallFibre E D.Index) := by
  zify
  simp [Fin.pos', finrank_real_of_complex, Module.finrank_pi_fintype]
  ring

/-- Let x = e⁻¹(1, b) have xᵀHx̄ ≠ 0, and let the real isomorphism `Q` agree with
`Existence.Variety.ballPeriod` at (1, b). Then `Q` is a period map (`Existence.Variety.IsPeriodMap`) for the
reflection `Existence.Variety.formReflection` for H in x̄. -/
private lemma isPeriodMap_formReflection_of_apply_eq_ballPeriod
    (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index) {H : Matrix D.Index D.Index ℂ}
    {b : BallBase D.Index} (hx : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0)
    {Q : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index}
    (hQ : ∀ w : RealVectors E D.Index, Q w = ballPeriod E e H (1, b) w) :
    IsPeriodMap (formReflection H (star (e.symm (1, b)))) Q := by
  simp_all [IsPeriodMap, ballPeriod, funext_iff, -smul_eq_mul, -Prod.smul_mk, -Pi.star_apply, ← Pi.sub_def,
    sub_mulVec, mulVec_smul, smul_mulVec, ← Pi.smul_def, Prod.ext_iff, vecMulVec_mulVec,
    ← dotProduct_mulVec, smul_smul, mulVec_sub]
  grind [smul_eq_mul]

open ThetaTori in
/-- Let `positiveBall e H` (the b with x = e⁻¹(1, b) satisfying Re ∑ x_i H_ij x̄_j > 0) be
connected. Let H = β.map (Φ v₀) be negative on the y ≠ 0 with (e ȳ).1 = 0, and let g be a frame for
β with β.map (Φ w) positive definite for every infinite place w ≠ v₀ and H * ℓ positive definite
(`IsSignedFrameFor g ℓ β`). Then some analytic family has domain `positiveBall e H` and frame g, and
at each b its reflection is `formReflection H u` for u = conj e⁻¹(1, b), and the period map of its
torus is `ballPeriod E e H (1, b)`: ℂ-linear in q, ℝ-linear in w, with value ((e⁻¹q)ᵀHw₀,
q₁y₂ − y₁q', (q₁w_v)_{v≠v₀}), where (y₁, y₂) = e(w̄₀). -/
lemma exists_analyticFamily_positiveBall (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ} (hS : IsConnected (positiveBall e H))
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).fst = 0 → star y ⬝ᵥ H *ᵥ y < 0)
    {ℓ : Matrix D.Index D.Index ℂ} {g : GL D.Index (𝔸f E)} {β : Matrix D.Index D.Index E}
    (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) :
    ∃ f : AnalyticFamily D,
      f.domain.carrier = positiveBall e H ∧
      f.frame = g ∧
      ∀ b ∈ f.domain,
        f.reflection b = formReflection H (star (e.symm (1, b))) ∧
        ⇑(f.torus b).realEquiv = ⇑(ballPeriod E e H (1, b)) := by
  -- The polarisation at `b` is the form `A` of `exists_form_along_ballPeriod`, read through the
  -- periods.
  obtain ⟨A, A_pos, A_alt, A_adj⟩ := exists_form_along_ballPeriod (D := D) e hneg hβ hH
  have ball_open : IsOpen (positiveBall e H) := isOpen_lt (by fun_prop) (by fun_prop)
  -- `r` is a retraction onto the ball, to have periods `P b` for all `b`.
  obtain ⟨r, hr, hr_eq⟩ := hS.nonempty.exists_retraction
  let x (b : BallBase D.Index) : D.Index → ℂ := e.symm (1, r b)
  have x_ne (b : BallBase D.Index) : x b ⬝ᵥ H *ᵥ star (x b) ≠ 0 := ne_zero_of_re_pos (hr b)
  let P (b : BallBase D.Index) : RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index :=
    ballPeriod E e H (1, r b)
  have hP_pos (b : BallBase D.Index) : ∀ w ≠ 0, 0 < (A w (P b w)).re := A_pos _ (hr b)
  -- By positivity of `A` the map `P b` is injective, so it is an isomorphism by dimension.
  have P_inj (b : BallBase D.Index) : Function.Injective (P b) := injective_of_re_pos (hP_pos b)
  let Q (b : BallBase D.Index) : RealVectors E D.Index ≃L[ℝ] BallFibre E D.Index :=
    ((P b).linearEquivOfInjective (P_inj b) finrank_realVectors_eq_finrank_ballFibre)
      |>.toContinuousLinearEquiv
  have hQ (b : BallBase D.Index) (w : RealVectors E D.Index) : Q b w = P b w := rfl
  have hper (b : BallBase D.Index) : IsPeriodMap (formReflection H (star (x b))) (Q b) :=
    isPeriodMap_formReflection_of_apply_eq_ballPeriod e (x_ne b) (hQ b)
  -- On the ball `Q b w = ballPeriod E e H (1, b) w` is affine in `b`.
  have hderiv {w : RealVectors E D.Index} (b : BallBase D.Index) (hb : b ∈ positiveBall e H) :
      HasFDerivAt (fun b' : BallBase D.Index ↦ Q b' w)
        (((ballPeriod E e H).flip w).toContinuousLinearMap ∘L .inr ℂ ℂ (BallBase D.Index)) b := by
    refine (hasFDerivAt_ballPeriod e H w b).congr_of_eventuallyEq ?_
    filter_upwards [ball_open.mem_nhds hb] with b' hb'
    simp [hQ, P, hr_eq b' hb']
  have h_alt (b : BallBase D.Index) (y z : RealVectors E D.Index) :
      A y (Q b z) - A z (Q b y) = 2 * π * Complex.I * polarisationForm D β y z :=
    A_alt (r b) y z
  have h_adj (b : BallBase D.Index) (c : E) (y z : RealVectors E D.Index) :
      A (cmEmbedding c • y) (Q b z) = A y (Q b (cmEmbedding (star c) • z)) := A_adj (r b) c y z
  -- `c` acts on the three components of the periods by `Φ v₀ c`, its conjugate and the `Φ v c`.
  have h_smul (b : BallBase D.Index) (c : E) (w : RealVectors E D.Index) :
      Q b (cmEmbedding c • w) =
        ((Φ v₀ c • (Q b w).1.1, star (Φ v₀ c) • (Q b w).1.2),
          fun v ↦ Φ v.val c • (Q b w).2 v) := by
    simp [hQ, P, ballPeriod, mulVec_smul, -smul_eq_mul, ← Pi.smul_def, smul_smul, Prod.ext_iff]
    simp [funext_iff, field, smul_sub, smul_smul]
  have h_pos (b : BallBase D.Index) : ∀ u ≠ 0, 0 < ((A ∘L (Q b).symm) u u).re :=
    re_comp_symm_apply_self_pos (hQ b) (hP_pos b)
  let family : AnalyticFamily D :=
    { domain := ⟨positiveBall e H, ball_open⟩
      isConnected := hS
      frame := g
      reflection b := formReflection H (star (x b))
      torus b :=
        { formMatrix := β, realEquiv := Q b
          automorphyForm := A ∘L (Q b).symm
          isFrameFor := hβ.left
          isPeriodMap := hper b
          -- the right side of `h_alt` is purely imaginary, and gives the Riemann form
          re_symm := by simp [reindex_equiv (Q b), ← sub_eq_zero, ← sub_re, h_alt, -Prod.forall]
          riemannForm_eq := by simp [riemannForm_def, h_alt, field]
          isPosRiemann := isPosRiemann_of_re_pos (h_pos b)
          reflection := ⟨star (x b), _, by simp [x_ne, ← dotProduct_mulVec], rfl⟩
          -- using! lets the two sides match after unfolding the equivalence
          adjoint c := by
            simpa [reindex_equiv (Q b), -Prod.forall, PeriodMap.intAction] using! h_adj b c
          exists_std_equiv := ⟨.refl ℂ (BallFibre E D.Index), fun a ↦ by
            simp [LinearMap.ext_iff, -Prod.forall, PeriodMap.intAction,
              h_smul, Prod.ext_iff, funext_iff]⟩ }
      analyticAt b hb w := analyticAt_of_eventually_differentiableAt
        (.mono (ball_open.mem_nhds hb) fun b' hb' ↦ (hderiv b' hb').differentiableAt)
      -- Test linearity on `Q b w` for `w` in the line of `b`: the `BallBase` component of the
      -- derivative along `v` is `-v` at this `w` and is antilinear in `w`, which forces `v = -v`.
      eq_zero_of_linear b hb v hlin := by
        let y : BallFibre E D.Index := Q b fun i _ ↦ star (x b) i
        have h_lin : (fderiv ℂ (Q · ((Q b).symm (Complex.I • y))) b v).1.2 =
            (Complex.I • fderiv ℂ (Q · ((Q b).symm y)) b v).1.2 :=
          congrArg (fun p : BallFibre E D.Index ↦ p.1.2) (hlin y)
        -- `hper ..` is the period equation of `Q b` with its vector left open, as a rewrite rule.
        simpa [ballPeriod, y, x, x_ne, ← hper .., (hderiv b hb).fderiv, two_smul, self_eq_neg, sub_mulVec,
          mulVec_smul, smul_mulVec, -smul_eq_mul, -Pi.star_apply, ← Pi.smul_def, vecMulVec_mulVec,
          ← dotProduct_mulVec, smul_smul] using h_lin
      form_const := by simp
      re_pos := h_pos }
  exact ⟨family, rfl, rfl, fun b hb ↦ by simp [family, x, hr_eq b hb, hQ, P, funext_iff]⟩

/-- If H is hermitian and a = ūᵀHu > 0, there are linear coordinates e : ℂⁿ ≅ ℂ × ℂ^(n−1) with
a·e(y)₁ = yᵀHu and e(ū) = (1, 0). In these coordinates the b for which x = e⁻¹(1, b) has Re xᵀHx̄ >
0 form a set star-convex at 0. -/
lemma exists_ball_chart (hH : H.IsHermitian) {u : n → ℂ} {a : ℂ} (ha : star u ⬝ᵥ H *ᵥ u = a)
    (hu : 0 < a) :
    ∃ e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n,
      StarConvex ℝ 0 (positiveBall e H) ∧
      (∀ y : n → ℂ, a * (e y).fst = y ⬝ᵥ H *ᵥ u) ∧
      e.symm (1, 0) = star u := by
  -- Split off the line through `star u`: the functional `y ↦ a⁻¹ * (y ⬝ᵥ H *ᵥ u)` is `1` at
  -- `star u`, and its kernel has dimension `card n - 1`.
  obtain ⟨e, he, he₀⟩ : ∃ e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n,
      (∀ y : n → ℂ, a * (e y).fst = y ⬝ᵥ H *ᵥ u) ∧ e.symm (1, 0) = star u := by
    let φ : (n → ℂ) →L[ℂ] ℂ := (a⁻¹ • (dotProductBilin ℂ ℂ).flip (H *ᵥ u)).toContinuousLinearMap
    have h_rightInv : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℂ (star u)) φ := by
      intro c
      simp [φ, ha, hu.ne']
    let j : (n → ℂ) ≃L[ℂ] ℂ × φ.ker :=
      ContinuousLinearEquiv.equivOfRightInverse φ (.toSpanSingleton ℂ (star u)) h_rightInv
    have h_rank : Module.finrank ℂ (ℂ × φ.ker) - 1 = Module.finrank ℂ (n → ℂ) - 1 :=
      congrArg (fun k : ℕ ↦ k - 1) j.finrank_eq.symm
    have rank_ker : Module.finrank ℂ φ.ker = Module.finrank ℂ (BallBase n) := by
      simpa -dsimp using h_rank
    exact ⟨j.trans (.prodCongr (.refl ℂ ℂ) (.ofFinrankEq rank_ker)), by simp -dsimp [j, φ, hu.ne']⟩
  refine ⟨e, fun b hb s t hs ht hst ↦ ?_, he, he₀⟩
  -- Put `x = e.symm (1, b)`. As `(x - star u) ⬝ᵥ H *ᵥ u = 0`, the cross terms vanish and the value
  -- of the form at `t • b` is `a + t ^ 2 * (x ⬝ᵥ H *ᵥ star x - a)`. Its real part is a convex
  -- combination of two positive numbers.
  set x : n → ℂ := e.symm (1, b) with hx
  have point_eq : e.symm (1, (t : ℂ) • b) = star u + t • (x - star u) :=
    e.injective (by simp [hx, ← he₀, ← Complex.coe_smul])
  have x_u : x ⬝ᵥ H *ᵥ u = a := by simp [hx, ← he]
  have u_x : star u ⬝ᵥ H *ᵥ star x = star a := by
    rw [← star_dotProduct_mulVec_comm hH (star x), star_star, x_u]
  have ha_re : 0 < a.re := (Complex.lt_def.1 hu).1
  have convex : 0 < a.re + t ^ 2 * ((x ⬝ᵥ H *ᵥ star x).re - a.re) :=
    (convex_Ioi 0).add_smul_sub_mem ha_re hb ⟨sq_nonneg t, by bound⟩
  simp [point_eq, ha, x_u, u_x, ← Complex.coe_smul, mulVec_add, mulVec_smul, mulVec_sub]
  linarith

end Existence.Variety
end BallModel
end
