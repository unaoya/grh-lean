module

public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.MarkedOrbits.MarkedPairs
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices

/-!
# Analytic families of theta tori

Define analytic families and show that their theta coordinates vary analytically.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The period families here are described in a ball chart.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-!
## Analytic families of theta tori and analytic theta coordinates

A theta torus (`Existence.ThetaTori.ThetaTorus`) has a period map Q onto V, a form B and lattices
`Existence.ThetaTori.PeriodMap.latticeOver` S. Its theta functions for the lattice over S = `D.lagrangian`
are the multiples of one function, chosen for each b with no regularity in b, and
`Existence.ThetaTori.PeriodMap.thetaCoord` lists its normalised translates by t ∈ T. The factor c(b)
replaces the chosen function by a Poincaré series (`ThetaFunction.IsAppellHumbert.poincareSeries`), which does
depend analytically on b.
-/

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety UnitaryGroups.Variety

open ThetaTori PeriodMap IsAppellHumbert

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

/-- A family of theta tori with fixed frame g over a parameter domain U = `domain` in ℂ^(n−1). The
periods are analytic, and their differential is injective modulo ℂ-linear maps. The matrix β and the
forms B(Q·, ·) are constant, and Re B is positive definite. -/
structure AnalyticFamily (D : PEL E) where
  /-- The parameter domain, an open subset of ℂⁿ⁻¹. -/
  domain : TopologicalSpace.Opens (BallBase D.Index)
  /-- The domain is non-empty and connected. -/
  isConnected : IsConnected domain.1
  /-- The adelic frame g, the same for all members of the family. -/
  frame : GL D.Index (𝔸f E)
  /-- The reflection J_b attached to the parameter b. -/
  reflection : BallBase D.Index → Matrix D.Index D.Index ℂ
  /-- The theta torus of the point (g, J_b), with period map Q_b onto the fixed space
  V = `Existence.Variety.BallFibre`. -/
  torus (b : BallBase D.Index) : ThetaTorus D frame (reflection b) (BallFibre E D.Index)
  /-- For each vector w, the period b ↦ Q_b w is analytic at every point of the domain. -/
  analyticAt : ∀ b₀ ∈ domain, ∀ w : RealVectors E D.Index, AnalyticAt ℂ (torus · |>.realEquiv w) b₀
  /-- On the domain, the derivative of Q in the direction v is complex linear for the complex
  structure given by Q_b only if v = 0. -/
  eq_zero_of_linear : ∀ b ∈ domain, ∀ v : BallBase D.Index,
    let d (y : BallFibre E D.Index) := fderiv ℂ (torus · |>.realEquiv ((torus b).realEquiv.symm y))
      b v
    (∀ y : BallFibre E D.Index, d (Complex.I • y) = Complex.I • d y) → v = 0
  /-- The matrix β over E and the complex linear forms B(Q_b w, ·) on V do not depend on b. -/
  form_const (b' b : BallBase D.Index) :
      (torus b).formMatrix = (torus b').formMatrix ∧
      ∀ w : RealVectors E D.Index, (torus b).automorphyForm ((torus b).realEquiv w) =
        (torus b').automorphyForm ((torus b').realEquiv w)
  /-- For every b, the real part of B(u, u) is positive for u ≠ 0. -/
  re_pos (b : BallBase D.Index) : ∀ u ≠ (0 : BallFibre E D.Index),
    0 < ((torus b).automorphyForm u u).re

attribute [local fun_prop] analyticAt_fst analyticAt_snd ContinuousLinearMap.analyticAt

/-- Let `c b • φ b` be a family of functions whose value at `(b, z)` is analytic in `(b, z)` at
`(b₀, w)` and nonzero there. Then `c b` is a unit for all `b` near `b₀`. -/
private lemma eventually_isUnit_of_analyticAt_of_apply_ne_zero {c : BallBase D.Index → ℂ}
    {φ : BallBase D.Index → BallFibre E D.Index → ℂ} {b₀ : BallBase D.Index}
    {w : BallFibre E D.Index}
    (h_an : AnalyticAt ℂ (fun p : BallBase D.Index × BallFibre E D.Index ↦ (c p.1 • φ p.1) p.2)
      (b₀, w))
    (h_ne : (c b₀ • φ b₀) w ≠ 0) :
    ∀ᶠ b : BallBase D.Index in nhds b₀, IsUnit (c b) := by
  -- The value at `w` is continuous in `b`, so it stays nonzero near `b₀`.
  have h_near : ∀ᶠ b : BallBase D.Index in nhds b₀, (c b • φ b) w ≠ 0 :=
    h_an.curry_left.continuousAt.eventually_ne h_ne
  exact h_near.mono fun b hb ↦ (left_ne_zero_of_mul (show c b * φ b w ≠ 0 from hb)).isUnit

/-- Let f be an analytic family of theta tori, b₀ in its domain, and θ_t(b, ·) (t ∈ T) the theta
coordinates of the member b, functions on V. There is a function c of b such that
(a) for each t, the function (b, z) ↦ c(b)·θ_t(b, z) is analytic at every point (b₀, z);
(b) c(b) ≠ 0 for b near b₀.
The factor is the same for all t and z, so the projective point (θ_t(b, z))_t is unchanged. -/
lemma AnalyticFamily.exists_analytic_thetaCoord (f : AnalyticFamily D) {b₀ : BallBase D.Index}
    (hb₀ : b₀ ∈ f.domain) :
    ∃ c : BallBase D.Index → ℂ,
      (∀ (z : BallFibre E D.Index) (t : D.dualTorsion),
        AnalyticAt ℂ
          (fun p : BallBase D.Index × BallFibre E D.Index ↦
            (c p.1 • fun s : D.dualTorsion ↦ (f.torus p.1).thetaCoord s p.2) t)
          (b₀, z)) ∧
      ∀ᶠ b : BallBase D.Index in nhds b₀, IsUnit (c b) := by
  -- The theta functions of the member `b` are multiples of its generator `φ b`. So a Poincaré
  -- series of `b` is `c b • φ b`; moved to the fixed lattice of `b₀` it is a series with
  -- parameters analytic in `b`, and it is not zero at `b₀`.
  let Q (b : BallBase D.Index) : BallFibre E D.Index ≃L[ℝ] BallFibre E D.Index :=
    (f.torus b₀).realEquiv.symm.trans (f.torus b).realEquiv
  let φ (b : BallBase D.Index) : BallFibre E D.Index → ℂ := (f.torus b).lagrangianTheta
  -- A point `w` where the Poincaré series of `b₀` does not vanish.
  obtain ⟨w, hw⟩ : ∃ w : BallFibre E D.Index,
      (f.torus b₀).isAppellHumbert_latticeOver_lagrangian.poincareSeries w w ≠ 0 := by
    obtain ⟨-, -, -, -, h_nonzero⟩ :=
      (f.torus b₀).isAppellHumbert_latticeOver_lagrangian.poincareSeries_mem_thetaSpace_and_quotMean
        (f.re_pos b₀)
    exact h_nonzero
  have h_mult (b : BallBase D.Index) : ∃ c : ℂ,
      c • φ b = (f.torus b).isAppellHumbert_latticeOver_lagrangian.poincareSeries (Q b w) := by
    obtain ⟨-, -, h_theta, -⟩ :=
      (f.torus b).isAppellHumbert_latticeOver_lagrangian.poincareSeries_mem_thetaSpace_and_quotMean
        (f.re_pos b)
    exact (f.torus b).exists_smul_lagrangianTheta_eq (h_theta (Q b w))
  choose c hc using h_mult
  have hQ_an (y : RealVectors E D.Index) (z : BallFibre E D.Index) :
      AnalyticAt ℂ (fun p : BallBase D.Index × BallFibre E D.Index ↦ (f.torus p.1).realEquiv y)
        (b₀, z) :=
    (f.analyticAt b₀ hb₀ y).comp_of_eq analyticAt_fst rfl
  -- The comparison map `Q b` carries the lattice of `b₀` onto that of `b`.
  have h_latt (b : BallBase D.Index) (x : BallFibre E D.Index) :
      x ∈ (f.torus b₀).latticeOver D.lagrangian ↔
        (Q b).toEquiv x ∈ (f.torus b).latticeOver D.lagrangian := by
    simp [Q, mem_classLattice, ContinuousLinearEquiv.eq_symm_apply]
  -- The series over the lattice of `b₀`, with `B` and `multiplier` of `b₀`; only `Q b` depends on
  -- `b`.
  let term (p : BallBase D.Index × BallFibre E D.Index)
      (l : (f.torus b₀).latticeOver D.lagrangian) : ℂ :=
    ((f.torus b₀).automorphyForm w (p.2 - Q p.1 w + Q p.1 l) - (f.torus b₀).automorphyForm l p.2 -
      (f.torus b₀).automorphyForm l (Q p.1 l) / 2).exp / (f.torus b₀).multiplier l
  have h_series_an (z : BallFibre E D.Index) :
      AnalyticAt ℂ (fun p : BallBase D.Index × BallFibre E D.Index ↦ ∑' l, term p l) (b₀, z) := by
    have hQ : ∀ᶠ b : BallBase D.Index in nhds b₀, ∀ x : BallFibre E D.Index,
        AnalyticAt ℂ (fun b' : BallBase D.Index ↦ (Q b').toContinuousLinearMap x) b :=
      (f.domain.isOpen.eventually_mem hb₀).mono fun b hb x ↦ f.analyticAt b hb _
    have h_pos (x : BallFibre E D.Index) (hx : x ≠ 0) :
      0 < ((f.torus b₀).automorphyForm x (Q b₀ x)).re := by
      simp [Q, re_pos, hx]
    have h_param : AnalyticAt ℂ (fun p ↦ (p.1, (f.torus b₀).automorphyForm w, p.2 - Q p.1 w, p.2))
      (b₀, z) := by
      dsimp [Q]
      fun_prop
    -- A theta series with positive quadratic part is analytic in all its parameters.
    obtain ⟨-, h_sum_an⟩ :=
      (f.torus b₀).isAppellHumbert_latticeOver_lagrangian.summable_and_analyticAt_tsum hQ h_pos
        ((f.torus b₀).automorphyForm w, z - Q b₀ w, z)
    exact (h_sum_an.comp_of_eq h_param rfl).congr .rfl
  -- Term by term it is the Poincaré series of `b`, as `β` and `B (Q ·)` are free of `b`
  -- (`f.form_const`).
  have h_series_eq (p : BallBase D.Index × BallFibre E D.Index) :
      ∑' l, term p l = (c p.1 • φ p.1) p.2 := by
    have h_term : ∀ l : (f.torus b₀).latticeOver D.lagrangian, term p l =
        (f.torus p.1).isAppellHumbert_latticeOver_lagrangian.poincareTerm (Q p.1 w) p.2
          ((Q p.1).toEquiv.subtypeEquiv (h_latt p.1) l) := by
      simp [term, Q, poincareTerm, f.form_const b₀, canonicalMultiplier, intAction,
        riemannForm_eq, mem_classLattice]
    calc
      _ = (f.torus p.1).isAppellHumbert_latticeOver_lagrangian.poincareSeries (Q p.1 w) p.2 := by
        rw [tsum_congr h_term, Equiv.tsum_eq, poincareSeries]
      _ = _ := by rw [hc]
  have h_lift_an (z : BallFibre E D.Index) : AnalyticAt ℂ (fun p ↦ (c p.1 • φ p.1) p.2) (b₀, z) :=
    (h_series_an z).congr (.of_forall h_series_eq)
  refine ⟨c, fun z t ↦ ?_, ?_⟩
  · -- `thetaCoord t` is a translate of `φ b` by a vector analytic in `b`, times a constant and an
    -- exponential.
    simp [thetaCoord, normalizedShift, PeriodMap.torsionLift, thetaShift, f.form_const b₀,
      canonicalMultiplier, intAction, riemannForm_eq, mul_left_comm (c _)]
    -- The goal is a constant times an exponential in `p` times `c p.1 • φ p.1` at a translate.
    refine AnalyticAt.mul ?_ (AnalyticAt.mul ?_ ?_)
    · fun_prop
    · fun_prop
    · exact (h_lift_an _).comp₂ analyticAt_fst (analyticAt_snd.add (hQ_an _ z))
  · -- The value of `c b • φ b` at `w` is continuous in `b` and not zero at `b₀`.
    have h_ne : (c b₀ • φ b₀) w ≠ 0 := by
      rw [hc]
      simpa [Q] using hw
    exact eventually_isUnit_of_analyticAt_of_apply_ne_zero (h_lift_an w) h_ne

end Existence.Variety

end
