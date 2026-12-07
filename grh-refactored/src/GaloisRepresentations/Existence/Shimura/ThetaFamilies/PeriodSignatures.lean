module

public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.MarkedOrbits.MarkedPairs
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices

/-!
# Signatures of polarised period maps

Express the signature of the Hermitian period matrix.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The period families here are described in a ball chart.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-!
## The signature of the hermitian matrix of a polarised period map

The matrix `β` over `E` of a polarised period map (`Existence.ThetaTori.PeriodMap`) for the frame `g` and
the complex matrix `ℓ` satisfies the sign condition `UnitaryGroups.Variety.IsSignedFrameFor g ℓ`.
-/

section PeriodSignature

open Pi ComplexOrder AutomorphicForm.Variety ClassField.Variety Existence.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety UnitaryGroups.Variety

open NumberFields.ThetaTori ThetaFunction.ThetaTori in
/-- The matrix `β` of a polarised period map for `(g, ℓ)` has `g` as a frame (`gᴴ β g` is a
scalar matrix, a unit of `Ẑ`), `Φ v β` is positive definite for every infinite place `v ≠ v₀`,
and `Φ v₀ β * ℓ` is positive definite (hermitian in particular). -/
lemma Existence.ThetaTori.PeriodMap.isSignedFrameFor {E : Type} [Field E] [CMBase E] {V : Type}
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    (x : PeriodMap D g ℓ V) :
    IsSignedFrameFor g ℓ x.formMatrix := by
  refine ⟨x.isFrameFor, fun v ↦ ?_⟩
  -- Test the Riemann form on vectors `q a` concentrated at the place `v`. There `x.realEquiv`
  -- carries `I • ite (v = v₀) ℓ 1` to multiplication by `I` and `polarisationForm` has a single
  -- term, which gives `h_riemannForm_I_smul`; symmetry and positivity of the Riemann form then pass
  -- to `H`.
  set H : Matrix D.Index D.Index ℂ := x.formMatrix.map (Φ v) * ite (v = v₀) ℓ 1 with hH
  let q (a : D.Index → ℂ) : V := x.realEquiv (Pi.single v ∘ a)
  -- `Φ v D.ξ` is purely imaginary, so `Φ v D.ξ * I = -(Φ v D.ξ).im`
  have h_riemannForm_I_smul (a b : D.Index → ℂ) :
      -(2 * ((Φ v D.ξ).im * (star a ⬝ᵥ H.mulVec b).re)) =
        x.automorphyForm.riemannForm (Complex.I • q b) (q a) := by
    have h_per :
        x.automorphyForm.riemannForm
            (x.realEquiv (Complex.I • fun i u ↦
              (if u = v₀ then ℓ else 1).mulVec
                (fun j ↦ (Pi.single v ∘ b : RealVectors E D.Index) j u) i))
            (q a) =
          x.automorphyForm.riemannForm (Complex.I • x.realEquiv (Pi.single v ∘ b)) (q a) :=
      congrArg (fun p : V ↦ x.automorphyForm.riemannForm p (q a)) (x.isPeriodMap (Pi.single v ∘ b))
    simpa +contextual [q, hH, x.riemannForm_eq, polarisationForm, Fintype.sum_eq_single v,
      ← zero_def, D.xi_im_pos_and_re_eq_zero, ← smul_def, Matrix.mulVec_smul, -smul_eq_mul,
      smul_eq_mul _ (_ ⬝ᵥ _), -mul_ite] using h_per
  -- symmetry of `Re B` makes `riemannForm (I • y) z` symmetric in `y` and `z`
  have h_symm (y z : V) :
      x.automorphyForm.riemannForm (Complex.I • y) z = x.automorphyForm.riemannForm (Complex.I • z)
        y := by
    simpa [riemannForm_def, x.re_symm] using x.re_symm (Complex.I • _) (Complex.I • _)
  have h_re (a b : D.Index → ℂ) : (star a ⬝ᵥ H.mulVec b).re = (star b ⬝ᵥ H.mulVec a).re := by
    simpa [← h_riemannForm_I_smul, ne_of_gt, D.xi_im_pos_and_re_eq_zero] using h_symm (q b) (q a)
  -- test `h_re` on multiples of two basis vectors
  have h_herm : H.IsHermitian := by
    refine .ext fun i j ↦ ext_inner_right ℝ fun c ↦ ?_
    simpa using h_re (Pi.single j 1) (Pi.single i c)
  refine .of_dotProduct_mulVec_pos h_herm fun u hu ↦
    ⟨?_, (h_herm.im_star_dotProduct_mulVec_self u).symm⟩
  -- positivity of the Riemann form at `q u`, together with `0 < (Φ v D.ξ).im`
  have hq : q u ≠ 0 := by simp_all [q, funext_iff, single_apply]
  have h_form_pos : 0 < x.automorphyForm.riemannForm (q u) (Complex.I • q u) :=
    x.isPosRiemann.riemannForm_pos (q u) hq
  -- By `h_riemannForm_I_smul` and the alternation of the Riemann form, this value is
  -- `2 Im (Φ v D.ξ) re H(u, u)`.
  have h_form_eq :
      x.automorphyForm.riemannForm (q u) (Complex.I • q u) =
        2 * ((Φ v D.ξ).im * (star u ⬝ᵥ H.mulVec u).re) := by
    rw [riemannForm_swap, ← h_riemannForm_I_smul, neg_neg]
  have h_prod : 0 < (Φ v D.ξ).im * (star u ⬝ᵥ H.mulVec u).re := by
    rw [h_form_eq] at h_form_pos
    linarith
  simpa using pos_of_mul_pos_right h_prod (D.xi_im_pos v).le

end PeriodSignature

end
