module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems
public import New.ThetaLift.SingleLifts.AdjointThetaLift

/-!
# Hecke polynomials of a single lift

Apply the eigensystem decomposition to the lift from the principal-level forms and prove
that its image is killed by the Hecke operator at the lift root.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace New.Data

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character, let `1 ≤ j ≤ m`, and let `y` be a form of level `J_M` on `W_j` in
`D.eigenPart (D.spaceW j) p`: each `D.heckeOperator (w, i)`, which is `T_{w,i}` at a split place `w`
not above `M` and `0` elsewhere, acts on `y` by `p (w, i)`. Then at each split `w` with `w`, `w̄`
off the chosen places and those of the twist, the lift `D.singleLift ϑ j y` is spherical. Its Hecke
polynomial is the q-Pochhammer polynomial of rank `t` times the rank `r` polynomial of the
eigenvalues `p (w, ·)`, both at rescaled variables. -/
theorem hasLiftHeckePolynomial_singleLift (ϑ : D.TameChar) {j : D.LiftIndex}
    {p : FinPlace D.E × ℕ → ℂ} {y : D.PrincipalForm (D.spaceW j)}
    (hy : y ∈ D.eigenPart (D.spaceW j) p) :
    (D.descentPair ϑ j).HasLiftHeckePolynomial (D.singleLift ϑ j y) fun (w : FinPlace D.E) (i : ℕ) ↦
      p (w, i) := by
  intro w hw hw_off
  -- The chosen places are among the places of the pair.
  have h_off : w ∉ (Set.range D.chosenPlace).conjClosure := by simp_all [descentPair, levelPlaces]
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).hasHeckePolynomial_thetaLift (D.fitsParams_descentPair ϑ j) hw hw_off
    (D.hasHeckePolynomial_of_mem_eigenPart _ hy ⟨hw, h_off⟩)

/-- Let `ϑ` be a tame character, let `1 ≤ j ≤ m`, and let `w` be a split place such that `w` and
`w̄` are neither chosen places nor places of the twist. The Hecke polynomial operator
`H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i}` on the forms on `V_j`, at the value `X = (α q^{t−1})⁻¹`,
kills the lift `D.singleLift ϑ j y` of every form `y` of level `J_M` on `W_j`. Here `q` is the norm
of `w` and `α` is the Frobenius value at `w` of the character `(D.descentPair ϑ j).charW`, the
character of the pair on the side of `W_j`. -/
theorem heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero (ϑ : D.TameChar) {j : D.LiftIndex}
    {w : FinPlace D.E} (hw : star w ≠ w) (hw_off : w ∉ (D.descentPair ϑ j).places.conjClosure)
    (y : D.PrincipalForm (D.spaceW j)) :
    (D.descentPair ϑ j).heckePolyOnForms hw hw_off ((D.descentPair ϑ j).liftHeckeRoot w)
      (D.singleLift ϑ j y) = 0 := by
  -- The forms with an eigensystem span, and the lift of such a form is killed.
  let heckeCompLift : D.PrincipalForm (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
    (D.descentPair ϑ j).heckePolyOnForms hw hw_off ((D.descentPair ϑ j).liftHeckeRoot w) ∘ₗ
      D.singleLift ϑ j
  have h_eigen (p : FinPlace D.E × ℕ → ℂ) :
      D.eigenPart (D.spaceW j) p ≤ LinearMap.ker heckeCompLift :=
    fun x hx ↦ heckePolyOnForms_liftHeckeRoot_eq_zero hw hw_off
      (D.hasLiftHeckePolynomial_singleLift ϑ hx)
  exact (D.iSup_eigenPart_eq_top (D.spaceW j)).ge.trans (iSup_le h_eigen) Submodule.mem_top

end New.Data
