module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower

/-!
# Complex automorphisms fixing the imaginary quadratic field

Given an automorphism `σ` of `ℂ`, either `σ` or its composition with complex conjugation fixes
the quadratic field and has the same absolute values as `σ`.

## Relation to the literature

Source: undetermined.
-/

open ClassField CyclotomicTower Existence MatrixAlgebra NumberFields

@[expose] public section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open NumberField InfinitePlace in
/-- If the restriction of `σ` to the imaginary quadratic field is not the inclusion,
the complex conjugate of that restriction is the inclusion. -/
lemma conjugateRestriction_eq (P : Parameters) (σ : ℂ ≃+* ℂ)
    (h : RingHom.domRestrict (σ : ℂ →+* ℂ) P.K ≠ P.K.subtype) :
    ComplexEmbedding.conjugate (RingHom.domRestrict (σ : ℂ →+* ℂ) P.K) = P.K.subtype :=
  (mk_eq_iff.1 (Subsingleton.elim _ _)).resolve_left h

open scoped Classical in
/-- Use `σ` if it fixes `P.K`, and complex conjugation composed with `σ` otherwise,
to obtain an automorphism fixing `P.K`. -/
noncomputable def normPreservingAut (P : Parameters) (σ : ℂ ≃+* ℂ) : Gal(ℂ/P.K) :=
  if h : RingHom.domRestrict (σ : ℂ →+* ℂ) P.K = P.K.subtype then
    .ofRingEquiv (f := σ) (RingHom.congr_fun h)
  else .ofRingEquiv (f := σ.trans starRingAut) (RingHom.congr_fun (P.conjugateRestriction_eq σ h))

/-- Every automorphism of `ℂ` has the same absolute values as some automorphism over the
imaginary quadratic field `K`. -/
lemma normPreservingAut_spec (P : Parameters) (σ : ℂ ≃+* ℂ) :
    ∀ z : ℂ, ‖σ z‖ = ‖P.normPreservingAut σ z‖ := by
  unfold normPreservingAut
  split
  · exact fun _ ↦ rfl
  · exact fun z ↦ (norm_star (σ z)).symm

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
