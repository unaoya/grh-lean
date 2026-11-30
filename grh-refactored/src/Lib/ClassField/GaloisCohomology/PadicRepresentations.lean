module

public import Lib.General.Algebra.AdicCompletion
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
public import Lib.ClassField.GaloisActions.GaloisDefs
public import Lib.General.NumberTheory.PadicAlgebraicClosure

/-! # Representations over p-adic fields and restriction of scalars -/

@[expose] public section

namespace New.Lift

open TensorProduct LinearMap

variable {p : ℕ} [ThePrime p] {T T' T'' A : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [Algebra ℤ_[p] A] (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

/-- The `A`-bilinear map `(A ⊗ T) × (A ⊗ T') → A ⊗ T''` obtained from a `ℤ_p`-bilinear map
`b : T × T' → T''` by extension of scalars. -/
noncomputable def baseChangePairing : A ⊗[ℤ_[p]] T →ₗ[A] A ⊗[ℤ_[p]] T' →ₗ[A] A ⊗[ℤ_[p]] T'' :=
  (baseChangeHom ℤ_[p] A T' T'' ∘ₗ b).liftBaseChange A

end New.Lift

namespace New.Period

/-- A group `Γ` together with a homomorphism `j` from `Γ` to `Gp p` = Gal(Q̄_p/Q_p) whose image
is open. -/
class OverGp (Γ : Type*) (p : outParam ℕ) [Fact p.Prime] [Group Γ] where
  /-- The homomorphism from the group to `New.Gp p`. -/
  toGp : Γ →* Gp p
  /-- The image of the homomorphism is open in `New.Gp p`. -/
  isOpen_range : Fact (IsOpen (SetLike.coe toGp.range))

attribute [instance] OverGp.isOpen_range

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]

/-- `(s, m)` is a Weil pair: `s` in `Gp p` acts on the residue field of the valuation ring of Q̄_p
as `x ↦ x ^ (1 / p ^ m)`, that is, `s⁻¹` is a Frobenius element for `p ^ m`; `m = 0` means
inertia. -/
def IsWeilPair (s : Gp p) (m : ℕ) : Prop := IsFrob (intQpBar p) (p ^ m) s⁻¹

end New.Period

namespace New.Period

variable {p : ℕ} [ThePrime p] {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T]
  [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  {ρ : Representation R Γ T}

variable (ρ) in
/-- A representation over `R`, read as a representation over `ℤ_[p]`. -/
noncomputable abbrev overZp : Representation ℤ_[p] Γ T := actionRep ℤ_[p] T ρ

end New.Period

namespace New.Period

open Matrix

/-- A finite index type m with a group homomorphism Γ → GL_m(ℚ̄_p): a matrix representation of
unspecified dimension. -/
structure PadicRep (Γ : Type*) [Group Γ] (p : ℕ) [ThePrime p] where
  /-- The index set of the rows and columns. -/
  {Index : Type}
  /-- The index set is finite. -/
  [fintypeIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]
  /-- The homomorphism from `Γ` to invertible matrices over the algebraic closure of `ℚ_p`. -/
  rep : Γ →* GL Index (PadicAlgCl p)

attribute [instance] PadicRep.fintypeIndex PadicRep.decEqIndex

end New.Period
