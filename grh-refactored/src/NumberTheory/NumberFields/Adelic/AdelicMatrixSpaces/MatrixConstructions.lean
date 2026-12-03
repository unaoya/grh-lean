module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices

/-! # Constructions on matrices and the diagonal adelic embedding -/

open Analysis MatrixAlgebra NumberFields

namespace MatrixAlgebra.U
end MatrixAlgebra.U
namespace NumberFields.GL
end NumberFields.GL

@[expose] public section

noncomputable section

namespace NumberFields.Exchange

open Finset Fintype

variable {α : Type*} [Fintype α] (a : α → ℤˣ)

/-- The number of indices `i` with sign `a i = -1`. It is additive over `a ⊕ᵥ b`, the sign vector
`Sum.elim a b` on `α ⊕ β` (`MatrixAlgebra.Exchange.negCount_sumElim`). -/
@[local simp]
def negCount : ℕ := Fintype.card {x // a x = -1}

end NumberFields.Exchange

end

namespace NumberFields

open Matrix Module

variable {n A W E : Type*} [Fintype n] [DecidableEq n] {m : Type*}

omit [DecidableEq n] in
/-- For a matrix x over a field k with columns indexed by n, the number of columns minus the rank
of x is the dimension of the kernel of x acting on column vectors. -/
lemma card_sub_rank_eq_finrank_ker {k : Type*} [Field k] (x : Matrix m n k) :
    Fintype.card n - x.rank = finrank k x.mulVecLin.ker := by
  grind [finrank_pi, rank, x.mulVecLin.finrank_range_add_finrank_ker]

end NumberFields

namespace NumberFields

open Finset Units Equiv Matrix WithZero Valued IsLocalRing PEquiv

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The homomorphism sending a permutation σ to the permutation matrix in GL_n(R) that maps e_i
to e_{σ(i)}. -/
abbrev permGL : Perm n →* GL n R := permMatrixHom.toHomUnits

end NumberFields

section

open U MeasureTheory ENNReal Fintype Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} [IsHermitianInvolution J]

omit [IsHermitianInvolution J] in
theorem IsProperMap.monoidHom_id : IsProperMap (MonoidHom.id (U J)) := by simp

end

noncomputable section

namespace NumberFields

open Complex Matrix NormedSpace Topology U Norms.L2Operator VectorField ContDiff Ring Module

variable {n : Type} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {J : Matrix n n ℂ}

variable (n E) in
/-- The space of real-smooth functions from complex `n × n` matrices to `E`. -/
def smoothMatrixFunctions : Submodule ℂ (Matrix n n ℂ → E) where
  carrier := {f : Matrix n n ℂ → E | ContDiff ℝ ∞ f}
  add_mem' := ContDiff.add (n := ∞)
  zero_mem' := contDiff_const (n := ∞)
  smul_mem' c _ := ContDiff.const_smul (n := ∞) c

open MatrixAlgebra.U in
@[fun_prop]
theorem _root_.MatrixAlgebra.U.continuous_mat : Continuous fun g : U J ↦ (g.val.val : Matrix n n ℂ) := by fun_prop

end NumberFields

end

noncomputable section

namespace NumberFields

open Matrix Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ)

/-- The algebra of complex matrices commuting with diag(ε), that is the block diagonal matrices
for the signs ε. -/
def blockDiagAlg : Subalgebra ℂ (Matrix n n ℂ) := Subalgebra.centralizer ℂ {signMatrix ε}

/-- For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as an element
of U(diag ε). -/
def diagTorus (t : n → Circle) : USign ε :=
  ⟨IsUnit.unit (a := diagonal fun i ↦ t i) (by simp [Pi.isUnit_iff]),
    by simp [U, signMatrix, field, ← Circle.coe_inv_eq_conj]⟩

/-- The underlying matrix of the diagonal torus element is diagonal with entries `t i`. -/
@[simp]
lemma diagTorus_val (t : n → Circle) :
    (diagTorus (ε := ε) t).val.val = Matrix.diagonal (fun i ↦ (t i : ℂ)) := rfl

end NumberFields

end

namespace NumberFields.GL
open MatrixAlgebra.GL

open Matrix

variable {Φ : Type} {R : Type _} [CommRing R]
  {n n' : Φ → Type} [∀ τ : Φ, DecidableEq (n τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) (s : Φ → R)

/-- For square matrices `g τ` and scalars `s τ`, the block diagonal matrix `diag(g τ, s τ)`,
reindexed by `n' τ` through the bijection `ι τ : n τ ⊕ Unit ≃ n' τ`. -/
noncomputable def blockScalar (τ : Φ) : Matrix (n' τ) (n' τ) R :=
  ((g τ).fromBlocks 0 0 (diagonal fun _ ↦ s τ)).reindex (ι τ) (ι τ)

end NumberFields.GL

noncomputable section

namespace NumberFields.Variety

open NumberField Matrix GeneralLinearGroup

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The diagonal embedding of `GL n E` in `GL n (𝔸f E)`. -/
abbrev toFinGL {E : Type} [Field E] [NumberField E] : GL n E →* GL n (𝔸f E) :=
  GeneralLinearGroup.map (algebraMap E (𝔸f E))

end NumberFields.Variety

end

noncomputable section

namespace NumberFields.Variety

open NumberField Matrix GeneralLinearGroup Prod MulAction

variable {n : Type} [Fintype n] [DecidableEq n]
  {E : Type} [Field.{0} E] [NumberField E] (K : Subgroup (GL n (𝔸f E)))

/-- Triples (xK, y, z): a coset of `K` in GL_n of the finite adeles, an element `y` of GL_n(E), and
a mark `z : Z`. In `Existence.Variety.countTerm` the type of marks is `Z = n`, the index of an eigenvalue
of `y`; the default is `Z = ℂ`. GL_n(E) acts by left multiplication on the coset, by
conjugation on `y`, and trivially on the mark. -/
def MarkedTriple (Z : Type := ℂ) : Type := (GL n (𝔸f E) ⧸ K) × GL n E × Z

instance {Z : Type} : MulAction (GL n E) (MarkedTriple K Z) :=
  @mulAction _ _ _ _ (.compHom _ toFinGL)
    (@mulAction _ _ _ _ (.compHom _ MulAut.conj) (.ofEndHom 1))

end NumberFields.Variety

end

section

open Matrix Kronecker

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Kronecker product x ⊗ y of invertible matrices x and y over a commutative semiring, as
an invertible matrix with inverse x⁻¹ ⊗ y⁻¹. -/
@[local simp]
noncomputable def NumberFields.kroneckerGL [CommSemiring R] (x : GL m R) (y : GL n R) : GL (m × n) R where
  val := x ⊗ₖ y
  inv := x⁻¹.val ⊗ₖ y⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]

end
