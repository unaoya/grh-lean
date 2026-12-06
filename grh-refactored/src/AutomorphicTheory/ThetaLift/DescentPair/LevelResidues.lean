module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-!
# Residue levels of a family of split places

Let M be the chosen places and Q the twist places of `AutomorphicForm.LevelPlaces`.
The embedding of a family `g` on M is (diag(g_w, 1), 1) on (M, Q).
The twist family of `A` on Q is (1, A_w⁻¹).

## Relation to the literature

See `Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels` for congruence subgroups obtained by reduction
at split places.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace AutomorphicForm.LevelPlaces
end AutomorphicForm.LevelPlaces

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Matrix NumberField Subgroup Sum

section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] (S : LevelPlaces E) (u : r ↪ n)

open AutomorphicForm.LevelPlaces in
/-- The finite group given by the product over the M-places w of GL_r of the residue field at w. -/
abbrev _root_.AutomorphicForm.LevelPlaces.ChosenGL (r : Type) [Fintype r] [DecidableEq r] : Type :=
  ∀ i : S.ChosenIndex, GL r (ResField (S.chosenPlace i))

/-! ### Levels at the places of M and Q -/

-- Two spellings of one place are compared without unfolding its ring of integers.
attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

/-- The homomorphism sending (g_w) in ∏_M GL_r(k_w) to the family equal to diag(g_w, 1) at the
places of M and 1 at those of Q. -/
def firstBlockHom :
    S.ChosenGL r →* ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)) :=
  MonoidHom.pi fun
    | .inl i => (extendGL u).comp (Pi.evalMonoidHom _ i)
    | .inr _ => 1

/-- At a place of Q the component of `firstBlockHom S u g` is 1. -/
lemma firstBlockHom_apply_inr (g : S.ChosenGL r) (i : S.TwistIndex) :
    firstBlockHom S u g (inr i) = 1 := rfl

/-- The group of families in GL_n(k_w) that at the places of M fix the basis vectors indexed by u,
and at the places of Q preserve the span of the other basis vectors. -/
def descentResidueLevel : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex,
  GL n (ResField (S.placeAt i))) :=
  pi Set.univ fun
    | .inl i => MulAction.stabilizer (GL n (ResField (S.placeAt (inl i))))
        (inclMatrix (ResField (S.placeAt (inl i))) u).col
    | .inr _ => rangeParabolic u

omit [Fintype r] [DecidableEq r] in
/-- A family `g` lies in `ThetaLift.descentResidueLevel S u` if and only if two conditions hold. First, at
each chosen place (`S.ChosenIndex`) it fixes the n × r inclusion matrix of `u`, whose columns are
the basis vectors indexed by `u`. Second, at each place of the twist (`S.TwistIndex`) it lies in the
opposite parabolic `MatrixAlgebra.rangeParabolic u`. -/
lemma mem_descentResidueLevel_iff {g : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField
  (S.placeAt i))} :
    g ∈ descentResidueLevel S u ↔
      (∀ i : S.ChosenIndex, (g (inl i)).val * inclMatrix (ResField (S.placeAt (inl i))) u =
        inclMatrix (ResField (S.placeAt (inl i))) u) ∧
      ∀ i : S.TwistIndex, g (inr i) ∈ rangeParabolic u := by
  simp only [descentResidueLevel, mem_pi, Set.mem_univ, true_implies, Sum.forall,
    mem_stabilizer_col_iff]

/-- Conjugation by `firstBlockHom S u s` does not change the components of `x` at the places of the
twist, indexed by `S.TwistIndex`. -/
lemma firstBlockHom_conj_apply_inr (s : S.ChosenGL r)
    (x : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))) (i : S.TwistIndex) :
    ((firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s) (inr i) = x (inr i) := by
  rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, firstBlockHom_apply_inr, inv_one, one_mul, mul_one]

/-- Conjugation by an element of the image of `ThetaLift.firstBlockHom`, that is, by diag(s_w, 1) at the
places w of M (indexed by `S.ChosenIndex`) and 1 at those of Q (indexed by `S.TwistIndex`), maps
the level `ThetaLift.descentResidueLevel` into itself. -/
lemma firstBlockHom_conj_mem_descentResidueLevel (s : S.ChosenGL r)
    {x : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))}
    (hx : x ∈ descentResidueLevel S u) :
    (firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s ∈ descentResidueLevel S u := by
  obtain ⟨h_fix, h_parabolic⟩ := (mem_descentResidueLevel_iff S u).1 hx
  refine (mem_descentResidueLevel_iff S u).2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · -- With `d = diag(t, 1)` and `e` the inclusion matrix, `d * e = e * t`, so `x` fixes `d * e`.
    let t : GL r (ResField (S.placeAt (inl i))) := s i
    let d : GL n (ResField (S.placeAt (inl i))) := extendGL u t
    let e : Matrix n r (ResField (S.placeAt (inl i))) := inclMatrix _ u
    have h_block : d.val * e = e * t.val := extendGL_mul_inclMatrix u t
    have h_fix_block : (x (inl i)).val * (d.val * e) = d.val * e := by
      rw [h_block, ← Matrix.mul_assoc, h_fix i]
    have h_apply : ((firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s) (inl i) =
        d⁻¹ * x (inl i) * d := rfl
    rw [h_apply, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_fix_block,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · simpa only [firstBlockHom_conj_apply_inr] using h_parabolic i

end

section

open LevelPlaces stdLevel

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (S : LevelPlaces E)

open AutomorphicForm.LevelPlaces in
/-- The product of the groups GL_n(k_w) over the places w of Q, where k_w is the residue field at
w. -/
abbrev _root_.AutomorphicForm.LevelPlaces.TwistGL (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  ∀ i : S.TwistIndex, GL n (ResField (S.placeAt (Sum.inr i)))

/-- The group ∏_{w ∈ Q} GL_n(k_w) is finite. -/
instance : Fintype (S.TwistGL n) := .ofFinite _

open AutomorphicForm.LevelPlaces in
/-- For A in the product of GL_n(k_w) over Q, the family of residue matrices that is 1 at the places
of M and the inverse of the component of A at each place of Q. -/
def _root_.AutomorphicForm.LevelPlaces.twistResidue (A : TwistGL S n) :
    ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))
  | .inl _ => 1
  | .inr i => (A i)⁻¹

open AutomorphicForm.LevelPlaces in
/-- The family `twistResidue A` is 1 at the places of M. -/
lemma _root_.AutomorphicForm.LevelPlaces.twistResidue_inl (A : TwistGL S n) (i : S.ChosenIndex) :
    S.twistResidue A (.inl i) = 1 := rfl

open AutomorphicForm.LevelPlaces in
/-- For an index `i : S.TwistIndex` of a place of the twist, the family `S.twistResidue A` at
`.inr i` is `(A i)⁻¹`, the inverse of the component of `A` at that place. -/
lemma _root_.AutomorphicForm.LevelPlaces.twistResidue_inr (A : TwistGL S n) (i : S.TwistIndex) :
    S.twistResidue A (.inr i) = (A i)⁻¹ := rfl

open AutomorphicForm.LevelPlaces in
/-- For A in the product of GL_n(k_w) over Q, a chosen element of K₀ reducing to A⁻¹ at the
places in Q and to 1 at those in M. -/
def _root_.AutomorphicForm.LevelPlaces.twistResidueLift (A : TwistGL S n) : stdLevel E n := liftResidue (S.twistResidue A)

open AutomorphicForm.LevelPlaces in
/-- The lift `twistResidueLift A` reduces to the family `twistResidue A`. -/
lemma _root_.AutomorphicForm.LevelPlaces.reduceFamily_twistResidueLift (A : TwistGL S n) :
    reduceFamily S.placeAt (S.twistResidueLift A) = S.twistResidue A :=
  reduceFamily_liftResidue (S.twistResidue A)

open AutomorphicForm.LevelPlaces in
/-- The lift `twistResidueLift A` reduces to 1 at each chosen place `S.placeAt (.inl i)`. -/
lemma _root_.AutomorphicForm.LevelPlaces.reduceAt_twistResidueLift_inl (A : TwistGL S n) (i : S.ChosenIndex) :
    stdLevel.reduceAt (S.placeAt (.inl i)) (S.twistResidueLift A) = 1 :=
  (congrFun (S.reduceFamily_twistResidueLift A) (.inl i)).trans (S.twistResidue_inl A i)

open AutomorphicForm.LevelPlaces in
/-- The lift `twistResidueLift A` reduces to `(A i)⁻¹` at each place of the twist
`S.placeAt (.inr i)`. -/
lemma _root_.AutomorphicForm.LevelPlaces.reduceAt_twistResidueLift_inr (A : TwistGL S n) (i : S.TwistIndex) :
    stdLevel.reduceAt (S.placeAt (.inr i)) (S.twistResidueLift A) = (A i)⁻¹ :=
  (congrFun (S.reduceFamily_twistResidueLift A) (.inr i)).trans (S.twistResidue_inr A i)

end

end ThetaLift

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : AutomorphicForm.LevelPlaces E`; we consider its quotient
ring.
-/

namespace ThetaLift
end ThetaLift
namespace AutomorphicForm.LevelPlaces
open ThetaLift

open Matrix Fintype

variable {N : Type} [Fintype N] [DecidableEq N] {E : Type} [Field E] [CMType E]

/-- Let `X` be a choice of level places: the chosen places and the places of the twist. An element
of `stdLevel E N`, the stabiliser of the standard lattice in the finite adelic unitary group,
reduces to `1` modulo `X.levelModulus 1`, the product of all places of `X`, exactly if it reduces
to `1` modulo each place of `X`. -/
lemma ker_reductionGL_eq (X : LevelPlaces E) :
    (X.levelModulus 1).reductionGL.ker = (stdLevel.reduceFamily (n := N) X.placeAt).ker := by
  -- By the Chinese remainder theorem for matrices, it suffices to reduce at each place of `X`.
  ext k
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, funext_iff, Units.ext_iff,
    Modulus.matrix_eq_iff_map_modulusResidue_eq X.apart.injective X.ideal_levelModulus_one]
  refine forall_congr' fun i ↦ ?_
  rw [Rows.reductionGL_map_modulusResidue, Units.ext_iff]
  simp [stdLevel.reduceFamily]

/-- The quotient ring of `X.levelModulus e`, the modulus `M ^ e Q`, has as order the `e`-th power of
the product of the norms of the places of `M`, times the product of the norms of the places of
`Q`. -/
lemma card_levelModulus_residueRing (X : LevelPlaces E) (e : ℕ) :
    card (X.levelModulus e).ResidueRing =
      (∏ i : X.ChosenIndex, (X.chosenPlace i).q) ^ e * ∏ i : X.TwistIndex, (X.twistPlace i).q := by
  -- The cardinality of the residue ring is the absolute norm of the ideal, which is multiplicative.
  rw [card_eq_nat_card]
  change Ideal.absNorm (X.levelModulus e).ideal = _
  simp [levelModulus]

variable (N)

/-- Let `R` be the residue ring of `X.levelModulus 1`, the modulus M·Q, where M and Q are the
products of the chosen places and of the places of the twist of X. Then the order of `GL N R` is the
level index `stdLevelIndex (levelOf X.placeAt ⊥)`, with ⊥ the trivial subgroup. -/
lemma card_GL_levelModulus (X : LevelPlaces E) :
    card (GL N (X.levelModulus 1).ResidueRing) = stdLevelIndex (levelOf (n := N) X.placeAt ⊥) := by
  -- The level is the kernel of reduction modulo `X.levelModulus 1`, the preimage of the trivial
  -- subgroup of `GL N ResidueRing`; its index is that of the trivial subgroup.
  have h_level : levelOf (n := N) X.placeAt ⊥ = (X.levelModulus 1).levelOfSubgroup ⊥ := by
    rw [levelOf, MonoidHom.comap_bot, ← ker_reductionGL_eq, ← MonoidHom.comap_bot]
  rw [h_level, Modulus.stdLevelIndex_levelOfSubgroup, Subgroup.index_bot, card_eq_nat_card]

end AutomorphicForm.LevelPlaces
namespace ThetaLift
end ThetaLift

end
