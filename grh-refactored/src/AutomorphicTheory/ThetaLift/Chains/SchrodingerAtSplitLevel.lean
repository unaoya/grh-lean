module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus -- shake: keep
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueData
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues

/-!
# The finite Weil action at split places

The Schrödinger operator at a family of split places acts by a residue datum there.
Its equivariance transports the datum by the two local matrices and multiplies the
result by their determinant characters.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace ThetaLift.Seesaw
end ThetaLift.Seesaw

@[expose] public section

open Exchange

noncomputable section

namespace ThetaLift

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]

open Weil.Seesaw in
/-- Let `ν`, `ν'` be finite adeles of norm one. The Weil action with characters `a`, `b` of the pair
of scalar matrices `(ν, ν')` on the finite part for the standard spaces on `n` and `n'` is the value
of the character `pairChar a b`, `(g, h) ↦ a (det h) * (b (det g))⁻¹`, at this pair, times the
action with trivial characters of the pair of scalar matrices `(1, ν' / ν)`. -/
lemma Seesaw.pairWeilFinite_scalarFin (a b : AutChar E) (ν ν' : unitary (𝔸f E)) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (scalarFin n ν, scalarFin n' ν') =
      pairChar (s := 1) (s' := 1) a b ((1, scalarFin n ν), 1, scalarFin n' ν') •
        pairWeilFinite (stdSpace E n) (stdSpace E n') 1 1 (1, scalarFin n' (ν' / ν)) := by
  -- The characters factor out, and on `Hom` both pairs of scalars act by the scalar `ν' / ν`.
  have h_onHom : G.onHom (s := 1) (s' := 1) ((1, scalarFin n ν), 1, scalarFin n' ν') =
      G.onHom (s := 1) (s' := 1) ((1, (1 : Gf E n)), 1, scalarFin n' (ν' / ν)) := by
    rw [← map_one (scalarFin n), G.onHom_scalarFin, G.onHom_scalarFin, div_one]
  ext v x
  simp [pairWeil, h_onHom]

open UnitaryGroups.Space in
/-- The projection `V.projOn S` on the vacuum at the places of `S` and their conjugates, restricted
to the finite part of the data space of `V`. -/
abbrev _root_.UnitaryGroups.Space.vacuumProjFinPart {s : n → ℤˣ} (V : Space E n s) (S : Set (FinPlace E)) :
    Module.End ℂ V.finitePart :=
  (V.projOn S).toLinearMap.restrict fun _ ↦ projOn_mem_finitePart

end ThetaLift
namespace AutomorphicForm.IsSplitLevel
open ThetaLift
open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]

/-- The operator `v ↦ Ψ ⊗ v` of the Schrödinger model at `P` on the finite part for the standard
spaces on `n` and `n'`, as a linear function of the function `Ψ` of matrices over `LocProd P`. Here
`Ψ` is read as a function of finite adelic matrices through their components at `P`. -/
def schrodingerOpAt [_h : IsSplitLevel P N] : (Matrix n' n (LocProd P) → ℂ) →ₗ[ℂ]
    Module.End ℂ ((stdSpace E n).hom (stdSpace E n')).finitePart :=
  LinearMap.mk₂ ℂ
    (fun Ψ v ↦ ⟨_, schrodingerOp_mem_finitePart P (Ψ ∘ fun T ↦ (vecToMatrix T).map (evalPlaces P))
      v.2⟩)
    (by simp [Pi.add_comp]) (by simp [Pi.smul_comp]) (by simp) (by simp)

variable [h : IsSplitLevel P N]

include h

section

omit [WeilData E]

omit h [DecidableEq n] [DecidableEq n'] in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`), so that `residueEquiv` identifies the residue fields at `P` with `ZMod N`.
Let `f` be a function of matrices modulo `N`, and `h.liftFn f` the function of matrices at `P` that
is `f` of the reduction on integral matrices and zero elsewhere. Evaluated on finite adelic matrices
through their components at `P`, it is the residue datum of `f`: the value of `f` at the residues
at `P` if the matrix is integral there, and zero otherwise. -/
lemma liftFn_eq_residueDatum [h : IsSplitLevel P N] (f : Matrix n' n (P → ZMod N) → ℂ) :
    (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦ (vecToMatrix T).map (evalPlaces P)) =
    residueDatum (fun w : P ↦ w.1) fun T : (w : P) → Matrix n' n (ResField w.1) ↦
      f (of fun (i : n') (j : n) (w : P) ↦ residueEquiv w (T w i j)) := by
  classical
  -- The conditions of integrality at `P` agree, and on integral entries so do the residue maps.
  refine funext fun x ↦ .symm (dite_congr ?_ (fun h_int ↦ ?_) (by simp))
  · simpa [mem_O_locProd] using
      ⟨fun h_int i j w hw ↦ h_int w hw i j, fun h_int w hw i j ↦ h_int i j w hw⟩
  · congr!
    exact congrArg _ (dite_eq_left _)

/-- The composite of `h.liftFn f` with the map sending `T` to the entrywise image of `vecToMatrix T`
under `evalPlaces P` is a Schwartz–Bruhat function at `P`. -/
instance isSchwartzBruhat_liftFn (f : Matrix n' n (P → ZMod N) → ℂ) :
    IsSchwartzBruhat P (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦
      (vecToMatrix T).map (evalPlaces P)) := by
  simpa [liftFn_eq_residueDatum] using
    isSchwartzBruhat_residueDatum (w := fun w : P ↦ w.1) _ (by grind [star_notMem])

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). Let `f` be a function of matrices modulo `N`, and `h.liftFn f` the function of
matrices at `P` that is `f` of the reduction on integral matrices and zero elsewhere. For invertible
matrices `g` and `k` at `P`, the function `T ↦ h.liftFn f (k⁻¹ T g)` of finite adelic matrices, read
through their components at `P`, is Schwartz–Bruhat at `P`. -/
lemma isSchwartzBruhat_liftFn_mul [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (k : GL n' (LocProd P)) :
    IsSchwartzBruhat P fun T : n' × n → 𝔸f E ↦
      h.liftFn f (k⁻¹.val * (vecToMatrix T).map (evalPlaces P) * g.val) := by
  rw [← atPlaces_embedGL g, ← atPlaces_embedGL k]
  -- The substitution `T ↦ k⁻¹ T g` is multiplication of the vector `T` by an invertible matrix.
  let M := (G.onHom (s := 1) (s' := 1) ((1, embedGL g), 1, embedGL k)).2⁻¹.1
  simpa only [M, onHom_snd_inv_mulVec, vecToMatrix_matrixToVec, Matrix.map_mul, Function.comp_def]
    using!
    (h.isSchwartzBruhat_liftFn f).comp_mulVec M

end

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). Let `Ψ = liftFn f` be `f` of the reduction modulo `N` on integral matrices at
`P` and zero elsewhere. Let `v` lie in the finite part of the Schwartz space of
`(stdSpace E n).hom (stdSpace E n')`, the matrices between the standard definite spaces, and let
`Ψ ⊗ v = schrodingerOpAt Ψ v` in the Schrödinger model at `P`. The Weil action `pairWeilFinite` with
characters `a`, `b` of the unitary elements above `N` with components `g`, `k` at `P` turns `Ψ ⊗ v`
into `(T ↦ Ψ (k⁻¹ T g)) ⊗ v`, times a scalar. The scalar is a quotient of values of
`detCharAt χ l : x ↦ χ (det x) |det x| ^ (-l / 2)`, for `χ = c.spaceChar l` the base change of `c`
divided by `υ ^ l`, with `υ` the splitting character: the value at `k` for `c = a`, `l = card n`,
over the value at `g` for `c = b`, `l = card n'`. -/
lemma pairWeilFinite_schrodingerOpAt [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (a b : AutChar E) (k : GL n' (LocProd P))
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (h.embedGL g, h.embedGL k)
        (h.schrodingerOpAt (h.liftFn f) v) =
      ((detCharAt (b.spaceChar (card n')) (card n') g)⁻¹ *
          detCharAt (a.spaceChar (card n)) (card n) k) •
        h.schrodingerOpAt
          (fun T : Matrix n' n (LocProd P) ↦ h.liftFn f (k⁻¹.val * T * g.val)) v := by
  -- Read `g` and `k` on the right as the components at `P` of their lifts; then this is
  -- `pairWeil_schrodingerOp_of_mem_supportedOn`.
  nth_rw 2 3 [← atPlaces_embedGL g, ← atPlaces_embedGL k]
  ext1
  simp [schrodingerOpAt, detCharAt, pairWeil_schrodingerOp_of_mem_supportedOn, h.isConjDisjoint,
    embedGL_mem_supportedOn,
    -coe_units_inv, -atPlaces_embedGL]
  -- The two functions of matrices agree, and the two scalars differ only in notation.
  congr 1
  simp [-atPlaces_embedGL, field]

end AutomorphicForm.IsSplitLevel
namespace ThetaLift
open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]

end ThetaLift

end
