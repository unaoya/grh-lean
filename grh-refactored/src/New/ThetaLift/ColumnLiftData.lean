module

public import New.NumberTheory.Fields.SplitLevel.EmbeddedMatrices
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import New.ThetaLift.LiftChains
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import New.YoungDiagram.LiftIndicesAndLabels
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import New.ThetaLift.LiftLawsModuloN
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights
public import New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.NumberTheory.Fields.SplitLevel.Residues
public import New.AutomorphicForm.SourceForms
public import New.NumberTheory.Fields.SplitLevel.ScalarFinAtPlace
public import New.ThetaFunction.Vacuum.TightFrames
public import New.ThetaFunction.Vacuum.IntegralVacuum

/-!
# Column data and restrictions for chains of theta lifts

Finite translations define the column data for a double lift. The restriction to `Y_m` is linear, and the glued and expanded chain data describe its value on source forms.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField

open scoped TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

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

variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
variable (n) in
/-- The finite adelic matrix whose last column is `-y / N` at the places of `P` and zero at the
other places, and whose other columns are zero. -/
abbrev Seesaw.poleColumn (y : n' → P → ZMod N) : n' × (n ⊕ Unit) → 𝔸f E :=
  fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0

variable (m) in
/-- The finite adelic matrix whose last row is the conjugate of `-y / N`, supported at the
conjugates of the places of `P`, and whose other rows are zero. -/
abbrev Seesaw.poleRow (y : n' → P → ZMod N) : (m ⊕ Unit) × n' → 𝔸f E :=
  fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fact N.Prime] in
/-- The entries of `poleColumn n y` vanish at the places outside `P`. -/
lemma Seesaw.poleColumn_apply_eq_zero (y : n' → P → ZMod N) (k : n' × (n ⊕ Unit)) (w : FinPlace E)
    (hw : w ∉ P) : poleColumn n y k w = 0 := by
  simp [poleColumn, apply_ite, ite_apply, hw]

omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime] [Fintype m] [DecidableEq m] in
/-- The entries of `poleRow m y` vanish at the places whose conjugate is outside `P`. -/
lemma Seesaw.poleRow_apply_eq_zero (y : n' → P → ZMod N) (k : (m ⊕ Unit) × n') (w : FinPlace E)
    (hw_star : star w ∉ P) : poleRow m y k w = 0 := by
  simp [poleRow, apply_ite, ite_apply, hw_star]

open scoped Classical in
variable (n n' P N m) in
/-- For a double lift, the sum over the vectors `y / N` with at most simple poles at `P`, modulo
integral vectors, of the translation of the first datum by the last column `-y / N` and of the
second by the last row `-ȳ / N`. -/
def Seesaw.doubleLiftGluing : Module.End ℂ
    (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart ⊗[ℂ]
      ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :=
  ∑ y : n' → P → ZMod N,
    TensorProduct.map (heisenbergFinPart _ (poleColumn n y)) (heisenbergFinPart _ (poleRow m y))

/-- The projection `V.projOn S` on the vacuum at the places of `S` and their conjugates, restricted
to the finite part of the data space of `V`. -/
abbrev Space.vacuumProjFinPart {s : n → ℤˣ} (V : Space E n s) (S : Set (FinPlace E)) :
    Module.End ℂ V.finitePart :=
  (V.projOn S).toLinearMap.restrict fun _ ↦ projOn_mem_finitePart

namespace IsSplitLevel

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

section Glued

omit h

open scoped Classical in
/-- Let `P` and `S` each hold one place of every conjugate pair above the prime `N`, all unramified
of degree one (`IsSplitLevel`); neither need contain the other. Translate the indicators of the
matrices integral at `P`, in the Schrödinger model at `P`, by `poleColumn` and `poleRow` (last
column `-y / N` at `S`, last row its conjugate). The products of their values at `T` and `R`, summed
over `y`, give `gluedDatum T' R'` at `T' = T diag (1, …, 1, N)_S` and
`R' = diag (1, …, 1, N)_{P \ S} R`. This is zero unless `T'` and `R'` are integral at `P`, and then
it is `ψ_N c`, where `c` is the residue modulo `N` at `P` of the entry of `R' T'` in the last row
and last column. Here `ψ_N c = ψ₀ (-c / N)` (`psiN`), with `ψ₀` the additive character
`stdLattice.selfDualAddChar E`. So the sum is supported on the pairs `(T, R)` that are integral at
`P` up to simple poles in the last column of `T` at `P ∩ S` and in the last row of `R` at
`P \ S`. -/
lemma sum_translate_eq_gluedDatum [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (T : n' × (n ⊕ Unit) → 𝔸f E) (R : (m ⊕ Unit) × n' → 𝔸f E) :
    ∑ y : n' → S → ZMod N,
        schrodingerAct P (poleColumn n y) (boxIndicator (n' × (n ⊕ Unit)) P) T *
          schrodingerAct P (poleRow m y) (boxIndicator ((m ⊕ Unit) × n') P) R =
      hP.gluedDatum ((vecToMatrix T).map (evalPlaces P) * (hP.diagN n S).val)
        ((hP.diagN m (P \ S)).val * (vecToMatrix R).map (evalPlaces P)) := by
  -- Let `t` be the last column of `T` and `r` the last row of `R`. At most one class `b` makes
  -- `t - b / N` and `r - b̄ / N` integral at `P`, and its term is `ψ₀ (-r ⬝ t)`.
  let j : 𝔸f E := idem P
  let p : 𝔸f E := 1 + idem S * ((N : 𝔸f E) - 1)
  let b (i : n') := gluedResidueClass P hS (T (i, .inr ())) (R (.inr (), i))
  have hb (i : n') : ∀ y : S → ZMod N,
      j * (T (i, .inr ()) - residueOverN y) ∈ Ô E ∧
        j * (R (.inr (), i) - star (residueOverN y)) ∈ Ô E ↔
      (j * (T (i, .inr ()) * p) ∈ Ô E ∧ j * ((N + 1 - p) * R (.inr (), i)) ∈ Ô E) ∧ b i = y :=
    hP.gluedResidueClass_spec hS rfl _ _
  have hD_S : (diagN n S).val = diagonal fun i ↦ evalPlaces P (if i.isLeft then 1 else p) := by
    simp +contextual [diagN, funext_iff, apply_ite, p, idem_apply]
  have hD_PS : (diagN m (P \ S)).val =
      diagonal fun i ↦ evalPlaces P (if i.isLeft then 1 else N + 1 - p) := by
    simp +contextual [diagN, funext_iff, apply_ite, p, idem_apply]
  have h_int (x : 𝔸f E) : evalPlaces P x ∈ O ↔ j * x ∈ Ô E := by
    simp [j, mem_O_locProd, idem_mul_mem_Ô]
  have h_norm (i : n') : star (residueOverN (b i)) * residueOverN (b i) = 0 :=
    hS.star_residueOverN_mul_self (b i)
  have hj_idem : j * j = j := idem_mul_self _
  have hp_mul : p * (N + 1 - p) = N := by grind [idem_mul_self]
  -- Each term is a character value on a set given by integrality conditions, and zero off it.
  simp [gluedDatum, charDatum, poleColumn, poleRow, hD_S, hD_PS, h_int, ← map_mul,
    schrodingerAct, ← ite_and, mem_integralBox, ← AddChar.map_add_eq_mul, liftFn_apply, ← map_sum,
    sum_prod_type, dotProduct, mul_sum]
  -- Only the class `b` contributes.
  rw [Fintype.sum_eq_single b fun y hy ↦ ite_eq_right fun h_y ↦
    hy (funext fun i ↦ ((hb i (y i)).1 (by grind)).right.symm)]
  replace hb (i : n') := hb i (b i)
  repeat split
  · -- Let `c` be the residue of `N r ⬝ t`. The two phases differ by
    -- `(t - b / N) ⬝ (r - b̄ / N) - (r ⬝ t - c / N)` at `P`, which is integral.
    generalize hc : hP.reduction _ = c
    have h_prod : ∑ i, j * (T (i, .inr ()) - residueOverN (b i)) *
        (j * (R (.inr (), i) - star (residueOverN (b i)))) ∈ Ô E :=
      sum_mem fun i _ ↦ ((hb i).2 (by grind)).elim mul_mem
    have h_red : j * (∑ i, R (.inr (), i) * T (i, .inr ()) - residueOverN c) ∈ Ô E := by
      refine (reduction_eq_iff_idem_mul_mem ?_).1 hc
      simp [-map_mul, mul_sum]
      grind
    apply selfDualAddChar_congr 0 (sub_mem h_prod h_red)
    simp [← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib, ← sub_add, mul_sub, mul_sum]
    grind [idem_mul_residueOverN]
  -- By `hb` the two supports agree.
  all_goals grind

open scoped Classical in
/-- **The glued datum in any model.** Let `P` and `S` each hold one place of every conjugate pair
above the prime `N`, all unramified of degree one (`IsSplitLevel`). Let `v`, `v'` be finite data of
`Hom (n + 1, n')` and `Hom (n', m + 1)`. Average each over the Heisenberg operators of the integral
vectors supported above `N` (`vacuumProjFinPart`), and apply `doubleLiftGluing`, the sum over `y`
modulo `N` at `S` of the translations by the last column `-y / N` and the last row `-ȳ / N`. The
result is given in the Schrödinger model at `P` by a sum over the vectors `z` modulo `N` at `P`.
Here `lastColDatum z` is the indicator of the matrices integral at `P` whose last column reduces to
`z` modulo `N`. The function `charDatum z` is zero off the integral matrices, and on these it is
`ψ_N (r ⬝ᵥ z)`, with `r` the reduction of the last row and `ψ_N c = ψ₀ (-c / N)` (`psiN`) for the
additive character `ψ₀ = stdLattice.selfDualAddChar E`. The matrices are first multiplied by
`hP.diagN n S` and `hP.diagN m (P \ S)`, which are `diag (1, …, 1, N)` at `P ∩ S` and at `P \ S`
respectively, and `1` at the other places of `P`. -/
lemma doubleLiftGluing_eq_sum_schrodingerOpAt [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart)
    (v' : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :
    doubleLiftGluing n n' S N m
        (vacuumProjFinPart ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')) S v ⊗ₜ[ℂ]
          vacuumProjFinPart ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))) S v') =
      ∑ z : n' → P → ZMod N,
        hP.schrodingerOpAt (fun T : Matrix n' (n ⊕ Unit) (LocProd P) ↦
            hP.lastColDatum z (T * (hP.diagN n S).val)) v ⊗ₜ[ℂ]
          hP.schrodingerOpAt (fun R : Matrix (m ⊕ Unit) n' (LocProd P) ↦
            hP.charDatum z ((hP.diagN m (P \ S)).val * R)) v' := by
  -- Both sides come from tensors of functions, and these tensors have the same values.
  let F (y : n' → S → ZMod N) := schrodingerAct P (poleColumn n y) (boxIndicator _ P)
  let G (y : n' → S → ZMod N) := schrodingerAct P (poleRow m y) (boxIndicator _ P)
  let F' (z : n' → P → ZMod N) (T : n' × (n ⊕ Unit) → 𝔸f E) : ℂ :=
    hP.lastColDatum z ((vecToMatrix T).map (evalPlaces P) * (hP.diagN n S).val)
  let G' (z : n' → P → ZMod N) (R : (m ⊕ Unit) × n' → 𝔸f E) : ℂ :=
    hP.charDatum z ((hP.diagN m (P \ S)).val * (vecToMatrix R).map (evalPlaces P))
  have h_kernel : ∑ y, F y ⊗ₜ[ℂ] G y = ∑ z, F' z ⊗ₜ G' z := by
    refine sub_eq_zero.1
      (tensor_eq_zero_of_separating (f := .proj) funext _ fun T ↦ funext fun R ↦ ?_)
    simpa [sub_eq_zero, gluedDatum_eq_sum] using hP.sum_translate_eq_gluedDatum hS T R
  have h_supp (y : S → ZMod N) :
      (idem S + star (idem S)) * residueOverN y = residueOverN y ∧
      (idem S + star (idem S)) * star (residueOverN y) = star (residueOverN y) := by
    grind [idem_mul_star hS.isConjDisjoint, idem_mul_residueOverN, star_mul']
  let applyModel := TensorProduct.map
    ((ContinuousLinearMap.apply ℂ _ v.val).toLinearMap ∘ₗ Space.schrodingerOp _ P)
    ((ContinuousLinearMap.apply ℂ _ v'.val).toLinearMap ∘ₗ Space.schrodingerOp _ P)
  apply Module.Flat.tensorProduct_mapIncl_injective_of_left
  calc
    _ = applyModel (∑ y, F y ⊗ₜ G y) := by
      -- A translated indicator gives a translate of the projection on vacua, and this projection
      -- is the same for `P` and `S`.
      simp [applyModel, F, G, doubleLiftGluing, poleColumn, poleRow, hP.idem_add_star_eq hS, h_supp,
        hS.star_residueOverN_mul_self, mul_comm (residueOverN _), projOn, finHeisenbergOp, semichar,
        idem_conjClosure_eq_add_star, schrodingerOp_schrodingerAct_boxIndicator,
        isConjDisjoint (N := N), Pi.smul_def, apply_ite, dotProduct]
    _ = applyModel (∑ z, F' z ⊗ₜ G' z) := congrArg applyModel h_kernel
    _ = _ := by simp [applyModel, F', G', schrodingerOpAt, Function.comp_def]

end Glued

end IsSplitLevel

end New

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- Explicit bound for the number of boxes in the tall columns at the last space. -/
def tallColumnBoxBound : ℕ := ∑ _ : D.Φ, D.n D.m * (D.n D.m * D.gap)

/-- The branching norm exponent `6 l log l`, where `l` bounds the number of tall-column boxes. -/
noncomputable def branchingLogNormSqBound : ℝ :=
  6 * (D.tallColumnBoxBound : ℝ) * Real.log D.tallColumnBoxBound

/-- The properties of a branching map from the Weyl module of the weight `μ(X_m)` to that of
`μ(Y_m)`. The weights have the column numbers `D.columnCount` and `D.columnsY`, and both have the
determinant exponents `D.lastEntry D.m`. -/
structure IsBranchingMap
    (br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ)
    (bound : ℝ) : Prop where
  /-- Over every field of characteristic zero, `br` takes the action of `y = diag (g, z)` to
  `∏ τ, z τ ^ n_τ` times the action of `g`, where `n_τ = D.branchExponent τ` is the sum of the
  entries of `μ(X_m)` at `τ` less that of `μ(Y_m)`. -/
  mul_weylRep (R : Type) [Field R] [CharZero R] (g : D.Φ → GL (D.Y D.m) R) (z : D.Φ → Rˣ)
    (y : D.Φ → GL (D.X D.m) R)
    (hy : ∀ τ : D.Φ, (y τ).val = GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
      (fun τ : D.Φ ↦ (g τ).val) (fun τ : D.Φ ↦ (z τ).val) τ) :
    br.map ((↑) : ℤ → R) * weylRep D.columnCount (D.lastEntry D.m) y =
      (∏ τ : D.Φ, z τ ^ D.branchExponent τ) •
        (weylRep D.columnsY (D.lastEntry D.m) g * br.map ((↑) : ℤ → R))
  /-- The square of the operator norm of `br` is at most `bound`. -/
  weylNormSq_le (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ) :
    weylNormSq (br.map (↑) *ᵥ ξ) ≤ bound * weylNormSq ξ
  /-- Every complex matrix that is equivariant for the elements `diag (g, 1)`, `g` unitary, is a
  multiple of `br`. -/
  spans : SpansBranchingMaps (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) (D.lastEntry D.m)
    (D.lastEntry D.m) (br.map (↑))

/-- The number of boxes in columns of height at least `k` and below the full height is
at most `tallColumnBoxBound`, summed over the infinite places. -/
lemma tallColumnBoxBound_spec :
    ∑ τ : D.Φ, ∑ u ∈ Ico D.k (card (D.Y D.m)), u * D.columnsY τ u ≤
      D.tallColumnBoxBound := by
  refine sum_le_sum fun τ _ ↦ ?_
  rw [card_Y_m]
  refine (sum_le_card_nsmul _ _ (D.n D.m * D.gap) fun u hu ↦ ?_).trans ?_
  · exact Nat.mul_le_mul (by grind) (D.columnsY_le τ (mem_Ico.1 hu).1)
  · exact Nat.mul_le_mul_right _ (by grind [Nat.card_Ico])

/-- The columns that lose a box and the columns that keep their height partition the source
diagram. -/
lemma branchingColumnSplit :
    (D.columnCount - fun _ ↦ D.keptColumns) + (fun _ ↦ D.keptColumns) = D.columnCount :=
  tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u

/-- The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. -/
def branching : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ :=
  branchingMatrix (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    D.columnsY D.k D.branchingColumnSplit

/-- The branching map is equivariant for block matrices, satisfies the norm bound, and spans
the unitary intertwiners. -/
lemma isBranchingMap_branching :
    D.IsBranchingMap D.branching (Real.exp D.branchingLogNormSqBound) := by
  -- The weights interlace: the columns counted by `keptColumns` keep their height, the others lose
  -- a box. As `keptColumns` vanishes below height `k`, the norm bound omits the heights below `k`.
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ + D.keptColumns (card (D.Y D.m)) := by
    rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
  have h_interlace (τ : D.Φ) (u : ℕ) (_ : u ∈ Ioo 0 (card (D.Y D.m))) :
      D.columnsY τ u = D.keptColumns u + (D.columnCount τ (u + 1) - D.keptColumns (u + 1)) := rfl
  obtain ⟨h_equivariant, h_norm, h_span⟩ := branchingMatrix_spec
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) D.columnsY D.k (D.lastEntry D.m)
    (D.lastEntry D.m) D.branchingColumnSplit h_interlace
    (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last
  refine ⟨fun R _ _ g z y hy ↦ ?_, fun ξ ↦ ?_, h_span⟩
  · rw [branching, h_equivariant R g z y hy]
    simp only [diagramWeight_apply, rankAt, card_X, branchExponent_eq_sum_columns, Pi.sub_apply]
  · refine (h_norm D.tallColumnBoxBound D.tallColumnBoxBound_spec ξ).trans
      (mul_le_mul_of_nonneg_right ?_ (weylNormSq_nonneg ξ))
    apply Real.le_exp_of_log_le
    simp only [branchingLogNormSqBound, Real.log_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)

/-- The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group on Y_m to that on X_m,
relabelling along `New.Data.lastIndexEquiv`. -/
def borderU :
    U (1 : Matrix (D.Y D.m) (D.Y D.m) (𝔸f D.E)) →*
      U (1 : Matrix (D.InitIndex D.m ⊕ Unit) (D.InitIndex D.m ⊕ Unit) (𝔸f D.E)) :=
  (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (Equiv.refl Unit))).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f D.E))))

/-- The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the
branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. -/
def restrictToY :
    AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m) →ₗ[ℂ]
      AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (∏ τ : NumberField.InfinitePlace D.E, Φ τ (star ↑D.piN) ^ (-D.branchExponent τ)) •
    ((D.branching.map (↑)).mulVecLin.compLeft (U 1) ∘ₗ
      .funLeft ℂ (WeylIndex (D.X D.m) D.columnCount → ℂ) D.borderU).restrict
      (p := AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m))
      (q := AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)) (by
    rintro ψ ⟨smooth, equivariant⟩
    refine ⟨?_, fun γ g ↦ ?_⟩
    · -- the stabiliser contains the preimage under `borderU` of the open stabiliser of `ψ`
      have cont : Continuous D.borderU := by
        refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)
        -- each entry of `diag (g, 1)` is a constant or an entry of `g`
        simp [U.sum]
        fun_prop
      exact ((rightStabilizer ψ).comap D.borderU).isOpen_mono (fun _ hk ↦ by simp [hk _])
        (smooth.preimage cont)
    -- `branching` intertwines the action of `diag (γ, 1)` with that of `γ`
    simp [stdSpace_weightRep_apply]
    -- `erw`: the index types of `borderU` and of `stdSpace` agree only up to unfolding.
    erw [block_embFin, equivariant, stdSpace_weightRep_apply]
    rw [mulVec_mulVec, D.isBranchingMap_branching.mul_weylRep _ _ 1, Finset.prod_eq_one,
      one_smul] <;>
      simp [← ext_iff, GL.blockScalar])

end New.Data

end ColumnDefs

namespace New.Data

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The column numbers `D.columnCount` and determinant exponents `D.lastEntry j` form a lift weight
(`IsLiftWeight`) from `X_j = D.X j` to `X_{j+1}` along the exponent ⌊n_{j+1} / 2⌋ - κ_{j+1}. That
is, n_j < n_{j+1}, and no column has a height strictly between n_j and n_{j+1}. Also,
`D.lastEntry j τ` is this exponent plus the number of columns of height n_j at `τ`. -/
lemma isLiftWeight_columnCount (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) D.columnCount
    (fun τ : D.Φ ↦ (Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ)
      (D.lastEntry j) := by
  have h_rank : Fintype.card (D.X j) < Fintype.card (D.X (j + 1)) := by grind [card_X, n_succ]
  refine ⟨fun τ ↦ ⟨h_rank.le, fun u hu ↦ D.columnCount_eq_zero_of_mem_Ioo j τ ?_⟩, h_rank,
    funext fun τ ↦ ?_⟩
  · simpa only [rankAt, card_X] using hu
  · rw [lastEntry_eq, card_X, card_X, Int.natCast_ediv, Nat.cast_ofNat]

/-- The hermitian space Hom(X_j, X_{j+1}) of the standard definite spaces on the index sets X_j
and X_{j+1}. -/
abbrev homX : Space D.E (D.X (j + 1) × D.X j) (homSigns 1 1) :=
  (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))

/-- The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part
(`New.Data.TameChar`). It goes from forms on X_j to forms on X_{j+1}, and its level on X_j is
`D.levelX j`. Its two characters are the twists `New.rankTwist`, by the ranks of X_j and X_{j+1}, of
`D.chainChar ϑ (j + 1)`, the product of `D.untwistedLiftChar (j + 1)` and ϑ^{j+1}. Derivatives are
scaled by π_M times the period `P.jetScale D.towerExp`, where π_M is the conjugate of the integer
`D.piMBar` of K of norm `D.M`. -/
@[simps! -isSimp ω]
def liftKernel :
    Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j)
      (D.homX j).finitePart := by
  -- Both characters are twists of `chainChar ϑ (j + 1)`, whose weight is
  -- `-D.liftWeight (j + 1)`; the twist by the rank `n_j` raises this weight to `lastEntry (j + 1)`.
  obtain weight :
      (D.chainChar ϑ j.succ).HasWeight (-D.liftWeight j.succ ·)
        (D.liftTamePart (ϑ.pow j.succ) j.succ) :=
    D.hasWeight_liftChar
  exact thetaKernel (D.isLiftWeight_columnCount j) (star ↑D.piMBar * P.jetScale D.towerExp)
    ((weight.hasWeight_rankTwist (n := D.X j)).of_weight_eq (by
      grind [lastEntry, card_X]))
    weight.hasWeight_rankTwist (D.levelX j)

/-- Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
that define the data of a chain. -/
abbrev Translations : Type := ∀ j : ℕ, D.X (j + 1) × D.X j → 𝔸f D.E

/-- The j-th datum of the tuple x: the normalised vacuum `New.Parameters.intVacuum` of Hom(X_j,
X_{j+1}) translated by the finite Heisenberg operator of x_j. -/
def translateDatum (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart (x j) ⟨P.intVacuum (homX j), SMulMemClass.smul_mem _ (by simp)⟩

/-- The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain
(`New.chain`) of j theta lifts with data Φ x. -/
abbrev chainCombination (Ψ : D.Translations →₀ ℂ)
    (Φ : D.Translations → ∀ i : ℕ, (D.homX i).finitePart) (j : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX j :=
  Ψ.sum fun x c ↦ c • chain (D.liftKernel ϑ) (Φ x) j

/-- **A chain of lifts is a plain sum.** Let `D.liftKernel ϑ j` be the theta kernel from forms on
`X_j` to forms on `X_{j+1}` for the twist `ϑ`, and let the tensor `∑ x, Ψ x • ⊗ⱼ Φ x j` of data be
jointly invariant under the levels `D.levelX j`, `j < D.m`. Let `φ` be a source form, a form on
`X_0` fixed by its level. The form `chainCombination ϑ Ψ Φ D.m φ` is the sum over `x` of `Ψ x` times
the result of `D.m` successive lifts of `φ` with data `Φ x`. Its value at `g D.m` is the sum, over
tuples `c` of classes for these levels and over `x` in the support of `Ψ`, of `Ψ x` times
`kernelProduct`: the kernels at the points `classPoints c g`, applied in turn to the value of `φ` at
the first point. -/
theorem chainCombination_eq_sum {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (φ : D.SourceForm) (g : ∀ j : ℕ, Gf D.E (D.X j)) :
    (chainCombination ϑ Ψ Φ D.m φ).val (g D.m) =
      ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct (D.liftKernel ϑ) (Φ x) φ (classPoints c g) D.m := by
  -- The classes for the levels below `D.m` have trivial automorphism groups.
  have free (j : ℕ) (hj : j < D.m) : ∀ g, classAut stdRatPoints (D.levelX j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, D.n_mono hj.le])
  simpa [Finsupp.sum] using h_inv.sum_chain_eq_sum_kernelProduct _ free φ.prop g

/-- The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum,
followed by the restriction to `Y_m`. The composite lift of a chain datum has this form, with `Ψ`
obtained by expanding its glued tensor (`IsChainDatum.expandedChainDatum_spec`). -/
def restrictedChain (Ψ : D.Translations →₀ ℂ) :
    D.SourceForm →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  D.restrictToY ∘ₗ chainCombination ϑ Ψ D.translateDatum D.m ∘ₗ D.SourceForm.subtype

end LiftKernelDefs

section GoodDatumDefs

open Seesaw Space

open scoped TensorProduct

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- The gluing for the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: the sum `doubleLiftGluing` of the
translates of `v (2 i) ⊗ v (2 i + 1)`, with simple poles at the places `w ∣ π` in the first factor
and at their conjugates in the second. -/
noncomputable def gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart :=
  doubleLiftGluing (D.InitIndex (2 * i)) (D.X (2 * i + 1)) D.piNPlaces D.N
    (D.InitIndex (2 * i + 1 + 1))
    (v (2 * i) ⊗ₜ v (2 * i + 1))

/-- The tuples of translations that become integral at all places prime to `q` after multiplication
by the conjugate of `D.piM`. -/
def admissibleTranslations (q : ℕ) : Set D.Translations :=
  {t : D.Translations | ∀ j : ℕ, t j ∈ translations (D.X (j + 1) × D.X j) q (star ↑D.piM)}

/-- Tensors of finite data for the chain `X_0 → ⋯ → X_m`, grouped by double lifts. -/
abbrev ChainTensor (D : Data P) : Type :=
  TensorChain (fun i : ℕ ↦ (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart)
    (D.ϱ + 1)

/-- A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions
for `ϑ`, with the identity on `X_m`. -/
def ChainTensor.IsInvariant (ϑ : D.TameChar) (w : D.ChainTensor) : Prop :=
  ∀ b : ∀ j : ℕ, D.levelX j, b (2 * D.ϱ + 2) = 1 →
    TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j : ℕ ↦ b j) (D.ϱ + 1) w = w

variable (D) in
/-- The tensor of the translates of the integral vacuum by `t`, glued in each double lift. -/
noncomputable def gluedVacuum (t : D.Translations) : D.ChainTensor :=
  TensorChain.pure (D.gluedDoubleLiftDatum (D.translateDatum t)) (D.ϱ + 1)

/-- The tensor `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j`. -/
noncomputable def plainTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • TensorChain.pure
    (fun i : ℕ ↦ D.translateDatum x (2 * i) ⊗ₜ D.translateDatum x (2 * i + 1)) (D.ϱ + 1)

/-- The glued tensor `φ^ch = Glue φ♭`, with `Glue` applied to each term of `φ♭`. -/
noncomputable def gluedTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.gluedVacuum x

/-- The tuples of translations that vanish at all places prime to `q`. -/
def supportedTranslations (q : ℕ) : Set D.Translations :=
  {t | ∀ (j : ℕ) (i : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑q ∉ w.asIdeal → t j i w = 0}

/-- `Ψ` is a chain datum for the tame character `ϑ` of weight 0 whose tame part is supported
on the finite set `ϑ.Q`. Let `q` be the product of their norms and `M` the
principal level `D.M`. The translations in the support of `Ψ` vanish at the places prime to `M q`
and lie in `admissibleTranslations q`; the values of `Ψ` are integral away from `q`, with
denominator `1`; if `ϑ.Q` is empty, then `∑ x, |σ (Ψ x)| ≤ M ^ (3 f m n_m²)` for every automorphism
`σ` of `ℂ`; and the glued tensor is jointly invariant. -/
structure IsChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends IsAdmissibleCoeffs
    (D.admissibleTranslations ϑ.normQ ∩ D.supportedTranslations (D.M * ϑ.normQ))
    ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) Ψ where
  /-- The glued tensor is jointly invariant. -/
  isInvariant : (gluedTensor Ψ).IsInvariant ϑ

/-- The translations in the support of a chain datum for `ϑ` are admissible for the norm of its
set `Q` of places: times the conjugate of `D.piM` they are integral away from that norm. -/
lemma IsChainDatum.mem_admissibleTranslations {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) {x : D.Translations} (hx : x ∈ Ψ.support) :
    x ∈ D.admissibleTranslations ϑ.normQ :=
  Set.inter_subset_left (hΨ.support_subset x hx)

/-- The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. -/
noncomputable def restrictToYOfEq {l : ℕ} (hl : D.m = l) :
    D.FormX l →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) := by
  subst hl
  exact D.restrictToY

/-- At `F l` with `l = m`, the map `restrictToYOfEq` takes the value `restrictToY (F m)`. -/
lemma restrictToYOfEq_apply {l : ℕ} (hl : D.m = l) (F : ∀ j : ℕ, D.FormX j) :
    restrictToYOfEq hl (F l) = D.restrictToY (F D.m) := by
  subst hl
  rfl

/-- The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. -/
noncomputable abbrev chainOfTensor (ϑ : D.TameChar) (φ : D.FormX 0) :
    D.ChainTensor →ₗ[ℂ] D.FormX (2 * D.ϱ + 2) :=
  TensorChain.lift (TensorChain.liftInPairs fun j : ℕ ↦ (D.liftKernel ϑ j).lift) φ (D.ϱ + 1)

/-- The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by
the restriction of forms from `X_m` to `Y_m`. -/
noncomputable def compositeLift (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm) :
    AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  restrictToYOfEq D.m_eq_two_mul_varrho_add_two (chainOfTensor ϑ φ (gluedTensor Ψ))

/-- A weak chain datum: the coefficients `Ψ` of a jointly invariant sum of translates of the
integral vacuum. The conditions are those of a chain datum, but there is no gluing, the translations
need not vanish anywhere and may have denominators above `N`, and the coefficient norm is at most
`bound` if `ϑ.Q` is empty. The default `exp (D.x ^ 60)` bounds both the original coefficients and
their expansion after gluing. -/
structure IsWeakChainDatum (Ψ : D.Translations →₀ ℂ)
    (bound : ℝ := Real.exp (D.x ^ 60)) : Prop extends
    IsAdmissibleCoeffs (D.admissibleTranslations (ϑ.normQ * D.N)) ϑ.normQ 1 (ϑ.Q = ∅)
      bound Ψ where
  /-- The tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j` is jointly invariant. -/
  isJointlyInvariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
    (fun x : D.Translations ↦ Ψ x • .id) D.translateDatum

variable {ϑ} in
/-- A weak datum remains admissible if its coefficient bound is increased. -/
lemma IsWeakChainDatum.mono_bound {Ψ : D.Translations →₀ ℂ} {B C : ℝ}
    (hΨ : IsWeakChainDatum ϑ Ψ B) (h : B ≤ C) : IsWeakChainDatum ϑ Ψ C where
  support_subset := hΨ.support_subset
  integral := hΨ.integral
  sum_norm_le hQ σ := (hΨ.sum_norm_le hQ σ).trans h
  isJointlyInvariant := hΨ.isJointlyInvariant

end GoodDatumDefs

end New.Data

end
