module

public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.ThetaLift.Chains.SchrodingerAtSplitLevel
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueData
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues

/-!
# Gluing two finite theta data at split places

The gluing operator sums over pairs of translations by a column with a simple
pole and its conjugate row. The Schrödinger operator expresses this translation
sum in terms of residue data.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace ThetaLift

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField

open scoped TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

open Weil.Seesaw in
variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
variable (n) in
/-- The finite adelic matrix whose last column is `-y / N` at the places of `P` and zero at the
other places, and whose other columns are zero. -/
def Seesaw.poleColumn (y : n' → P → ZMod N) : n' × (n ⊕ Unit) → 𝔸f E :=
  fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0

open Weil.Seesaw in
variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
omit [Fintype n'] [DecidableEq n'] [Fact N.Prime] in
/-- The last column of `poleColumn` is `-y / N`, and every other column is zero. -/
lemma Seesaw.poleColumn_eq (y : n' → P → ZMod N) :
    poleColumn n y = fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0 := rfl

open Weil.Seesaw in
variable (m) in
/-- The finite adelic matrix whose last row is the conjugate of `-y / N`, supported at the
conjugates of the places of `P`, and whose other rows are zero. -/
def Seesaw.poleRow (y : n' → P → ZMod N) : (m ⊕ Unit) × n' → 𝔸f E :=
  fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0

open Weil.Seesaw in
omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime]
  [Fintype m] [DecidableEq m] in
/-- The last row of `poleRow` is the conjugate of `-y / N`, and every other row is zero. -/
lemma Seesaw.poleRow_eq (y : n' → P → ZMod N) :
    poleRow m y = fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0 := rfl

open Weil.Seesaw in
omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fact N.Prime] in
/-- The entries of `poleColumn n y` vanish at the places outside `P`. -/
lemma Seesaw.poleColumn_apply_eq_zero (y : n' → P → ZMod N) (k : n' × (n ⊕ Unit)) (w : FinPlace E)
    (hw : w ∉ P) : poleColumn n y k w = 0 := by
  simp [poleColumn_eq, apply_ite, ite_apply, hw]

open Weil.Seesaw in
omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime] [Fintype m] [DecidableEq m] in
/-- The entries of `poleRow m y` vanish at the places whose conjugate is outside `P`. -/
lemma Seesaw.poleRow_apply_eq_zero (y : n' → P → ZMod N) (k : (m ⊕ Unit) × n') (w : FinPlace E)
    (hw_star : star w ∉ P) : poleRow m y k w = 0 := by
  simp [poleRow_eq, apply_ite, ite_apply, hw_star]

open Weil.Seesaw in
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

end ThetaLift
namespace AutomorphicForm.IsSplitLevel
open ThetaLift
open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
open scoped TensorProduct
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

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
  simp [gluedDatum, charDatum, poleColumn_eq, poleRow_eq, hD_S, hD_PS, h_int, ← map_mul,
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
      simp [applyModel, F, G, doubleLiftGluing, poleColumn_eq, poleRow_eq,
        hP.idem_add_star_eq hS, h_supp, hS.star_residueOverN_mul_self, mul_comm (residueOverN _),
        projOn, finHeisenbergOp, semichar,
        idem_conjClosure_eq_add_star, schrodingerOp_schrodingerAct_boxIndicator,
        isConjDisjoint (N := N), Pi.smul_def, apply_ite, dotProduct]
    _ = applyModel (∑ z, F' z ⊗ₜ G' z) := congrArg applyModel h_kernel
    _ = _ := by simp [applyModel, F', G', schrodingerOpAt, Function.comp_def]

end AutomorphicForm.IsSplitLevel
namespace ThetaLift
open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
open scoped TensorProduct
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

end ThetaLift

end
