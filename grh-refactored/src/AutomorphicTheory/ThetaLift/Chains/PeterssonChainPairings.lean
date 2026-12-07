module

public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Foundations.LinearAlgebra.General.LinearAlgebra.MatrixChains

/-!
# Petersson pairings of weighted theta-lift chains

For a sequence of spaces `V i`, the weighted lifts go from `V 0` to `V m`.
The transposed lifts with the same weights go in the reverse direction.
The integral of the two forms agrees at each common stage `i`.
Fixed endpoint data place the two chains in level subspaces, where injectivity of the weighted
lift gives surjectivity of its transpose.

The Petersson diagonal period formula at `V 0` evaluates the resulting integral.
When the descending steps are weighted sums indexed by matrices, the integral is a weighted
sum of pairings of two matrix chains.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

open ThetaLift.Exchange

@[expose] public section

namespace ThetaLift

open Matrix Modulus Space

/-- If `ψ` is trivial outside `M.places` and `u` reduces to the identity modulo `M`,
then `χ.val (detFin s u.val) = 1`. -/
private lemma _root_.ClassField.AutChar.HasWeight.apply_det_eq_one_of_reductionGL_eq_one
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {χ : AutChar E} {weight : NumberField.InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} {M : Modulus E}
    (h_weight : χ.HasWeight weight ψ) (h_unramified : ∀ w ∉ M.places, ψ w = 1)
    (s : n → ℤˣ) {u : stdLevel E n} (hu : M.reductionGL u = 1) :
    χ.val (detFin s u.val) = 1 := by
  have h_value : (χ.val (detFin s u.val) : ℂ) = M.charOfTamePart ψ (M.reductionGL u).val.det :=
    h_weight.apply_det_eq_charOfTamePart h_unramified u
  ext
  simp [h_value, hu]

/-- For spaces `S` and `T`, suppose the reductions of `u` and `v` transport the
matrix `Y` to `X` as in `h_matrix`. The translated transpose with point mass `X`
is the transpose with point mass `Y` on the translated input, scaled by
`χ.toUnitHom ((M.reductionGL v).det / (M.reductionGL u).det)`. -/
private lemma Exchange.formRep_modTransposedLift_single_of_residue_determinants
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} (S : Space E n s) (T : Space E n' t)
    (a : ∀ (I : Type) [Fintype I], AutChar E) (M : Modulus E) (χ : MulChar M.ResidueRing ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ)
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {X Y : Matrix n' n M.ResidueRing}
    (u : stdLevel E n) (v : stdLevel E n')
    (h_matrix : X = (M.reductionGL v)⁻¹.val * Y * (M.reductionGL u).val)
    (h_source : (a n').val (G.det (s := s) (1, u.val)) = χ (M.reductionGL u).val.det)
    (h_target : (a n).val (G.det (s := t) (1, v.val)) = χ (M.reductionGL v).val.det)
    (h_arrow : IsArrow (pairThetaKer S T (a n) (a n')).swap e' e
      (modDatum S T M (Pi.single X 1) (Fock.polyVector (realSigns E (homSigns s t)) P)))
    (f : T.Form e') :
    S.formRep e u.val (modTransposedLift S T a P (Pi.single X 1) e' e f) =
      (χ.toUnitHom ((M.reductionGL v).det / (M.reductionGL u).det) : ℂ) •
        modTransposedLift S T a P (Pi.single Y 1) e' e (T.formRep e' v.val f) := by
  have h_char : pairChar (s := s) (s' := t) (a n) (a n') ((1, u.val), (1, v.val)) =
      (χ.toUnitHom ((M.reductionGL v).det / (M.reductionGL u).det) : ℂ) := by
    simp [pairChar_apply, h_source, h_target, div_eq_mul_inv]
  simpa only [h_char] using h_arrow.formRep_formLift_of_eq_smul
    (pairWeil_modDatum_single u v h_matrix) f

end ThetaLift

namespace ThetaLift

open MeasureTheory Space Submodule

/-- For forms `y` at `V 0` and `x` at `V m`, the integral of their two chain values
at every `i ≤ m` equals the integral at `V 0`. Both directions use the weight `w i`
at the step between `V i` and `V (i + 1)`. -/
private lemma integral_descendingChain_mul_compUpTo
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e e' : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (descent : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    {m : ℕ} (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_descent_eq : ∀ i < m,
      descent i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (y : (V 0).Form (e 0)) (x : (V m).Form (e' m)) :
    let up (i : ℕ) := w i • lift i
    ∀ i ≤ m,
      ∫ g : G E (s i), LinearMap.descendingChain (F := fun b ↦ (V b).Form (e' b)) descent m i x g *
          compUpTo (M := fun b ↦ (V b).Form (e b)) up i y g ∂(V i).quotMeasure =
        ∫ g : G E (s 0), LinearMap.descendingChain (F := fun b ↦ (V b).Form (e' b)) descent m 0 x g * y g
          ∂(V 0).quotMeasure := by
  intro up i hi
  induction i with
  | zero => rfl
  | succ i ih => ?_
  obtain ⟨h_lift, h_swap⟩ := h_edge i hi
  have h_transpose (z : (V (i + 1)).Form (e' (i + 1))) (u : (V i).Form (e i)) :
      ∫ g, z g * up i u g ∂(V (i + 1)).quotMeasure =
        ∫ g, descent i z g * u g ∂(V i).quotMeasure := by
    simp only [up, h_lift_eq i hi, h_descent_eq i hi, LinearMap.smul_apply]
    rw [← map_smul]
    refine (h_lift.integral_mul_formLift_swap h_swap (w i • u) z).trans ?_
    congr 1 with g
    exact mul_right_comm (w i) (u g) _
  rw [MatrixAlgebra.compUpTo_succ_apply, h_transpose, ← ih (Nat.le_of_succ_le hi),
    LinearMap.descendingChain_of_lt (F := fun b ↦ (V b).Form (e' b)) descent hi, LinearMap.comp_apply]

/-- The transpose sends the level `H` onto the level `J` when its image lies in `J`,
the conjugated weighted lift lands at level `H`, and the weighted lift
has zero kernel on level `J` for the original character. -/
private theorem levelSpace_eq_map_descendingChain_of_injective_weightedLift
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e e' : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (descent : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    {m : ℕ} {J : Subgroup (Gf E (n 0))} {H : Subgroup (Gf E (n m))}
    [Module.Finite ℂ (levelSpace ((V m).formRep (e' m)) H)]
    (h_conj₀ : e 0 = star (e' 0)) (h_conjₘ : e' m = star (e m))
    (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_descent_eq : ∀ i < m,
      descent i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_map : (levelSpace ((V m).formRep (e' m)) H).map
      (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0) ≤ levelSpace ((V 0).formRep (e' 0)) J)
    (h_lift_level : ∀ y ∈ levelSpace ((V 0).formRep (e 0)) J,
      conjForm h_conjₘ (compUpTo (fun i ↦ w i • lift i) m y) ∈
        levelSpace ((V m).formRep (e' m)) H)
    (h_lift_zero : ∀ y ∈ levelSpace ((V 0).formRep (e 0)) J,
      compUpTo (fun i ↦ w i • lift i) m y = 0 → y = 0) :
    levelSpace ((V 0).formRep (e' 0)) J =
      (levelSpace ((V m).formRep (e' m)) H).map (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0) := by
  let lower := levelSpace ((V 0).formRep (e' 0)) J
  let upper := levelSpace ((V m).formRep (e' m)) H
  let A := LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0
  change lower = upper.map A
  have h_le : upper.map A ≤ lower := h_map
  suffices h_orth : (upper.map A)ᗮ ⊓ lower ≤ ⊥ by
    simpa [le_bot_iff.1 h_orth] using (sup_orthogonal_inf_of_hasOrthogonalProjection h_le).symm
  rintro z ⟨h_orth, h_level⟩
  let y := conjForm h_conj₀ z
  have hy : y ∈ levelSpace ((V 0).formRep (e 0)) J :=
    mem_levelSpace_formRep_iff.2 fun k hk g ↦
      congrArg star (mem_levelSpace_formRep_iff.1 h_level k hk g)
  let U := compUpTo (fun i ↦ w i • lift i) m y
  let x := conjForm h_conjₘ U
  have hx : x ∈ upper := h_lift_level y hy
  have h_pair : ∫ g, x g * U g ∂(V m).quotMeasure =
      ∫ g, y g * A x g ∂(V 0).quotMeasure := by
    simpa only [A, U, LinearMap.descendingChain_self, LinearMap.id_apply,
      mul_comm (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0 x _)] using
      integral_descendingChain_mul_compUpTo V K datum w lift descent h_edge h_lift_eq h_descent_eq y x m le_rfl
  have h_inner : inner ℂ U U = inner ℂ z (A x) := h_pair
  have hU : U = 0 := by
    simpa [inner_eq_zero_symm.1 (h_orth _ ⟨x, hx, rfl⟩)] using h_inner
  have hy_zero := h_lift_zero y hy hU
  exact Subtype.ext (star_eq_zero.1 (congrArg Subtype.val hy_zero))

end ThetaLift

namespace ThetaLift.IsArrow

open Space

/-- A finite point that fixes the datum on the target side fixes each scalar multiple of its
lift. -/
private lemma formRep_smul_formLift_eq_self_of_datum_fixed
    {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {S : Space E n s} {T : Space E n' t}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K : ThetaKernel X S T} {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {φ : X}
    (hφ : IsArrow K e e' φ) {k' : Gf E n'} (h_fix : K.ω ((1, 1), 1, k') φ = φ)
    (w : ℂ) (y : S.Form e) :
    T.formRep e' k' (w • formLift K e e' φ y) = w • formLift K e e' φ y := by
  rw [map_smul]
  refine congrArg (w • ·) ?_
  simpa only [map_one, Module.End.one_apply, one_smul] using
    hφ.formRep_formLift_of_eq_smul (k := 1) (k' := k') (c := 1)
      (h_fix.trans (one_smul ℂ φ).symm) y

end ThetaLift.IsArrow

namespace UnitaryGroups.Space

/-- A linear map lands in the level subspace if its images are fixed by the level subgroup. -/
private lemma map_le_levelSpace_of_formRep_fixed
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {e : GInf E s → ℂ} {K : Subgroup (Gf E n)}
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (A : Submodule ℂ X) (L : X →ₗ[ℂ] V.Form e)
    (h_fixed : ∀ f ∈ A, ∀ k ∈ K, V.formRep e k (L f) = L f) :
    A.map L ≤ levelSpace (V.formRep e) K := by
  rintro _ ⟨f, hf, rfl⟩
  exact mem_levelSpace_formRep_iff.2 fun k hk g ↦
    congrArg (fun y : V.Form e ↦ y g) (h_fixed f hf k hk)

end UnitaryGroups.Space

namespace UnitaryGroups.Space

open MeasureTheory

variable {E n n' Θ : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
  {e e' : GInf E s → ℂ} {κ : GInf E t → ℂ}
  {X : Type*} [AddCommGroup X] [Module ℂ X] {A : Submodule ℂ (V.Form e)}

/-- A restriction has the diagonal period formula on the given test spaces. The pairing uses
conjugation on the test form and the descent of the form being restricted. -/
def HasPeterssonDiagonalPeriodFormula (test : Θ → Submodule ℂ (V.Form e))
    (he : e' = star e) (period : Θ → V.Form e' →ₗ[ℂ] W.Form κ →ₗ[ℂ] ℂ)
    (descent : X →ₗ[ℂ] W.Form κ) (r : X →ₗ[ℂ] A) : Prop :=
  ∀ (φ : X) (θ : Θ), ∀ y ∈ test θ,
    V.petersson y (r φ) = period θ (conjForm he y) (descent φ)

/-- In the bilinear period, one tests the formula with the conjugate of the first form. -/
private lemma HasPeterssonDiagonalPeriodFormula.integral_mul
    {test : Θ → Submodule ℂ (V.Form e)} {he : e' = star e}
    {period : Θ → V.Form e' →ₗ[ℂ] W.Form κ →ₗ[ℂ] ℂ}
    {descent : X →ₗ[ℂ] W.Form κ} {r : X →ₗ[ℂ] A}
    (hr : HasPeterssonDiagonalPeriodFormula test he period descent r)
    (h_back : e = star e') {θ : Θ} {y : V.Form e'} (hy : conjForm h_back y ∈ test θ) (φ : X) :
    ∫ x, y x * (r φ).1 x ∂V.quotMeasure = period θ y (descent φ) := by
  have h_conj : conjForm he (conjForm h_back y) = y := by
    apply Subtype.ext
    funext x
    exact star_star _
  simpa [petersson] using! (hr φ θ (conjForm h_back y) hy).trans
    (congrArg (fun f ↦ period θ f (descent φ)) h_conj)

end UnitaryGroups.Space

namespace ThetaLift.IsArrow

open Space

/-- If `k` fixes the datum `φ` in step `i` and `step i` is the weighted lift of that
datum, then `k` fixes `chain i y` for every input `y` at `V m`. -/
private lemma formRep_descendingChain_eq_self_of_datum_fixed
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    {V : ∀ i, Space E (n i) (s i)} {e : ∀ i, GInf E (s i) → ℂ} {m i : ℕ}
    {step : ∀ i, (V (i + 1)).Form (e (i + 1)) →ₗ[ℂ] (V i).Form (e i)} (hi : i < m)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K : ThetaKernel X (V (i + 1)) (V i)} {φ : X}
    (hφ : IsArrow K (e (i + 1)) (e i) φ) {k : Gf E (n i)}
    (h_fix : K.ω ((1, 1), 1, k) φ = φ) {w : ℂ}
    (h_step : step i = w • formLift K (e (i + 1)) (e i) φ) (y : (V m).Form (e m)) :
    let chain := LinearMap.descendingChain (F := fun j ↦ (V j).Form (e j)) step m
    (V i).formRep (e i) k (chain i y) = chain i y := by
  dsimp only
  rw [LinearMap.descendingChain_of_lt (F := fun j ↦ (V j).Form (e j)) step hi,
    LinearMap.comp_apply, h_step, LinearMap.smul_apply]
  exact hφ.formRep_smul_formLift_eq_self_of_datum_fixed h_fix w _

end ThetaLift.IsArrow

namespace ThetaLift

open MeasureTheory Space

/-- If `H (i + 1)` fixes `datum i` at each step `i < m`, the conjugate of the
weighted lift of `y` lies in the level subspace for `H m`. -/
private lemma conjForm_weightedChain_mem_levelSpace_of_fixed_datum
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i)
    (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (H : ∀ i, Subgroup (Gf E (n i))) {m : ℕ} (hm : 0 < m)
    {e' : GInf E (s m) → ℂ} (h_conj : e' = star (e m))
    (h_arrow : ∀ i < m, IsArrow (K i) (e i) (e (i + 1)) (datum i))
    (h_lift : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_fixed : ∀ i < m, ∀ u ∈ H (i + 1), (K i).ω ((1, 1), 1, u) (datum i) = datum i)
    (y : (V 0).Form (e 0)) :
    conjForm h_conj (compUpTo (fun i ↦ w i • lift i) m y) ∈
      levelSpace ((V m).formRep e') (H m) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [MatrixAlgebra.compUpTo_succ_apply, LinearMap.smul_apply, h_lift i (Nat.lt_succ_self _)]
  refine mem_levelSpace_formRep_iff.2 fun k hk g ↦ ?_
  have h_invariant := (h_arrow i (Nat.lt_succ_self _)).formRep_smul_formLift_eq_self_of_datum_fixed
    (h_fixed i (Nat.lt_succ_self _) k hk) (w i) (compUpTo (fun i ↦ w i • lift i) i y)
  exact congrArg star (congrFun (congrArg Subtype.val h_invariant) g)

/-- Fixed endpoint data put the two chains at the required levels, so injectivity of the lift yields surjectivity of its transpose. -/
private theorem levelSpace_eq_map_descendingChain_of_fixed_datum_and_injective
    {E : Type} [Field E] [CMType E] {n : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {s : ∀ i, n i → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {e e' : ∀ i, GInf E (s i) → ℂ}
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (descent : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    (H : ∀ i, Subgroup (Gf E (n i))) {m : ℕ} (hm : 0 < m)
    [Module.Finite ℂ (levelSpace ((V m).formRep (e' m)) (H m))]
    (h_conj₀ : e 0 = star (e' 0)) (h_conjₘ : e' m = star (e m))
    (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_descent_eq : ∀ i < m,
      descent i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_first : ∀ k ∈ H 0, (K 0).swap.ω ((1, 1), 1, k) (datum 0) = datum 0)
    (h_last : ∀ i < m, ∀ k ∈ H (i + 1), (K i).ω ((1, 1), 1, k) (datum i) = datum i)
    (h_lift_zero : ∀ y ∈ levelSpace ((V 0).formRep (e 0)) (H 0),
      compUpTo (fun i ↦ w i • lift i) m y = 0 → y = 0) :
    levelSpace ((V 0).formRep (e' 0)) (H 0) =
      (levelSpace ((V m).formRep (e' m)) (H m)).map
        (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) descent m 0) := by
  refine levelSpace_eq_map_descendingChain_of_injective_weightedLift V K datum w lift descent
    h_conj₀ h_conjₘ h_edge h_lift_eq h_descent_eq ?_ ?_ h_lift_zero
  · refine Space.map_le_levelSpace_of_formRep_fixed _ _ fun y _ k hk ↦ ?_
    exact (h_edge 0 hm).2.formRep_descendingChain_eq_self_of_datum_fixed
      (step := descent) hm (h_first k hk) (h_descent_eq 0 hm) y
  · intro y _
    exact conjForm_weightedChain_mem_levelSpace_of_fixed_datum V K datum w lift H hm h_conjₘ
      (fun i hi ↦ (h_edge i hi).1) h_lift_eq h_last y

/-- Transposing the weighted lift chain gives the diagonal period when the
first transposed datum is fixed by the group of the test level. -/
private lemma integral_compUpTo_eq_diagonalPeriod_of_fixed_datum
    {E q Θ : Type} [Field E] [CMType E] [Fintype q] [DecidableEq q]
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {s : ∀ i, n i → ℤˣ} {t : q → ℤˣ}
    (V : ∀ i, Space E (n i) (s i)) {W : Space E q t}
    {e e' : ∀ i, GInf E (s i) → ℂ} {κ : GInf E t → ℂ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Submodule ℂ ((V 0).Form (e 0))}
    {J : Θ → Subgroup (Gf E (n 0))} {he : e' 0 = star (e 0)}
    {period : Θ → (V 0).Form (e' 0) →ₗ[ℂ] W.Form κ →ₗ[ℂ] ℂ}
    {descent : M →ₗ[ℂ] W.Form κ} {r : M →ₗ[ℂ] A}
    (h_period : Space.HasPeterssonDiagonalPeriodFormula
      (fun θ ↦ levelSpace ((V 0).formRep (e 0)) (J θ)) he period descent r)
    {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V i) (V (i + 1))) (datum : ∀ i, X i) (w : ℕ → ℂ)
    (lift : ∀ i, (V i).Form (e i) →ₗ[ℂ] (V (i + 1)).Form (e (i + 1)))
    (down : ∀ i, (V (i + 1)).Form (e' (i + 1)) →ₗ[ℂ] (V i).Form (e' i))
    {m : ℕ} (hm : 0 < m) (h_edge : ∀ i < m,
      IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
        IsArrow (K i).swap (e' (i + 1)) (e' i) (datum i))
    (h_lift_eq : ∀ i < m, lift i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_down_eq : ∀ i < m, down i = w i • formLift (K i).swap (e' (i + 1)) (e' i) (datum i))
    (θ : Θ) (h_fixed : ∀ k ∈ J θ, (K 0).swap.ω ((1, 1), 1, k) (datum 0) = datum 0)
    (y : (V m).Form (e' m)) (φ : M) :
    ∫ x, y x * compUpTo (fun i ↦ w i • lift i) m (r φ).val x ∂(V m).quotMeasure =
      period θ (LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) down m 0 y) (descent φ) := by
  let y₀ := LinearMap.descendingChain (F := fun i ↦ (V i).Form (e' i)) down m 0 y
  have h_back : e 0 = star (e' 0) := by rw [he, star_star]
  have h_level : conjForm h_back y₀ ∈ levelSpace ((V 0).formRep (e 0)) (J θ) := by
    refine mem_levelSpace_formRep_iff.2 fun k hk x ↦ ?_
    have h_fix : (V 0).formRep (e' 0) k y₀ = y₀ :=
      IsArrow.formRep_descendingChain_eq_self_of_datum_fixed hm (h_edge 0 hm).2
        (h_fixed k hk) (h_down_eq 0 hm) y
    exact congrArg (fun v : (V 0).Form (e' 0) ↦ star (v x)) h_fix
  calc
    _ = ∫ x, y₀ x * (r φ).val x ∂(V 0).quotMeasure := by
      simpa only [y₀, LinearMap.descendingChain_self, LinearMap.id_apply] using
        integral_descendingChain_mul_compUpTo V K datum w lift down
          h_edge h_lift_eq h_down_eq (r φ).val y m le_rfl
    _ = _ := h_period.integral_mul h_back h_level φ

open Finset in
/-- The Petersson integral at `V false m` equals a sum over the matrices of two
descending chains. The coefficient outside the sum is the product of `c z i`
for both chains. Each summand pairs their outputs under `P` and has weight
`∏ z : Bool, ∏ i : ↥(Ico 0 m), weight z i.val (Y z i)`. -/
private lemma integral_compUpTo_eq_weighted_descending_chain_pairings
    {E R H : Type} [Field E] [CMType E] [Zero R] [Fintype R]
    [AddCommGroup H] [Module ℂ H]
    {n : Bool → ℕ → Type} [∀ z i, Fintype (n z i)] [∀ z i, DecidableEq (n z i)]
    {s : ∀ z i, n z i → ℤˣ}
    (V : ∀ z i, Space E (n z i) (s z i))
    (κ : ∀ z i, GInf E (s z i) → ℂ) (e : ∀ i, GInf E (s false i) → ℂ)
    {m : ℕ} (hm : 0 < m) {A : Submodule ℂ ((V false 0).Form (e 0))}
    {J : Subgroup (Gf E (n false 0))} {he : κ false 0 = star (e 0)}
    (P : (V false 0).Form (κ false 0) →ₗ[ℂ] (V true 0).Form (κ true 0) →ₗ[ℂ] ℂ)
    (r : H →ₗ[ℂ] A) (endForm : H →ₗ[ℂ] (V true m).Form (κ true m))
    {X : ℕ → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)]
    (K : ∀ i, ThetaKernel (X i) (V false i) (V false (i + 1))) (datum : ∀ i, X i)
    (c : Bool → ℕ → ℂ)
    (up : ∀ i, (V false i).Form (e i) →ₗ[ℂ] (V false (i + 1)).Form (e (i + 1)))
    (down : ∀ z i, Matrix (n z (i + 1)) (n z i) R →
      (V z (i + 1)).Form (κ z (i + 1)) →ₗ[ℂ] (V z i).Form (κ z i))
    (weight : ∀ z i, Matrix (n z (i + 1)) (n z i) R → ℂ)
    (h_petersson : HasPeterssonDiagonalPeriodFormula (Θ := Unit)
      (fun _ ↦ levelSpace ((V false 0).formRep (e 0)) J) he (fun _ ↦ P)
      ((LinearMap.descendingChain (F := fun i ↦ (V true i).Form (κ true i))
        (fun i ↦ c true i • ∑ Y, weight true i Y • down true i Y) m 0).comp endForm) r)
    (h_arrow : ∀ i < m, IsArrow (K i) (e i) (e (i + 1)) (datum i) ∧
      IsArrow (K i).swap (κ false (i + 1)) (κ false i) (datum i))
    (h_up : ∀ i < m, up i = formLift (K i) (e i) (e (i + 1)) (datum i))
    (h_down : ∀ i < m,
      c false i • ∑ Y, weight false i Y • down false i Y =
        c false i • formLift (K i).swap (κ false (i + 1)) (κ false i) (datum i))
    (h_fixed : ∀ k ∈ J, (K 0).swap.ω ((1, 1), 1, k) (datum 0) = datum 0)
    (y : (V false m).Form (κ false m)) (φ : H) :
  ∫ x, y x * MatrixAlgebra.compUpTo (fun i ↦ c false i • up i) m (r φ).val x ∂(V false m).quotMeasure =
    (∏ z : Bool, ∏ i ∈ Ico 0 m, c z i) *
      ∑ Y : ∀ z (i : ↥(Ico 0 m)), Matrix (n z (i.val + 1)) (n z i.val) R,
        (∏ z : Bool, ∏ i : ↥(Ico 0 m), weight z i.val (Y z i)) *
          P (LinearMap.descendingChainWithMatrices (n := n false)
              (F := fun i ↦ (V false i).Form (κ false i)) (down false) (Y false) y)
            (LinearMap.descendingChainWithMatrices (n := n true)
              (F := fun i ↦ (V true i).Form (κ true i)) (down true) (Y true) (endForm φ)) := by
  exact (integral_compUpTo_eq_diagonalPeriod_of_fixed_datum (V false)
    (e := e) (e' := κ false) h_petersson K datum (c false) up
    (fun i ↦ c false i • ∑ Y, weight false i Y • down false i Y)
    hm h_arrow h_up h_down () h_fixed y φ).trans
    (LinearMap.pairing_descending_weighted_matrix_sums
      (n := n) (F := fun z i ↦ (V z i).Form (κ z i)) m down weight c P y (endForm φ))

end ThetaLift
