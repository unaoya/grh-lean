module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Weil.Lift
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# Theta lifts between definite unitary groups and algebraic lifts by jets

This file studies the theta correspondence from the definite space `I_n` to `I_n'` (`UnitaryGroups.stdSpace`),
for a weight that goes up from rank `n` to the larger rank `n'` (`ThetaLift.IsLiftWeight`). There are two
lifts between these groups. The theta lift is an integral of a theta kernel over `[U(n)]`, and the
algebraic lift is a class sum with the matrix of jets `ThetaLift.thetaKernel`.

## Main definitions and results

* `DiscreteSeries.IsHCParam.paramsCorrespond_iff`: the parameter `l` of the weight in rank `n` corresponds to
  `l'` (`ThetaLift.ParamsCorrespond`) exactly when `l'` is the parameter of the weight `(κ, ea)` in rank
  `n'`, with the same columns `κ`.
* `ThetaLift.lift_ofAlgForm_eq_smul`: the analytic theta lift `UnitaryGroups.Space.lift` with the joint
  harmonic `ThetaLift.jointHarmonic` as real datum is a constant (possibly zero), divided by the index of
  the level, times the lift `ThetaLift.Kernel.lift` of algebraic forms by `ThetaLift.thetaKernel`.
* `ThetaLift.isThetaLift_thetaKernel`: the lifts of the kernels of jets are theta lifts in the sense of
  `UnitaryGroups.Space.IsThetaLift`.

Notions from other files:
* `ThetaLift.IsLiftWeight`: `n < n'`, no column of `κ` has height strictly between the two ranks, and the
  exponent in rank `n` is `eb` plus the number `κ w (card n)` of columns of height `n`.
* `ThetaLift.thetaKernel`: the kernel whose matrix at a finite datum is made of the Taylor coefficients
  (jets) of its theta series, paired with Schur polynomials.
* `DiscreteSeries.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `UnitaryGroups.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.

## Relation to the literature

Known result: Theta lift for a definite unitary pair as a class sum on algebraic modular forms. The
pair is U(n)×U(n′) over a CM field with `Weil.WeilData`, n < n′, and the kernel is the matrix of
Taylor coefficients of the theta function against Schur polynomials. The constant is left
unspecified. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara–Vergne
1978; R. Howe, Transcending classical invariant theory, JAMS 2 (1989).
-/

/-! ## The harmonic theta lift of definite spaces as a multiple of the algebraic lift -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange


section DefiniteLift

open NumberField Matrix Finset MvPolynomial Fintype UnitaryGroups.Space

variable {E n n' : Type} [Field E] [NumberField E] [Fintype n] [Fintype n']
  {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
  {ea eb ec : InfinitePlace E → ℤ}

/-- The image of `l w` under a map `f`, for `l` twice the Harish-Chandra parameter of `(κ, ec)`
(`DiscreteSeries.IsHCParam`), is the image of the first `card n` values of `hcParameter`. -/
lemma DiscreteSeries.IsHCParam.image_comp_eq (h : IsHCParam κ ec l) (w : InfinitePlace E) (f : ℤ → ℤ) :
    univ.image (fun i : n ↦ f (l w i)) =
      (range (card n)).image (fun p : ℕ ↦ f (hcParameter κ ec (card n) w p)) := by
  classical
  simpa [image_image, Function.comp_def] using congrArg (image f) (h.image_eq w)

/-- Theta correspondence of definite spaces of ranks `n < n'`. Let `E` be a number field, let
`κ τ h` be the number of columns of height `h` at the infinite place `τ`, and let the weight
`(κ, ec)` go up from rank `n` to rank `n'` along `eb` (`ThetaLift.IsLiftWeight`): `card n < card n'`, no
column has height strictly between `card n` and `card n'`, and `ec τ = eb τ + κ τ (card n)`. Let `l`
be the parameter of `(κ, ec)`, that is, twice its Harish-Chandra parameter in some order; then `l`
and `l'` correspond (`ThetaLift.ParamsCorrespond`: the block rule `Weil.IsBlockRule` (for `n ≤ n'`, among
its conditions: the entries `l' w - 2 ea w + card n` are those of `l w - 2 eb w + card n'` plus
`doubledBlock (card n' - card n)`) holds at every infinite place, for the signs `1` and characters
of U(1) of weights `ea`, `eb`) exactly when `l'` is the parameter of `(κ, ea)`. -/
lemma DiscreteSeries.IsHCParam.paramsCorrespond_iff (hl : IsHCParam κ ec l) (hκ : IsLiftWeight n n' κ eb ec) :
    ParamsCorrespond (n := n) (n' := n') ea eb l l' 1 1 ↔ IsHCParam κ ea l' := by
  classical
  obtain ⟨fits, h_lt, rfl⟩ := hκ
  -- No column has height strictly between the two ranks.
  have sum_eq (w : InfinitePlace E) (p : ℕ) :
      ∑ x ∈ Ioo p (card n'), κ w x = ∑ x ∈ Ioc p (card n), κ w x :=
    (sum_subset (Ioc_subset_Ioo_right h_lt) (by grind [FitsRanks])).symm
  -- The shifted entries of the parameter of `(κ, ea)` in rank `n'`, in decreasing order.
  let entry (w : InfinitePlace E) (p : ℕ) : ℤ :=
    hcParameter κ ea (card n') w p - 2 * ea w + card n
  -- The first `card n` of them are positive, and they are the shifted entries of `l`.
  have h_low (w : InfinitePlace E) (p : ℕ) (hp : p < card n) :
      hcParameter κ (fun τ ↦ eb τ + κ τ (card n)) (card n) w p - 2 * eb w + card n' = entry w p ∧
        0 < entry w p := by
    have h_split : (Ioo p (card n)).sum (κ w) + κ w (card n) = ∑ x ∈ Ioc p (card n), κ w x :=
      sum_Ioo_add_eq_sum_Ioc hp
    simp only [entry, hcParameter, diagramWeight_apply, sum_eq]
    omega
  -- The others form the block `[n' - n]`.
  have h_high (w : InfinitePlace E) (p : ℕ) (hp : card n ≤ p) :
      entry w p = card n' + card n - 1 - 2 * p := by
    simp only [entry, hcParameter, diagramWeight_apply, sum_eq, Ioc_eq_empty hp.not_gt,
      Finset.sum_empty]
    omega
  have h_entries (w : InfinitePlace E) :
      univ.image (shiftedEntry (eb w) (card n') (l w)) ∪ doubledBlock (card n' - card n) =
        (range (card n')).image (entry w) := by
    have h_small : univ.image (shiftedEntry (eb w) (card n') (l w)) =
        (range (card n)).image (entry w) :=
      (hl.image_comp_eq w fun y : ℤ ↦ y - 2 * eb w + card n').trans
        (image_congr fun p hp ↦ (h_low w p (by simpa using hp)).1)
    have h_block : doubledBlock (card n' - card n) = (Ico (card n) (card n')).image (entry w) := by
      ext y
      simp only [doubledBlock, mem_image, mem_range, mem_Ico]
      refine ⟨fun ⟨b, hb, hy⟩ ↦ ⟨card n + b, ?_⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p - card n, ?_⟩⟩
      · grind [h_high w (card n + b) (by omega)]
      · grind [h_high w p hp.1]
    rw [h_small, h_block, ← image_union, range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) h_lt.le]
  constructor
  · intro h_rule w
    refine ⟨(h_rule w).hasGap_right.injective, fun r ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ :
        ∃ p ∈ range (card n'), entry w p = shiftedEntry (ea w) (card n) (l' w) r :=
      mem_image.1 (by simp [← h_entries, ← (h_rule w).entries_of_le h_lt.le])
    exact ⟨p, mem_range.1 hp, by simpa [entry, shiftedEntry] using h_eq.symm⟩
  · intro hl' w
    refine ⟨hl.hasGap w _, hl'.hasGap w _, fun _ ↦ ?_, fun h_ge ↦ absurd h_lt h_ge.not_gt,
      -- The signs are all `1`; the last condition concerns negative shifted entries of `l`.
      fun _ _ _ _ ↦ rfl, fun c _ _ h_neg ↦ ?_⟩
    · exact (hl'.image_comp_eq w fun y : ℤ ↦ y - 2 * ea w + card n).trans (h_entries w).symm
    · -- A shifted entry of `l` is positive, so it is not negative.
      obtain ⟨p, hp, hc⟩ : ∃ p < card n, l w c = hcParameter κ _ (card n) w p := (hl w).2 c
      grind [shiftedEntry, h_low w p hp]

/-- The matrix with a one where the row and column occupy the same decreasing position. -/
noncomputable def ThetaLift.matchingPositionEntry (l : n → ℤ) (l' : n' → ℤ) (a : n' × n) : ℂ :=
  if decreasingPosition l' a.1 = decreasingPosition l a.2 then 1 else 0

/-- For corresponding definite parameters, matched indices have the same decreasing position. -/
private theorem ThetaLift.decreasingPosition_eq_of_definiteMatch (hl : IsHCParam κ ec l)
    (hl' : IsHCParam κ ea l') (hκ : IsLiftWeight n n' κ eb ec)
    (w : InfinitePlace E) {r : n'} {c : n}
    (h_pair : (FockDualPair.std 1 1 (ea w) (-eb w)).IsMatchedPair (l' w) (-l w) r c) :
    decreasingPosition (l' w) r = decreasingPosition (l w) c := by
  classical
  obtain ⟨fits, h_lt, rfl⟩ := hκ
  let p := decreasingPosition (l w) c
  have hp : p < card n := by
    dsimp only [p]
    rw [(decreasingPositionEquiv_spec (hl w).1 c).1]
    exact (decreasingPositionEquiv (hl w).1 c).isLt
  have h_sum : ∑ x ∈ Ioo p (card n'), κ w x = ∑ x ∈ Ioc p (card n), κ w x :=
    (sum_subset (Ioc_subset_Ioo_right h_lt) (by grind [FitsRanks])).symm
  have h_split : (Ioo p (card n)).sum (κ w) + κ w (card n) = ∑ x ∈ Ioc p (card n), κ w x :=
    sum_Ioo_add_eq_sum_Ioc hp
  have h_shift :
      hcParameter κ (fun τ ↦ eb τ + κ τ (card n)) (card n) w p - 2 * eb w + card n' =
        hcParameter κ ea (card n') w p - 2 * ea w + card n := by
    simp only [hcParameter, diagramWeight_apply, h_sum]
    omega
  have h_centred : l' w r - 2 * ea w + card n = l w c - 2 * eb w + card n' := by
    have h := h_pair.1
    change l' w r - 2 * ea w + (card n : ℤ) =
      -(-l w c - 2 * (-eb w + (card n' : ℤ)) + (card n' : ℤ)) at h
    linarith
  rw [hl'.eq_hcParameter w r, hl.eq_hcParameter w c] at h_centred
  exact hcParameter_strictAnti.injective (by linarith only [h_centred, h_shift])

/-- The product of matched layer minors evaluates to one at the equal-position matrix
for corresponding definite parameters. -/
private theorem ThetaLift.eval_matchingPositionEntry_matchedLayerMinorProd
    (hl : IsHCParam κ ec l)
    (hl' : IsHCParam κ ea l') (hκ : IsLiftWeight n n' κ eb ec) (w : InfinitePlace E) :
    eval (matchingPositionEntry (l w) (l' w))
      ((FockDualPair.std 1 1 (ea w) (-eb w)).matchedLayerMinorProd (l' w) (-l w)) = 1 := by
  classical
  have hm := ((hl.paramsCorrespond_iff hκ).2 hl').isMatch w
  refine hm.eval_matchedLayerMinorProd_eq_one _ ?_
  intro r c h d
  have h_pos := decreasingPosition_eq_of_definiteMatch hl hl' hκ w h
  let e := decreasingPositionEquiv (hl w).1
  have he := decreasingPositionEquiv_spec (hl w).1
  have h_same : decreasingPosition (l w) c = decreasingPosition (l w) d ↔ c = d := by
    constructor
    · intro hcd
      apply e.injective
      exact Fin.ext ((he c).1.symm.trans (hcd.trans (he d).1))
    · rintro rfl
      rfl
  simp only [Equiv.refl_apply, matchingPositionEntry, h_pos, h_same]

/-- For definite parameters, the product of matched layer minors is the staircase product. -/
private theorem ThetaLift.matchedLayerMinorProd_eq_staircaseProd
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l') (hκ : IsLiftWeight n n' κ eb ec)
    (w : InfinitePlace E) :
    ((FockDualPair.std (1 : n' → ℤˣ) (1 : n → ℤˣ) (ea w) (-eb w))).matchedLayerMinorProd
      (l' w) (-l w) =
      ∏ p : Fin (card n'), (staircaseBlock (1 : n → ℤˣ) (decreasingPosition (l w)) (l' w) 1 p).det ^
        κ w p := by
  classical
  have hm := ((hl.paramsCorrespond_iff hκ).2 hl').isMatch w
  let layer := ((FockDualPair.std (1 : n' → ℤˣ) (1 : n → ℤˣ) (ea w) (-eb w))).matchedLayerMinorProd
    (l' w) (-l w)
  -- The exponents `κ w i` vanish for `card n < i < card n'`; for the sign `-1` all are zero.
  have h_cols (w : InfinitePlace E) (η : ℤˣ) : ∀ i : ℕ, card {j : n // (1 : n → ℤˣ) j = η} < i →
      i < card n' → (Pi.single 1 (κ w) : ℤˣ → ℕ → ℕ) η i = 0 := by
    intro i h_low h_high
    fin_cases η
    · simpa using (hκ.1 w).2 i (mem_Ioo.2 ⟨by simpa using h_low, h_high⟩)
    · simp
  -- `M w p` is the block of variables on the first `p` rows and columns, ordered by decreasing
  -- `l' w` and `l w`.
  let M (w : InfinitePlace E) (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (n' × n) ℂ) :=
    of fun i j ↦ ∑ a : n', ∑ c : n,
      if decreasingPosition (l' w) a = i ∧ decreasingPosition (l w) c = j then X (a, c) else 0
  have h_highest := isJointHighest_prod_det_pow_staircaseWeight (s := 1) (γ := ea w) (γ' := -eb w)
    (ν := HCParam.lowestKType (ε := 1) (l' w)) (o := decreasingPosition (l w))
    (hl w).1 (hl' w).1 (by simp [decreasingPosition]) _ (h_cols w) (by simp)
    (by simp [hl'.lowestKType_eq, diagramWeight_apply, vacuumWeight])
  let c := matchingScalar (.std 1 1 (ea w) (-eb w)) (l' w) (-l w)
    layer (∏ p : Fin (card n'), (M w p).det ^ κ w p)
  have hc : layer =
      c • ∏ p : Fin (card n'), (M w p).det ^ κ w p := by
    simpa [c, M, staircaseBlock] using hm.eq_smul_matchingScalar
      (hm.isJointHarmonic_matchedLayerMinorProd).isJointHighest.isPreJointHarmonic
      h_highest.isPreJointHarmonic
  let e := decreasingPositionEquiv (hl w).1
  have he := decreasingPositionEquiv_spec (hl w).1
  let e' := decreasingPositionEquiv (hl' w).1
  have he' := decreasingPositionEquiv_spec (hl' w).1
  have h_eval : eval (matchingPositionEntry (l w) (l' w))
      (∏ p : Fin (card n'), (M w p).det ^ κ w p) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro p _
    by_cases hp : p.val ≤ card n
    · have h_block :
          (M w p).map (eval (matchingPositionEntry (l w) (l' w))) = 1 := by
        ext i j
        let a : n' := e'.symm ⟨i, i.isLt.trans p.isLt⟩
        let b : n := e.symm ⟨j, j.isLt.trans_le hp⟩
        have ha : decreasingPosition (l' w) a = i := calc
          _ = (e' a : ℕ) := (he' a).1
          _ = i := by simp [a]
        have hb : decreasingPosition (l w) b = j := calc
          _ = (e b : ℕ) := (he b).1
          _ = j := by simp [b]
        simp only [M, Matrix.map_apply, Matrix.of_apply, map_sum]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [ha, hb, matchingPositionEntry, Matrix.one_apply, Fin.ext_iff]
          · intro b' _ hne
            have hb' : decreasingPosition (l w) b' ≠ j := by
              rw [(he _).1, ← hb, (he _).1]
              exact fun h ↦ hne (e.injective (Fin.ext h))
            simp [hb']
          · simp
        · intro a' _ hne
          have ha' : decreasingPosition (l' w) a' ≠ i := by
            rw [(he' _).1, ← ha, (he' _).1]
            exact fun h ↦ hne (e'.injective (Fin.ext h))
          simp [ha']
        · simp
      rw [map_pow, RingHom.map_det]
      change ((M w p).map (eval (matchingPositionEntry (l w) (l' w)))).det ^ κ w p = 1
      rw [h_block, det_one, one_pow]
    · have hκp : κ w p = 0 := by
        simpa using h_cols w 1 p (by simpa using Nat.lt_of_not_ge hp) p.isLt
      simp [hκp]
  have h_layer : eval (matchingPositionEntry (l w) (l' w)) layer = 1 :=
    eval_matchingPositionEntry_matchedLayerMinorProd hl hl' hκ w
  have hc_one : c = 1 := by
    have h := congrArg (⇑(MvPolynomial.eval (matchingPositionEntry (l w) (l' w)))) hc
    rw [h_layer, smul_eval, h_eval, mul_one] at h
    exact h.symm
  simpa [M, staircaseBlock, hc_one] using hc

/-- The factor that relates the joint harmonic to the Schur polynomial. -/
noncomputable def ThetaLift.jointHarmonicSchurCoeff {E : Type} [Field E] [CMType E]
    (κ : InfinitePlace E → ℕ → ℕ) (ea eb : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ) : ℂ :=
  (∏ w : InfinitePlace E, eval (matchingPositionEntry (l w) (l' w))
    (jointHarmonicAt ea eb l l' 1 1 w)) *
      (detPow ℂ (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)).eval
        (permArray fun w ↦ decreasingPosition (l w))

/-- For corresponding definite parameters, the local layer products each evaluate to one.
The Schur coefficient is the determinant factor of the column permutation array. -/
private theorem ThetaLift.jointHarmonicSchurCoeff_eq_detPow {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {ea eb ec : InfinitePlace E → ℤ}
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l') (hκ : IsLiftWeight n n' κ eb ec) :
    jointHarmonicSchurCoeff κ ea eb l l' =
      (detPow ℂ (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)).eval
        (permArray fun w ↦ decreasingPosition (l w)) := by
  have h_one (w : InfinitePlace E) :
      eval (matchingPositionEntry (l w) (l' w)) (jointHarmonicAt ea eb l l' 1 1 w) = 1 :=
    eval_matchingPositionEntry_matchedLayerMinorProd hl hl' hκ w
  simp [jointHarmonicSchurCoeff, h_one]

/-- The joint harmonic is a multiple of the Fock polynomial of two highest vectors. Let `E` be a CM
field, let the weight `(κ, ec)` of rank `n` go up to rank `n'` along `eb`, and let
`l`, `l'` be parameters of `(κ, ec)` and `(κ, ea)`. Then `jointHarmonic ea eb l l' 1 1` is a
multiple of `schurCoeffPoly` at the highest vectors of `l` and of `l'`, the latter paired by the
Gram matrix `weylGramOver` of the weight. `jointHarmonic ea eb l l' 1 1` is the product over the
infinite places `w` of the matched layer products `jointHarmonicAt`, each in the variables of `w` and,
by `isJointHarmonic_jointHarmonicAt`, a joint highest vector for the match of `l' w` with `-l w`.
Here a parameter is twice the Harish-Chandra parameter, and `schurCoeffPoly A ξ` is the polynomial
`z ↦ Aᵀ S_κ(z) ξ` for the Schur matrix `S_κ`. -/
lemma ThetaLift.jointHarmonicSchurCoeff_spec {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {ea eb ec : InfinitePlace E → ℤ}
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l')
    (hκ : IsLiftWeight n n' κ eb ec) :
    jointHarmonicSchurCoeff κ ea eb l l' • schurCoeffPoly (highestVector κ l' ᵥ* weylGramOver) (highestVector κ l) =
      jointHarmonic ea eb l l' 1 1 := by
  classical
  let M (w : InfinitePlace E) (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (n' × n) ℂ) :=
    staircaseBlock 1 (decreasingPosition (l w)) (l' w) 1 p
  have h_staircase (w : InfinitePlace E) :
      jointHarmonicAt ea eb l l' 1 1 w = ∏ p : Fin (card n'), (M w p).det ^ κ w p :=
    matchedLayerMinorProd_eq_staircaseProd hl hl' hκ w
  -- The Schur matrix of `x`, times the scalar `d`, maps the evaluation vector at the array `y` to
  -- the evaluation vector at the product `x y` (`schur_mulVec_weylEval`).
  let y : ((_ : InfinitePlace E) × n) × ℕ → ℂ := permArray fun w ↦ decreasingPosition (l w)
  let d : ℂ := (detPow ℂ (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)).eval y
  rw [jointHarmonicSchurCoeff_eq_detPow hl hl' hκ]
  change d • _ = _
  refine funext fun x ↦ ?_
  have h_schur : d * eval x (schurCoeffPoly (highestVector κ l' ᵥ* weylGramOver) (weylEval _ κ y)) =
      ∏ w : InfinitePlace E, ∏ p : Fin (card n'),
        eval (fun v : n' × n ↦ x (w, v)) (M w p)ᵀ.det ^ κ w p := by
    rw [eval_schurCoeffPoly hκ, ← smul_eq_mul, ← dotProduct_smul, schur_mulVec_weylEval hκ.1,
      highestVector, ← dotProduct_mulVec, ← GL.eval_toPoly, toPoly_weylEval]
    simp [M, staircaseBlock, y, RingHom.map_det, AlgHom.map_det, Matrix.map, permArray, highestPoly, tableauPoly,
      ite_and, apply_ite, weylKernel, rowSubst, minor, Matrix.transpose]
  rw [smul_eval, highestVector.eq_def κ l, h_schur]
  simp [jointHarmonic, h_staircase, det_transpose, eval_rename, Function.comp_def]

/-- The coefficient relating the harmonic theta lift to the algebraic lift with jet scale `c`. -/
noncomputable def ThetaLift.harmonicThetaLiftCoeff {E : Type} [Field E] [CMType E]
    (κ : InfinitePlace E → ℕ → ℕ) (ea eb : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ) (c : ℂ) : ℂ :=
  jointHarmonicSchurCoeff κ ea eb l l' / c ^ boxes κ (card n') / card (WeylIndex n κ)

/-- The harmonic theta lift is a multiple of the algebraic lift. Let the weight `(κ, ec)` of rank
`n` go up to rank `n'` along `eb`, let `l`, `l'` be the parameters (twice the Harish-Chandra
parameters) of `(κ, ec)` and `(κ, ea)`, and let `c ≠ 0` be the scale of the jets, the Taylor
coefficients of theta series. There is a number `β` (possibly zero) with the following property for
all characters `a`, `b` of weights `ea`, `eb` (with characters `ψ`, `ψ'` of the residue fields at
the finite places, as in `HasWeight`), every level `K`, every finite datum `f` and every algebraic
form `φ`. The theta lift of the function `F_φ = ofAlgForm l 1 φ` with datum (joint harmonic) ⊗ `f`
is `β / [K₀ : K ∩ K₀]` times `F_φ'`. Here `K₀ = stdLevel E n`, and `φ'` is the lift of `φ` at `f` by
the kernel `ThetaLift.thetaKernel hκ c ha hb K`, for the measure that gives `K` volume `1`. -/
lemma ThetaLift.lift_ofAlgForm_eq_smul {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {ea eb ec : InfinitePlace E → ℤ} [DecidableEq n'] [DecidableEq n] [WeilData E]
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l') (hκ : IsLiftWeight n n' κ eb ec)
    {c : ℂ} (hc : c ≠ 0) :
    ∀ ⦃a b : AutChar E⦄ ⦃ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ⦄
        (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') (K : Subgroup (Gf E n)) [IsLevel K]
        (f : ((stdSpace E n).hom (stdSpace E n')).finitePart) (φ : AlgForm n κ ec),
      lift (pairThetaKer (stdSpace E n) (stdSpace E n') a b)
          (integrated ((stdSpace E n).hom (stdSpace E n')) (jointHarmonic ea eb l l' 1 1) f)
          (ofAlgForm l 1 φ) =
        (harmonicThetaLiftCoeff κ ea eb l l' c / stdLevelIndex K) • ofAlgForm l' 1 ((thetaKernel hκ c ha hb K).lift f φ) := by
  -- As the joint harmonic is a multiple of the Fock polynomial of the two highest vectors, the
  -- theta function is a matrix coefficient in the real variable, and
  -- `integral_mul_eq_classIntegral` turns the integral into a mean over the finite points.
  let β := jointHarmonicSchurCoeff κ ea eb l l'
  have hβ := jointHarmonicSchurCoeff_spec hl hl' hκ
  let d : ℂ := β / c ^ boxes κ (card n')
  -- The factor `(card (WeylIndex n κ))⁻¹` comes from `integral_mul_eq_classIntegral`.
  intro a b ψ ψ' ha hb K _ f φ
  change _ = (d / card (WeylIndex n κ) / stdLevelIndex K) • _
  set k : Kernel n n' κ ec ea K ((stdSpace E n).hom (stdSpace E n')).finitePart :=
    thetaKernel hκ c ha hb K with hk
  ext ⟨y, z⟩
  -- The theta function `Θ` of the first variable is automorphic, as `f` has a level `J`.
  let Φ := integrated ((stdSpace E n).hom (stdSpace E n')) (jointHarmonic ea eb l l' 1 1) f
  let Θ (g : G E 1) : ℂ := θ _ (pairWeil (stdSpace E n) (stdSpace E n') a b (g, y, z) Φ)
  let J := pairWeilSourceLevel a b f.val f.property
  let J' := pairWeilTargetLevel a b f.val f.property
  have hJ (g : Gf E n) (hg : g ∈ J) (g' : Gf E n') (hg' : g' ∈ J') :=
    pairWeilLevels_spec a b f.val f.property hg hg'
  -- An element of `J` acts on the finite part only, and fixes `f`.
  have Φ_fixed (g : Gf E n) (hg : g ∈ J) :
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, 1) Φ = Φ := by
    rw [pairWeil_integrated_fin, hJ g hg 1 (one_mem J')]
  have Θ_aut : (stdSpace E n).IsAutomorphic Θ :=
    (pairThetaKer (stdSpace E n) (stdSpace E n') a b).isAutomorphic J Φ_fixed (y, z)
  -- In the real variable, `Θ` is a coefficient at the highest vector
  -- (`theta_pairWeil_schurCoeffPoly`); rescaling the jets by `c` gives the power of `c` in `d`.
  let L : (WeylIndex n' κ → ℂ) →ₗ[ℂ] ℂ :=
    d • gramForm (highestVector κ l') ∘ₗ conjWeylRep κ ea y⁻¹
  have Θ_coef (x : GInf E 1) (g : Gf E n) :
      Θ (x, g) = (L ∘ₗ k.jetMap (k.ω (g, z) f)) (conjWeylRep κ ec x (highestVector κ l)) := by
    simp [Θ, Φ, L, d, ← hβ, hk, thetaKernel, gramForm_apply, star_highestVector, dotProduct_mulVec,
      ← theta_pairWeil_schurCoeffPoly hκ c ha hb x g y z
        (highestVector κ l' ᵥ* weylGramOver) (highestVector κ l) f, field]
  -- `L` commutes with the mean, which is the value of the algebraic lift at `z`.
  refine (integral_mul_eq_classIntegral hl K Θ_aut _ Θ_coef).trans ?_
  rw [classIntegral_map_mul_right L 1 (k.integrand_mem_smoothInvariants f φ z) (by simp)]
  simp [L, algFormCoeff, Kernel.lift, field]

end DefiniteLift

/-! ## The algebraic lift by jets as a theta lift -/

namespace ThetaLift

open MeasureTheory Space ThetaKernel FiniteDimensional

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace E → ℤ}
/-- The theta integral over `[U(n)]` (for `quotMeasure`) against the coefficient of an algebraic
form `φ` at a linear form is additive in the linear form. Here `θ` is the theta functional,
`pairWeil` the Weil action of the pair twisted by `a`, `b`, and `v` any test function. -/
lemma integral_theta_mul_algFormCoeff_add [DecidableEq n'] [DecidableEq n] (a b : AutChar E)
    (v : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) (φ : AlgForm n κ e) (h : G E (1 : n' → ℤˣ))
    (s t : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) :
    ∫ g : G E 1, θ ((stdSpace E n).hom (stdSpace E n'))
      (pairWeil (stdSpace E n) (stdSpace E n') a b (g, h) v) *
        algFormCoeff 1 (s + t) φ g ∂(stdSpace E n).quotMeasure =
      (∫ g : G E 1, θ ((stdSpace E n).hom (stdSpace E n'))
        (pairWeil (stdSpace E n) (stdSpace E n') a b (g, h) v) *
        algFormCoeff 1 s φ g ∂(stdSpace E n).quotMeasure) +
      ∫ g : G E 1, θ ((stdSpace E n).hom (stdSpace E n'))
        (pairWeil (stdSpace E n) (stdSpace E n') a b (g, h) v) *
        algFormCoeff 1 t φ g ∂(stdSpace E n).quotMeasure := by
  have h_rapid (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) :
      algFormCoeff 1 L φ ∈ (stdSpace E n).RapidAutomorphicForm :=
    (isAutomorphic_algFormCoeff φ).mem_rapidAutomorphicForm fun _ _ ↦ rfl
  rw [← integral_add ((pairThetaKer _ _ a b).integrable_theta_mul (h_rapid s) v h)
    ((pairThetaKer _ _ a b).integrable_theta_mul (h_rapid t) v h)]
  simp [algFormCoeff, mul_add]
 
/-- Let `(κ, e)` go up from rank `n > 0` to rank `n' > 0` along `eb`, let `a o n` and `a o n'` be
characters at the ranks `n` and `n'` of weights `ea` and `eb` (with residue-field characters `ψ o`,
`ψ' o` at the finite places), let `c ≠ 0` and let `K` be a level. Then the lifts of the kernels of
jets `ThetaLift.thetaKernel` at the scale `c` compute theta lifts (`UnitaryGroups.Space.IsThetaLift`): for every
polynomial `P` and linear form `t` there is one linear form `t'` such that, for every index `o`,
finite datum `Φ` and form `φ`, the coefficient at `t'` of the lift of `φ` is the theta integral,
with datum `P ⊗ Φ`, of the coefficient of `φ` at `t`.

The existence of `t'` for every `P` and `t` is the consequence for theta lifts of Howe's (GL n', GL
n)-duality on polynomials on matrices; the multiplicity formula of the duality is not stated
here. -/
lemma isThetaLift_thetaKernel [Nonempty n] [Nonempty n'] [DecidableEq n'] [DecidableEq n]
    {O : Type*} {a : O → (n : Type) → [Fintype n] → AutChar E} {c : ℂ} {K : Subgroup (Gf E n)}
    [IsLevel K] {hκ : IsLiftWeight n n' κ eb e} (hc : c ≠ 0)
    {ψ ψ' : O → (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : ∀ o : O, (a o n).HasWeight ea (ψ o)} {hb : ∀ o : O, (a o n').HasWeight eb (ψ' o)} :
    IsThetaLift κ e ea a fun o : O ↦ (thetaKernel hκ c (ha o) (hb o) K).lift := by
  -- The translates of the highest coefficient span all linear forms `t`, and the claim is linear
  -- in `t`. For a translate, the lift with datum `P` is a convolution over the real points of the
  -- lift with the harmonic datum, and that lift is a multiple of the algebraic one.
  intro P t
  let l (w : NumberField.InfinitePlace E) : HCParam (1 : n → ℤˣ) :=
    fun i ↦ hcParameter κ e (Fintype.card n) w (Fintype.equivFin n i)
  let l' (w : NumberField.InfinitePlace E) : HCParam (1 : n' → ℤˣ) :=
    fun i ↦ hcParameter κ ea (Fintype.card n') w (Fintype.equivFin n' i)
  have hl : IsHCParam κ e l := isHCParam_hcParameter n κ e
  have hl' : IsHCParam κ ea l' := isHCParam_hcParameter n' κ ea
  -- By `ThetaLift.IsEdge`, the lift with any Fock polynomial is a convolution over the real points of
  -- the lift with the joint harmonic.
  have h_edge : IsEdge (realPairWeil ea eb) (typeKernel l 1) (typeKernel l' 1)
      (jointHarmonic ea eb l l' 1 1) :=
    ((hl.paramsCorrespond_iff hκ).2 hl').isEdge_jointHarmonic
  let β := harmonicThetaLiftCoeff κ ea eb l l' c
  have hβ := lift_ofAlgForm_eq_smul hl hl' hκ hc
  have h_span : t ∈ Submodule.span ℂ
      (.range fun x ↦ gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e (s := 1) x) := by
    simp [span_gramForm_highestVector_comp_eq_top hl.injective e]
  induction h_span using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, rfl⟩ := ht
    -- The translate of `P` by the compact group element `x` is a Fock polynomial, so its lift is a
    -- convolution with some `α`. The linear form asked for is the integral of `T`, where `T u` is
    -- the multiple by `α u * (β / stdLevelIndex K)` of the highest coefficient moved by `u⁻¹`.
    obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv
      (realPairWeil ea eb (x, 1) (Fock.polyVector _ P))
      (by simp [realPairWeil_polyVector, ← map_smul])
    let T (u : GInf E (1 : n' → ℤˣ)) : (WeylIndex n' κ → ℂ) →L[ℂ] ℂ :=
      .mk <| (α u * (β / stdLevelIndex K)) •
        gramForm (highestVector κ l') ∘ₗ conjWeylRep κ ea (s := 1) u⁻¹
    refine ⟨(strongIntegral volume T).toLinearMap, fun o Φ φ h ↦ ?_⟩
    have h_realPart : HasRealPart (pairThetaKer (stdSpace E n) (stdSpace E n') (a o n) (a o n'))
        (realPairWeil ea eb) := pairWeil_integrated _ _ (a o n) (a o n')
    -- The lift with the real datum `P` translated by `x` is the convolution `realConv α` of the
    -- lift with the harmonic datum.
    have h_mean : lift (pairThetaKer (stdSpace E n) (stdSpace E n') (a o n) (a o n'))
          (integrated _ (realPairWeil ea eb (x, 1) (Fock.polyVector _ P)) Φ) (ofAlgForm l 1 φ) =
        realConv α (lift (pairThetaKer (stdSpace E n) (stdSpace E n') (a o n) (a o n'))
          (integrated _ (jointHarmonic ea eb l l' 1 1) Φ) (ofAlgForm l 1 φ)) :=
      hα _ h_realPart (isForm_ofAlgForm hl φ)
    -- On the left, move `x` onto the form; on the right, use `hβ`.
    rw [← h_realPart, Prod.mk_one_one, lift_omega_left _ (isAutomorphic_algFormCoeff φ),
      hβ (ha o) (hb o) K] at h_mean
    have T_int (v : WeylIndex n' κ → ℂ) : Integrable fun u : GInf E (1 : n' → ℤˣ) ↦ T u v := by
      simpa [T] using DiscreteSeries.integrable_of_compactSpace
    simpa [strongIntegral_apply volume T T_int, T, realConv, algFormCoeff, ← mul_assoc, lift]
      using congrFun h_mean h
  | zero => exact ⟨0, by simp [algFormCoeff]⟩
  | add s t _ _ hs ht =>
    obtain ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ := hs, ht
    refine ⟨s' + t', fun o Φ φ h ↦ ?_⟩
    rw [integral_theta_mul_algFormCoeff_add, hs' o Φ φ h, ht' o Φ φ h]
    simp [algFormCoeff]
  | smul r t _ ht =>
    obtain ⟨t', ht'⟩ := ht
    -- The integral is linear in `t` and the coefficient of the lift is linear in `t'`.
    refine ⟨r • t', fun o Φ φ h ↦ ?_⟩
    simpa [algFormCoeff, mul_left_comm _ r, integral_const_mul] using
      congrArg (r * ·) (ht' o Φ φ h)

end ThetaLift
