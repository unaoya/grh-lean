module

public import New.NumberTheory.Sizes.LevelPrimes
public import New.AutomorphicForm.SourceForms.RamificationProjection
public import New.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients

/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`IsChainDatum.gluedTensor_eq_sum_translates`), and collecting its terms gives a weak chain datum
(`IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`) with the coefficient
bound from gluing. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭` is jointly
invariant too (`IsChainDatum.isWeakChainDatum`).

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* `D.piNPlaces`: the places `w ∣ π`.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `Seesaw.doubleLiftGluingAt`: the gluing operator, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `vacuumTranslateTensorSum Ψ`, `gluedTensor Ψ`:
  the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ B`, `IsWeakChainDatum ϑ Ψ B`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open TensorProduct Seesaw Space TensorChain

variable {P : Parameters} (D : Data P)

variable {D} in
/-- A place `w` above the level `N` does not divide `ϑ.normQ`, the product of the norms of the
places in the finite set `ϑ.Q` of the tame character `ϑ`. -/
lemma TameChar.normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑ϑ.normQ ∉ w.asIdeal :=
  w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast hw

/-- Let `ϑ` be a tame character and `ϑ.normQ = q` the product of the norms of the places in its
finite set `ϑ.Q`. Let the tuple of translations `t` be admissible for `q`: each matrix `t j`, times
the conjugate of `D.piM`, is integral at the places prime to `q`. Then the projection on the vacuum
at the places of `D.piNPlaces` and their conjugates fixes the translate `D.translateDatum t j` of
the integral vacuum by `t j`. -/
lemma vacuumProjFinPart_translateDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (j : ℕ) :
    vacuumProjFinPart (D.homX j) D.piNPlaces (D.translateDatum t j) = D.translateDatum t j := by
  -- `t j` is integral above `N`: these places are not chosen and do not divide the modulus.
  refine Subtype.ext ?_
  rw [translateDatum, heisenbergFinPart_apply_coe]
  refine P.projOn_finHeisenbergOp_intVacuum_of_integral (D.homX j)
    (D.mem_integralAfter_of_mem_admissibleTranslations ht (fun w hw ↦ ?_))
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator D.N_modEq_one D.piN_mul_star
  have hN : ↑D.N ∈ w.asIdeal := (h_split.natCast_mem_iff w).2 hw
  exact ⟨ϑ.normQ_notMem_of_N_mem hN, .inr (D.not_isChosen_of_N_mem hN).right⟩

local notation "GluingClass" => Seesaw.GluingClasses D.InitIndex D.piNPlaces D.N (D.ϱ + 1)

/-- The tensor `⊗ⱼ translateDatum t j` of the translates of the integral vacuum by `t`, grouped by
double lifts and not glued. -/
noncomputable def ungluedVacuum (t : D.Translations) : D.ChainTensor :=
  pure (fun i : ℕ ↦ D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1)) (D.ϱ + 1)

variable {D} in
/-- The plain tensor of `Ψ` is `∑ x, Ψ x • D.ungluedVacuum x`. -/
lemma vacuumTranslateTensorSum_eq_sum_ungluedVacuum (Ψ : D.Translations →₀ ℂ) :
    vacuumTranslateTensorSum Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.ungluedVacuum x :=
  rfl

open scoped Classical in
/-- If the translations `t` vanish at the places above `N`, the glued tensor `D.gluedVacuum t` is
the sum over the gluing classes of the tensors of the integral vacuum translated by `t` plus
the translation of the class, before gluing. -/
lemma gluedVacuum_eq_sum_translates {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0) :
    D.gluedVacuum t = ∑ y : GluingClass,
      D.ungluedVacuum (t + Seesaw.gluingTuple D.InitIndex y) := by
  have h_datum (x : D.Translations) (j : ℕ) :
      D.translateDatum x j = (D.homX j).heisenbergFinPart (x j) (D.translateDatum 0 j) :=
    Subtype.ext (by simp [translateDatum, finHeisenbergOp_finHeisenbergOp])
  have h_split : IsSplitLevel D.piNPlaces D.N :=
    isSplitLevel_placesDividingLevelGenerator D.N_modEq_one D.piN_mul_star
  have h_vanish (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E)
      (hw : w ∈ (D.piNPlaces : Set (FinPlace D.E)).conjClosure) : t j k w = 0 :=
    ht j k w ((h_split.natCast_mem_iff w).2 hw)
  have h_pair (i : ℕ) :
      Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N i
          (D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1)) =
        ∑ y : D.X (2 * i + 1) → D.piNPlaces → ZMod D.N,
          (D.homX (2 * i)).heisenbergFinPart (poleColumn (D.InitIndex (2 * i)) y + t (2 * i))
              (D.translateDatum 0 (2 * i)) ⊗ₜ
            (D.homX (2 * i + 1)).heisenbergFinPart
              (poleRow (D.InitIndex (2 * i + 1 + 1)) y + t (2 * i + 1))
              (D.translateDatum 0 (2 * i + 1)) := by
    rw [Seesaw.doubleLiftGluingAt, h_datum t (2 * i), h_datum t (2 * i + 1)]
    exact Seesaw.doubleLiftGluing_heisenbergFinPart_of_disjointPlaces
      (h_vanish (2 * i)) (h_vanish (2 * i + 1)) _ _
  -- Expand each double lift, then the tensor product of the sums.
  unfold gluedVacuum ungluedVacuum
  rw [pure_congr fun i _ ↦ h_pair i]
  refine pure_sum _ _ fun y i ↦ ?_
  rw [h_datum, h_datum _ (2 * i + 1), add_comm t, Pi.add_apply, Pi.add_apply,
    Seesaw.gluingTuple_two_mul, Seesaw.gluingTuple_two_mul_add_one]

variable {D}

/-- A place `w` above the level `N` divides neither the principal level `D.M` nor `ϑ.normQ`, the
product of the norms of the places in the finite set `ϑ.Q` of the tame character `ϑ`. -/
lemma TameChar.M_mul_normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑(D.M * ϑ.normQ) ∉ w.asIdeal := by
  have h_gProd : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, IsChosen, w.isPrime.mul_mem_iff_mem_or_mem]
      using D.not_isChosen_of_N_mem hw
  simpa [w.isPrime.mul_mem_iff_mem_or_mem, h_gProd] using ϑ.normQ_notMem_of_N_mem hw

open scoped Classical in
/-- **Expanding the gluing.** Fix admissible data `D`: a CM field `E` with `f` infinite places, a
chain of `m` theta lifts `X_0 → ⋯ → X_m` with `X_j` of rank `n_j`, and a prime level `N = π π̄`. A
twist `ϑ` is a character of `U(1)(𝔸)` of weight `0` with tame part non-trivial exactly at a finite
set of places of norm prime to `N`. A tuple of translations (`D.Translations`) is a finite adelic
matrix for each lift. A chain datum `Ψ` for `ϑ` is a finitely supported coefficient function on such
tuples, with bounded support and size, whose glued tensor `gluedTensor Ψ` (its tensor, glued in each
double lift) is invariant.

Then `gluedTensor Ψ` is the double sum, over `x` and over the classes `y` in `Seesaw.GluingClasses` (a
residue modulo `N` for each double lift, middle basis index and place above `π`), of `Ψ x` times
the tensor of integral vacua translated by `x + Seesaw.gluingTuple D.InitIndex y`. The integral
vacuum is a fixed scalar multiple of the vacuum vector of `Hom(X_j, X_{j+1})`. There are at most
`N ^ (f m n_m / 2)` classes `y`, and their translations are supported at the places above `N`. -/
lemma IsChainDatum.gluedTensor_eq_sum_translates {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) :
    (gluedTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦
      c • ∑ y : GluingClass, D.ungluedVacuum (x + Seesaw.gluingTuple D.InitIndex y)) ∧
    Fintype.card GluingClass ≤ D.N ^ (D.f * D.m * D.n D.m / 2) ∧
    ∀ y : GluingClass, Seesaw.gluingTuple D.InitIndex y ∈ D.supportedTranslations D.N := by
  have h_card : Fintype.card GluingClass ≤ D.N ^ (D.f * D.m * D.n D.m / 2) := by
    have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
    have h_exp : D.f * D.m * D.n D.m = D.f * D.n D.m * (D.ϱ + 1) * 2 := by
      linear_combination (D.f * D.n D.m) * hm
    have h_rank (i : Fin (D.ϱ + 1)) :
        Fintype.card (D.InitIndex (2 * (i : ℕ) + 1) ⊕ Unit) ≤ D.n D.m :=
      (D.card_X (2 * (i : ℕ) + 1)).le.trans (D.n_mono (by lia))
    calc
      _ ≤ D.N ^ (D.piNPlaces.card * D.n D.m * (D.ϱ + 1)) :=
        Seesaw.card_gluingClasses_le D.InitIndex D.piNPlaces D.N (D.ϱ + 1) h_rank
      _ = _ := by
        have h_places : D.piNPlaces.card = D.f :=
          card_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star
        rw [h_places, h_exp, Nat.mul_div_cancel _ two_pos]
  refine ⟨Finsupp.sum_congr fun x hx ↦ ?_, h_card, ?_⟩
  · -- `x` vanishes at the places prime to `D.M * ϑ.normQ`, hence above `N`.
    have hx_zero : x ∈ D.supportedTranslations (D.M * ϑ.normQ) :=
      Set.inter_subset_right (hΨ.support_subset x hx)
    rw [D.gluedVacuum_eq_sum_translates fun j k w hw ↦
      hx_zero j k w (ϑ.M_mul_normQ_notMem_of_N_mem hw)]
  · intro y j k w hw
    have h_away := not_or.mp (mt ((isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).natCast_mem_iff w).2 hw)
    exact Seesaw.gluingTuple_apply_eq_zero_of_notMem D.InitIndex y j k w h_away.1 h_away.2

open scoped Classical in
/-- Expansion of a glued chain datum into its unglued translations. -/
noncomputable def expandedChainDatum (Ψ : D.Translations →₀ ℂ) : D.Translations →₀ ℂ :=
  IsAdmissibleCombination.bindCoeffs Ψ
    (Seesaw.gluingClassCoeffs D.InitIndex D.piNPlaces D.N (D.ϱ + 1))

/-- Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that
on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree:
`compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the
combination `Ψ'` of chains of `m` single lifts, restricted in the same way. -/
lemma IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq {ϑ : D.TameChar}
    {Ψ : D.Translations →₀ ℂ} {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) :
    let Ψ' := expandedChainDatum Ψ
    IsWeakChainDatum ϑ Ψ' (bound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m)) ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ := by
  classical
  let Ψ' := expandedChainDatum Ψ
  have h_glued := hΨ.gluedTensor_eq_sum_translates
  have h_count : (Fintype.card GluingClass : ℝ) ≤ D.N ^ (D.f * D.m * D.n D.m) :=
    mod_cast h_glued.2.1.trans
      (Nat.pow_le_pow_right NeZero.one_le (Nat.div_le_self _ 2))
  have h_mem (x : D.Translations) (hx : x ∈ Ψ.support) (y : GluingClass) :
      x + Seesaw.gluingTuple D.InitIndex y ∈ D.admissibleTranslations (ϑ.normQ * D.N) := by
    have h_x : x ∈ D.admissibleTranslations ϑ.normQ :=
      (hΨ.toIsAdmissibleCoeffs.support_subset x hx).1
    exact fun j ↦ Seesaw.add_mem_weightedTranslations_mul_of_eq_zero (h_x j)
      (fun k w hw ↦ h_glued.2.2 y j k w hw)
  have h_inner (x) (hx : x ∈ Ψ.support) :=
    Seesaw.gluingClassCoeffs_spec D.InitIndex D.piNPlaces D.N (D.ϱ + 1)
      D.ungluedVacuum (q := ϑ.normQ) (p := ϑ.Q = ∅) (h_mem x hx)
  obtain ⟨h_adm, h_expand⟩ := IsAdmissibleCombination.bindCoeffs_spec
    (r := Seesaw.gluingClassCoeffs D.InitIndex D.piNPlaces D.N (D.ϱ + 1))
    hΨ.toIsAdmissibleCoeffs
    (fun x hx ↦
      have h := (h_inner x hx).1
      ⟨h.support_subset, h.integral, fun hp σ ↦ (h.sum_norm_le hp σ).trans h_count⟩)
    (fun x hx ↦ (h_inner x hx).2)
    (e := 1) (by simp) (C := bound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m))
    (fun _ ↦ by rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)])
  have h_sum := h_glued.1.trans h_expand
  have h_eq : gluedTensor Ψ = vacuumTranslateTensorSum Ψ' := by
    rw [vacuumTranslateTensorSum_eq_sum_ungluedVacuum]
    exact h_sum
  have h_inv : (vacuumTranslateTensorSum Ψ').IsInvariant ϑ := by simpa [← h_eq] using hΨ.isInvariant
  refine ⟨⟨h_adm, ?_⟩, fun φ ↦ ?_⟩
  · rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
    exact IsJointlyInvariant.of_pairedTensor_sum_fixed (D.liftKernel ϑ) (D.ϱ + 1) Ψ'
      D.translateDatum h_inv
  · have h_chain : chainOfTensor ϑ φ (vacuumTranslateTensorSum Ψ') =
        chainCombination ϑ Ψ' D.translateDatum (2 * (D.ϱ + 1)) φ := by
      simp [vacuumTranslateTensorSum, chain, Finsupp.sum, compUpTo_liftInPairs_tmul]
    rw [compositeLift, h_eq, h_chain]
    exact restrictToYOfEq_apply _ fun j ↦ chainCombination ϑ Ψ' D.translateDatum j φ

/-- Let `ϑ` be a twist and `Ψ` a chain datum for `ϑ`: coefficients on tuples `x` of translation
matrices whose glued tensor is invariant. Then the plain tensor
`φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` of the translated integral vacua is invariant too: under the
Weil actions of the theta kernels `D.liftKernel ϑ`, every tuple `b j ∈ D.levelX j` with `b m = 1`
fixes it. -/
lemma IsChainDatum.isInvariant_vacuumTranslateTensorSum {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) : (vacuumTranslateTensorSum Ψ).IsInvariant ϑ := by
  let pr : D.ChainTensor →ₗ[ℂ] D.ChainTensor := TensorChain.map
    (fun i ↦ map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
      (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)) (D.ϱ + 1)
  have h_pair {t : D.Translations} (ht : t ∈ D.admissibleTranslations ϑ.normQ) (i : ℕ) :
      map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
        (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)
          (Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N i
            (D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1))) =
        D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1) :=
    Seesaw.vacuumProjFinPart_doubleLiftGluing
      (isSplitLevel_placesDividingLevelGenerator D.N_modEq_one D.piN_mul_star : IsSplitLevel D.piNPlaces D.N)
      (D.translateDatum t (2 * i)) (D.translateDatum t (2 * i + 1))
      (D.vacuumProjFinPart_translateDatum ϑ ht _) (D.vacuumProjFinPart_translateDatum ϑ ht _)
  have h_pr : pr (gluedTensor Ψ) = vacuumTranslateTensorSum Ψ := by
    simp +contextual [pr, gluedTensor, vacuumTranslateTensorSum, gluedVacuum, Finsupp.sum,
      hΨ.mem_admissibleTranslations, h_pair]
  -- The levels are integral, so they commute with the projection.
  have h_comm (j : ℕ) (a : D.levelX j) (b : D.levelX (j + 1)) :
      (D.liftKernel ϑ j).ω (a, b) ∘ₗ vacuumProjFinPart (D.homX j) D.piNPlaces =
        vacuumProjFinPart (D.homX j) D.piNPlaces ∘ₗ (D.liftKernel ϑ j).ω (a, b) := by
    ext v : 2
    simp [liftKernel_ω, pairWeil_apply, omega_projOn,
      mem_stdLevel_iff.1 (D.isLevel_levelX.le a.property),
      mem_stdLevel_iff.1 (D.isLevel_levelX.le b.property)]
  intro b hb
  calc
    TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1)
        (vacuumTranslateTensorSum Ψ) =
      pr (TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1)
        (gluedTensor Ψ)) := by
      simp only [← h_pr, pr, gluedTensor, gluedVacuum, Finsupp.sum, map_sum, map_smul,
        TensorChain.map_pure, twoKernelAction, TensorProduct.map_map, h_comm]
    _ = vacuumTranslateTensorSum Ψ := by rw [hΨ.isInvariant b hb, h_pr]

/-- Here `D` is admissible data with scale `x = D.x` and prime level `N`. `ϑ` is a twist: a
weight-`0` character whose tame part is non-trivial exactly at the places of the finite set `ϑ.Q`.
Also `q = ϑ.normQ`, the product of their norms. A chain datum `Ψ` for `ϑ` is a weak chain datum.
That is: the tuples of translations in its support are admissible for `q N`, its values are integral
away from `q`, their conjugates have `ℓ¹`-norm at most `bound` if `ϑ.Q` is empty, and its
plain tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j`, with no gluing, is invariant under all the levels
`D.levelX j` at once. -/
lemma IsChainDatum.isWeakChainDatum {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) :
    IsWeakChainDatum ϑ Ψ bound where
  support_subset x hx j k w hw :=
    -- A place prime to `q N` is prime to `q`.
    hΨ.mem_admissibleTranslations hx j k w fun h_mem ↦
      hw (by simpa using w.asIdeal.mul_mem_right _ h_mem)
  integral := hΨ.integral
  sum_norm_le := hΨ.sum_norm_le
  isJointlyInvariant := by
    rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
    exact IsJointlyInvariant.of_pairedTensor_sum_fixed (D.liftKernel ϑ) (D.ϱ + 1) Ψ
      D.translateDatum hΨ.isInvariant_vacuumTranslateTensorSum

end New.Data
