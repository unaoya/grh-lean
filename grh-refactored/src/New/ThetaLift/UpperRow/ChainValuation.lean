module

public import New.NumberTheory.Levels.LevelN.LevelPrimePlaces
public import New.ThetaLift.UpperRow.TranslationSupport
public import New.NumberTheory.Marked.MarkedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import New.ThetaLift.UpperRow.ColumnLiftData

/-!
# p-adic gauges of source forms and restrictions to `Y_m`

This file gives gauge bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `AutomorphicForm.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `AutomorphicForm.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

Throughout, `D : Data P` fixes a CM field `E = D.E`, primes `p₀`, `p₁`, `N = D.N`, an integer
`π = D.piN` of `E` with `π π̄ = N`, and a length `m = D.m`. The type `D.X j` indexes a basis of a
definite hermitian space `X_j` over `E`, and `Gf D.E (D.X j)` is the group of finite adelic points
of its unitary group. Forms on `X_j` (`D.FormX j`) are algebraic automorphic forms on this group.
The level of `X_j` is `D.levelX j`, the elements of the integral subgroup `D.chosenLevel` whose last
row is `(0, …, 0, 1)` modulo `π`. Source forms are the forms on `X_0` fixed by `D.levelX 0`.

Notions from other files:
* `New.Data.Twist`: A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial
  at every place of its set Q.
* `New.Data.Translations`: Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j,
  the translations that define the data of a chain.
* `ThetaLift.IsJointlyInvariant`: the tensor ∑_x L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
  action of the levels K_j, j < m.
* `New.Data.translateDatum`: The j-th datum of the tuple x: the normalised vacuum of Hom(X_j,
  X_{j+1}) translated by the finite Heisenberg operator of x_j.
* The set of primes dividing `π`, where `π π̄ = N`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace ThetaLift.Seesaw

open NumberField Parameters Space

/-- A weighted translation of the integral vacuum is standard data at a prime coprime
to its modulus if the chosen generator is used or its norm is a unit at the prime. -/
lemma finHeisenbergOp_intVacuum_mem_standardData_of_weightedTranslation
    {P : Parameters} {s j : ℕ} {I : ℕ → Type}
    [Fintype (I (j + 1) × I j)] [DecidableEq (I (j + 1) × I j)]
    {ε : I (j + 1) × I j → ℤˣ}
    (V : Space (P.E s) (I (j + 1) × I j) ε) (π : 𝓞 P.K) {δ : 𝓞 P.K}
    {q M p : ℕ} [Fact p.Prime] [PadicPlace p]
    {t : ∀ i, I (i + 1) × I i → 𝔸f (P.E s)}
    (ht : t ∈ weightedChainTranslations I q
      (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))))
    (h_coprime : p.Coprime q)
    (h_norm : star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) *
      star (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π)) = M)
    (hδ : δ = π ∨ ¬p ∣ M) :
    V.finHeisenbergOp (t j) (P.intVacuum V) ∈ Parameters.standardData V δ := by
  refine Parameters.finHeisenbergOp_intVacuum_mem_standardData (V := V) ?_
  refine mem_integralAfter_of_mem_weightedChainTranslations π (j := j) ht fun w hw ↦
    ⟨w.2.notMem_of_isCoprime_of_mem h_coprime.cast hw, hδ.imp_right fun h ↦ ?_⟩
  simp_all [← h_norm, FinPlace.Divides, ← w.natCast_mem_iff_dvd, w.2.mul_mem_iff_mem_or_mem]

end ThetaLift.Seesaw

namespace New.Data

/-!
## Standard data at p

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

/-! ## Standard data -/

section StandardData

open Finset Parameters Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

variable {D} {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- At the indicated primes, every translate in the support of a weak chain datum
lies in the standard data lattice. -/
lemma IsWeakChainDatum.translateDatum_mem_standardData (h_weak : IsWeakChainDatum ϑ Ψ bound)
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Ψ.support) (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  have hN : p.Coprime D.N := (Nat.coprime_primes Fact.out Fact.out).2 hp
  exact Seesaw.finHeisenbergOp_intVacuum_mem_standardData_of_weightedTranslation
    (s := D.towerExp) (I := D.X) (D.homX j) D.piMBar
    (by simpa only [piM] using h_weak.support_subset x hx)
    (Nat.coprime_mul_iff_right.2 ⟨hQ, hN⟩) D.piM_mul_star hδ

end StandardData

end New.Data

/-! ## Gauge bounds for the restriction of forms -/

section RestrictionGauge

open Matrix Finset Valued WithZero New IsSplitLevel Gf NeZero Fintype

namespace AutomorphicForm

/-- The gauge of a branching restriction is bounded by the gauge at a diagonal base point
when its last entries have the same absolute values as the generator under the weight
embeddings. The branching rule cancels the generator scale of the restricted form. -/
theorem GaugeLe.of_diagonal_block_restriction
    {E n r : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {bound : ℝ} {d : Gf E (r ⊕ Unit)}
    {φ : AlgForm (r ⊕ Unit) κ e} {ψ : AlgForm n κ' e'}
    (number : n ≃ r) (br : Matrix (WeylIndex n κ') (WeylIndex (r ⊕ Unit) κ) ℤ)
    (π : E) (exponent : NumberField.InfinitePlace E → ℤ)
    {u : NumberField.InfinitePlace E → ℂ_[p]ˣ}
    (h_diag : ∀ τ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : r ⊕ Unit ↦ if i.isLeft then 1 else u τ)
    (h_norm : ∀ τ, ‖weightEmbedding ιₚ τ π‖ = ‖(u τ : ℂ_[p])‖)
    (h_branch : ∀ (g : NumberField.InfinitePlace E → GL n ℂ_[p])
      (s : NumberField.InfinitePlace E → ℂ_[p]ˣ)
      (y : NumberField.InfinitePlace E → GL (r ⊕ Unit) ℂ_[p]),
      (∀ τ, (y τ).val = GL.blockScalar (fun _ ↦ number.sumCongr (.refl Unit))
        (fun τ ↦ (g τ).val) (fun τ ↦ (s τ).val) τ) →
      br.map ((↑) : ℤ → ℂ_[p]) * weylRep κ e y =
        (∏ τ, s τ ^ exponent τ) • (weylRep κ' e' g * br.map ((↑) : ℤ → ℂ_[p]))) :
    let incl := (U.block (R := 𝔸f E) (number.sumCongr (Equiv.refl Unit))).comp
      (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f E))))
    let a : ℂ := ∏ τ, NumberFields.Φ τ (star π) ^ (-exponent τ)
    (∀ g, ψ.val g = a • (br.map (↑) *ᵥ φ.val (incl g))) →
    GaugeLe d bound φ → GaugeLe 1 bound ψ := by
  intro incl a h_eval hφ
  let s (τ : NumberField.InfinitePlace E) : ℂ_[p]ˣ :=
    (d.val.map (adeleExtension (weightEmbedding ιₚ τ))).det⁻¹
  have h_intertwine (g : Gf E n) :
      br.map (↑) * weylRep κ e (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (incl g * d)⁻¹.val) =
      (∏ τ, s τ ^ exponent τ) • (weylRep κ' e' (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.val) *
        br.map (↑)) := by
    refine h_branch _ _ _ fun τ ↦ ?_
    simp [s, ← map_inv, ← ext_iff, incl, GL.blockScalar, map_inv _ d.val, h_diag]
  have h_prod : ∏ τ, ‖weightEmbedding ιₚ τ π‖ ^ exponent τ =
      ∏ τ, ‖(u τ : ℂ_[p])‖ ^ exponent τ :=
    prod_congr rfl fun τ _ ↦ congrArg (· ^ exponent τ) (h_norm τ)
  have h_scalar : ‖ιₚ a‖ = ‖((∏ τ, s τ ^ exponent τ : ℂ_[p]ˣ) : ℂ_[p])‖ := by
    simpa [a, s, h_diag, starRingEnd_apply (R := E)] using h_prod
  exact GaugeLe.of_branching_restriction incl br a
    (fun _ ↦ ∏ τ, s τ ^ exponent τ) h_eval h_intertwine (fun _ ↦ h_scalar) hφ

end AutomorphicForm

namespace New.Data

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-! ## Standard data -/

open scoped Classical in
/-- At the weight embeddings, the level generator has the valuation of the auxiliary prime
over its own places and the valuation of a unit elsewhere. -/
private lemma valuation_weightEmbedding_piN_eq_ite (τ : D.Φ) : NormedField.valuation.comap (weightEmbedding ιₚ τ) D.piN =
    NormedField.valuation.comap (weightEmbedding ιₚ τ)
        (if star (inducedPlace τ) ∈ placesDividingPiN then D.N else 1) := by
  rw [(isEquiv_placeOfEmb (weightEmbedding ιₚ τ)).eq_iff]
  split
  · rename_i hw
    have h_v := (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).v_natCast _ hw
    simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
      v_algebraMap_eq_intValuation,
      Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star]
    exact h_v.symm
  · simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
      v_algebraMap_eq_intValuation]

-- Keeps definitional checks from unfolding the finite sums.
open scoped Classical in
/-- Let `φ : D.FormX D.m` be an algebraic automorphic form on the unitary group of the hermitian
space `X_m`, and `D.restrictToY φ` its restriction to the subspace `Y_m` orthogonal to the last
basis vector. For each infinite place `τ : D.Φ` of `E`, let `w = inducedPlace τ` be the place above
`p` that `ιₚ ∘ τ` induces; the map `adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[p]`
through its component at the conjugate place `w̄`. Suppose that this component of `d` is
`diag (1, …, 1, N)` if `w̄` lies in the primes dividing `π = D.piN` (where
`π π̄ = N`), and `1` otherwise. Then `GaugeLe d c φ` implies the bound `c` for the restriction, with
base point `1`. -/
lemma GaugeLe.restrictToY_of_diag {d : Gf D.E (D.X D.m)}
    (hd : ∀ τ : D.Φ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ placesDividingPiN then Units.mk0 ↑D.N NeZero.out else 1)
    {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ) := by
  let exponent (τ : D.Φ) := branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
  let u (τ : D.Φ) : ℂ_[p]ˣ :=
    if star (inducedPlace τ) ∈ placesDividingPiN then Units.mk0 ↑D.N NeZero.out else 1
  let κ := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)
  let kept := keptColumnsAt D.k D.t D.halfGap
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ +
        keptColumnsAt D.k D.t D.halfGap (Fintype.card (RowStageIndex (D.n 0) D.t D.m D.m)) := by
    rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
  have h_branch := SchurModule.branchingMatrix_spec
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
    (branchingColumnCountsAt κ kept) D.k (D.lastEntry D.m) (D.lastEntry D.m)
    (tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last
  have h_exponent (τ : D.Φ) :
      diagramWeight (rankAt fun _ : D.Φ ↦ D.X D.m) (κ - fun _ ↦ kept) (τ, 0) +
        D.lastEntry D.m τ = exponent τ := by
    have h := branchingWeightSumDiff_eq_sum_columnLoss (D.n D.m)
      (D.weightX D.m τ) (D.weightY τ) (κ τ) kept (D.lastEntry D.m τ)
      (columnStageRank_pos D.k_pos D.t D.m) (D.weightY_eq_weightX_add τ)
      (D.weightX_eq D.m τ (columnStageRank_pos D.k_pos D.t D.m)) (D.keptColumns_le_columnCount τ)
    simpa only [exponent, diagramWeight_apply, rankAt, card_X, Pi.sub_apply] using h.symm
  have h_exponent_block (τ : D.Φ) :
      diagramWeight (rankAt fun _ : D.Φ ↦ D.InitIndex D.m ⊕ Unit)
        (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a) -
          fun _ ↦ keptColumnsAt D.k D.t D.halfGap) (τ, 0) +
        D.lastEntry D.m τ = exponent τ :=
    h_exponent τ
  refine GaugeLe.of_diagonal_block_restriction
    D.lastIndexEquiv D.branching (D.piN : D.E) exponent (u := u) hd
    (fun τ ↦ by
      simpa [u, apply_ite] using congrArg NNReal.toReal (valuation_weightEmbedding_piN_eq_ite D τ))
    (fun g s y hy ↦ by
      simpa only [branching, h_exponent_block] using h_branch.1 ℂ_[p] g s y hy)
    (fun _ ↦ rfl) hφ

/-- For `p ≠ N`, a form that has gauge at most `c` at every point has a restriction to `Y_m` with
the same bound. -/
lemma GaugeLe.restrictToY (hp : p ≠ D.N) {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe 1 c φ) :
    GaugeLe 1 c (D.restrictToY φ) :=
  restrictToY_of_diag D
    (by simp [Parameters.natCast_notMem_and_star_notMem_placesDividingLevelGenerator_of_ne (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star hp, p_mem_inducedPlace,
      Units.ext_iff]) hφ

end New.Data

end RestrictionGauge

end
