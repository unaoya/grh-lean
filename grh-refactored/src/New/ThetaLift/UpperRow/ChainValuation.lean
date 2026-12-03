module

public import New.NumberTheory.Levels.LevelN.LevelPrimePlaces
public import New.ThetaLift.UpperRow.TranslationSupport
public import New.NumberTheory.Marked.MarkedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import New.ThetaLift.UpperRow.ColumnLiftData

/-!
# p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`

This file bounds the p-adic gauge of a chain of theta lifts using its expansion over classes.
It also gives gauge bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `AutomorphicForm.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `AutomorphicForm.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_chain`: let `Ψ` be a weak chain datum for the twist `ϑ`, and
  let the places of `ϑ` have norm prime to `p`. Suppose every datum of the chain, changed by an
  operator `t j` that commutes with the levels, multiplies gauges by at most `p ^ r j` from the base
  point `d j` to `d (j + 1)`. Then the `Ψ`-combination of the chains sends a source form of gauge at
  most 1 at `d 0` to a form of gauge at most `p ^ ∑ r j` at `d D.m`.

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
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

/-!
## Standard data at p

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

section StandardData

open Finset Parameters Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

variable {D} {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- An admissible translate is integral, up to the factor `star D.piM`, at the places prime to
`ϑ.normQ * N`. For a prime `p ≠ N` coprime to `ϑ.normQ`, the datum of `x` at `j` lies in
`CyclotomicTower.Parameters.standardData` (the span of the translates of the integral vacuum by points that `δ`
makes integral above `p`) for `δ = D.piMBar`, and for every `δ` if `p` does not divide
`D.M = p₀ p₁`. -/
lemma translateDatum_mem_standardData
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ D.admissibleTranslations (ϑ.normQ * D.N)) (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  -- The datum is the translate of the vacuum by `x j`, which `δ` has to make integral above `p`.
  suffices h_int : x j ∈ Parameters.integralAfter δ fun w ↦ ↑p ∈ w.asIdeal from
    Submodule.subset_span ⟨x j, h_int, rfl⟩
  refine D.mem_integralAfter_of_mem_admissibleTranslations hx fun w hw ↦
    ⟨?_, ?_⟩
  · -- `w` lies above `p`, which is prime to `ϑ.normQ` and to `N`
    rw [Nat.cast_mul, w.2.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨w.2.notMem_of_isCoprime_of_mem hQ.cast hw,
      (D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp hw).1⟩
  -- as `M = piM * star piM`, a chosen `star w` above `p` forces `p ∣ M`
  refine hδ.imp_right fun h ↦ ?_
  simp_all [← piM_mul_star, IsChosen, ← w.natCast_mem_iff_dvd, w.2.mul_mem_iff_mem_or_mem]

/-- The translates in the support of a weak chain datum have standard data at the indicated primes. -/
lemma IsWeakChainDatum.translateDatum_mem_standardData (h_weak : IsWeakChainDatum ϑ Ψ bound)
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Ψ.support) (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  exact New.Data.translateDatum_mem_standardData (ϑ := ϑ) hQ hp (h_weak.support_subset x hx) j hδ

end StandardData

/-!
## Valuation bound for chains with data changed by commuting operators

`ThetaLift.Kernel.raises` collects the data whose kernel multiplies gauges by at most a constant.
-/

section ChainValuation

open Finset Real

variable {P : Parameters} {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- Let the tensor of data `∑ x, Ψ x • ⊗ⱼ Φ x j` be jointly invariant: it is unchanged when `Φ x j`
is moved by `(D.liftKernel ϑ j).ω (a j, a (j + 1))`, for `a j` in the level `D.levelX j` and
`a j = 1` for `j ≥ m = D.m`. Let the `Ψ x` be integral at `p`, and let the kernel of each `Φ x j`
send vectors of gauge `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`). Then the `Ψ`-combination of the chains of `m` lifts sends a source form of gauge at most
`1` at `d 0` to a form of gauge at most `p ^ ∑ j < m, r j` at `d m`. -/
lemma gaugeLe_chainCombination {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (h_int : ∀ x : D.Translations, ‖ιₚ (Ψ x)‖ ≤ 1) (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      Φ x j ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j) (chainCombination ϑ Ψ Φ D.m φ) := by
  -- The value at `h` is a plain sum of products of kernels, each of gauge at most `∏ p ^ r j`. The
  -- gauge is ultrametric, so the whole sum obeys the same bound.
  intro h
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j : ℕ, Gf D.E (D.X j), g D.m = h := ⟨Pi.mulSingle D.m h, by simp⟩
  rw [chainCombination_eq_sum h_inv]
  refine weylGauge_sum_le _ (by positivity) fun c _ ↦
    weylGauge_sum_le _ (by positivity) fun x hx ↦ ?_
  have h_term : weylGauge D.columnCount (D.lastEntry D.m) (g D.m * d D.m)
      (kernelProduct (D.liftKernel ϑ) (Φ x) φ.val (classPoints c g) D.m) ≤
      (∏ j ∈ range D.m, max ((p : ℝ) ^ r j) 0) * 1 := by
    simpa only [classPoints_of_le c g le_rfl] using apply_kernelProduct_le_prod_mul (D.liftKernel ϑ)
      (fun j g ↦ weylGauge D.columnCount (D.lastEntry j) (g * d j)) (by simp) (h_raise x hx) hφ
      (classPoints c g)
  grw [weylGauge_smul, h_term, h_int]
  simp [rpow_nonneg, rpow_sum_of_pos, NeZero.pos]

/-- Suppose the tensor `∑ x, Ψ x • ⊗ⱼ D.translateDatum x j` is jointly invariant under the levels
and the coefficients `Ψ x` are integral at `p`. Let `t j` be linear
operators on the finite part of `D.homX j`, and let `d j` be base points. Suppose that (a) the `t j`
commute with the action of `D.levelX j × D.levelX (j + 1)` on the data `D.translateDatum x j`, `x`
in the support of `Ψ`; (b) the theta kernel of each `t j (D.translateDatum x j)` sends vectors of
gauge at most `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`); (c) the source form `φ` has gauge at most `1` at `d 0`. Then the `Ψ`-combination of the
chains of `m` lifts with data `t j (D.translateDatum x j)` sends `φ` to a form of gauge at most
`p ^ ∑ j < m, r j` at `d m`. -/
lemma gaugeLe_chain_of_commute
    (h_joint : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) D.translateDatum)
    (h_int : ∀ x : D.Translations, ‖ιₚ (Ψ x)‖ ≤ 1)
    (t : ∀ j : ℕ, Module.End ℂ (D.homX j).finitePart)
    (ht : ∀ j : ℕ, ∀ x ∈ Ψ.support, ∀ a : D.levelX j, ∀ b ∈ D.levelX (j + 1),
      (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
        t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)))
    (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j)
      (chainCombination ϑ Ψ (fun (x : D.Translations) (j : ℕ) ↦ t j (D.translateDatum x j))
        D.m φ) := by
  -- The changed data are still jointly invariant, as the `t j` commute with the levels.
  have h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x ↦ Ψ x • LinearMap.id) fun x j ↦ t j (D.translateDatum x j) := fun a ha β ↦ by
    -- apply the invariance of the original data to `β` composed with the tensor of the `t j`
    simpa +contextual [*] using
      h_joint a ha (β ∘ₗ TensorChain.map (fun j ↦ t j) D.m)
  exact gaugeLe_chainCombination h_inv h_int d h_raise hφ

/-- For a weak chain datum at a prime coprime to the twist, apply the gauge estimate for commuting operators. -/
lemma IsWeakChainDatum.gaugeLe_chain (h_weak : IsWeakChainDatum ϑ Ψ bound) (hQ : p.Coprime ϑ.normQ)
    (t : ∀ j : ℕ, Module.End ℂ (D.homX j).finitePart)
    (ht : ∀ j : ℕ, ∀ x ∈ Ψ.support, ∀ a : D.levelX j, ∀ b ∈ D.levelX (j + 1),
      (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
        t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)))
    (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j)
      (chainCombination ϑ Ψ (fun (x : D.Translations) (j : ℕ) ↦ t j (D.translateDatum x j))
        D.m φ) := by
  exact gaugeLe_chain_of_commute h_weak.isJointlyInvariant
    (fun x ↦ by simpa using h_weak.integral x p hQ ιₚ) t ht d h_raise hφ

end ChainValuation

end New.Data

/-! ## Gauge bounds for the restriction of forms -/

section RestrictionGauge

open Matrix Finset Valued WithZero New IsSplitLevel Gf NeZero Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
-- Keeps definitional checks from unfolding the finite sums.
open scoped Classical in
/-- Let `φ : D.FormX D.m` be an algebraic automorphic form on the unitary group of the hermitian
space `X_m`, and `D.restrictToY φ` its restriction to the subspace `Y_m` orthogonal to the last
basis vector. For each infinite place `τ : D.Φ` of `E`, let `w = inducedPlace τ` be the place above
`p` that `ιₚ ∘ τ` induces; the map `adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[p]`
through its component at the conjugate place `w̄`. Suppose that this component of `d` is
`diag (1, …, 1, N)` if `w̄` lies in `D.piNPlaces`, the primes dividing `π = D.piN` (where
`π π̄ = N`), and `1` otherwise. Then `GaugeLe d c φ` implies the bound `c` for the restriction, with
base point `1`. -/
lemma GaugeLe.restrictToY_of_diag {d : Gf D.E (D.X D.m)}
    (hd : ∀ τ : D.Φ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 ↑D.N NeZero.out else 1)
    {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ) := by
  -- The branching map turns the action of `d⁻¹` into a scalar with the absolute value of the scalar
  -- in `restrictToY`; and it has integer entries, so it does not increase norms.
  have h_integral (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ_[p]) :
    ‖D.branching.map (↑) *ᵥ ξ‖ ≤ ‖ξ‖ := by
    simpa using norm_mulVec_le (c := 1) (by simp [IsUltrametricDist.norm_intCast_le_one]) ξ
  intro g
  suffices h_eq : weylGauge D.columnsY (D.lastEntry D.m) (g * 1) ((D.restrictToY φ).1 g) =
      ‖D.branching.map (↑) *ᵥ weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) *ᵥ
        (ιₚ ∘ φ.1 (D.borderU g))‖ from
    h_eq.trans_le ((h_integral _).trans (hφ (D.borderU g)))
  -- At `τ`, `(diag (g, 1) * d)⁻¹` is the block matrix `diag (g⁻¹, s τ)`.
  let s (τ : D.Φ) : ℂ_[p]ˣ := (d.1.map (adeleExtension (weightEmbedding ιₚ τ))).det⁻¹
  have h_block (τ : D.Φ) : ((D.borderU g * d)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1 =
      GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl _))
        (fun τ ↦ ((g * 1)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1) (fun τ ↦ s τ) τ := by
    simp [s, ← map_inv, ← ext_iff, borderU, GL.blockScalar, map_inv _ d.1, hd]
  let a : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have h_restrict : (D.restrictToY φ).1 g = a • D.branching.map (↑) *ᵥ φ.1 (D.borderU g) := rfl
  have h_intertwine : D.branching.map (↑) * weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) =
      (∏ τ, s τ ^ D.branchExponent τ) • (weylRep D.columnsY (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.1) *
        D.branching.map (↑)) :=
    D.isBranchingMap_branching.mul_weylRep _ _ s _ h_block
  -- The scalars: `weightEmbedding ιₚ τ π = ιₚ (Φ τ π̄)` has the absolute value of `N` if
  -- `star (inducedPlace τ)` divides `π`, and is a unit if not.
  have h_norm (τ : D.Φ) : NormedField.valuation.comap (weightEmbedding ιₚ τ) D.piN =
      NormedField.valuation.comap (weightEmbedding ιₚ τ)
        (if star (inducedPlace τ) ∈ D.piNPlaces then D.N else 1) := by
    rw [(isEquiv_placeOfEmb (weightEmbedding ιₚ τ)).eq_iff]
    split <;> simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
      v_algebraMap_eq_intValuation, intValuation_piN, D.isSplitLevel_piNPlaces.v_natCast, piNPlaces]
  have h_scalar : ‖ιₚ a‖ = ‖((∏ τ, s τ ^ D.branchExponent τ : ℂ_[p]ˣ) : ℂ_[p])‖ := by
    have h_prod : ∏ τ, ‖weightEmbedding ιₚ τ (D.piN : D.E)‖ ^ D.branchExponent τ =
        ∏ τ, ‖weightEmbedding ιₚ τ (if star (inducedPlace τ) ∈ D.piNPlaces then (D.N : D.E) else 1)‖
          ^ D.branchExponent τ :=
      prod_congr rfl fun τ _ ↦ congrArg (· ^ D.branchExponent τ) (congrArg NNReal.toReal (h_norm τ))
    simpa [a, s, hd, apply_ite, starRingEnd_apply (R := D.E)] using h_prod
  have h_comp : ιₚ ∘ (D.branching.map (↑) *ᵥ φ.1 (D.borderU g)) =
      D.branching.map (↑) *ᵥ (ιₚ ∘ φ.1 (D.borderU g)) := funext (by simp [mulVec_eq_sum])
  rw [h_restrict, weylGauge_smul, mulVec_mulVec]
  -- `erw`, as `D.X D.m` and `InitIndex ⊕ Unit` agree only after unfolding
  erw [h_intertwine, smul_mulVec, ← mulVec_mulVec, Units.smul_def, norm_smul]
  rw [h_scalar, weylGauge, h_comp]

/-- For `p ≠ N`, a form that has gauge at most `c` at every point has a restriction to `Y_m` with
the same bound. -/
lemma GaugeLe.restrictToY (hp : p ≠ D.N) {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe 1 c φ) :
    GaugeLe 1 c (D.restrictToY φ) :=
  restrictToY_of_diag D
    (by simp [D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp, p_mem_inducedPlace,
      Units.ext_iff]) hφ

end New.Data

end RestrictionGauge

end
