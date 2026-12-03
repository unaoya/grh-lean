module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix

/-!
# Algebraic modular forms with a level and character

`AutomorphicForm.LevelPlaces` specifies two disjoint families of split places for reduction of finite adelic
points. `AutomorphicForm.LevelPlaces.LevelForm` is the space of algebraic modular forms of weight `(κ, e)`
on the standard definite space that transform by the prescribed character of the residue group.
Its inner product is the class sum of the Gram pairings of values. The Petersson pairing of the
corresponding functions differs by the index of the level and the dimension of the weight.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AutomorphicForm.Rows
end AutomorphicForm.Rows

@[expose] public section

noncomputable section

namespace AutomorphicForm

open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup Real «GL» Finset

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

section

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (K : Subgroup (Gf E n))

/-- The set of classes of the standard space I_n for a subgroup K: double cosets of the finite
adelic unitary group by its rational points on the left and K on the right. -/
abbrev StdClasses : Type := DoubleCosets (stdSpace E n).Γf K

variable {K} [HasFiniteType stdRatPoints K]

noncomputable instance : Fintype (StdClasses K) := @.ofFinite _ HasFiniteType.finite_classes

end

variable (E) in
/-- Two finite families of finite places of E, called the chosen places and the places of the
twist, all distinct, none of them conjugate to itself or to another. -/
structure LevelPlaces where
  /-- The index set of the chosen places. -/
  ChosenIndex : Type
  /-- The index set of the places of the twist. -/
  TwistIndex : Type
  /-- There are finitely many chosen places. -/
  [fintypeChosen : Fintype ChosenIndex]
  /-- There are finitely many places of the twist. -/
  [fintypeTwist : Fintype TwistIndex]
  /-- The chosen places. -/
  chosenPlace : ChosenIndex → FinPlace E
  /-- The places of the twist. -/
  twistPlace : TwistIndex → FinPlace E
  /-- No place of either family equals another place or the conjugate of one. -/
  apart : IsConjApart (chosenPlace ⊕ᵥ twistPlace)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- If none of the places `u i` is `w` or `w̄`, then every element of K₀ = `UnitaryGroups.stdLevel` supported
at `w` and `w̄` lies in `levelOf u H`, the subgroup of elements of K₀ whose reductions at the `u i`
form an element of `H`. -/
lemma maxCompactAt_le_levelOf {ι : Type*} {u : ι → FinPlace E} {w : FinPlace E}
    {H : Subgroup ((i : ι) → GL n (ResField (u i)))} (hw : w ∉ (Set.range u).conjClosure) :
    maxCompactAt n w ≤ levelOf u H :=
  le_trans (b := stdLevel E n ⊓ Gf.trivialOn n (.range u)) (fun k hk ↦ by
    -- no `u i` is `w` or its conjugate, so `k` is trivial at every `u i`
    have h_ne (i : ι) : u i ≠ w ∧ star (u i) ≠ w :=
      ⟨fun h_eq ↦ hw (.inl ⟨i, h_eq⟩), fun h_eq ↦ hw (.inr ⟨i, by simp [← h_eq]⟩)⟩
    simp_all [Subgroup.mem_inf]) inf_trivialOn_le_levelOf

end

section

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-! ### Forms of a level and the class sum metric -/

/-- The class sum on the standard definite space: for a subgroup K and a function f on the finite
points, the sum of f(g_c) / #Aut(g_c) over the double cosets c of the rational points and K. -/
abbrev stdClassSum {X : Type*} [AddCommMonoid X] [Module ℚ X] :
    Subgroup (Gf E n) → (Gf E n → X) → X :=
  classSum (stdSpace E n).Γf

/-- The Cauchy–Schwarz inequality for class sums of any level `K`. Let `σ` be an automorphism of
`ℂ` and `σ' = conj ∘ σ ∘ conj`. The image under `σ` of the class sum of the Gram pairings of `φ g`
and `φ' g` has absolute value at most the norm of `φ` at `σ'` times the norm of `φ'` at `σ`; the
norm at `σ` is the square root of the class sum of the squared norms of the images under `σ`. -/
lemma norm_map_stdClassSum_gramForm_le {κ : InfinitePlace E → ℕ → ℕ} (K : Subgroup (Gf E n))
    [IsLevel K] (σ : ℂ ≃+* ℂ) (φ φ' : Gf E n → WeylIndex n κ → ℂ) :
    ‖σ (stdClassSum K fun g : Gf E n ↦ gramForm (φ g) (φ' g))‖ ≤
      √(stdClassSum K fun g : Gf E n ↦
          weylNormSq (((starRingAut.trans σ).trans starRingAut) ∘ φ g)) *
        √(stdClassSum K fun g : Gf E n ↦ weylNormSq (σ ∘ φ' g)) := by
  set σ' : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut with hσ'
  -- The Gram matrix has integer entries, so `σ` passes through the pairing.
  have h_map (u v : WeylIndex n κ → ℂ) : σ (gramForm u v) = gramForm (σ' ∘ u) (σ ∘ v) := by
    simp [hσ', gramForm_apply, dotProduct, mulVec]
  have h_nonneg (N : ℕ) (ξ : WeylIndex n κ → ℂ) : 0 ≤ (N : ℚ)⁻¹ • weylNormSq ξ := by
    simp [Rat.smul_def, mul_nonneg]
  -- Cauchy–Schwarz for the Gram matrix at each class, then for the sum over the classes.
  have h_class (N : ℕ) (u v : WeylIndex n κ → ℂ) : ‖σ ((N : ℚ)⁻¹ • gramForm u v)‖ ≤
      √((N : ℚ)⁻¹ • weylNormSq (σ' ∘ u)) * √((N : ℚ)⁻¹ • weylNormSq (σ ∘ v)) := by
    have h_cs : ‖gramForm (σ' ∘ u) (σ ∘ v)‖ ^ 2 ≤ weylNormSq (σ ∘ v) * weylNormSq (σ' ∘ u) := by
      simpa [weylNormSq, gramForm_apply] using
        posDef_cauchy_schwarz weylGramOver_posDef (σ' ∘ u) (σ ∘ v)
    rw [← sqrt_mul (h_nonneg N _)]
    refine le_sqrt_of_sq_le ?_
    calc ‖σ ((N : ℚ)⁻¹ • gramForm u v)‖ ^ 2
      _ = (N : ℝ)⁻¹ ^ 2 * ‖gramForm (σ' ∘ u) (σ ∘ v)‖ ^ 2 := by
        simp [h_map, Rat.smul_def, mul_pow]
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (weylNormSq (σ ∘ v) * weylNormSq (σ' ∘ u)) := by gcongr
      _ = _ := by simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]; ring
  let m (c : DoubleCosets (stdSpace E n).Γf K) : ℕ := Nat.card (classAut (stdSpace E n).Γf K c.out)
  simp_rw [classSum, finsum_eq_sum_of_fintype, map_sum]
  calc
    _ ≤ ∑ c, √((m c : ℚ)⁻¹ • weylNormSq (σ' ∘ φ c.out)) *
          √((m c : ℚ)⁻¹ • weylNormSq (σ ∘ φ' c.out)) :=
      (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ h_class (m c) _ _)
    _ ≤ _ := sum_sqrt_mul_sqrt_le _ (fun _ ↦ h_nonneg _ _) fun _ ↦ h_nonneg _ _

end

namespace LevelPlaces

attribute [instance] fintypeChosen fintypeTwist apart

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

/-- The chosen places are pairwise distinct, and none is the conjugate of itself or of another. -/
instance isConjApart_chosenPlace : IsConjApart P.chosenPlace where
  injective := P.apart.injective.comp Sum.inl_injective
  star_ne _ _ := P.apart.star_ne (.inl _) (.inl _)

/-- The family of all places of `P`: the chosen places and the places of the twist, indexed by the
disjoint union of the two index sets. -/
abbrev placeAt : P.ChosenIndex ⊕ P.TwistIndex → FinPlace E := P.chosenPlace ⊕ᵥ P.twistPlace

/-- The set of the chosen places and the places of the twist of `P`. -/
abbrev places : Set (FinPlace E) := Set.range P.placeAt

end

section Defs

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (S : LevelPlaces E)
  (H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))) (χ : H →* ℂ)
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)

/-- The space of algebraic forms of weight (κ, e) on the standard definite space on which the level
cut out by H at the places of S acts through the character χ. -/
def LevelForm : Type :=
  levelSpace (algFormRep κ e) (levelOf S.placeAt H) (χ.comp (levelOf.reduction S.placeAt H))
  deriving AddCommGroup, Module ℂ, Module ℚ

-- An algebraic form is read as a function on the finite adelic points.
instance : CoeFun (S.LevelForm H χ κ e) fun _ ↦ Gf E n → WeylIndex n κ → ℂ := ⟨(·.val.val)⟩

end Defs

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

/-- A form is fixed by the elements of `UnitaryGroups.stdLevel E n`, the stabiliser of the standard lattice,
that reduce to `1` at all places of `S`. -/
lemma LevelForm.algFormRep_eq_self_of_mem {k : Gf E n} (hk : k ∈ levelOf S.placeAt ⊥) :
    algFormRep κ e k φ.val = φ.val := by
  simp [levelSpace_levelOf_apply φ.prop _ 1 (mem_levelOf.mp hk).2]

/-- A form is spherical (fixed by every element of `UnitaryGroups.maxCompactAt n w`) at every place `w` such
that neither `w` nor `w̄` is a place of `S`. -/
lemma LevelForm.mem_sphericalAt {w : FinPlace E} (hS : w ∉ S.places.conjClosure) :
    φ.val ∈ sphericalAt (algFormRep κ e) w := by
  intro k
  simp [φ.algFormRep_eq_self_of_mem (maxCompactAt_le_levelOf hS k.2)]

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
/-- Evaluation at g, as a complex-linear map on the forms of the level. -/
def _root_.AutomorphicForm.Rows.evalForm (g : Gf E n) : S.LevelForm H χ κ e →ₗ[ℂ] WeylIndex n κ → ℂ where
  toFun φ := φ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
lemma _root_.AutomorphicForm.Rows.apply_eq_evalForm (g : Gf E n) : φ g = Rows.evalForm g φ := rfl

/-- An algebraic form of level H on the standard definite space, viewed as a smooth form, that is, a
form with open stabiliser under right translation. -/
def LevelForm.toSmoothForm : S.LevelForm H χ κ e →ₗ[ℂ] (stdSpace E n).AlgebraicForm (κ, e) :=
  Submodule.subtype _

/-- For an automorphism σ of ℂ, the pairing sending (φ, φ') to σ⁻¹ of the class sum of
conj(σ φ(g))ᵀ G (σ φ'(g)), with G the integral Gram matrix of weight κ. -/
@[irreducible]
def LevelForm.innerAt :
    S.LevelForm H χ κ e →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (↑σ : ℂ →+* ℂ))]
      S.LevelForm H χ κ e →ₗ[ℂ] ℂ :=
  -- the Gram form with `σ⁻¹ ∘ conj ∘ σ` as conjugation is invariant by `gramForm_map_weightRep`
  ((stdLevelIndex (levelOf S.placeAt H) : ℂ) •
      smoothPairing
        (toLinearMapₛₗ₂' ℂ (RingHom.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ)) (RingHom.id ℂ)
          (weylGramOver (κ := κ)))
        fun γ u v ↦
          σ.injective (by simpa [Int.cast_comm, toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
            mulVec, mul_sum] using gramForm_map_weightRep σ γ u v)).compl₂
    (toSmoothForm (χ := χ)) ∘ₛₗ toSmoothForm (χ := χ) (e := e)

/-- An element `k` of the level acts on a form, by right translation, through the character `χ`. -/
lemma LevelForm.apply_mul_eq_smul {k : Gf E n} (hk : k ∈ levelOf S.placeAt H) (g : Gf E n) :
    φ (g * k) = χ (levelOf.reduction S.placeAt H ⟨k, hk⟩) • φ g :=
  congrFun (congrArg Subtype.val (φ.2 ⟨k, hk⟩)) g

/-- For two forms of level `K = levelOf S.placeAt H` with the same character, the pairing
`innerAt σ φ φ'` equals `[K₀ : K]` times the class integral of
`g ↦ σ⁻¹ (gramForm (σ ∘ φ g) (σ ∘ φ' g))` over `stdRatPoints ∖ G_f`.
The integral is normalised by `vol K₀ = 1` for the standard level `K₀ = stdLevel E n`. -/
lemma LevelForm.innerAt_eq_mul_classIntegral :
    innerAt σ φ φ' =
      stdLevelIndex (levelOf S.placeAt H) *
        classIntegral stdRatPoints (stdLevel E n) (fun g : Gf E n ↦
          σ⁻¹ (gramForm (σ ∘ φ g) (σ ∘ φ' g))) := by
  have h_values (ψ : S.LevelForm H χ κ e) : (toSmoothForm ψ).val = ψ := rfl
  simp [innerAt, smoothPairing, h_values, toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
    mulVec, mul_sum, mul_comm, mul_left_comm]

/-- For a CM field `E`, level places `S`, a subgroup `H` of the product of the groups `GL n` over
the residue fields at the places of `S`, a character `χ` and weight `(κ, e)`, let `φ φ'` be level
forms and `σ` an automorphism of `ℂ`. The pairing `innerAt σ φ φ'` equals `σ⁻¹` of the class sum at
the level `levelOf S.placeAt H`, which consists of the elements of `K₀` whose reductions at the
places of `S` lie in `H`. That class sum is the sum over double cosets `c` of the rational points
and this level in `Gf E n` of `gramForm (σ ∘ φ g_c) (σ ∘ φ' g_c) / #Aut(g_c)`. -/
lemma LevelForm.innerAt_eq_stdClassSum :
    innerAt σ φ φ' =
      σ⁻¹ (stdClassSum (levelOf S.placeAt H) fun g : Gf E n ↦ gramForm (σ ∘ φ g) (σ ∘ φ' g)) := by
  -- The pairing is the index of the level times the integral of `f`; as `f` is invariant under the
  -- level, the integral is the class sum at the level divided by this index.
  let f (g : Gf E n) : ℂ := σ⁻¹ (gramForm (σ ∘ φ g) (σ ∘ φ' g))
  have h_left : stdRatPoints.FixesLeft f := by
    rintro _ ⟨γ, rfl⟩ g
    have h_equivariant (ψ : S.LevelForm H χ κ e) :
        ψ (stdEmbFin γ * g) = (stdSpace E n).weightRep κ e γ (ψ g) := ψ.val.2.2 γ g
    simp only [f, h_equivariant]
    exact congrArg ⇑σ⁻¹ (gramForm_map_weightRep σ γ _ _)
  -- An element `k` of the level multiplies both forms by the root of unity `χ k`.
  have h_right : levelOf S.placeAt H ≤ rightStabilizer f := by
    intro k hk g
    have h_norm : ‖σ (χ (levelOf.reduction S.placeAt H ⟨k, hk⟩))‖ = 1 :=
      (σ.toRingHom.isOfFinOrder (χ.isOfFinOrder (isMulTorsion_of_finite _))).norm_eq_one
    have h_smul (c : ℂ) (v : WeylIndex n κ → ℂ) : σ ∘ (c • v) = σ c • (σ ∘ v) :=
      funext fun i ↦ map_mul σ c (v i)
    simp [f, apply_mul_eq_smul _ hk, h_smul, ← mul_assoc, RCLike.mul_conj, h_norm]
  rw [innerAt_eq_mul_classIntegral,
    classIntegral_eq_inv_smul_classSum h_left h_right levelOf_le_stdLevel]
  simp [f, Rat.smul_def, map_classSum]

/-- The pairing `innerAt σ` is Hermitian for the conjugation `σ⁻¹ ∘ conj ∘ σ`. -/
lemma LevelForm.conj_innerAt : σ⁻¹ (conj (σ (φ'.innerAt σ φ))) = φ.innerAt σ φ' := by
  -- The Gram matrix is Hermitian.
  simp [innerAt_eq_stdClassSum, starRingEnd_apply, map_classSum, gramForm_apply,
    star_dotProduct_mulVec_comm weylGramOver_posDef.1]

/-- The pairing `innerAt σ` is definite: a form whose pairing with itself is zero is zero. -/
lemma LevelForm.eq_zero_of_innerAt_self (h_zero : φ.innerAt σ φ = 0) : φ = 0 := by
  -- A form is determined by its values at the representatives of the classes; if `φ` did not
  -- vanish at one of them, the class sum would be positive.
  suffices h_out : ∀ c : StdClasses (levelOf S.placeAt H), φ c.out = 0 from
    levelSpace_ext_doubleCosets Quot.out_eq h_out
  by_contra! ⟨c, hc⟩
  rw [innerAt_eq_stdClassSum, map_eq_zero] at h_zero
  have h_nonneg (g : Gf E n) : 0 ≤ gramForm (σ ∘ φ g) (σ ∘ φ g) :=
    weylGramOver_posDef.posSemidef.dotProduct_mulVec_nonneg _
  have hc_ne : σ ∘ φ c.out ≠ 0 := by simpa [_root_.funext_iff] using hc
  exact (classSum_pos h_nonneg (weylGramOver_posDef.dotProduct_mulVec_pos hc_ne)).ne' h_zero

instance : NormedAddCommGroup (S.LevelForm H χ κ e) :=
  InnerProductSpace.Core.toNormedAddCommGroup
    (cd :=
      { inner := (·.innerAt 1)
        conj_inner_symm := LevelForm.conj_innerAt 1
        re_inner_nonneg := fun φ ↦ by
          have h_class : RCLike.re (φ.innerAt 1 φ) =
              classSum stdRatPoints (levelOf S.placeAt H) fun g : Gf E n ↦ weylNormSq (φ g) := by
            simp [LevelForm.innerAt_eq_stdClassSum, ← Complex.reLm_coe, map_classSum,
              gramForm_apply, weylNormSq]
          rw [h_class, classSum, finsum_eq_sum_of_fintype]
          exact sum_nonneg fun c _ ↦ by simp [Rat.smul_def, mul_nonneg]
        add_left := by simp
        smul_left := by simp
        definite := LevelForm.eq_zero_of_innerAt_self 1 })

instance : InnerProductSpace ℂ (S.LevelForm H χ κ e) := .ofCore _

/-- The inner product of two forms is the class sum, at the level cut out by `H`, of the Gram
pairings of their values. -/
lemma LevelForm.inner_eq_stdClassSum :
    inner ℂ φ φ' = stdClassSum (levelOf S.placeAt H) fun g : Gf E n ↦ gramForm (φ g) (φ' g) :=
  -- by definition the inner product is `innerAt 1`
  innerAt_eq_stdClassSum 1 φ φ'

instance : FiniteDimensional ℂ (S.LevelForm H χ κ e) := finite_levelSpace_smoothFormRep

/-- The character `χ` of the finite group `H`, read on the level, has values of finite order. -/
lemma isOfFinOrder_level_char (k : levelOf S.placeAt H) :
    IsOfFinOrder (χ.comp (levelOf.reduction S.placeAt H) k) :=
  χ.isOfFinOrder (isMulTorsion_of_finite _)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ} in
instance : Fact (χ.comp (levelOf.reduction S.placeAt H) =ᶠ[nhds 1] 1) := by
  -- The character is trivial on the open level of the trivial subgroup.
  refine ⟨.mono (((isOpen_levelOf (w := S.placeAt) (H := ⊥)).preimage
    continuous_subtype_val).mem_nhds (by simp)) fun k hk ↦ ?_⟩
  simp [show levelOf.reduction S.placeAt H k = 1 from Subtype.ext (mem_levelOf.mp hk).2]

/-- Let φ, ψ be forms of the level cut out by H, σ ∈ Aut ℂ, p a permutation of the infinite places
carrying the diagrams κ of φ to those of ψ, and write p also for the induced bijection of the
coordinate indices. If for all g, i we have σ(φ(g)_i) = c·a(g)·ψ(g)_{p i},
conj σ(conj φ(g)_i) = c'·a'(g)·ψ(g)_{p i} and a(g)·conj a'(g) = 1, then
σ⟨φ, φ⟩ = conj(c')·c·⟨ψ, ψ⟩. -/
lemma map_inner_self_eq {χ' : H →* ℂ} {e' : InfinitePlace E → ℤ}
    {p : InfinitePlace E ≃ InfinitePlace E} {c c' : ℂ}
    {ψ : S.LevelForm H χ' (fun τ : InfinitePlace E ↦ κ (p.symm τ)) e'} {a a' : Gf E n → ℂ}
    (hφ : ∀ (g : Gf E n) (i : WeylIndex n κ), σ (φ g i) = c * a g * ψ g (p.piCongrLeft' _ i))
    (hφ_star : ∀ (g : Gf E n) (i : WeylIndex n κ),
      star (σ (star (φ g i))) = c' * a' g * ψ g (p.piCongrLeft' _ i))
    (ha : ∀ g : Gf E n, a g * star (a' g) = 1) :
    σ (inner ℂ φ φ) = star c' * c * inner ℂ ψ ψ := by
  set f : WeylIndex n κ ≃ WeylIndex n fun τ : InfinitePlace E ↦ κ (p.symm τ) := p.piCongrLeft' _
  -- Expand both class sums in coordinates, reindexed by `f`, which preserves the Gram matrix;
  -- the factors `a g` and `star (a' g)` cancel.
  have h_star (g : Gf E n) (i : WeylIndex n κ) :
      σ (conj (φ g i)) = conj c' * conj (a' g) * conj (ψ g (f i)) := by
    simpa [f] using congrArg star (hφ_star g i)
  have h_gram (g : Gf E n) :
      σ (gramForm (φ g) (φ g)) = star c' * c * gramForm (ψ g) (ψ g) := by
    simp only [gramForm_apply, dotProduct, mulVec, mul_sum, reindex_equiv f, map_sum, map_mul,
      map_intCast, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      weylGram_eq_submatrix κ p, Matrix.submatrix_apply, hφ, h_star]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have ha_conj : a g * conj (a' g) = 1 := ha g
    linear_combination (conj c' * c * conj (ψ g (f x)) *
      (weylGram (fun _ ↦ n) (fun τ ↦ κ (p.symm τ)) (f x) (f y) : ℂ) * ψ g (f y)) * ha_conj
  simp_rw [LevelForm.inner_eq_stdClassSum, map_classSum, mul_classSum, h_gram]

end InnerProduct

/-- On a standard space `V` with signs `s`, let `l` be twice the Harish-Chandra parameter of the
weight `(κ, e)`. Let the residue group `H` be a group of families of invertible matrices over the
residue fields at the places `placeAt i`, for `i` in the index set `ChosenIndex ⊕ TwistIndex` of
the chosen places and the places of the twist; the level `levelOf S.placeAt H` is the group of
elements of `stdLevel E n`, the stabilizer of the standard lattice in the finite adelic unitary
group, that reduce into `H`. Let `φ`, `φ'` be algebraic forms of weight `(κ, e)` on which the level
acts by `χ`. Their inner product is the weighted sum, over the double cosets of the rational points
and the level, of the Gram pairings of their values. It equals the index of the level in
`stdLevel E n`, times the dimension `card (WeylIndex n κ)` of the weight, times the Petersson
product of `ofAlgForm l s φ` and `ofAlgForm l s φ'`, the functions on the adelic unitary group that
belong to the forms. -/
lemma LevelForm.inner_eq_petersson {s : n → ℤˣ} (V : Space E n s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} [V.IsStd] (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
    (φ φ' : S.LevelForm H χ κ e) :
    inner ℂ φ φ' =
      (levelOf S.placeAt H).relIndex (stdLevel E n) * Fintype.card (WeylIndex n κ) *
        V.petersson (ofAlgForm l s φ.val) (ofAlgForm l s φ'.val) := by
  -- The inner product is the class sum of the Gram pairings at the level; the character factors
  -- through a finite group.
  rw [LevelForm.inner_eq_stdClassSum]
  exact V.classSum_gramForm_eq_mul_petersson h_param _ (χ.comp (levelOf.reduction S.placeAt H))
    isOfFinOrder_level_char φ.prop φ'.prop

/-- If `gramForm (σ ∘ φ g) (σ ∘ φ' g) = gramForm (ψ g) (ψ' g)` at every finite point `g`,
then `innerAt σ φ φ'` equals `[K₀ : K] · card (WeylIndex n κ')` times `σ⁻¹` applied to the
Petersson pairing of the analytic forms attached to `ψ, ψ'`. Both pairs have level
`K = levelOf S.placeAt H`, with characters `χ` and `χ'` respectively, and `K₀ = stdLevel E n`.
The analytic forms are obtained by `ofAlgForm l s` on a standard space `V`, with
`IsHCParam κ' e' l` for the weight of `ψ, ψ'`. -/
lemma LevelForm.innerAt_eq_mul_map_petersson {s : n → ℤˣ} (V : Space E n s)
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} [V.IsStd] (h_param : IsHCParam κ' e' l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))}
    {χ χ' : H →* ℂ} (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)
    (ψ ψ' : S.LevelForm H χ' κ' e')
    (h_gram : ∀ g : Gf E n, gramForm (σ ∘ φ g) (σ ∘ φ' g) = gramForm (ψ g) (ψ' g)) :
    φ.innerAt σ φ' =
      (levelOf S.placeAt H).relIndex (stdLevel E n) * Fintype.card (WeylIndex n κ') *
        σ⁻¹ (V.petersson (ofAlgForm l s ψ.val) (ofAlgForm l s ψ'.val)) := by
  rw [LevelForm.innerAt_eq_stdClassSum, funext h_gram, ← LevelForm.inner_eq_stdClassSum,
    LevelForm.inner_eq_petersson V h_param ψ ψ']
  simp

end LevelPlaces

end AutomorphicForm

end
