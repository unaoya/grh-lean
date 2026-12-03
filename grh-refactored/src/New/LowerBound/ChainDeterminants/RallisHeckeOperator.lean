module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems
public import New.ThetaLift.SingleLifts.AdjointThetaLift

/-!
# Equality of Hecke multiplicities

The determinant comparison identifies multiplicities on the source and the target of the lift.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

/-- The principal level inside the off-level group used in the translate pairing. -/
noncomputable def pairingLevel : Subgroup D.offLevelGroup :=
  (stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup

/-- The stabilizer inside the level of the right coset translated by `g`. -/
noncomputable def pairingStabilizer (g : D.offLevelGroup) : Subgroup D.pairingLevel :=
  (D.pairingLevel.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf D.pairingLevel

/-- The finite cosets used to define the translate pairing operator. -/
@[instance_reducible] noncomputable def pairingCosetFintype (g : D.offLevelGroup) :
    Fintype (D.pairingLevel ⧸ D.pairingStabilizer g) :=
  let K := D.pairingLevel
  have h_closed : IsClosed (D.offLevelGroup : Set (Gf D.E D.RowIndex)) := by
    have h_eq : (D.offLevelGroup : Set (Gf D.E D.RowIndex)) =
        ⋂ w ∈ Set.range D.chosenPlace, {k | k.atPlace w = 1} := Set.ext fun k ↦ by
          simp [mem_trivialOn]
    rw [h_eq]
    exact isClosed_biInter fun w _ ↦ isClosed_eq (continuous_atPlace w) continuous_const
  have h_compact : IsCompact (K : Set D.offLevelGroup) :=
    h_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_stdLevel
  have h_open : IsOpen (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set D.offLevelGroup) :=
    (IsTopologicalGroup.continuous_conj g⁻¹).isOpen_preimage _
      (isOpen_stdLevel.preimage continuous_subtype_val)
  (D.pairingStabilizer g).fintypeOfIndexNeZero (h_compact.relIndex_ne_zero h_open)

/-- The unnormalized sum of translates over the off-level cosets. -/
noncomputable def pairingCosetSum (g : D.offLevelGroup) : ℂ[D.offLevelGroup] :=
  letI := D.pairingCosetFintype g
  ∑ q : D.pairingLevel ⧸ D.pairingStabilizer g, .single (q.out * g) 1

/-- In a representation of the off-level group, the group-algebra coset sum acts by the sum
of the corresponding translates. -/
lemma pairingCosetSum_asAlgebraHom_apply (g : D.offLevelGroup)
    {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ D.offLevelGroup M) (y : M) :
    letI := D.pairingCosetFintype g
    ρ.asAlgebraHom (D.pairingCosetSum g) y =
      ∑ q : D.pairingLevel ⧸ D.pairingStabilizer g, ρ (q.out * g) y := by
  let _ := D.pairingCosetFintype g
  simp [pairingCosetSum]

/-- The off-level coset sum preserves level vectors. -/
lemma pairingCosetSum_mem (g : D.offLevelGroup) : D.pairingCosetSum g ∈ D.sphericalAlgebra := by
  let K := D.pairingLevel
  let H := D.pairingStabilizer g
  let _ := D.pairingCosetFintype g
  refine D.mem_sphericalAlgebra_of_mem_universalLevelAlgebra (mem_universalLevelAlgebra.2
    fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_)
  have h_inv (k h : K) (hh : h ∈ H) : ρ ((k * h).val * g) y = ρ (k.val * g) y := by
    have h_mem : g⁻¹ * h * g ∈ K := by simpa [H, pairingStabilizer, Subgroup.mem_subgroupOf] using hh
    have h_fix : ρ (g⁻¹ * h * g) y = y := by simpa using mem_levelSpace.1 hy ⟨g⁻¹ * h * g, h_mem⟩
    have h_mul : (k * h).val * g = k.val * g * (g⁻¹ * h * g) := by simp [mul_assoc]
    rw [h_mul, map_mul, End.mul_apply, h_fix]
  have h_act : ρ.asAlgebraHom (D.pairingCosetSum g) y = ∑ q : K ⧸ H, ρ (q.out * g) y :=
    D.pairingCosetSum_asAlgebraHom_apply g ρ y
  rw [h_act]
  intro k
  have hs := sum_mul_out H (fun u : K ↦ ρ (u * g) y) h_inv k
  change (∑ q : K ⧸ H, ρ (k.val * q.out.val * g) y) = _ at hs
  simpa using hs

/-- Average the translates by `k γ` over the right cosets `k H` of the stabilizer
`H = K ∩ γ K γ⁻¹` in the standard level inside the off-level group. -/
noncomputable def translatePairingOperator {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) : D.heckeAlgebra :=
  let g : D.offLevelGroup := ⟨γ, hγ⟩
  letI := D.pairingCosetFintype g
  (Fintype.card (D.pairingLevel ⧸ D.pairingStabilizer g) : ℂ)⁻¹ •
    D.sphericalHeckeOperator (D.pairingCosetSum_mem g)

/-- The translate pairing operator gives the inner product with the translated form. -/
lemma translatePairingOperator_spec {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) :
    let p := D.translatePairingOperator hγ
    ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.PrincipalForm W),
      inner ℂ z (p.val W y) = inner ℂ z.val (W.formRep (FormKernel.ofHC D.paramW s) γ y) := by
  -- The operator is the mean of the translations by `k γ` over the cosets `k H` in
  -- `K = K₀ ∩ G^M`. The group `H = K ∩ γ K γ⁻¹` is open in the compact group `K`.
  let g : D.offLevelGroup := ⟨γ, hγ⟩
  let K := D.pairingLevel
  let H := D.pairingStabilizer g
  let h_fin := D.pairingCosetFintype g
  let a := D.pairingCosetSum g
  have h_act {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ D.offLevelGroup M)
      (y : M) : ρ.asAlgebraHom a y = ∑ q : K ⧸ H, ρ (q.out * g) y :=
    D.pairingCosetSum_asAlgebraHom_apply g ρ y
  have ha : a ∈ D.sphericalAlgebra := D.pairingCosetSum_mem g
  let p := D.sphericalHeckeOperator ha
  have hp {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.PrincipalForm V) :=
    D.sphericalHeckeOperator_spec ha V y
  dsimp only
  refine fun {s} W z y ↦ ?_
  -- All terms have the same inner product with `z`, as `K` acts unitarily and fixes `z`.
  set π := W.formRep (typeKernel D.paramW s)
  have h_term (k : K) (u : W.Form (typeKernel D.paramW s)) :
      inner ℂ z.val (π k.val u) = inner ℂ z.val u := by
    have h_fix : π k.val z.val = z.val := mem_levelSpace_iff_forall_apply_eq.1 z.prop _
      (inf_trivialOn_le_levelOf ⟨k.prop, k.val.prop⟩)
    rw [← W.inner_formRep k.val z.val u, h_fix]
  have h_sum : inner ℂ z (p.val W y) = h_fin.card * inner ℂ z.val (π γ y) := by
    rw [coe_inner, hp, asAlgebraHom_mapDomain, h_act, inner_sum]
    simp [π, g, h_term, K, H]
  change inner ℂ z ((h_fin.card : ℂ)⁻¹ • (p.val W y)) = inner ℂ z.val (π γ y)
  rw [inner_smul_right, h_sum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- The number of matrices modulo the twist level between the two spaces used in the Rallis
sum. This is the denominator of its finite vacuum coefficient. -/
noncomputable def rallisResidueMatrixCount (ϑ : D.TameChar) : ℕ :=
  Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)

/-- Multiply the translated matrix coefficient by the vacuum coefficient divided by
`rallisResidueMatrixCount` to obtain a term of the Rallis sum. -/
noncomputable def rallisTermCoefficient (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) : ℂ :=
  SiegelWeil.vacuumCoeff (Fintype.card (D.Y 1)) (D.descentPair ϑ j).charV (SiegelWeil.cosetRep i : Gf D.E D.RowIndex) /
    D.rallisResidueMatrixCount ϑ

/-- The Rallis coset representative is trivial at the prescribed level places. -/
lemma rallisCosetRep_mem (ϑ : D.TameChar)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) :
    (SiegelWeil.cosetRep i : Gf D.E D.RowIndex) ∈ D.offLevelGroup :=
  mem_trivialOn.2 fun w ⟨x, hx⟩ ↦ by
    have hw : w ∈ (D.twistModulus ϑ 1).places := (Rows.places_levelModulus ..).ge ⟨.inl x, hx⟩
    simp [mem_supportedOn.1 (SiegelWeil.cosetRep i).prop, hw]

/-- The weighted translation operator for a term of the Rallis sum. -/
noncomputable def rallisTermOperator (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) : D.heckeAlgebra :=
  D.rallisTermCoefficient ϑ j i • D.translatePairingOperator (D.rallisCosetRep_mem ϑ i)

/-- The matrix coefficient of the weighted translate is the corresponding term of the Rallis sum. -/
lemma rallisTermOperator_spec (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ)
    {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (z y : D.PrincipalForm W) :
    D.rallisTerm ϑ j W z y i = inner ℂ z ((D.rallisTermOperator ϑ j i).val W y) := by
  let γ : Gf D.E D.RowIndex := SiegelWeil.cosetRep i
  let p := D.translatePairingOperator (D.rallisCosetRep_mem ϑ i)
  have hp := D.translatePairingOperator_spec (D.rallisCosetRep_mem ϑ i) W z y
  let coeff := D.rallisTermCoefficient ϑ j i
  calc D.rallisTerm ϑ j W z y i
      = coeff * inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by
        rw [rallisTerm, SiegelWeil.cosetTerm, mul_div_right_comm]
        rfl
    _ = inner ℂ z (coeff • p.val W y) := by rw [← hp, inner_smul_right]

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each
infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries
with different signs are at least `2 * D.gap` apart. Let `D.rallisTerm ϑ j` be the terms of Rallis'
inner product formula for the tame character `ϑ` and the descent pair `D.descentPair ϑ j`. Suppose
that for all forms `z`, `y` of principal level the series of these terms times `a` sums to `B z y`
on `V`, and times `a'` sums to `B' z y` on `V'`. Then one spherical Hecke operator `p` gives
`B z y = a ⟪z, p y⟫` on `V` and `B' z y = a' ⟪z, p y⟫` on `V'`. -/
lemma exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) {a a' : ℂ}
    {B : D.PrincipalForm V → D.PrincipalForm V → ℂ}
    {B' : D.PrincipalForm V' → D.PrincipalForm V' → ℂ}
    (hB : ∀ z y : D.PrincipalForm V, HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a * D.rallisTerm ϑ j V z y i) (B z y))
    (hB' : ∀ z y : D.PrincipalForm V', HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a' * D.rallisTerm ϑ j V' z y i) (B' z y)) :
    ∃ p : D.heckeAlgebra,
      (∀ z y : D.PrincipalForm V, B z y = a * inner ℂ z (p.val V y)) ∧
      ∀ z y : D.PrincipalForm V', B' z y = a' * inner ℂ z (p.val V' y) := by
  -- The pairs `(a ⟪z, p y⟫, a' ⟪z, p y⟫)` of functions of `z`, `y` with one `p` in `D.heckeAlgebra`
  -- make a finite-dimensional, hence closed, subspace `N`; it contains every pair of terms of the
  -- two series, so it contains the pair of sums.
  -- `matrixCoeff W` sends an operator `T` to its matrix coefficients `(z, y) ↦ ⟪z, T y⟫`.
  let matrixCoeff {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) :
      End ℂ (D.PrincipalForm W) →ₗ[ℂ] D.PrincipalForm W → D.PrincipalForm W → ℂ :=
    .pi fun z ↦ .pi fun y ↦ innerₛₗ ℂ z ∘ₗ applyₗ y
  let ev {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) :
      D.heckeAlgebra →ₗ[ℂ] End ℂ (D.PrincipalForm W) :=
    { toFun p := p.val W, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let pairs := range ((ev V).prod (ev V'))
  let N := pairs.map ((a • matrixCoeff V).prodMap (a' • matrixCoeff V'))
  -- Finiteness is given explicitly, as instance search for it is too slow on these types.
  have : Module.Finite ℂ (End ℂ (D.PrincipalForm V)) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ (End ℂ (D.PrincipalForm V')) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ pairs := FiniteDimensional.finiteDimensional_submodule pairs
  have : Module.Finite ℂ N := Module.Finite.map pairs _
  have h_term (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
    (D.twistModulus ϑ 1).places.conjClosureᶜ) :
      (fun z y ↦ a * D.rallisTerm ϑ j V z y i, fun z y ↦ a' * D.rallisTerm ϑ j V' z y i) ∈ N := by
    let p := D.rallisTermOperator ϑ j i
    refine mem_map.2 ⟨(p.val V, p.val V'), mem_range.2 ⟨p, by simp [ev]⟩, ?_⟩
    ext <;> simp [matrixCoeff, rallisTermOperator_spec, p]
  have h_sum : HasSum (fun i ↦ (fun z y ↦ a * D.rallisTerm ϑ j V z y i,
      fun z y ↦ a' * D.rallisTerm ϑ j V' z y i)) (B, B') :=
    (Pi.hasSum.2 fun z ↦ Pi.hasSum.2 (hB z)).prodMk (Pi.hasSum.2 fun z ↦ Pi.hasSum.2 (hB' z))
  have h_mem : (B, B') ∈ N := N.closed_of_finiteDimensional.mem_of_tendsto h_sum
    (.of_forall fun t ↦ sum_mem fun i _ ↦ h_term i)
  obtain ⟨T, h_hecke, h_image⟩ := h_mem
  obtain ⟨p, hp⟩ : ∃ p : D.heckeAlgebra, (ev V).prod (ev V') p = T := mem_range.1 h_hecke
  obtain ⟨hB_eq, hB'_eq⟩ :
      a • matrixCoeff V (p.val V) = B ∧ a' • matrixCoeff V' (p.val V') = B' := by
    rw [← hp] at h_image
    simpa [ev] using h_image
  refine ⟨p, fun z y ↦ ?_, fun z y ↦ ?_⟩
  · simp [← hB_eq, matrixCoeff]
  · simp [← hB'_eq, matrixCoeff]

/-- The rescaled Hecke operator acts as the Rallis operator on a space where its matrix coefficients
agree with the Rallis series. The former name `rallisHeckeOperator_spec` referred to the
Hecke operator after undoing the residue-matrix normalization. -/
lemma smul_heckeAlgebra_apply_eq_rallisOperator [_hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (p : D.heckeAlgebra)
    (hp : ∀ z y : D.PrincipalForm V, inner ℂ z (D.rallisOperator ϑ j V y) =
      (D.rallisResidueMatrixCount ϑ : ℂ) *
        inner ℂ z (p.val V y)) :
    ((D.rallisResidueMatrixCount ϑ : ℂ) • p).val V = D.rallisOperator ϑ j V :=
  LinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦
    (inner_smul_right z (p.val V y) _).trans (hp z y).symm

/-- Multiplying each term by `rallisResidueMatrixCount ϑ` cancels the vacuum coefficient's
denominator and gives a series summing to the matrix coefficient of the Rallis operator. -/
lemma hasSum_rescaled_rallisTerm [_hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (z y : D.PrincipalForm V) :
    HasSum (fun i ↦ (D.rallisResidueMatrixCount ϑ : ℂ) *
      D.rallisTerm ϑ j V z y i) (inner ℂ z (D.rallisOperator ϑ j V y)) :=
  (D.hasSum_inner_rallisOperator ϑ j V z y).congr_fun fun _ ↦ by
    unfold rallisResidueMatrixCount
    exact mul_div_cancel₀ _ NeZero.out

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V`. The series of Rallis'
formula (`New.Data.rallisOperator`) preserves the good forms of `V`, as it acts as a spherical Hecke
operator. This is its restriction to the good forms. -/
noncomputable def rallisOnGood [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) : End ℂ (D.GoodForm V) :=
  (D.rallisOperator ϑ j V).restrict fun y hy ↦ by
    obtain ⟨p, hp, -⟩ := D.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm V V ϑ j
      (D.hasSum_rescaled_rallisTerm V ϑ j) (D.hasSum_rescaled_rallisTerm V ϑ j)
    rw [← D.smul_heckeAlgebra_apply_eq_rallisOperator V ϑ j p hp]
    exact (D.heckeOnGood V ((D.rallisResidueMatrixCount ϑ : ℂ) • p) ⟨y, hy⟩).prop

lemma coe_rallisOnGood_apply [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (y : D.GoodForm V) :
    (D.rallisOnGood V ϑ j y : D.PrincipalForm V) = D.rallisOperator ϑ j V y :=
  rfl

/-- Let `V`, `V'` be hermitian spaces with signs `s`, `s'`, and let the parameter `D.paramW` have
gap `D.gap` for both. Let `D.rallisOnGood V ϑ j` be the series of Rallis' formula for the tame
character `ϑ` and the descent pair `D.descentPair ϑ j`, restricted to the good forms of `V`. It has
the same determinant as the corresponding operator on the good forms of `V'`. -/
theorem det_rallisOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    (D.rallisOnGood V ϑ j).det = (D.rallisOnGood V' ϑ j).det := by
  obtain ⟨p₀, hp₀, hp₀'⟩ := D.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm V V' ϑ j
    (D.hasSum_rescaled_rallisTerm V ϑ j) (D.hasSum_rescaled_rallisTerm V' ϑ j)
  let p := (D.rallisResidueMatrixCount ϑ : ℂ) • p₀
  have hp : p.val V = D.rallisOperator ϑ j V := D.smul_heckeAlgebra_apply_eq_rallisOperator V ϑ j p₀ hp₀
  have hp' : p.val V' = D.rallisOperator ϑ j V' := D.smul_heckeAlgebra_apply_eq_rallisOperator V' ϑ j p₀ hp₀'
  have h_good {t : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex t)
      [ht : ∀ v : D.Φ, (toHCParam t (D.paramW v)).HasGap D.gap]
      (hW : p.val W = D.rallisOperator ϑ j W) : D.rallisOnGood W ϑ j = D.heckeOnGood W p := by
    ext y : 2
    rw [coe_rallisOnGood_apply, coe_heckeOnGood_apply, hW]
  rw [h_good V hp, h_good V' hp', D.det_heckeOnGood_eq V V']

end Data

end New
