module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.Landherr
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.GlobalRoot
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.UnitaryRootQuotients
public import GaloisRepresentations.Existence.Shimura.TraceFormula.DefiniteTrace
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.WeightedSamples

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

/-!
## The twisted trace of a Hecke operator as a sum over a sample

The moves from a pair `(x, γ)` to a pair `(y, δ)` are the rational `g` with `y⁻¹ * j g * x ∈ K`
and `g⁻¹ * δ * τ g = γ`, where `j` is `V.embFin`.
-/

section TwistedTraceSum

open Subgroup LinearMap AutomorphicForm.Variety ClassField.Variety Existence.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety Selmer.Variety UnitaryGroups.Variety DoubleCoset NumberFields.HasFiniteType Finset

variable {E n : Type} [Field E] [NumberFields.CMType E] [Fintype n] [DecidableEq n]
  (V : UnitaryGroups.Space E n 1) (κ : MatrixAlgebra.Weight E)

/-- The twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` maps forms of weight `κ` on `V` to forms. Here `σ` is an
automorphism of the finite adelic group with continuous inverse, `τ` an automorphism of the
rational unitary group with `V.embFin (τ γ) = σ (V.embFin γ)`, and `s` a linear map of the
coefficient space with `s * ρ γ = ρ (τ γ) * s` for `ρ = V.weightRep κ.fst κ.snd`. -/
private lemma UnitaryGroups.Space.compLeft_comp_funLeft_mem_forms (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (τ : U V.J ≃* U V.J)
    (hτ : ∀ γ : U V.J, V.embFin (τ γ) = σ (V.embFin γ))
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (hs : ∀ γ : U V.J, s * V.weightRep κ.fst κ.snd γ = V.weightRep κ.fst κ.snd (τ γ) * s)
    {ψ : Gf E n → WeylIndex n κ.fst → ℂ} (hψ : ψ ∈ V.AlgebraicForm κ) :
    (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ ∈ V.AlgebraicForm κ := by
  obtain ⟨hψ_smooth, hψ_equivariant⟩ := hψ
  refine ⟨?_, ?_⟩
  · -- the twist is fixed by the preimage under `σ⁻¹` of the right stabiliser of `ψ`, which is open
    have h_stab : (rightStabilizer ψ).comap σ.symm.toMonoidHom ≤
        rightStabilizer ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ) := by
      intro k (hk : ∀ g : Gf E n, ψ (g * σ.symm k) = ψ g)
      simp [hk]
    exact Subgroup.isOpen_mono h_stab (hσ_cont.isOpen_preimage _ hψ_smooth)
  · -- equivariance under `τ γ` follows from that of `ψ` under `γ`, by `hτ` and `hs`
    refine τ.toEquiv.forall_congr_right.mp fun γ g ↦ ?_
    simp_all [DFunLike.ext_iff]

/-- The twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` of forms of weight `κ` (a map of `V.AlgebraicForm κ` by `h_forms`) maps
forms fixed by `L` to forms fixed by `L`, when the automorphism `σ` maps `L` onto itself. -/
private lemma UnitaryGroups.Space.restrict_compLeft_comp_funLeft_mem_levelSpace {L : Subgroup (Gf E n)}
    (σ : Gf E n ≃* Gf E n) (hσ : L.comap σ = L)
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (h_forms : ∀ x ∈ V.AlgebraicForm κ,
      (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.AlgebraicForm κ)
    {ψ : V.AlgebraicForm κ} (hψ : ψ ∈ levelSpace (V.formTranslation κ) L) :
    ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h_forms) ψ ∈
      levelSpace (V.formTranslation κ) L := by
  intro k
  -- `ψ` is fixed by `σ⁻¹ k ∈ L`, and the twist turns right translation by `σ⁻¹ k` into that by `k`
  have h_fixed (g : Gf E n) :
      (ψ : Gf E n → WeylIndex n κ.fst → ℂ) (g * σ.symm k) =
        (ψ : Gf E n → WeylIndex n κ.fst → ℂ) g := by
    simpa using congrFun (congrArg Subtype.val (hψ ⟨σ.symm k, hσ.le (by simp)⟩)) g
  ext g i
  simp [LinearMap.restrict, h_fixed]

open Classical in
/-- A weighted count of transporters. Let `L ≤ J` be subgroups of `Gf E n` of finite type for the
rational points `V.Γf`, and let `S g h` be finite sets with `#(S g h) = #(classAut V.Γf J g)` if `g`
and `h` lie in one double coset (`Γ g J = Γ h J`), and `0` otherwise. Then for every `x` the sum
over the double cosets `i` in `Γ \ G / L` of `#(S x i.out) / #(classAut V.Γf L i.out)` is the
index `[J : L]`. -/
private lemma UnitaryGroups.Space.sum_inv_card_classAut_mul_card_eq_relIndex {L J : Subgroup (Gf E n)}
    [HasFiniteType V.Γf L] [HasFiniteType V.Γf J] (hJ : L ≤ J)
    (S : Gf E n → Gf E n → Finset (U V.J))
    (h_card : ∀ g h : Gf E n, #(S g h) =
      if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then Nat.card (classAut V.Γf J g) else 0)
    (x : Gf E n) :
    ∑ i : DoubleCoset.Quotient V.Γf L,
      (((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = L.relIndex J := by
  -- The sum is the class sum of `#(S x ·)` at level `L`, which is `[J : L]` times that at level
  -- `J`; to the latter only the class of `x` contributes, with value `1`.
  have h_sum : classSum V.Γf L (fun y ↦ (#(S x y) : ℂ)) =
      (L.relIndex J : ℚ) • classSum V.Γf J fun y ↦ (#(S x y) : ℂ) :=
    classSum_eq_relIndex_smul hJ 1 (Subgroup.ext (by simp)) fun y ↦ by
      rw [h_card, h_card, out_eq', mul_one]
  -- `-mem_classAut` and `-MonoidHom.coe_range` keep `classAut` folded, and `↓` moves its order to
  -- the representative of the class of `x` before the sum is split
  have h_one : ∑ i : DoubleCoset.Quotient V.Γf J,
      (((Nat.card (classAut V.Γf J i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = 1 := by
    simp [h_card, out_eq', ↓card_classAut_out x, -mem_classAut, -MonoidHom.coe_range]
  simp_rw [classSum, finsum_eq_sum_of_fintype, Rat.smul_def] at h_sum
  rw [h_sum, h_one]
  simp

/-- The `L`-fixed forms of weight `κ` on `V`, seen as functions on `Gf E n`, are the functions that
are equivariant for `ρ = V.weightRep κ.fst κ.snd` (`ψ (V.embFin γ * g) = ρ γ (ψ g)`) and right
invariant under the open subgroup `L`. The factor `Submodule.pi ∅ ⊥` (no vanishing condition) is
the form in which `Existence.trace_eq_weighted_sum` takes this space. -/
private lemma UnitaryGroups.Space.range_domRestrict_levelSpace_eq_coindV_inf {L : Subgroup (Gf E n)}
    (hL_open : L.IsOpen) :
    LinearMap.range ((V.AlgebraicForm κ).subtype.domRestrict (levelSpace (V.formTranslation κ) L)) =
      (V.weightRep κ.fst κ.snd).coindV V.embFin ⊓ Submodule.pi (∅ : Set (Gf E n)) ⊥ ⊓
        levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.fst → ℂ)) L := by
  refine le_antisymm ?_ fun F hF ↦ ?_
  · rintro _ ⟨⟨⟨ψ, hψ_smooth, hψ_equivariant⟩, hψ_fixed⟩, rfl⟩
    exact ⟨⟨hψ_equivariant, by simp⟩, fun k ↦ congrArg Subtype.val (hψ_fixed k)⟩
  · obtain ⟨⟨hF_equivariant, _⟩, hF_fixed⟩ := hF
    exact ⟨⟨⟨F, mem_smoothFunctions_of_eigen _ hL_open hF_fixed, hF_equivariant⟩,
        fun k ↦ Subtype.ext (hF_fixed k)⟩, rfl⟩

/-- Twisted trace formula on a definite space `V`. Let `σ` be an automorphism of `Gf E n` with
continuous inverse, `L ≤ K ≤ stdLevel E n` with `L` open and `σ`-stable, `τ` a lift of `σ` to the
rational unitary group along `j = V.embFin`, and `s * ρ γ = ρ (τ γ) * s` for
`ρ = V.weightRep κ.fst κ.snd`. Then `ψ ↦ s ∘ ψ ∘ σ⁻¹` preserves forms and `L`-fixed forms, and for
some `c ≠ 0` the trace of each Hecke operator `T` of `φ` at level `L` composed with it is a sample
sum of weight `c` over pairs. -/
lemma UnitaryGroups.Space.isSampleTotal_twisted_trace {K L : Subgroup (Gf E n)} (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (hK : K ≤ stdLevel E n) (hL : L ≤ K) (hL_open : L.IsOpen)
    (hσ : L.comap σ = L) (τ : U V.J ≃* U V.J) :
    let j := V.embFin
    let ρ := V.weightRep κ.fst κ.snd
    (∀ γ : U V.J, j (τ γ) = σ (j γ)) →
    ∀ s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ,
      (∀ γ : U V.J, s * ρ γ = ρ (τ γ) * s) →
      ∃ c ≠ (0 : ℂ), ∃ (h : ∀ x ∈ V.AlgebraicForm κ,
        (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.AlgebraicForm κ)
        (h' : ∀ x ∈ levelSpace (V.formTranslation κ) L,
          ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h)
            x ∈ levelSpace (V.formTranslation κ) L),
        ∀ {φ : Gf E n → ℂ} {T : Module.End ℂ (levelSpace (V.formTranslation κ) L)},
        IsOperatorOf (V.formTranslation κ) L T φ →
        IsSampleTotal
          -- the moves from the pair `p` to the pair `q`
          (fun p q : Gf E n × U V.J ↦
            {g : U V.J | q.fst⁻¹ * j g * p.fst ∈ K ∧ g⁻¹ * q.snd * τ g = p.snd})
          -- the term of a pair
          (fun y : Gf E n × U V.J ↦
            φ (y.fst⁻¹ * j y.snd * σ y.fst) * (ρ y.snd * s).trace ℂ (WeylIndex n κ.fst → ℂ)) c
          -- the trace of `T` composed with `ψ ↦ s ∘ ψ ∘ σ⁻¹`
          ((T *
              ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict
                h).restrict h').trace ℂ (levelSpace (V.formTranslation κ) L)) := by
  classical
  -- The twist preserves forms and `L`-fixed forms by the two lemmas above. By
  -- `trace_eq_weighted_sum` the trace is a sum over the classes `i` of `Γ \ G / L`, with weights
  -- `1 / #classAut`, and over `γ`. The pairs `(i.out, γ)` with nonzero term form the sample; the
  -- moves from it to a given pair are counted by transporters, whose weighted number is
  -- `c = [K : L]`.
  intro j ρ hτ s hs
  have hK_fin : HasFiniteType V.Γf K := V.hasFiniteType_of_isLevel.of_le hK (isOpen_mono hL hL_open)
  have hL_fin : HasFiniteType V.Γf L := hK_fin.of_le hL hL_open
  refine ⟨L.relIndex K, Nat.cast_ne_zero.2 (hK_fin.isCompact.relIndex_ne_zero hL_open),
    fun ψ hψ ↦ V.compLeft_comp_funLeft_mem_forms κ σ hσ_cont τ hτ s hs hψ,
    fun ψ hψ ↦ V.restrict_compLeft_comp_funLeft_mem_levelSpace κ σ hσ s _ hψ, ?_⟩
  rintro φ T ⟨a, rfl, hT⟩
  -- the transporter `S J g h` is the finite set of rational `γ` with `g⁻¹ * j γ * h ∈ J` (`hS`);
  -- it has `#(classAut V.Γf J g)` elements if `Γ g J = Γ h J` and is empty otherwise (`h_card`)
  have h_transporter (J : Subgroup (Gf E n)) [HasFiniteType V.Γf J] (g h : Gf E n) :
      ∃ S : Finset (U V.J), (∀ γ : U V.J, γ ∈ S ↔ V.embFin γ ∈ V.Γf ∧ g⁻¹ * V.embFin γ * h ∈ J) ∧
        #S = if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then
          Nat.card (classAut V.Γf J g) else 0 :=
    exists_transporter V.Γf Fact.out .rfl J g h
  choose S hS h_card using h_transporter
  let wt (i : DoubleCoset.Quotient V.Γf L) : ℂ := ((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ)
  -- `cosetFn L a` lives on finitely many cosets `q`, and each is met by finitely many `γ`
  have h_fin (x : Gf E n) :
      (fun γ : U V.J ↦ cosetFn L a (x⁻¹ * j γ * σ x) *
        (ρ γ * s).trace ℂ (WeylIndex n κ.fst → ℂ)).HasFiniteSupport := by
    refine .mul_left ((cosetFn L a).hasFiniteSupport.preimage' fun q _ ↦
      .ofFinset (S L (x * q.out) (σ x)) ?_) _
    simp [j, hS, mul_assoc, ← QuotientGroup.eq, eq_comm]
  refine ⟨∑ i, ∑ γ ∈ (h_fin i.out).toFinset, .single (i.out, γ) (wt i), ?_, ?_⟩
  · -- apply `trace_eq_weighted_sum` to the forms of level `L`, seen as functions on the group
    refine (trace_eq_weighted_sum (e := j) (ρ := ρ) (s := s) (D := ∅) (a := a)
      (domRestrict (Submodule.subtype _) _) (Subtype.val_injective.comp Subtype.val_injective)
      (V.range_domRestrict_levelSpace_eq_coindV_inf κ hL_open) (fun i ↦ i.out) wt
      (fun i g ↦ S L g i.out)
      -- the side condition stays inline, since it elaborates only against the expected type that
      -- `trace_eq_weighted_sum` supplies
      (by simp [j, hS, mul_assoc]) (by simp) (fun g _ ↦ ?_) σ hσ fun ψ ↦ ?_).2.trans ?_
    · -- at level `L` the weighted number of transporters is `1`
      simpa [wt] using V.sum_inv_card_classAut_mul_card_eq_relIndex le_rfl (S L) (h_card L) g
    · -- `T` acts on the `L`-fixed forms through the group ring element `a`
      have h_T_val (v : levelSpace (V.formTranslation κ) L) :
          ((T v : V.AlgebraicForm κ) : Gf E n → WeylIndex n κ.fst → ℂ) =
            ((V.formTranslation κ).asAlgebraHom a v : V.AlgebraicForm κ) :=
        congrArg Subtype.val (hT v)
      -- `using!`: the twist of `ψ` is `g ↦ s (ψ (σ⁻¹ g))` only by unfolding `restrict`
      simpa [-map_mul, asAlgebraHom_eq_sum_support] using! h_T_val _
    · -- reindex by `τ`, using `hτ` and `hs`
      have h_reindex (x : Gf E n) :
          ∑ᶠ γ : U V.J, cosetFn L a (x⁻¹ * j (τ γ) * σ x) *
              (ρ (τ γ) * s).trace ℂ (WeylIndex n κ.fst → ℂ) =
            ∑ γ ∈ (h_fin x).toFinset,
              cosetFn L a (x⁻¹ * j γ * σ x) * (ρ γ * s).trace ℂ (WeylIndex n κ.fst → ℂ) :=
        (finsum_comp _ τ.bijective).trans (finsum_eq_sum _ (h_fin x))
      simp [j, ρ, ← hτ, hs, h_reindex, mul_sum]
  · -- sort the transporter from `x` to `y` by the second coordinate `g⁻¹ * δ * τ g`
    rintro ⟨y, δ⟩ hy
    have h_fibre (x : Gf E n) : #(S K y x) =
        ∑ γ ∈ (h_fin x).toFinset, #{g ∈ S K y x | g⁻¹ * δ * τ g = γ} := by
      exact card_eq_sum_card_fiberwise fun g hg ↦ (h_fin x).mem_toFinset.2
        (hy (x, g⁻¹ * δ * τ g) g ⟨((hS K y x g).mp hg).right, rfl⟩)
    -- `↓`: `h_fibre` must rewrite the card before `← Set.ncard_coe_finset` turns it into an ncard
    calc _ = ∑ i, wt i * (#(S K y i.out) : ℂ) := by
          simp [j, hS, mul_sum, ← Set.ncard_coe_finset, ↓h_fibre]
      _ = L.relIndex K := V.sum_inv_card_classAut_mul_card_eq_relIndex hL (S K) (h_card K) y

end TwistedTraceSum
