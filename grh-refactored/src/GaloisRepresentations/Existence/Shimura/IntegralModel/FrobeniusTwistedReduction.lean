module

public import GaloisRepresentations.Existence.Shimura.TorsionReduction.KernelReduction
public import GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.IntegralModel.IsogenyTorsionKernels
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup

/-!
# Frobenius-twisted reductions of Hecke isogenies

Compare the classes of isogenies after reduction along Frobenius twists.

## Relation to the literature

Source: variant of known. T. Wedhorn, *Congruence relations on some Shimura varieties* (2000).
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.PEL
end Existence.PEL
namespace Existence.PEL.IsGoodAt
end Existence.PEL.IsGoodAt

@[expose] public section

section CongruenceStep

open Module Matrix CategoryTheory FiniteField NumberField Over CartesianMonoidalCategory
  ThetaObject Obj Pic QuadField IsGroupBaseChange Category AddSubgroup AlgebraicGeometry

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety

variable {E k : Type} [Field E] [CMBase E] [Field k] {D : PEL E}

variable {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}

section TwistedReduction

variable {V : Type} [CommRing V]

/-- The absolute Frobenius `t ↦ t ^ l ^ f` of a `k`-scheme, as a map over `V` between its two
structures given by `π` followed by the Frobenius of `k` and by `π`. -/
noncomputable def frobeniusTwist (π : V →+* k) (l : ℕ) [Fact l.Prime] [CharP k l] (f : ℕ) :
    Over.map (specMap ((iterateFrobenius k l f).comp π)) ⟶ Over.map (specMap π) where
  app T := homMk (absFrobenius f T) (by
    have h_frob : absFrobenius f T ≫ T.hom = T.hom ≫ specMap (iterateFrobenius k l f) :=
      (absFrobenius_comm ..).trans
        (T.hom ≫= by simpa using! comp_absFrobenius f (.mk (𝟙 _)) (𝟙 _))
    simpa [specMap] using! h_frob =≫ specMap π)
  naturality := by simp [absFrobenius_comm, OverMorphism.ext_iff]

variable {π : V →+* k} {l f : ℕ} [Fact l.Prime] [CharP k l]
  {y y' : ThetaObject X (Spec (CommRingCat.of V))} {x₀ x : ThetaObject X (Spec (CommRingCat.of k))}

open scoped MonoidalCategory in
/-- Let `x₀` be the reduction of `y` along `π`, and `x` that of `y'` along `π` followed by the
Frobenius `t ↦ t ^ l ^ f`. The map `g : x₀ → x` is the reduction of `ψ : y → y'` twisted by that
Frobenius. -/
structure IsTwistedReduction (hx₀ : x₀.IsPullbackAlong (specMap π) y)
    (hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y')
    (ψ : y.groupScheme ⟶ y'.groupScheme) (g : x₀.groupScheme ⟶ x.groupScheme) : Prop where
  /-- On points, `g` is the Frobenius followed by `ψ`. -/
  pointEquiv_comp {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ x₀.groupScheme) :
    hx.isGroupBaseChange.pointEquiv (u ≫ g) =
      (frobeniusTwist π l f).app T ≫ hx₀.isGroupBaseChange.pointEquiv u ≫ ψ
  /-- The map `g` is `𝓞 E`-linear. -/
  isLinear : IsLinear g
  /-- The map `g` sends the reduction of a section `a` to the reduction of `ψ a`. -/
  pullSection_comp (a : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) :
    hx₀.isGroupBaseChange.pullSection a ≫ g = hx.isGroupBaseChange.pullSection (a ≫ ψ)

variable {hx₀ : x₀.IsPullbackAlong (specMap π) y}
  {hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y'}
  {ψ : y.groupScheme ⟶ y'.groupScheme} {g : x₀.groupScheme ⟶ x.groupScheme}

variable (hx₀ hx ψ) in
/-- A linear map `ψ : y ⟶ y'` over `V` has a twisted reduction: a map `g : x₀ ⟶ x` between the
reductions of `y` and `y'` that is the reduction of `ψ` twisted by the Frobenius `t ↦ t ^ l ^ f`
(`Existence.Variety.IsTwistedReduction`). -/
lemma exists_isTwistedReduction [IsLinear ψ] :
    ∃ g : x₀.groupScheme ⟶ x.groupScheme, IsTwistedReduction hx₀ hx ψ g :=
  -- `x` is a base change of `y'`, so maps into it are given by their points
  (hx₀.isGroupBaseChange.exists_hom_baseChange hx.isGroupBaseChange (frobeniusTwist π l f) ψ).imp
    fun _ ⟨h_point, h_lin, h_section⟩ ↦ ⟨h_point, h_lin, h_section⟩

/-- The multiplier of the twisted reduction is that of `ψ` times `l ^ f`. Here `X` is a theta family
of the PEL datum `D`, and `x₀`, `x` are its objects over the field `k` of characteristic `l`. -/
lemma IsTwistedReduction.pull_picClass_eq_nsmul (hg : IsTwistedReduction hx₀ hx ψ g) {r : ℕ}
    (hψ : pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass) :
    pull g.left x.lineBundle.picClass = (l ^ f * r) • x₀.lineBundle.picClass := by
  rw [mul_nsmul, picClass_pull_absFrobenius _ _ x₀.isProjEmbedding.isLinearSystem,
    hx.lineBundle_eq_pull, hx₀.lineBundle_eq_pull]
  -- on underlying schemes, `g` followed by the map to `y'` is the Frobenius followed by `ψ`
  have h_pull : pull (hx.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme ≫ g)).left
      y'.lineBundle.picClass = pull ((frobeniusTwist π l f).app x₀.groupScheme ≫
        hx₀.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme) ≫ ψ).left y'.lineBundle.picClass := by
    rw [hg.pointEquiv_comp]
  simpa [← pull_picClass, pull_comp, hψ, pointEquiv_apply, frobeniusTwist] using h_pull

/-- If `π` and `ψ` are surjective, then so is a twisted reduction `g` of `ψ`, on underlying
schemes. -/
lemma IsTwistedReduction.surjective [IsAlgClosed k] (hg : IsTwistedReduction hx₀ hx ψ g)
    (hπ : Function.Surjective π) [Surjective ψ.left] : Surjective g.left := by
  have h_closed : IsClosedImmersion hx.schemeMap.left :=
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback hx.isGroupBaseChange.isPullback.flip
      (.spec_of_surjective _ ((bijective_iterateFrobenius k l f).surjective.comp hπ))
  refine ⟨fun c' ↦ ?_⟩
  -- A preimage under `ψ` of the image of `c'` lies in the special fibre, so it comes from a
  -- point `c` of `x₀.groupScheme`; Frobenius does not move points.
  obtain ⟨a, ha⟩ := ψ.left.surjective (hx.schemeMap.left c')
  -- `a` lies over the image of `c'` in `Spec k`, moved by the Frobenius of `k`
  have h_over : y.groupScheme.hom.base a =
      (specMap π).base ((specMap (iterateFrobenius k l f)).base (x.groupScheme.hom.base c')) := by
    simpa [specMap, ← ψ.w, ha, -Over.w] using congrArg (fun φ ↦ φ.base c') hx.schemeMap.w
  obtain ⟨c, hc, -⟩ :=
    Scheme.exists_preimage_of_isPullback hx₀.isGroupBaseChange.isPullback a _ h_over
  refine ⟨c, hx.schemeMap.left.isClosedEmbedding.injective ?_⟩
  have h_point_left : (hx.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme ≫ g)).left c =
      ((frobeniusTwist π l f).app x₀.groupScheme ≫
        hx₀.isGroupBaseChange.pointEquiv (𝟙 x₀.groupScheme) ≫ ψ).left c := by
    rw [hg.pointEquiv_comp]
  simpa [ha, hc, frobeniusTwist, absFrobenius_apply, pointEquiv_apply] using h_point_left

/-- If `x₀` is rigid, `g` has multiplier `μ` and `μ` kills the kernel of `ψ`, then `μ` kills the
points of the kernel of `g` with values in local Noetherian rings. -/
lemma IsTwistedReduction.comp_nsmul_id_eq_zero (hg : IsTwistedReduction hx₀ hx ψ g)
    (h_rigid : x₀.HasSpanningCoords) {μ : ℕ}
    (h_cls : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_ker : ∀ {T : Over (Spec (CommRingCat.of V))} (a : T ⟶ y.groupScheme),
      a ≫ ψ = 0 → a ≫ (μ • 𝟙 y.groupScheme) = 0)
    (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
    (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g = 0) : u ≫ (μ • 𝟙 x₀.groupScheme) = 0 := by
  -- The point `μ • u` vanishes after Frobenius and is in the kernel of the polarisation, hence
  -- vanishes by rigidity.
  have hg_lin : IsLinear g := hg.isLinear
  refine h_rigid.eq_zero_of_pairing_eq_zero (id_comp x₀) (u ≫ (μ • 𝟙 x₀.groupScheme)) 0
    ((frobeniusTwist π l f).app (specOver k B)).left ?_ ?_
  · refine hx₀.isGroupBaseChange.pointEquiv.map_eq_zero_iff.mp ?_
    -- after Frobenius, `u` gives a point of `y` that `ψ` kills, hence that `μ` kills
    have h_frob_ψ : ((frobeniusTwist π l f).app (specOver k B) ≫
        hx₀.isGroupBaseChange.pointEquiv u) ≫ ψ = 0 := by
      simp [← hg.pointEquiv_comp, hu]
    simpa [eq_zero_iff_factors_zero_section, pointEquiv_apply,
      hx₀.isGroupBaseChange.nsmul_id_comp] using h_ker _ h_frob_ψ
  · -- `μ` times the pairing of `u` and `a` is the pairing of `g u` and `g a`, which is `0`
    -- because `g u = 0`.
    obtain ⟨h_parallelogram, -⟩ := x₀.hasClassLaws
    have h_pair {T : Over (Spec (CommRingCat.of k))} (a c : T ⟶ x₀.groupScheme) :
        (μ • x₀.lineBundle.picClass).pairing a c =
          x.lineBundle.picClass.pairing (a ≫ g) (c ≫ g) := by
      rw [← h_cls, pairing_comp]
    simp [← h_parallelogram.nsmul_pairing_eq_pairing_nsmul, h_pair, hu, pairing.eq_1, comp_nsmul]

/-- Let `y`, `y'` be objects of the theta family `X` over `V`, `k` an algebraically closed field of
characteristic `l`, `ψ : y ⟶ y'` a linear isogeny with multiplier `r`, and `l ^ f * r = M` with
`M ≠ 0`. Then the reduction `x` of `y'` along `π` followed by the Frobenius `t ↦ t ^ l ^ f` has a
twisted reduction `g : x₀ ⟶ x` of `ψ`, and `g` is an isogeny with multiplier `M`. -/
lemma exists_isTwistedReduction_isIsogeny [IsAlgClosed k] (hπ : Function.Surjective π)
    (hx₀ : x₀.IsPullbackAlong (specMap π) y) (ψ : y.groupScheme ⟶ y'.groupScheme) [IsIsogeny ψ]
    [IsLinear ψ] {r M : ℕ} [NeZero M]
    (hψ_cls : pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass)
    (h_mul : l ^ f * r = M) :
    ∃ (x : ThetaObject X (Spec (CommRingCat.of k)))
      (hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y')
      (g : x₀.groupScheme ⟶ x.groupScheme), IsTwistedReduction hx₀ hx ψ g ∧
        pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass ∧ IsIsogeny g := by
  obtain ⟨x, hx⟩ : ∃ x : ThetaObject X (Spec (CommRingCat.of k)),
      x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y' :=
    y'.exists_isPullbackAlong _
  obtain ⟨g, hg⟩ : ∃ g : x₀.groupScheme ⟶ x.groupScheme, IsTwistedReduction hx₀ hx ψ g :=
    exists_isTwistedReduction hx₀ hx ψ
  have hg_lin : IsLinear g := hg.isLinear
  have hg_cls : pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass := by
    rw [hg.pull_picClass_eq_nsmul hψ_cls, h_mul]
  -- `g` is quasi-finite, since its multiplier is not zero, and surjective, hence an isogeny
  have hg_isog : IsIsogeny g :=
    isIsogeny_of_locallyQuasiFinite g
      (locallyQuasiFinite_of_pull_picClass x₀.isProjEmbedding NeZero.out hg_cls) (hg.surjective hπ)
  exact ⟨x, hx, g, hg, hg_cls, hg_isog⟩

end TwistedReduction

/-- Let `X` be a theta family of the PEL datum `D` of the CM field `E`, and `k` an algebraically
closed field. Let `g`, `g'` be twisted reductions of `ψ`, `ψ'` (`hg`, `hg'`), with `D.β - b` in the
kernel of `𝓞 E → k` and coprime to its conjugate (`hb`, `h_cop`), and `c`, `c'` injective families
of torsion vectors killed by that kernel. If `υ` moves the torsion of the kernel of `ψ` into `c`,
`ψ'` kills `c'`, `(D.β - b) ^ n • υ` kills the kernel of the isogeny `g`, and `c`, `c'` have equal
numbers of sections through each `k`-point (weights `l ^ f`, `l ^ f'`), then `υ • g'` factors
through `g`. -/
lemma IsTwistedReduction.exists_comp_eq_smul [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f f' : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f').comp π)) y₂}
    {ψ : y.groupScheme ⟶ y₁.groupScheme} {ψ' : y.groupScheme ⟶ y₂.groupScheme}
    {g : x₀.groupScheme ⟶ x₁.groupScheme} {g' : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny ψ] [IsIsogeny ψ'] [IsIsogeny g] (hg : IsTwistedReduction hx₀ hx₁ ψ g)
    (hg' : IsTwistedReduction hx₀ hx₂ ψ' g') (e : y.FullLevelStructure) {b : ℤ}
    (hb : D.β - b ∈ RingHom.ker x₀.baseHom) (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ι ι' : Type} {c : ι → AdelicTorsion E D.Index} {c' : ι' → AdelicTorsion E D.Index}
    (hc_inj : Function.Injective c) (hc'_inj : Function.Injective c')
    (hc_mem : ∀ i : ι, c i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    (hc'_mem : ∀ i : ι', c' i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {υ : 𝓞 E} {n : ℕ}
    (h_into : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → υ • s ∈ Set.range c)
    (h_kills : ∀ i : ι', e.torsionPoint (c' i) ≫ ψ' = 0)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g = 0 → (D.β - b) ^ n • υ • u = 0)
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ f * sectionCount e c a = l ^ f' * sectionCount e c' a) :
    ∃ ν : x₁.groupScheme ⟶ x₂.groupScheme, IsAdditive ν ∧ g ≫ ν = υ • g' := by
  have hg'_lin : IsLinear g' := hg'.isLinear
  refine exists_isAdditive_comp_eq_of_isIsogeny g (υ • g') ?_
  intro B inst_ring inst_local inst_alg inst_finite inst_noetherian u hu
  set a : (Over.map (specMap π)).obj (specOver k B) ⟶ y.groupScheme :=
    υ • hx₀.isGroupBaseChange.pointEquiv u with ha
  have ha_killed : (D.β - b) ^ n • a = 0 := by
    simpa [ha] using congrArg hx₀.isGroupBaseChange.pointEquiv (h_killed B u hu)
  obtain ⟨res, -⟩ : ∃ res : B →ₐ[k] k, ⊥ ≤ RingHom.ker res :=
    nullstellensatz_exists_le_ker bot_ne_top
  -- For each family, a power of `θ` is a local equation at `a` for its sections; the exponent is
  -- the number of them through the closed point `a₀` of `a`.
  obtain ⟨θ, -, hθ⟩ : ∃ θ : B, res θ = 0 ∧ ∀ ⦃J : Type⦄ (c : J → AdelicTorsion E D.Index),
      Function.Injective c →
      (∀ i : J, c i ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index)
        (RingHom.ker x₀.baseHom)) →
      IsLocalEquation e c a
        (θ ^ sectionCount e c ((Over.map (specMap π)).map (specOver.map res) ≫ a)) :=
    exists_isLocalEquation_pow_sectionCount e hx₀ hb h_cop n a ha_killed res
  let a₀ : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme :=
    (Over.map (specMap π)).map (specOver.map res) ≫ a
  -- Vanishing along the Frobenius of `B` is vanishing after the twist.
  have hl : (l : B) = 0 := natCast_eq_zero_of_over_charP (B := .of B) (specOver k B).hom
  let : Nontrivial B := res.toRingHom.domain_nontrivial
  let : CharP B l := (CharP.charP_iff_prime_eq_zero Fact.out).2 hl
  have h_along (r : ℕ) {A : Over (Spec (CommRingCat.of V))} [AddObj A]
      (p : (Over.map (specMap π)).obj (specOver k B) ⟶ A) :
      VanishesAlong p (iterateFrobenius B l r) ↔
        (frobeniusTwist π l r).app (specOver k B) ≫ p = 0 := by
    rw [← frobPow_eq_iterateFrobenius hl r]
    exact vanishesAlong_iff _ (comp_absFrobenius r (.mk _) (𝟙 _))
  -- The equation for `c` vanishes after Frobenius, since `g` kills `u`; by `h_count` so does the
  -- equation for `c'`, and then `ψ'` kills `a` after Frobenius.
  have h_frob_zero :
      (frobeniusTwist π l f).app (specOver k B) ≫ hx₀.isGroupBaseChange.pointEquiv u ≫ ψ = 0 := by
    simp [← hg.pointEquiv_comp, hu]
  have h_pow : (θ ^ sectionCount e c a₀) ^ l ^ f = 0 :=
    (hθ c hc_inj hc_mem).map_eq_zero ψ rfl h_into
      ((h_along f (hx₀.isGroupBaseChange.pointEquiv u ≫ ψ)).2 h_frob_zero)
  have h_pow' : (θ ^ sectionCount e c' a₀) ^ l ^ f' = 0 := by
    rwa [← pow_mul, mul_comm, ← h_count, mul_comm, pow_mul]
  have h_frob : (frobeniusTwist π l f').app (specOver k B) ≫ a ≫ ψ' = 0 :=
    (h_along f' _).1 ((hθ c' hc'_inj hc'_mem).vanishesAlong ψ' h_kills h_pow')
  simpa [ha, ← hg'.pointEquiv_comp, ← map_smul, ← ModuleObj.comp_smul] using h_frob

/-- Rigidity for two twisted reductions `g₁ : x₀ ⟶ x₁` and `g₂ : x₀ ⟶ x₂` of maps from `y` that
respect the level points: if they are linear isogenies with multiplier `l ^ n`, `l ^ n` kills the
kernel of `g₂`, `x₁`, `x₂` are rigid with the same map `𝓞 E → k`, `D.β - b` is coprime to its
conjugate (`h_cop`), and `(star D.β - b) ^ n` times each of `g₁`, `g₂` factors through the other,
then `x₂ = x₁`, and some `j : x₂ ⟶ x₁` with `g₂ ≫ j = g₁` respects the maps to the family. -/
lemma IsTwistedReduction.eq_of_conj_pow_smul_factors [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f₁ f₂ n : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f₁).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f₂).comp π)) y₂}
    {ψ₁ : y.groupScheme ⟶ y₁.groupScheme} {ψ₂ : y.groupScheme ⟶ y₂.groupScheme}
    {g₁ : x₀.groupScheme ⟶ x₁.groupScheme} {g₂ : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny g₁] [IsIsogeny g₂] [IsLinear g₁] [IsLinear g₂]
    (hg₁ : IsTwistedReduction hx₀ hx₁ ψ₁ g₁) (hg₂ : IsTwistedReduction hx₀ hx₂ ψ₂ g₂)
    (e : y.FullLevelStructure) (e₁ : y₁.FullLevelStructure) (e₂ : y₂.FullLevelStructure)
    (h_level₁ : ∀ s ∈ D.levelTorsion, e.torsionPoint s ≫ ψ₁ = e₁.torsionPoint s)
    (h_level₂ : ∀ s ∈ D.levelTorsion, e.torsionPoint s ≫ ψ₂ = e₂.torsionPoint s)
    (h_rigid₁ : x₁.HasSpanningCoords) (h_rigid₂ : x₂.HasSpanningCoords)
    (hg₁_cls : pull g₁.left x₁.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (hg₂_cls : pull g₂.left x₂.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (h_killed₂ : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g₂ = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    (h_base : x₂.baseHom = x₁.baseHom) {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ν : x₁.groupScheme ⟶ x₂.groupScheme} (hν : g₁ ≫ ν = (star D.β - b) ^ n • g₂)
    {ν' : x₂.groupScheme ⟶ x₁.groupScheme} [IsAdditive ν']
    (hν' : g₂ ≫ ν' = (star D.β - b) ^ n • g₁) :
    ∃ j : x₂.groupScheme ⟶ x₁.groupScheme,
      g₂ ≫ j = g₁ ∧ x₂ = x₁ ∧ j.left ≫ x₁.toFamily.left = x₂.toFamily.left := by
  obtain ⟨j, hj_add, hj⟩ :=
    exists_factor_of_conj_pow_smul_factors h_cop h_rigid₁ hg₁_cls hg₂_cls h_killed₂ hν hν'
  -- `j` respects the level points, so rigidity applies
  have hj_level (s : D.levelTorsion) : x₂.levelPoints s ≫ j = x₁.levelPoints s := by
    simp [hx₁.levelPoints_eq_pullSection, hx₂.levelPoints_eq_pullSection, e₁.levelPoints_eq,
      e₂.levelPoints_eq, ← hg₁.pullSection_comp, ← hg₂.pullSection_comp, hj, ← h_level₁,
      ← h_level₂]
  exact ⟨j, hj, eq_of_comp_eq_of_pull_picClass_eq h_rigid₂ hg₁_cls hg₂_cls h_base hj hj_level⟩

end Existence.Variety
end CongruenceStep
