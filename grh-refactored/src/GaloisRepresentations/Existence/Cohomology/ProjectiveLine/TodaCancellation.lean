module

public import GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ZeroLocusCohomology
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.KummerTateAction
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ProjectiveLineFormula
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# Cancellation in a pair of Toda triangles

Use the exactness of two triangles to transfer bijectivity and then apply it to the relevant pushout.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

/-!
## Squares, a criterion for the line formula, and the tilted theory

`Existence.Variety.TotalH` is total Ext with Yoneda product `Existence.Variety.TotalH.comp` in diagrammatic
order; `Existence.Variety.TorsionCoeff.mulClass` is the product with a class valued in the Tate module,
and `Existence.Variety.sliceEquiv` passes from S ⊗ ℤ[X] to S over the category of points of X.
-/

section TiltedLineFormula

set_option backward.isDefEq.respectTransparency false

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory Limits Abelian TotalH PerfectLine projLine Finsupp
open ShortComplex (exact_cokernel ShortExact)
open Function hiding comp comp_id comp_assoc

variable {C : Type 1} [Category.{0} C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}

/-- Let `B → W → I → B` (maps `a`, `b`, `c`) and `I → P → K → I` (maps `d`, `e`, `f`) be two
triangles of additive groups that meet at `I`. The hypothesis `h_first` says that the first is exact
at `W`, `I` and `B`, and `h_second` that the second is exact at `P`, `K` and `I`. If the path
`d ∘ b` from `W` to `P` is bijective, then so is the path `c ∘ f` from `K` to `B`. -/
lemma TotalH.bijective_of_two_triangles {K P I W B : Type*} [AddGroup K] [AddGroup P]
    [AddGroup I] [AddGroup W] [AddGroup B] {a : B → W} {b : W →+ I} {c : I →+ B} {d : I →+ P}
    {e : P → K} {f : K →+ I} (h_first : Exact a b ∧ Exact b c ∧ Exact c a)
    (h_second : Exact d e ∧ Exact e f ∧ Exact f d) (h_bij : Bijective (d.comp b)) :
    Bijective (c.comp f) := by
  obtain ⟨hab, hbc, hca⟩ := h_first
  obtain ⟨hde, hef, hfd⟩ := h_second
  obtain ⟨h_inj, h_surj⟩ := h_bij
  -- As `d ∘ b` is onto, `d` is onto, so `e = 0` and `f` is injective; as `d ∘ b` is injective,
  -- `a = 0` and `c` is onto.
  have h_e_zero (p : P) : e p = 0 := by
    obtain ⟨w, rfl⟩ := h_surj p
    exact (hde (d (b w))).2 ⟨b w, rfl⟩
  have h_zero_of_db (w : W) (hw : d (b w) = 0) : w = 0 := (injective_iff_map_eq_zero _).1 h_inj w hw
  constructor
  · -- If `c (f x) = 0` then `f x = b w` with `d (b w) = d (f x) = 0`; so `w = 0` and `f x = 0`.
    refine (injective_iff_map_eq_zero (c.comp f)).2 fun x hx ↦ ?_
    obtain ⟨w, hw⟩ : ∃ w : W, b w = f x := (hbc (f x)).1 hx
    obtain rfl : w = 0 := h_zero_of_db w (by rw [hw, hfd.apply_apply_eq_zero x])
    obtain ⟨p, rfl⟩ := (hef x).1 (by rw [← hw, map_zero])
    exact h_e_zero p
  · -- Write `y = c r` and correct `r` by some `b w` so that it lies in the kernel of `d`.
    intro y
    obtain ⟨r, rfl⟩ : ∃ r : I, c r = y :=
      (hca y).1 (h_zero_of_db (a y) (by rw [hab.apply_apply_eq_zero y, map_zero]))
    obtain ⟨w, hw⟩ : ∃ w : W, d (b w) = d r := h_surj (d r)
    obtain ⟨x, hx⟩ : ∃ x : K, f x = r - b w := (hfd (r - b w)).1 (by simp [hw])
    exact ⟨x, by simp [hx, hbc.apply_apply_eq_zero]⟩

/-- Fix `i : W' ⟶ W`, `δ : W ⟶ W`, `q : W ⟶ X`, a class `η ∈ Ext²(X, Y)` and `ε : Z₀ ⟶ Y`.
The maps `j : B ⟶ X`, `y : Z₀ ⟶ K` and the class `ω ∈ Ext(B, K)` cancel `η` if `j` has a lifting
property and, after any exact functor `Φ` that makes the cokernel of `i` acyclic for a
coefficient `F`, the product with `ω` is onto and `j^* (η m)` determines `ε^* m`. -/
structure IsTodaCancellation {X Y B K : AbFunctor C} (i : W' ⟶ W) (δ : W ⟶ W) (q : W ⟶ X)
    (η : H X Y 2) (ε : Z₀ ⟶ Y) (j : B ⟶ X) (y : Z₀ ⟶ K) (ω : TotalH B K) : Prop where
  /-- If `g` kills `i` and `δ` and `g ≫ r = q ≫ s`, then `j ≫ s` lifts along `r`. -/
  exists_lift {Q R : AbFunctor C} (g : W ⟶ Q) (r : Q ⟶ R) (s : X ⟶ R) (hi : i ≫ g = 0)
    (hδ : δ ≫ g = 0) (hr : g ≫ r = q ≫ s) : ∃ t : B ⟶ Q, t ≫ r = j ≫ s
  /-- After `Φ`, if `j^* (η m) = ω s`, then `ε^* m = y^* s`. -/
  pullback_eq {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
    {F : AbFunctor E} (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n))
    (m : TotalH (Φ Y) F) (s : TotalH (Φ K) F)
    (h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ η.toTotalH) m) = comp (TotalH.map Φ ω) s) :
    pullbackAlong (Φ.map ε) m = pullbackAlong (Φ.map y) s
  /-- After `Φ`, the product `s ↦ ω s` is onto. -/
  surjective {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
    {F : AbFunctor E} (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) :
    Surjective (comp (F := F) (TotalH.map Φ ω))

/-- After `Φ`, if `j^* (η m) = ω s`, then `ε^* m` and `y^* s` have the same pull-back along
every `τ`. -/
lemma IsTodaCancellation.pullbackAlong_comp_map_eq {X Y B K : AbFunctor C} {i : W' ⟶ W} {δ : W ⟶ W}
    {q : W ⟶ X} {η : H X Y 2} {ε : Z₀ ⟶ Y} {j : B ⟶ X} {y : Z₀ ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation i δ q η ε j y ω) {E : Type 1} [Category.{0} E]
    (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ] {F N : AbFunctor E}
    (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) (τ : N ⟶ Φ Z₀)
    (m : TotalH (Φ Y) F) (s : TotalH (Φ K) F)
    (h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ η.toTotalH) m) = comp (TotalH.map Φ ω) s) :
    pullbackAlong (τ ≫ Φ.map ε) m = pullbackAlong (τ ≫ Φ.map y) s := by
  rw [← pullbackAlong_pullbackAlong, ← pullbackAlong_pullbackAlong,
    h_toda.pullback_eq Φ h_acyclic m s h_eq]

/-- Let `δ' ≫ i = i ≫ δ` with `i` a monomorphism, and let `Φ` be an exact functor after which the
cokernel of `i` has no Ext into `F` in any degree. Then `Φ` of the map `(i, δ)` out of the
pushout of `δ'` and `i` is an equivalence for `F`: it induces bijections on `Ext(–, F)`. -/
lemma isCohomEquiv_pushout_desc {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'} {δ : W ⟶ W}
    (h_comm : δ' ≫ i = i ≫ δ) {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E)
    [IsExactFunctor Φ] {F : AbFunctor E}
    (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) :
    IsCohomEquiv F (Φ.map (pushout.desc i δ h_comm)) := by
  -- `i` and `pushout.inl` have the same acyclic cokernel, so both are equivalences, and
  -- `pushout.inl` followed by `(i, δ)` is `i`.
  have h_eqv {M N : AbFunctor C} (g : M ⟶ N) [Mono g]
      (hg : ∀ k : ℕ, Subsingleton (H (Φ (cokernel g)) F k)) : IsCohomEquiv F (Φ.map g) :=
    (isCohomEquiv_iff_subsingleton (.map ⟨exact_cokernel g⟩ Φ)).2 hg
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  let e := cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w
  have h_iso : IsIso e := isIso_cokernel_map_of_isPushout h_sq
  have h_inl : IsCohomEquiv F (Φ.map (pushout.inl δ' i)) :=
    h_eqv (pushout.inl δ' i) fun k ↦
      (IsCohomEquiv.of_isIso (Φ.map (inv e)) k).surjective.subsingleton
  refine h_inl.comp_iff.1 ?_
  rw [← Φ.map_comp, pushout.inl_desc]
  exact h_eqv i h_acyclic


-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
/-- Lemma on squares, for short exact `S`, `T`: let `i` be mono with `δ' ≫ i = i ≫ δ`, `z ≫ δ = 0`,
`f : W ⟶ S.X₂` with `δ ≫ f = 0` and `i ≫ f = α₁ ≫ S.f`, and `α` with `α ≫ T.g = α₁ ≫ n` and
`δ' ≫ α = i ≫ κ ≫ T.f`. Let `η` be the extension class of `S` times that of `T` pulled back along
`n`, and set `q = f ≫ S.g` and `ε = z ≫ κ`. Then there are `j : B ⟶ S.X₃`, `y : Z₀ ⟶ K` and
`ω ∈ Ext(B, K)` that cancel `η` (`Existence.Variety.IsTodaCancellation`): `j` has the lifting property,
and after any exact functor that makes `coker i` acyclic for a coefficient F, the product with `ω`
is onto and `j^*(η m)` determines `ε^* m`. -/
lemma exists_isTodaCancellation {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'} {δ : W ⟶ W}
    (h_comm : δ' ≫ i = i ≫ δ) (z : Z₀ ⟶ W) (hz : z ≫ δ = 0) (hS : S.ShortExact) (hT : T.ShortExact)
    (f : W ⟶ S.X₂) (α : W' ⟶ T.X₂) (κ : W ⟶ T.X₁) (n : S.X₁ ⟶ T.X₃) (α₁ : W' ⟶ S.X₁)
    (hα₁ : α₁ ≫ S.f = i ≫ f) (hδf : δ ≫ f = 0) (hα : δ' ≫ α = i ≫ κ ≫ T.f) (hn : α₁ ≫ n = α ≫ T.g) :
    ∃ (B K : AbFunctor C) (j : B ⟶ S.X₃) (y : Z₀ ⟶ K) (ω : TotalH B K),
      IsTodaCancellation i δ (f ≫ S.g) (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl)
        (z ≫ κ) j y ω := by
  -- Let `σ` be the map `(i, δ)` out of the pushout `P` of `δ'` and `i`. Then `ω` is the class
  -- of `0 → ker σ → P → W → coker → 0`, the product of the classes of its halves `c₁`, `c₂`.
  let σ : pushout δ' i ⟶ W := pushout.desc i δ h_comm
  let ι : Abelian.coimage σ ⟶ W := Abelian.factorThruCoimage σ
  have c₁ : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    ShortExact.mk (exact_cokernel ι)
  have c₂ : (ShortComplex.mk (kernel.ι σ) (cokernel.π (kernel.ι σ))
      (cokernel.condition (kernel.ι σ))).ShortExact :=
    ShortExact.mk (exact_cokernel (kernel.ι σ))
  let ω : TotalH (cokernel ι) (kernel σ) := comp c₁.extClass.toTotalH c₂.extClass.toTotalH
  have := hS.mono_f
  have := hT.mono_f
  -- `f` maps `c₁` to `S`: it restricts to `β` on the coimage of `σ` and induces `j` on the
  -- cokernel.
  have hδα₁ : δ' ≫ α₁ = i ≫ 0 := by simp [← cancel_mono S.f, reassoc_of% h_comm, hα₁, hδf]
  have h_square :
      CommSq (pushout.desc α₁ 0 hδα₁) (cokernel.π (kernel.ι σ)) S.f (ι ≫ f) :=
    ⟨by ext1 <;> simp [ι, σ, hα₁, hδf]⟩
  let β : Abelian.coimage σ ⟶ S.X₁ := h_square.lift
  have hβ : cokernel.π (kernel.ι σ) ≫ β = pushout.desc α₁ 0 hδα₁ := h_square.fac_left
  have hβf : β ≫ S.f = ι ≫ f := h_square.fac_right
  let j : cokernel ι ⟶ S.X₃ := cokernel.desc ι (f ≫ S.g) (by simp [← reassoc_of% hβf])
  -- `τ = (α, κ ≫ T.f)` maps `c₂` to `T`: it lies over `β ≫ n` and restricts to `u` on the kernel.
  let τ : pushout δ' i ⟶ T.X₂ := pushout.desc α (κ ≫ T.f) hα
  have hτ : τ ≫ T.g = cokernel.π (kernel.ι σ) ≫ β ≫ n := by
    ext1 <;> simp [τ, hn, reassoc_of% hβ]
  obtain ⟨u, hu⟩ : ∃ u : kernel σ ⟶ T.X₁, u ≫ T.f = kernel.ι σ ≫ τ :=
    hT.exact.lift' (kernel.ι σ ≫ τ) (by simp [hτ])
  let y : Z₀ ⟶ kernel σ := kernel.lift σ (z ≫ pushout.inr δ' i) (by simp [σ, hz])
  have hyu : y ≫ u = z ≫ κ := by simp [← cancel_mono T.f, y, τ, hu]
  -- Naturality of the classes of `c₁` and `c₂` gives `j^* η = ω u`.
  have h_nat₁ : c₁.extClass.comp (Ext.mk₀ β) (add_zero 1) =
      (Ext.mk₀ j).comp hS.extClass (zero_add 1) :=
    c₁.extClass_naturality hS ⟨β, f, j, hβf, (cokernel.π_desc ..).symm⟩
  have h_nat₂ : c₂.extClass.comp (Ext.mk₀ u) (add_zero 1) =
      (Ext.mk₀ (β ≫ n)).comp hT.extClass (zero_add 1) :=
    c₂.extClass_naturality hT ⟨u, τ, β ≫ n, hu, hτ⟩
  -- The product with `ω` is bijective because `σ` is an equivalence for `F`.
  have h_bij {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
      {F : AbFunctor E} (h_acyclic : ∀ k : ℕ, Subsingleton (H (Φ (cokernel i)) F k)) :
      Bijective (comp (F := F) (TotalH.map Φ ω)) := by
    have hσ : Bijective (pullbackAlong (G := F) (Φ.map (cokernel.π (kernel.ι σ)) ≫ Φ.map ι)) := by
      rw [← Φ.map_comp, Abelian.coimage.fac]
      exact (isCohomEquiv_pushout_desc h_comm Φ h_acyclic).bijective_pullbackAlong
    have hσ_comp : Bijective ((pullbackAlong (G := F) (Φ.map (cokernel.π (kernel.ι σ)))).comp
        (pullbackAlong (Φ.map ι))) := by
      simpa only [AddMonoidHom.coe_comp, Function.comp_def, pullbackAlong_pullbackAlong] using hσ
    -- The connecting maps of the two image sequences compose to a bijection.
    have h_tri := bijective_of_two_triangles (exact_triangle (c₁.map_of_exact Φ) F)
      (exact_triangle (c₂.map_of_exact Φ) F) hσ_comp
    -- `using!`: the image of an extension class under `Φ` is the class of the image sequence only
    -- up to unfolding `ShortComplex.map` (`Ext.mapExactFunctor_extClass`).
    simpa [ω, funext (map_comp_assoc _), Ext.mapExactFunctor_extClass] using! h_tri
  have h_class : comp ω (homClass u) =
      comp (homClass j) (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl).toTotalH := by
    simp [ω, j, H.map, h_nat₂, ← Ext.comp_assoc (h₁₂ := zero_add 1), comp_of, ← h_nat₁]
  refine ⟨_, _, j, y, ω, ⟨?_, ?_, ?_⟩⟩
  · -- `e` kills the image of `σ`, so it factors through the cokernel.
    intro Q R e r s hi hδ hr
    have h_ι_e : ι ≫ e = 0 := by
      refine coequalizer.hom_ext ?_
      ext1 <;> simp [ι, σ, hi, hδ]
    exact ⟨cokernel.desc ι e h_ι_e, coequalizer.hom_ext (by simp [j, hr])⟩
  · -- Cancel `ω` in `j^* (η m) = ω s` to get `s = u^* m`, then `ε = y ≫ u`.
    intro E _ Φ _ F h_acyclic m s hs
    have h_nat : comp (TotalH.map Φ ω) (homClass (Φ.map u)) = pullbackAlong (Φ.map j)
        (TotalH.map Φ (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl).toTotalH) := by
      simpa only [TotalH.map_comp, map_homClass] using congr(TotalH.map Φ $h_class)
    have hs_eq : pullbackAlong (Φ.map u) m = s :=
      (h_bij Φ h_acyclic).1 ((comp_assoc_of_sq h_nat m).trans hs)
    rw [← hs_eq, pullbackAlong_pullbackAlong, ← Φ.map_comp, hyu]
  · exact fun Φ _ _ h_acyclic ↦ (h_bij Φ h_acyclic).2

end Existence.Variety
end TiltedLineFormula
