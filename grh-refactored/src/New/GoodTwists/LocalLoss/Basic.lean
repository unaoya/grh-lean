module

public import Lib.GaloisRep.Main.SelmerModules
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.NumberTheory.PadicLimitsValuation
public import New.Setting.AdmissibleData
public import New.ThetaFunction.SpaceTheta.ResolutionProducts -- shake: keep

/-!
# Crystalline relations and local embeddings

For an embedding `e : E → ℚ̄_ℓ` and `g : New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. The sign `New.Selmer.cmSign σ`
records whether the CM type chooses the embedding `σ`.

## Main definitions and results

* `New.Selmer.crystallineLoss`: the valuation of a factorial times a product near the weight.
* `New.Selmer.ribetCocycles.graphSubrepresentation_spec`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

variable {E : Type*} [Field E] in
open scoped Classical in
/-- The sign of a complex embedding σ of E: 1 if σ is the embedding the CM type chooses at its
place, and −1 otherwise. -/
def cmSign [c : PlaceEmbedding E] (σ : E →+* ℂ) : ℤˣ :=
  if σ = c.Φ (NumberField.InfinitePlace.mk σ) then 1 else -1

variable {E : Type*} [Field E] in
/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, for e: E → ℚ̄_ℓ and g in G_ℓ. -/
def complexEmbeddingOf {ℓ : ℕ} [Fact ℓ.Prime] [PadicIso ℓ] (e : E →+* PadicAlgCl ℓ) (g : Gp ℓ) :
    E →+* ℂ :=
  ιℓ.symm.toRingHom.comp (g⁻¹.toRingHom.comp (α := E) e)

/-- The factorial and the product over the weight interval whose valuations bound the
crystalline loss. The interval contains the integers `k` with `b - 30h³ < k ≤ b + 30h³`. -/
def crystallineLossInteger (h b : ℕ) : ℕ :=
  (2 * b).factorial * (∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3

/-- The crystalline loss at `p` is the `p`-adic valuation of `crystallineLossInteger h b`. -/
@[irreducible]
def crystallineLoss (h b p : ℕ) : ℕ :=
  padicValNat p (crystallineLossInteger h b)

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

section CocyclesAndSummands

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

section Cocycles

variable {O X G σ d : Type*} [CommRing O] [Group G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

/-- The cocycles `c : G → B ^ d` for `ρ`, with values in any `O`-module `B`, that obey the linear
relations among the families `(u x g - 1)_x`: for finitely supported `θ : G → O`, if
`∑ θ g • (u x g - 1) = 0` for all `x`, then `∑ θ g • c g = 0`. -/
def ribetCocyclesIn (B : Type*) [AddCommGroup B] [Module O B] : Submodule O (G → d → B) where
  carrier := {c ∈ obeying (cocycleRelations ρ) B | ∀ θ : G →₀ O,
    linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro c c' ⟨h_coc, h_rel⟩ ⟨h_coc', h_rel'⟩
    refine ⟨add_mem h_coc h_coc', fun θ hθ ↦ ?_⟩
    simpa [h_rel θ hθ, h_rel' θ hθ] using (bilinearCombination O O).map_add₂ c c' θ
  smul_mem' := by
    rintro s c ⟨h_coc, h_rel⟩
    refine ⟨smul_mem _ s h_coc, fun θ hθ ↦ ?_⟩
    exact ((bilinearCombination O O).map_smul₂ s c θ).trans (smul_eq_zero_of_right s (h_rel θ hθ))

/-- The cocycles `c : G → (O / a) ^ d` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x`: the case `B = O / a` of `ribetCocyclesIn`. -/
abbrev ribetCocycles (a : O) : Submodule O (G → d → QuotSpan a) :=
  ribetCocyclesIn u ρ (QuotSpan a)

variable {u ρ} in
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

/-- The Artin–Rees lemma supplies a stabilization index for the matrix differences. -/
lemma exists_graphStabilizationIndex [Finite X] [IsNoetherianRing O] (a : O) :
    let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
    ∃ k : ℕ, ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
      a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range) := by
  intro L
  simpa only [span_singleton_pow, ideal_span_singleton_smul] using
    (span {a}).exists_pow_inf_eq_pow_smul L.range

/-- The graph map takes a formal linear combination of group elements and adds the prescribed
multiple of a matrix family. -/
noncomputable def ribetCocycles.graphMap (a : O) (e : ℕ) (c : G → d → QuotSpan a) :
    (G →₀ O) × (X → Matrix σ σ O) →ₗ[O] (X → Matrix σ σ O) × (d → QuotSpan a) :=
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  (L.prod C).coprod (a ^ e • inl O (X → Matrix σ σ O) (d → QuotSpan a))

/-- The image of the graph map is stable under the product representation. -/
noncomputable def ribetCocycles.graphSubrepresentation {a : O} (e : ℕ) {c : G → d → QuotSpan a}
    (hc : c ∈ ribetCocycles u ρ a) :
    Subrepresentation ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod
      (actionRep O (d → QuotSpan a) ρ)) :=
  let N := graphMap u a e c
  have h_coc := (mem_ribetCocycles.1 hc).1
  let shift (g : G) : End O ((G →₀ O) × (X → Matrix σ σ O)) :=
    prodMap (lsum O fun h ↦ lsingle (g * h) - lsingle g) (mulLeft O fun x ↦ u x g)
  have h_shift (g : G) :
      ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod (actionRep O (d → QuotSpan a) ρ)) g
        ∘ₗ N = N ∘ₗ shift g := by
    ext <;> simp [N, graphMap, shift, h_coc, mul_sub]
  ⟨N.range, by
    rintro g _ ⟨z, rfl⟩
    exact ⟨shift g z, (LinearMap.congr_fun (h_shift g) z).symm⟩⟩

/-- If the Artin–Rees intersections stabilize at `k`, the graph at `k + 1` is determined
by the matrix component and contains every prescribed pair. -/
lemma ribetCocycles.graphSubrepresentation_spec [Finite X] [IsNoetherianRing O] {a : O}
    {c : G → d → QuotSpan a} (hc : c ∈ ribetCocycles u ρ a) {k : ℕ}
    (hk : let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
      ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
        a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range)) :
    let Y := graphSubrepresentation u ρ (k + 1) hc
    Function.Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧
    ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ (k + 1) • v, c g) ∈ Y := by
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  let N := graphMap u a (k + 1) c
  have h_ker : ∀ θ : G →₀ O, L θ = 0 → C θ = 0 := (mem_ribetCocycles.1 hc).2
  change Function.Injective (fun y : N.range ↦ y.val.fst) ∧
    ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ (k + 1) • v, c g) ∈ N.range
  refine ⟨?_, fun g v ↦ ?_⟩
  · -- a point `N (θ, v)` of `Y` with first component zero is zero
    refine (injective_iff_map_eq_zero
      (domRestrict (fst O (X → Matrix σ σ O) (d → QuotSpan a)) N.range)).2 ?_
    rintro ⟨_, ⟨θ, v⟩, rfl⟩ (h_fst : (N (θ, v)).fst = 0)
    have hv : L θ = a ^ (k + 1) • -v := by simpa [N, graphMap, add_eq_zero_iff_eq_neg] using h_fst
    -- by `hk`, `L θ = L (a • η)` for some `η`; so `C θ = a • C η = 0`
    have h_mem : L θ ∈ a ^ (k + 1) • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range :=
      ⟨⟨-v, Submodule.mem_top, hv.symm⟩, L.mem_range_self θ⟩
    rw [hk (k + 1) k.le_succ] at h_mem
    obtain ⟨w, ⟨-, η, hw : L η = w⟩, hη : a ^ (k + 1 - k) • w = L θ⟩ := h_mem
    have h_aη : a • C η = 0 := funext fun i : d ↦ smul_quot_eq_zero_of_dvd dvd_rfl (C η i)
    have h_snd : C θ = 0 := by simpa [h_aη] using h_ker (a • η - θ) (by simp [← hη, hw])
    exact Subtype.ext (Prod.ext h_fst (by simpa [N, graphMap, L, C] using h_snd))
  · exact ⟨(.single g 1, v), by simp [N, graphMap]⟩

end Cocycles

/-- The index sets of the summands of a lift: `r` for the main summand, and one point for each of
the `t` characters, which are `1 × 1` summands. -/
def SummandCoordIndex (r : Type) {t : ℕ} : Option (Fin t) → Type
  | none => r
  | .some _ => Unit

/-- Each index set `SummandCoordIndex r i` is finite if `r` is. -/
instance {r : Type} [inst : Fintype r] {t : ℕ} :
    ∀ i : Option (Fin t), Fintype (SummandCoordIndex r i)
  | none => inst
  | .some _ => PUnit.fintype

/-- Each index set `SummandCoordIndex r i` has decidable equality if `r` has. -/
instance {r : Type} [inst : DecidableEq r] {t : ℕ} :
    ∀ i : Option (Fin t), DecidableEq (SummandCoordIndex r i)
  | none => inst
  | .some _ => instDecidableEqPUnit

variable {d : Type} [Fintype d] [DecidableEq d] {t ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
  [EmbeddedNumberField E] {O : CoeffRing ℓ} (T : Gal(Ω/E) →* Matrix d d O)

/-- The summands of a lift: `T` on the main summand, and on the summand of `e : Fin t` the Tate
twist `O(-e)`, the `e`-th power of the inverse cyclotomic character. -/
def summandRep : ∀ i : Option (Fin t), Gal(Ω/E) →* Matrix (SummandCoordIndex d i)
  (SummandCoordIndex d i) O
  | none => T
  | Option.some e => tateTwist ℓ E O e

end CocyclesAndSummands

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

section CrystallineConditions

variable (ℓ : ℕ) [ThePrime ℓ] {n : Type*} [Fintype n] [DecidableEq n]
  (E : Type) [Field E] [CMFieldWithRoot5040 E] (v : placesDividing E ℓ) {O : CoeffRing ℓ}

/-- A chosen embedding Ω → ℚ̄_ℓ that induces the chosen place of Ω above v, together with the
homomorphism to Gal(ℚ̄_ℓ over ℚ_ℓ) from the decomposition group of that place that goes with it in
the sense of `New.GaloisRep.InducesPlace`. -/
instance localChart : GaloisRep.PadicPlaceEmbedding E (placeOver v.1) ℓ :=
  -- An embedding of `Ω` into `PadicAlgCl ℓ` induces the place, which lies above `ℓ`; it gives the
  -- open embedding of the decomposition group. Both chosen maps are read off the type of `loc`.
  have loc :=
    (exists_inducesPlace E _
      (exists_comap_intQpBar_eq
        (v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 v.2)).choose_spec).choose_spec
  { isOpen_range := ⟨loc.2.1.2⟩, inducesPlace := loc, .. }

variable {ℓ E} (u : Gal(Ω/E) →* Matrix n n O)

/-- For g in Gal(ℚ̄_ℓ over ℚ_ℓ), the embedding of the coefficient ring O in ℂ_ℓ sending x to
g(x). -/
def coefficientEmbedding (O : CoeffRing ℓ) (g : Gp ℓ) : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] :=
  IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]
    |>.comp (g.toAlgHom.restrictScalars ℤ_[ℓ])
    |>.comp O.val.val

/-- The O-module Z_f at v: crystalline cocycles (`New.Period.crysCocycles`) of the decomposition
group of the chosen place above v, with values in O^n acted on through u. -/
def crysCocyclesAt : Submodule O (decompGroup Gal(Ω/E) (placeOver v.val) → n → ↑O) :=
  Period.crysCocycles
    (actionRep O (n → ↑O) (u.comp (decompGroup Gal(Ω/E) (placeOver v.val)).subtype))

/-- The linear relations that hold on the crystalline cocycles `New.Selmer.crysCocyclesAt v u` for
some v above ℓ, extended by zero from the decomposition group to relations on functions on
Gal(Ω/E). -/
def crysRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ v : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (crysCocyclesAt v u)

/-- The crystalline colength of the summand `u` modulo `ℓ ^ M`, with respect to a family `w` of
matrix representations of Gal(Ω/E): the length of the module of cocycles for `u` with values in
`(O/ℓ^M)^n` that obey every linear relation among the `(w x g - 1)_x` (`New.Selmer.ribetCocycles`),
modulo those that also obey the relations `New.Selmer.crysRelations u` of the crystalline cocycles
above `ℓ`. -/
abbrev crystallineColength {X σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : X → Gal(Ω/E) →* Matrix σ σ O) (M : ℕ) : ℕ∞ :=
  relLength (ribetCocycles w u (ℓ ^ M)) (obeying (crysRelations u) (QuotSpan ((ℓ : ↑O) ^ M)))

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, `O` the ring of integers of a finite Galois extension of `ℚ_ℓ` in `ℚ̄_ℓ`, and `u` a matrix
representation of `Gal(Ω/E)` over `O`. A function `c : Gal(Ω/E) → (O/a)^n` obeys the relations
`New.Selmer.crysRelations u` if and only if, for every place `v` of `E` above `ℓ`, its restriction
to the decomposition group of the chosen place over `v` obeys every linear relation
(`New.relationsOn`) that holds on the crystalline cocycles `New.Selmer.crysCocyclesAt v u`. -/
lemma obeying_crysRelations (u : Gal(Ω/E) →* Matrix n n O) {a : ↑O} :
    obeying (crysRelations u) (QuotSpan a) =
      ⨅ v : placesDividing E ℓ, (obeying (relationsOn (crysCocyclesAt v u)) (QuotSpan a)).comap
        (LinearMap.funLeft O (n → QuotSpan a) (↑)) := by
  ext c
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [crysRelations, obeying, forall_comm (α := _ →₀ _), LinearMap.funLeft, Function.comp_def]

end CrystallineConditions

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

section LocalEmbeddings

open Period IsAlgClosed GaloisRep Set Algebra.IsAlgebraic Setoid QuotientGroup

variable {ℓ : ℕ} [ThePrime ℓ] {E Γ : Type _} [Field E] [Group Γ] [TopologicalSpace Γ]
  {e : E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ}

/-- Every `ℤ_ℓ`-algebra map `O → ℂ_ℓ` is the restriction of an element of `Gp ℓ`, the Galois
group of `ℚ̄_ℓ` over `ℚ_ℓ`: it equals `coefficientEmbedding O g` for some `g`. -/
lemma coefficientEmbedding_surjective {O : CoeffRing ℓ} : (coefficientEmbedding O).Surjective := by
  intro γ
  -- Extend `γ` to an embedding `φ` of the algebraic extension `PadicAlgCl ℓ` of `O` in the
  -- algebraically closed field `ℂ_[ℓ]`; every such embedding comes from an element of `Gp ℓ`.
  let : Algebra O ℂ_[ℓ] := γ.toAlgebra
  have : Algebra.IsAlgebraic O (PadicAlgCl ℓ) := (isAlgebraic_iff_top ℤ_[ℓ] O).1 inferInstance
  have : Module.IsTorsionFree O ℂ_[ℓ] := (faithfulSMul_tower_top ℤ_[ℓ] O ℂ_[ℓ]).to_isTorsionFree
  let φ : PadicAlgCl ℓ →ₐ[O] ℂ_[ℓ] := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_gp_eq_algHom (φ.restrictScalars ℤ_[ℓ])
  refine ⟨g, AlgHom.ext fun x ↦ ?_⟩
  calc coefficientEmbedding O g x = φ x := (hg x).symm
    _ = γ x := φ.commutes x

/-- Let `emb` be an embedding `Ω → ℚ̄_ℓ` that induces the place `A` of `Ω`, with its map
`emb.toGp` from the decomposition group of `A` to `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. An element `g` of this
group acts on `O` through the Tate twist `tateTwist ℓ E O c`, the `c`-th power of the inverse
cyclotomic character, as the power `-c` of the local cyclotomic character at `emb.toGp g`. -/
lemma tateTwist_smul [CMFieldWithRoot5040 E] {O : CoeffRing ℓ} {A : ClosurePlace}
    {emb : PadicPlaceEmbedding E A ℓ} (c : ℕ) (g : decompGroup Gal(Ω/E) A) (x : Unit → ↑O) :
    tateTwist ℓ E O c g.val • x = cyclotomicGp (emb.toGp g) ^ (-c : ℤ) • x := by
  simp [funext_iff, emb.cyclotomicGp_eq_cyclotomicChar, tateTwist, cyclotomicInv, Units.smul_def,
    Algebra.smul_def]

variable [PadicIso ℓ]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise (`IsCompletionGroup e j`). Then `g` and `g'` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e` if and only if `g * g'⁻¹` is in the image of `j`. -/
lemma IsCompletionGroup.complexEmbeddingOf_eq_iff (hj : IsCompletionGroup e j) {g g' : Gp ℓ} :
    complexEmbeddingOf e g = complexEmbeddingOf e g' ↔ g * g'⁻¹ ∈ j.range := by
  have h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : E, g (e x) = e x := hj.2
  -- the left side says that `g⁻¹` and `g'⁻¹` agree on `e E`, the right that `g * g'⁻¹` fixes it
  simp [complexEmbeddingOf, g.symm_apply_eq, eq_comm, RingHom.ext_iff, h_range]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise. The index of this image is the number of distinct complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`, for `g` in `Gp ℓ`. -/
lemma IsCompletionGroup.index_eq_card_range (hj : IsCompletionGroup e j) :
    j.range.index = Nat.card (range (complexEmbeddingOf e)) := by
  -- Two elements give the same embedding iff their inverses lie in one coset of `j.range`.
  have h_left (g g' : Gp ℓ) : leftRel j.range g g' ↔ ker (complexEmbeddingOf e) g⁻¹ g'⁻¹ := by
    simp [hj.complexEmbeddingOf_eq_iff, leftRel_eq]
  exact Nat.card_congr
    ((Quotient.congr (Equiv.inv (Gp ℓ)) h_left).trans
      (quotientKerEquivRange (complexEmbeddingOf e)))

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, and `ι : ℂ ≃ ℚ̄_ℓ` the isomorphism fixed by `PadicIso ℓ`. Let `v` and `w` be places of `E`
above the prime `ℓ`, and `e_v`, `e_w` the restrictions to `E` of the embeddings `Ω → ℚ̄_ℓ` of their
charts `localChart`. If `ι⁻¹ ∘ g⁻¹ ∘ e_v = ι⁻¹ ∘ g'⁻¹ ∘ e_w` for some `g` and `g'` in
`Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, then `v = w`: a complex embedding determines its place above `ℓ`. -/
lemma eq_of_complexEmbeddingOf_localChart_eq [CMFieldWithRoot5040 E] {v w : placesDividing E ℓ}
    {g g' : Gp ℓ}
    (h_eq : complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g =
      complexEmbeddingOf ((localChart ℓ E w).e.comp (algebraMap E Ω)) g') :
    v = w := by
  -- the valuation ring that the chart at a place pulls back lies over that place
  have h_over (v : placesDividing E ℓ) :
      IsPlaceOver ((intQpBar ℓ).comap (localChart ℓ E v).e) v.1 := by
    obtain ⟨⟨h_comap : (intQpBar ℓ).comap (localChart ℓ E v).e = placeOver v.1, -⟩, -⟩ :=
      (localChart ℓ E v).inducesPlace
    simpa only [h_comap] using FinPlace.isPlaceOver_placeOver v.1
  ext x
  -- `x` lies in the place exactly when its image has norm `< 1`, and `Gp ℓ` acts by isometries.
  have h_norm :
      ‖(ιℓ (complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g x) : ℂ_[ℓ])‖ < 1 ↔
      ‖(ιℓ (complexEmbeddingOf ((localChart ℓ E w).e.comp (algebraMap E Ω)) g' x) : ℂ_[ℓ])‖ <
        1 := by
    rw [h_eq]
  simpa [← h_over v x, ← h_over w x, comap_apply_lt_one_iff, complexEmbeddingOf, ← smul_coe_Cp]
    using h_norm

open scoped Classical in
/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, and `ι : ℂ ≃ ℚ̄_ℓ` the isomorphism fixed by `PadicIso ℓ`. For each place `v` of `E` above the
prime `ℓ`, the chart `localChart ℓ E v` has an embedding `Ω → ℚ̄_ℓ` that induces a place above `v`.
Its restriction `e` to `E` gives the complex embeddings `complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`,
for `g` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. For distinct `v` these sets of embeddings are disjoint, so the
sums of `a` over them add up to at most the sum of `a` over all complex embeddings of `E`. -/
lemma sum_complexEmbeddingOf_le [CMFieldWithRoot5040 E] (a : (E →+* ℂ) → ℕ) :
    ∑ v : placesDividing E ℓ,
        ∑ σ : E →+* ℂ with
          ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g = σ,
        a σ ≤
      ∑ σ : E →+* ℂ, a σ := by
  let R (v : placesDividing E ℓ) : Finset (E →+* ℂ) :=
    {σ : E →+* ℂ | ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ E v).e.comp
      (algebraMap E Ω)) g = σ}
  -- An embedding determines its place, so the sets for distinct places are disjoint.
  have h_disj : Set.PairwiseDisjoint (Finset.univ : Finset (placesDividing E ℓ)) R :=
    fun v _ w _ hvw ↦ Finset.disjoint_filter.2 fun σ _ ⟨g, hg⟩ ⟨g', hg'⟩ ↦
      hvw (eq_of_complexEmbeddingOf_localChart_eq (hg.trans hg'.symm))
  rw [← Finset.sum_biUnion h_disj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end LocalEmbeddings

end New.Selmer

end
