module

public import GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules
public import GaloisRepresentations.PadicHodge.GaloisRep.Main.LocalConditions
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation
public import New.Setting.Data
public import KeyTheorems.GoodTwists.Ribet.RelationsGraph
public import AutomorphicTheory.ThetaFunction.SpaceTheta.ResolutionProducts -- shake: keep

/-!
# Crystalline relations and local embeddings

For an embedding `e : E → ℚ̄_p` and `g : NumberFields.Gp p`,
`GoodTwists.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. The sign `GoodTwists.Selmer.cmSign σ`
records whether the CM type chooses the embedding `σ`.

## Main definitions and results

* `GoodTwists.Selmer.crystallineLoss`: the valuation of a factorial times a product near the weight.
* `GoodTwists.Selmer.ribetCocycles.graphSubrepresentation_spec`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `GoodTwists.Selmer.SummandCoordIndex`, `GoodTwists.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`Selmer.tateTwist`).
* `GoodTwists.Selmer.crysCocyclesAt`, `GoodTwists.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `p` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `GoodTwists.Selmer.crystallineColength`: the length by which cocycles in `GoodTwists.Selmer.ribetCocycles`, with
  values in `(O/p^M O)^n`, can miss these relations.

Notions from other files:
* `NumberFields.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `PadicHodge.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `NumberFields.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_p` inside `ℚ̄_p`.

## Relation to the literature

Source: new. Crystalline relations, summands of a lift and the crystalline colength, defined for
this proof; sources of the inputs are in Lib.PadicHodge.BlochKato.

See `GaloisRepresentations.PadicHodge.BlochKato` and `NumberTheory.NumberFields.ClassField.Places.LocalFields` for sources.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

namespace New.Selmer
end New.Selmer
namespace NumberFields.Selmer.IsCompletionGroup
end NumberFields.Selmer.IsCompletionGroup

@[expose] public section

open GoodTwists

noncomputable section

namespace New
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
end New.Selmer
namespace NumberFields.Selmer.IsCompletionGroup
open New.Selmer
end NumberFields.Selmer.IsCompletionGroup
namespace New.Selmer
end Selmer
end New

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

variable {E : Type*} [Field E] in
open scoped Classical in
/-- The sign of a complex embedding σ of E: 1 if σ is the embedding the CM type chooses at its
place, and −1 otherwise. -/
def cmSign [c : PlaceEmbedding E] (σ : E →+* ℂ) : ℤˣ :=
  if σ = c.Φ (NumberField.InfinitePlace.mk σ) then 1 else -1

variable {E : Type*} [Field E] in
/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, for e: E → ℚ̄_p and g in G_p. -/
def complexEmbeddingOf {p : ℕ} [Fact p.Prime] [PadicIso p] (e : E →+* PadicAlgCl p) (g : Gp p) :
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

/-! ## Summands of a lift -/

section CocyclesAndSummands

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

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

variable {d : Type} [Fintype d] [DecidableEq d] {t p : ℕ} [ThePrime p] {E : Type} [Field E]
  [EmbeddedNumberField E] {O : CoeffRing p} (T : Gal(Ω/E) →* Matrix d d O)

/-- The summands of a lift: `T` on the main summand, and on the summand of `e : Fin t` the Tate
twist `O(-e)`, the `e`-th power of the inverse cyclotomic character. -/
def summandRep : ∀ i : Option (Fin t), Gal(Ω/E) →* Matrix (SummandCoordIndex d i)
  (SummandCoordIndex d i) O
  | none => T
  | Option.some e => tateTwist p E O e

end CocyclesAndSummands

/-!
## Crystalline conditions above p as relations on cocycles, and crystalline colength

* `GoodTwists.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_p / ℚ_p)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`NumberFields.relationsOn Z` is the set of relations that hold on `Z`, `NumberFields.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `NumberFields.relLength S T` the length of
`S / (S ⊓ T)`.
-/

section CrystallineConditions

variable (p : ℕ) [ThePrime p] {n : Type*} [Fintype n] [DecidableEq n]
  (E : Type) [Field E] [CMFieldWithRoot5040 E] (v : placesDividing E p) {O : CoeffRing p}

/-- A chosen embedding Ω → ℚ̄_p that induces the chosen place of Ω above v, together with the
homomorphism to Gal(ℚ̄_p over ℚ_p) from the decomposition group of that place that goes with it in
the sense of `NumberFields.GaloisRep.InducesPlace`. -/
instance localChart : GaloisRep.PadicPlaceEmbedding E (placeOver v.1) p :=
  -- An embedding of `Ω` into `PadicAlgCl p` induces the place, which lies above `p`; it gives the
  -- open embedding of the decomposition group. Both chosen maps are read off the type of `loc`.
  have loc :=
    (exists_inducesPlace E _
      (exists_comap_intQpBar_eq
        (v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 v.2)).choose_spec).choose_spec
  { isOpen_range := ⟨loc.2.1.2⟩, inducesPlace := loc, .. }

variable {p E} (u : Gal(Ω/E) →* Matrix n n O)

/-- For g in Gal(ℚ̄_p over ℚ_p), the embedding of the coefficient ring O in ℂ_p sending x to
g(x). -/
def coefficientEmbedding (O : CoeffRing p) (g : Gp p) : O →ₐ[ℤ_[p]] ℂ_[p] :=
  IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) ℂ_[p]
    |>.comp (g.toAlgHom.restrictScalars ℤ_[p])
    |>.comp O.val.val

/-- The O-module Z_f at v: crystalline cocycles (`PadicHodge.Period.crysCocycles`) of the decomposition
group of the chosen place above v, with values in O^n acted on through u. -/
def crysCocyclesAt : Submodule O (decompGroup Gal(Ω/E) (placeOver v.val) → n → ↑O) :=
  Period.crysCocycles
    (actionRep O (n → ↑O) (u.comp (decompGroup Gal(Ω/E) (placeOver v.val)).subtype))

/-- The linear relations that hold on the crystalline cocycles `GoodTwists.Selmer.crysCocyclesAt v u` for
some v above p, extended by zero from the decomposition group to relations on functions on
Gal(Ω/E). -/
def crysRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ v : placesDividing E p, Finsupp.mapDomain Subtype.val '' relationsOn (crysCocyclesAt v u)

/-- The crystalline colength of the summand `u` modulo `p ^ M`, with respect to a family `w` of
matrix representations of Gal(Ω/E): the length of the module of cocycles for `u` with values in
`(O/p^M)^n` that obey every linear relation among the `(w x g - 1)_x` (`GoodTwists.Selmer.ribetCocycles`),
modulo those that also obey the relations `GoodTwists.Selmer.crysRelations u` of the crystalline cocycles
above `p`. -/
abbrev crystallineColength {X σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : X → Gal(Ω/E) →* Matrix σ σ O) (M : ℕ) : ℕ∞ :=
  relLength (ribetCocycles w u (p ^ M)) (obeying (crysRelations u) (QuotSpan ((p : ↑O) ^ M)))

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, `O` the ring of integers of a finite Galois extension of `ℚ_p` in `ℚ̄_p`, and `u` a matrix
representation of `Gal(Ω/E)` over `O`. A function `c : Gal(Ω/E) → (O/a)^n` obeys the relations
`GoodTwists.Selmer.crysRelations u` if and only if, for every place `v` of `E` above `p`, its restriction
to the decomposition group of the chosen place over `v` obeys every linear relation
(`NumberFields.relationsOn`) that holds on the crystalline cocycles `GoodTwists.Selmer.crysCocyclesAt v u`. -/
lemma obeying_crysRelations (u : Gal(Ω/E) →* Matrix n n O) {a : ↑O} :
    obeying (crysRelations u) (QuotSpan a) =
      ⨅ v : placesDividing E p, (obeying (relationsOn (crysCocyclesAt v u)) (QuotSpan a)).comap
        (LinearMap.funLeft O (n → QuotSpan a) (↑)) := by
  ext c
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [crysRelations, obeying, forall_comm (α := _ →₀ _), LinearMap.funLeft, Function.comp_def]

end CrystallineConditions

/-!
## Embeddings at a place above p, local degree and Tate twists

`NumberFields.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

section LocalEmbeddings

open Period IsAlgClosed GaloisRep Set Algebra.IsAlgebraic Setoid QuotientGroup

variable {p : ℕ} [ThePrime p] {E Γ : Type _} [Field E] [Group Γ] [TopologicalSpace Γ]
  {e : E →+* PadicAlgCl p} {j : Γ →* Gp p}

/-- Every `ℤ_p`-algebra map `O → ℂ_p` is the restriction of an element of `Gp p`, the Galois
group of `ℚ̄_p` over `ℚ_p`: it equals `coefficientEmbedding O g` for some `g`. -/
lemma coefficientEmbedding_surjective {O : CoeffRing p} : (coefficientEmbedding O).Surjective := by
  intro γ
  -- Extend `γ` to an embedding `φ` of the algebraic extension `PadicAlgCl p` of `O` in the
  -- algebraically closed field `ℂ_[p]`; every such embedding comes from an element of `Gp p`.
  let : Algebra O ℂ_[p] := γ.toAlgebra
  have : Algebra.IsAlgebraic O (PadicAlgCl p) := (isAlgebraic_iff_top ℤ_[p] O).1 inferInstance
  have : Module.IsTorsionFree O ℂ_[p] := (faithfulSMul_tower_top ℤ_[p] O ℂ_[p]).to_isTorsionFree
  let φ : PadicAlgCl p →ₐ[O] ℂ_[p] := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_gp_eq_algHom (φ.restrictScalars ℤ_[p])
  refine ⟨g, AlgHom.ext fun x ↦ ?_⟩
  calc coefficientEmbedding O g x = φ x := (hg x).symm
    _ = γ x := φ.commutes x

/-- Let `emb` be an embedding `Ω → ℚ̄_p` that induces the place `A` of `Ω`, with its map
`emb.toGp` from the decomposition group of `A` to `Gp p = Gal(ℚ̄_p/ℚ_p)`. An element `g` of this
group acts on `O` through the Tate twist `tateTwist p E O c`, the `c`-th power of the inverse
cyclotomic character, as the power `-c` of the local cyclotomic character at `emb.toGp g`. -/
lemma tateTwist_smul [CMFieldWithRoot5040 E] {O : CoeffRing p} {A : ClosurePlace}
    {emb : PadicPlaceEmbedding E A p} (c : ℕ) (g : decompGroup Gal(Ω/E) A) (x : Unit → ↑O) :
    tateTwist p E O c g.val • x = cyclotomicGp (emb.toGp g) ^ (-c : ℤ) • x := by
  simp [funext_iff, emb.cyclotomicGp_eq_cyclotomicChar, tateTwist, cyclotomicInv, Units.smul_def,
    Algebra.smul_def]

variable [PadicIso p]

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer New.Selmer NumberFields.Selmer.IsCompletionGroup in
open NumberFields.Selmer.IsCompletionGroup in
/-- Let `j : Γ → Gp p` be an open embedding whose image is the group of elements that fix `e E`
pointwise (`IsCompletionGroup e j`). Then `g` and `g'` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e` if and only if `g * g'⁻¹` is in the image of `j`. -/
lemma _root_.NumberFields.Selmer.IsCompletionGroup.complexEmbeddingOf_eq_iff (hj : IsCompletionGroup e j) {g g' : Gp p} :
    complexEmbeddingOf e g = complexEmbeddingOf e g' ↔ g * g'⁻¹ ∈ j.range := by
  have h_range : ∀ g : Gp p, g ∈ j.range ↔ ∀ x : E, g (e x) = e x := hj.2
  -- the left side says that `g⁻¹` and `g'⁻¹` agree on `e E`, the right that `g * g'⁻¹` fixes it
  simp [complexEmbeddingOf, g.symm_apply_eq, eq_comm, RingHom.ext_iff, h_range]

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer New.Selmer NumberFields.Selmer.IsCompletionGroup in
open NumberFields.Selmer.IsCompletionGroup in
/-- Let `j : Γ → Gp p` be an open embedding whose image is the group of elements that fix `e E`
pointwise. The index of this image is the number of distinct complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`, for `g` in `Gp p`. -/
lemma _root_.NumberFields.Selmer.IsCompletionGroup.index_eq_card_range (hj : IsCompletionGroup e j) :
    j.range.index = Nat.card (range (complexEmbeddingOf e)) := by
  -- Two elements give the same embedding iff their inverses lie in one coset of `j.range`.
  have h_left (g g' : Gp p) : leftRel j.range g g' ↔ ker (complexEmbeddingOf e) g⁻¹ g'⁻¹ := by
    simp [hj.complexEmbeddingOf_eq_iff, leftRel_eq]
  exact Nat.card_congr
    ((Quotient.congr (Equiv.inv (Gp p)) h_left).trans
      (quotientKerEquivRange (complexEmbeddingOf e)))

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, and `ι : ℂ ≃ ℚ̄_p` the isomorphism fixed by `PadicIso p`. Let `v` and `w` be places of `E`
above the prime `p`, and `e_v`, `e_w` the restrictions to `E` of the embeddings `Ω → ℚ̄_p` of their
charts `localChart`. If `ι⁻¹ ∘ g⁻¹ ∘ e_v = ι⁻¹ ∘ g'⁻¹ ∘ e_w` for some `g` and `g'` in
`Gp p = Gal(ℚ̄_p/ℚ_p)`, then `v = w`: a complex embedding determines its place above `p`. -/
lemma eq_of_complexEmbeddingOf_localChart_eq [CMFieldWithRoot5040 E] {v w : placesDividing E p}
    {g g' : Gp p}
    (h_eq : complexEmbeddingOf ((localChart p E v).e.comp (algebraMap E Ω)) g =
      complexEmbeddingOf ((localChart p E w).e.comp (algebraMap E Ω)) g') :
    v = w := by
  -- the valuation ring that the chart at a place pulls back lies over that place
  have h_over (v : placesDividing E p) :
      IsPlaceOver ((intQpBar p).comap (localChart p E v).e) v.1 := by
    obtain ⟨⟨h_comap : (intQpBar p).comap (localChart p E v).e = placeOver v.1, -⟩, -⟩ :=
      (localChart p E v).inducesPlace
    simpa only [h_comap] using FinPlace.isPlaceOver_placeOver v.1
  ext x
  -- `x` lies in the place exactly when its image has norm `< 1`, and `Gp p` acts by isometries.
  have h_norm :
      ‖(ιℓ (complexEmbeddingOf ((localChart p E v).e.comp (algebraMap E Ω)) g x) : ℂ_[p])‖ < 1 ↔
      ‖(ιℓ (complexEmbeddingOf ((localChart p E w).e.comp (algebraMap E Ω)) g' x) : ℂ_[p])‖ <
        1 := by
    rw [h_eq]
  simpa [← h_over v x, ← h_over w x, comap_apply_lt_one_iff, complexEmbeddingOf, ← smul_coe_Cp]
    using h_norm

open scoped Classical in
/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, and `ι : ℂ ≃ ℚ̄_p` the isomorphism fixed by `PadicIso p`. For each place `v` of `E` above the
prime `p`, the chart `localChart p E v` has an embedding `Ω → ℚ̄_p` that induces a place above `v`.
Its restriction `e` to `E` gives the complex embeddings `complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`,
for `g` in `Gp p = Gal(ℚ̄_p/ℚ_p)`. For distinct `v` these sets of embeddings are disjoint, so the
sums of `a` over them add up to at most the sum of `a` over all complex embeddings of `E`. -/
lemma sum_complexEmbeddingOf_le [CMFieldWithRoot5040 E] (a : (E →+* ℂ) → ℕ) :
    ∑ v : placesDividing E p,
        ∑ σ : E →+* ℂ with
          ∃ g : Gp p, complexEmbeddingOf ((localChart p E v).e.comp (algebraMap E Ω)) g = σ,
        a σ ≤
      ∑ σ : E →+* ℂ, a σ := by
  let R (v : placesDividing E p) : Finset (E →+* ℂ) :=
    {σ : E →+* ℂ | ∃ g : Gp p, complexEmbeddingOf ((localChart p E v).e.comp
      (algebraMap E Ω)) g = σ}
  -- An embedding determines its place, so the sets for distinct places are disjoint.
  have h_disj : Set.PairwiseDisjoint (Finset.univ : Finset (placesDividing E p)) R :=
    fun v _ w _ hvw ↦ Finset.disjoint_filter.2 fun σ _ ⟨g, hg⟩ ⟨g', hg'⟩ ↦
      hvw (eq_of_complexEmbeddingOf_localChart_eq (hg.trans hg'.symm))
  rw [← Finset.sum_biUnion h_disj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end LocalEmbeddings

end Selmer
end GoodTwists

end
