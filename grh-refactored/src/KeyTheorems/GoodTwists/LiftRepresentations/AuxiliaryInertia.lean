module

public import KeyTheorems.GoodTwists.LiftRepresentations.AttachedRepresentations
public import KeyTheorems.GoodTwists.Auxiliary.PrimeSets

/-!
# Inertia at auxiliary twist places

A weight-zero twist has inverse avatar determined by its tame exponent. At the
auxiliary places and their conjugates, the attached representation has finite
inertia killed by the quadratic with roots 1 and that avatar value. The same
quadratic holds for the normalised representation.

## Relation to the literature

Source: new. The inertia relation at the auxiliary twist places for the attached and normalised
representations, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

open FiniteGL

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open Matrix Polynomial Fintype GaloisRep Fact IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open Multiset hiding card
open scoped NumberField

variable {p : ℕ} [hp : ThePrime p]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] [PadicIso p]
  {O : DescentPair E r n} {χ : AutChar E}
  {θ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- Let `χ` be an automorphic character of weight zero with tame part `θ`, and let its inverse
have trivial tame part at the conjugate of `w`. Its inverse has an `p`-adic avatar, the Galois character
with values in `ℚ̄_p` obtained through the fixed isomorphism `ιℓ : ℂ ≅ ℚ̄_p`. Let `A` be a place of
`Ω = ℚ̄` not over `p`, let `w` be a place different from its conjugate `star w`, with
residue field `k` of order `q`, and let `T = faithfulChar k` be the fixed injective character of the
algebraic closure of `k`. Let `s` have tame exponent `a` of level `f` at `A` over `w`: `s` is in
inertia, and `T` sends the residue of `s z / z` to `exp (2πi / (q ^ f - 1)) ^ a` for a
`(q ^ f - 1)`-th root `z` of a uniformiser. Then the avatar sends `s` to `ιℓ ((T ^ a) x⁻¹)`,
where `x` is the unit of `k` that corresponds to the character `θ w` under the isomorphism
`charName T`. -/
lemma invAvatar_eq_of_isTameExponent (h_char : χ.HasWeight 0 θ)
    {w : FinPlace E} (h_star : θ⁻¹ (star w) = 1) (h_split : star w ≠ w)
    {A : ClosurePlace} (h_val : A.valuation p = 1) {s : Gal(Ω/E)} {f a : ℕ}
    (ha : IsTameExponent w A (faithfulChar (ResField w)) f s a) :
    (↑((h_char.inv.toAlgebraic 0 0).avatar s) : PadicAlgCl p) = ιℓ ((faithfulChar (ResField w) ^ a)
      (algebraMap (ResField w) (AlgebraicClosure (ResField w))
        (charName (faithfulChar (ResField w)) (θ w)).val)⁻¹) := by
  -- the avatar, as a one-dimensional representation, is labelled by `X - x⁻¹` at `w`
  have h_kill : aeval
      ((GeneralLinearGroup.scalar (Fin 1)).comp
        (h_char.inv.toAlgebraic 0 0).avatar s).val
      ((((X - C (charName (faithfulChar (ResField w)) (θ⁻¹ w)).val).aroots
        (AlgebraicClosure (ResField w))).map fun x ↦
          X - C (ιℓ ((faithfulChar (ResField w) ^ a) x))).prod : (PadicAlgCl p)[X]) = 0 :=
    (isLabelledAt_avatar (p := p) h_char.inv 0 0 h_star h_split ha).1 h_val
  -- on `1 × 1` scalar matrices this says that the avatar takes the value `ιℓ ((T ^ a) x⁻¹)`
  simpa [algebraMap_eq_diagonal, funext_iff, sub_eq_zero] using h_kill

omit [WeilData E] in
/-- Each place `O.twistPlace i` of the twist of the pair `O` differs from its conjugate. -/
lemma isSplit_twistPlace (O : DescentPair E r n) (i : O.TwistIndex) : (O.twistPlace i).IsSplit :=
  O.apart.star_ne (.inr i) (.inr i)

variable (O) in
/-- The function `f` on the finite adelic unitary group `Gf E n`, with values in the coordinates
`WeylIndex n O.columnCount → ℂ` of the Weyl module of weight `O.columnCount`, has the parahoric type
(`Selmer.HasParahoricType`) of the pair `O` at `w = O.twistPlace i`, a place of the twist of `O`.
Block `0` is empty; block `1` is the complement of the range of the embedding `O.incl : r ↪ n`, with
the trivial character; block `2` is that range, with the character `(O.tamePart w)⁻¹`. So an
integral matrix at `w` whose reduction is block triangular multiplies `f` by `(O.tamePart w)⁻¹` of
the determinant of block `2` of the reduction. -/
def HasTwistParahoricType [DecidableEq n] (f : Gf E n → WeylIndex n O.columnCount → ℂ)
    (i : O.TwistIndex) : Prop :=
  HasParahoricType f (isSplit_twistPlace O i) (ρ := Empty) Function.Embedding.ofIsEmpty
    (fun a : n ↦ if a ∈ Set.range O.incl then 2 else 1) 1 ![1, (O.tamePart (O.twistPlace i))⁻¹]
    fun _ : GL Empty (ResField (O.twistPlace i)) ↦ f

omit hp [WeilData E] [PadicIso p] in
/-- If the auxiliary set and its conjugate avoid the places over `p`, then `p` is a
unit at each of these places. -/
lemma natCast_notMem_of_mem_conjClosure {bad Q : Finset (FinPlace E)}
    (h_bad : placesDividing E p ⊆ bad) (hQ : IsAuxiliary bad Q) {w : FinPlace E}
    (hwQ : w ∈ Set.conjClosure Q) : (p : 𝓞 E) ∉ w.asIdeal := by
  have h_notMem {v : FinPlace E} (hv : v ∈ placesDividing E p) : v ∉ Q :=
    fun hvQ ↦ (hQ v hvQ).1 (h_bad hv)
  exact fun hw ↦ hwQ.elim (h_notMem hw) (h_notMem (star_mem_placesDividing.2 hw))

/-- At an auxiliary place of the weight-zero character `χ` or its conjugate, a representation
attached to an eigenform of the corresponding parahoric type has finite inertia. Its inertia
is killed by the quadratic whose roots are 1 and the avatar of `χ⁻¹`. -/
lemma isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure [DecidableEq n] [Nonempty n]
    {bad Q : Finset (FinPlace E)} (h_bad : placesDividing E p ⊆ bad) (hQ : IsAuxiliary bad Q)
    (h_places : Set.range O.twistPlace = Q)
    (h_char : χ.HasWeight 0 θ) (h_trivial : ∀ v ∉ Q, θ v = 1)
    (h_nontrivial : ∀ v ∈ Q, θ v ≠ 1)
    (h_tame : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) = θ (O.twistPlace i))
    {f : (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp)} {H : FinPlace E → ℂ[X]}
    {R : Gal(Ω/E) →* GL n (PadicAlgCl p)} (he : IsEigenform f.val H) (hR : Attached H R)
    (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) {w : FinPlace E}
    (hwQ : w ∈ Set.conjClosure Q) {A : ClosurePlace} (hA : IsPlaceOver A w) :
    IsFiniteTypeAt R A ∧
      ∀ s ∈ inertiaGroup (Gal(Ω/E)) A, PolyKillsAt R A s
        ((X - C (↑((h_char.inv.toAlgebraic 0 0).avatar s) : PadicAlgCl p)) * (X - 1)) := by
  -- At a place of `Q` inertia acts through `1` and the tame character `θ⁻¹`; duality
  -- carries both clauses to the conjugate places.
  wlog hw : w ∈ Q generalizing w A with at_Q
  · have hw_star : star w ∈ Q := hwQ.resolve_left hw
    obtain ⟨h_fin_conj, h_poly⟩ := at_Q (.inl hw_star) hA.conjPlace_star hw_star
    obtain ⟨h_fin, -, h_dual⟩ :=
      isFiniteTypeAt_and_hasJumpsAt_of_conjPlace (isConjSelfDual_of_attached he hR) h_fin_conj
    refine ⟨h_fin, fun s hs ↦ ?_⟩
    have hs_conj : conjGal s⁻¹ ∈ inertiaGroup (Gal(Ω/E)) (conjPlace A) := by simpa using hs
    have h_av : (↑((h_char.inv.toAlgebraic 0 0).avatar (conjGal s⁻¹)) : PadicAlgCl p) =
          ↑((h_char.inv.toAlgebraic 0 0).avatar s) := by
      simp [eq_inv_of_mul_eq_one_left (avatar_conjGal_mul_avatar _ 0 0 s)]
    have h_kill : PolyKillsAt R (conjPlace A) (conjGal s⁻¹)
        ((X - C (↑((h_char.inv.toAlgebraic 0 0).avatar s) : PadicAlgCl p)) * (X - 1)) := by
      rw [← h_av]
      exact h_poly _ hs_conj
    simpa using h_dual _ hs_conj _ h_kill
  have hw_range : w ∈ Set.range O.twistPlace := by rwa [h_places]
  obtain ⟨i, rfl⟩ := hw_range
  let K : Type := AlgebraicClosure (ResField (O.twistPlace i))
  let T : MulChar K ℂ := faithfulChar _
  have h_val : A.valuation p = 1 :=
    hA.valuation_natCast_eq_one_iff.2 (natCast_notMem_of_mem_conjClosure h_bad hQ hwQ)
  have h_split : star (O.twistPlace i) ≠ O.twistPlace i := isSplit_twistPlace O i
  -- block `0` is empty, so its label is `1`, whose idempotent does not kill `f`
  obtain ⟨t, h_lab⟩ : ∃ t : Fin 2 → ℕ,
      HasProductLabel f.val h_split T (card Empty) 1 ![1, (θ (O.twistPlace i))⁻¹] t := by
    have h_idem : (1 : Representation ℂ _ _).asAlgebraHom
        (labelIdem (k := ResField (O.twistPlace i)) Empty 1) f.val ≠ 0 := by
      simp [he.1, labelIdem, IsLabel, asAlgebraHom_eq_sum]
    have h_lab := (h_type i).hasProductLabel 1 Function.injective_id h_idem
      (by simp [h_tame i, h_nontrivial _ hw]) (by simp)
    exact ⟨_, by simpa only [scaleRoots_one, map_one, Units.val_one, h_tame i] using h_lab⟩
  obtain ⟨h_fin, -, h_labelled⟩ := hR.isLabelledAt f.prop he h_lab hA
  refine ⟨h_fin, fun s hs ↦ ?_⟩
  -- with `a` the tame exponent of `s`, the roots of the label give the eigenvalues of `s`
  obtain ⟨a, ha, -⟩ := (GaloisRep.exists_isTameExponent T hA (card Empty)).2 s hs
  refine ⟨fun _ ↦ h_fin.aeval_eq_zero_of_roots h_val hs (h_labelled ha) _ ?_, fun {L} ↦ ?_⟩
  · -- the roots of the label are `1` and the name of `θ⁻¹`, whose images are the roots
    -- of the quadratic
    have h_star : θ⁻¹ (star (O.twistPlace i)) = 1 := by
      simp [h_trivial _ (hQ _ hw).2.2.1]
    rw [invAvatar_eq_of_isTameExponent h_char h_star h_split h_val ha]
    simp +contextual [or_imp, T, K, eval_multiset_prod, sub_eq_zero]
  · -- `A` is not above `p`, so no embedding in `ℚ̄_p` induces it
    obtain ⟨⟨h_comap, -⟩, -⟩ := L.inducesPlace
    rw [← h_comap] at h_val
    exact absurd h_val (valuation_comap_intQpBar_lt_one L.e).ne

/-- The normalised representation attached to the eigenform satisfies the same quadratic
on inertia above the auxiliary set of `χ` and its conjugate. The normalising character is
unramified at these places. -/
lemma normalisedRep_quadratic_on_inertia [DecidableEq n] [Nonempty n]
    {bad Q : Finset (FinPlace E)} (h_bad : placesDividing E p ⊆ bad) (hQ : IsAuxiliary bad Q)
    (h_places : Set.range O.twistPlace = Q)
    (h_char : χ.HasWeight 0 θ) (h_trivial : ∀ v ∉ Q, θ v = 1)
    (h_nontrivial : ∀ v ∈ Q, θ v ≠ 1)
    (h_tame : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) = θ (O.twistPlace i))
    {f : (stdSpace E n).AlgebraicForm (O.columnCount, O.detExp)}
    {H : FinPlace E → ℂ[X]} {R : Gal(Ω/E) →* GL n (PadicAlgCl p)} (he : IsEigenform f.val H)
    (hR : Attached H R) (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) :
    ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((normalisedRep O R g).val - (↑((h_char.inv.toAlgebraic 0 0).avatar g) : PadicAlgCl p) • 1) *
        ((normalisedRep O R g).val - 1) = 0 := by
  -- On inertia away from `p` the normalising character is trivial, so it is enough that
  -- the quadratic for the avatar of `χ⁻¹` kills `s` on `R`.
  rintro s ⟨w, hwQ, A, hA, hs⟩
  have hℓ : (p : 𝓞 E) ∉ w.asIdeal := natCast_notMem_of_mem_conjClosure h_bad hQ hwQ
  obtain ⟨-, h_kill⟩ := isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure h_bad hQ h_places
    h_char h_trivial h_nontrivial h_tame he hR h_type hwQ hA
  have h_aeval : aeval (R s).val ((X - C (↑((h_char.inv.toAlgebraic 0 0).avatar s) : PadicAlgCl p)) * (X - 1) : (PadicAlgCl p)[X]) = 0 :=
    (h_kill s hs).1 (hA.valuation_natCast_eq_one_iff.2 hℓ)
  simpa [Units.smul_def, normalizingAvatar_eq_of_isFrob_inv hA hℓ 0 (inv_mem hs), Algebra.smul_def]
    using h_aeval


end GoodTwists.Selmer
