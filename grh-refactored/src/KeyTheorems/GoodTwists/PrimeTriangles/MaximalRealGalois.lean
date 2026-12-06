module

public import KeyTheorems.GoodTwists.PrimeTriangles.EvenClasses

/-!
# Galois restriction to the maximal real subfield

Restriction of scalars embeds the Galois group above the CM field into the group above its
maximal real subfield, with two cosets. The representative map and its effect on the cyclotomic
character, inertia, and Frobenius give the Tate twists used over the maximal real subfield.

## Relation to the literature

Source: undetermined. General facts on restriction from a CM field to its maximal real subfield; no
reference is recorded here.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

@[expose] public section


open Rows

open GoodTwists

noncomputable section

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open NumberField Cohomology IsCMField Function Fintype PadicInt Subgroup Finset DiscreteModule QZ

variable {p : ℕ} [ThePrime p] {E : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The datum `x` (a prime of degree one, a place above it and a Frobenius element) is `ν`-split if
its prime does not lie above `p` and its Frobenius element fixes the `p ^ ν`-th roots of unity. -/
def IsNuSplitPlace (ν : ℕ) (x : FrobeniusDatum E) : Prop :=
  (p : 𝓞 E) ∉ x.place.asIdeal ∧ cyclotomicCharMod Ω (p ^ ν) x.frob = 1

/-- The contraction `w.below (maximalRealSubfield E)`, written as an abbreviation to use
the prime-below API directly. -/
abbrev primeBelowPlus (w : FinPlace E) : FinPlace (maximalRealSubfield E) :=
  w.below (maximalRealSubfield E)

/-- Conjugate primes of `E` contract to the same prime of the real subfield. -/
lemma primeBelowPlus_star (w : FinPlace E) : primeBelowPlus (star w) = primeBelowPlus w := by
  ext x
  have h_star : star (algebraMap _ (𝓞 E) x) = algebraMap _ (𝓞 E) x :=
    Subtype.ext (mem_maximalRealSubfield_iff_star_eq.1 (x : maximalRealSubfield E).property)
  change algebraMap _ (𝓞 E) x ∈ (star w).asIdeal ↔ algebraMap _ (𝓞 E) x ∈ w.asIdeal
  rw [mem_star_place, h_star]

/-- A prime of degree one has the same residue field cardinality as its contraction to `F`. -/
lemma q_primeBelowPlus (x : FrobeniusDatum E) : (primeBelowPlus x.place).q = x.place.q :=
  (x.prime_q.pow_eq_iff.1
    (Ideal.absNorm_pow_inertiaDeg (primeBelowPlus x.place).asIdeal x.place.asIdeal)).left

/-! ### Passing to the maximal real subfield -/

variable (E) in
/-- The open inclusion of index two `Gal(Ω/E) → Gal(Ω/F)` obtained by restricting scalars
to the maximal real subfield `F`. -/
def toGalPlus : Gal(Ω/E) →* Gal(Ω/maximalRealSubfield E) :=
  AlgEquiv.restrictScalarsHom (maximalRealSubfield E)

variable (E) in
/-- The chosen complex conjugation `c` (`ClassField.cmConj`) as an element of `G_F`. -/
def conjPlus : Gal(Ω/maximalRealSubfield E) :=
  { cmConj with
    commutes' x := by
      change cmConj (algebraMap E Ω x) = algebraMap E Ω x
      rw [cmConj_algebraMap, mem_maximalRealSubfield_iff_star_eq.1 x.property] }

lemma isOpenEmbedding_toGalPlus : Topology.IsOpenEmbedding (toGalPlus E) :=
  isOpenEmbedding_galois_restrict (toGalPlus E) fun _ _ ↦ rfl

lemma index_range_toGalPlus : (toGalPlus E).range.index = 2 := by
  obtain ⟨-, -, h_index⟩ := isClosedEmbedding_galois_restrict (K := maximalRealSubfield E)
    (L := E) (toGalPlus E) fun _ _ ↦ rfl
  rw [h_index, Algebra.IsQuadraticExtension.finrank_eq_two]

lemma isComplexConj_conjPlus : IsComplexConj (conjPlus E) := isComplexConj_cmConj

lemma conjPlus_mul_self : conjPlus E * conjPlus E = 1 := isComplexConj_conjPlus.mul_self

lemma isFrob_toGalPlus_iff {A : ClosurePlace} {q : ℕ} {g : Gal(Ω/E)} :
    IsFrob A q (toGalPlus E g) ↔ IsFrob A q g := Iff.rfl

/-- The inertia group in `G` of a place `A` of `Ω` is the preimage of the one in `G_F`. -/
lemma toGalPlus_mem_inertiaGroup_iff {A : ClosurePlace} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) A ↔ g ∈ inertiaGroup Gal(Ω/E) A :=
  Iff.rfl

lemma cyclotomicChar_toGalPlus (g : Gal(Ω/E)) :
    cyclotomicChar Ω p (toGalPlus E g) = cyclotomicChar Ω p g := rfl

lemma toGalPlus_conjGal (g : Gal(Ω/E)) :
    toGalPlus E (conjGal g) = conjPlus E * toGalPlus E g * conjPlus E := rfl

/-- No complex conjugation lies in `Gal(Ω/E)`, because `E` is totally complex. -/
lemma notMem_range_toGalPlus {c : Gal(Ω/maximalRealSubfield E)} (hc : IsComplexConj c) :
    c ∉ (toGalPlus E).range := by
  rintro ⟨s, rfl⟩
  exact hc.false_of_isTotallyComplex (c := s)

open Classical in
/-- Choose the representative of the coset of the complex conjugation that fixes `E`. -/
noncomputable def galPlusRepresentative (σ : Gal(Ω/maximalRealSubfield E)) :
    Gal(Ω/maximalRealSubfield E) :=
  if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E

open Classical in
/-- The adjusted automorphism fixes each element of `E`. -/
lemma galPlusRepresentative_fixes (σ : Gal(Ω/maximalRealSubfield E)) (x : E) :
    (galPlusRepresentative σ) (algebraMap E Ω x) = algebraMap E Ω x := by
  have h_mem : galPlusRepresentative σ ∈ (toGalPlus E).range := by
    unfold galPlusRepresentative
    split_ifs with hσ
    · exact hσ
    · rw [mul_mem_iff_of_index_two index_range_toGalPlus]
      exact iff_of_false hσ (notMem_range_toGalPlus isComplexConj_conjPlus)
  obtain ⟨g, hg⟩ := h_mem
  rw [← hg]
  exact g.commutes x

/-- Remove the complex conjugation coset and view the result as an automorphism fixing `E`. -/
noncomputable def ofGalPlus (σ : Gal(Ω/maximalRealSubfield E)) : Gal(Ω/E) :=
  AlgEquiv.ofRingEquiv (f := (galPlusRepresentative σ).toRingEquiv) (galPlusRepresentative_fixes σ)

open Classical in
/-- In `Gal(Ω/F)`, `ofGalPlus σ` is represented by `σ` on the image of `Gal(Ω/E)` and by
`σ * conjPlus E` on its other coset. -/
lemma toGalPlus_ofGalPlus (σ : Gal(Ω/maximalRealSubfield E)) :
    toGalPlus E (ofGalPlus σ) = if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E :=
  by ext x; rfl

lemma toGalPlus_ofGalPlus_of_mem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∈ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ :=
  (toGalPlus_ofGalPlus σ).trans (ite_eq_left hσ)

lemma toGalPlus_ofGalPlus_of_notMem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∉ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ * conjPlus E :=
  (toGalPlus_ofGalPlus σ).trans (ite_eq_right hσ)

@[simp] lemma ofGalPlus_toGalPlus (g : Gal(Ω/E)) : ofGalPlus (toGalPlus E g) = g :=
  isOpenEmbedding_toGalPlus.injective (toGalPlus_ofGalPlus_of_mem ⟨g, rfl⟩)

/-- Let `F` be the maximal real subfield of the CM field `E`, let `Ω` be the algebraic closure of
`ℚ` and `c` the chosen complex conjugation. The map `ofGalPlus : Gal(Ω/F) → Gal(Ω/E)`, which sends
`g` and `g c` to `g` for `g ∈ Gal(Ω/E)`, is continuous. -/
lemma continuous_ofGalPlus : Continuous (ofGalPlus (E := E)) := by
  classical
  -- The two cosets are open and closed, and the map is continuous on each.
  have h_open : IsOpen ((toGalPlus E).range : Set Gal(Ω/maximalRealSubfield E)) :=
    isOpenEmbedding_toGalPlus.isOpen_range
  have h_front : frontier {σ : Gal(Ω/maximalRealSubfield E) | σ ∈ (toGalPlus E).range} = ∅ :=
    IsClopen.frontier_eq ⟨(toGalPlus E).range.isClosed_of_isOpen h_open, h_open⟩
  have h_cont : Continuous fun σ : Gal(Ω/maximalRealSubfield E) ↦
      if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E :=
    continuous_id.if (fun σ hσ ↦ (h_front.subset hσ).elim) (by fun_prop)
  exact isOpenEmbedding_toGalPlus.isInducing.continuous_iff.2
    (h_cont.congr fun σ ↦ (toGalPlus_ofGalPlus σ).symm)

open Classical in
/-- The product of the chosen representatives conjugates the second factor precisely when the
first factor is in the nontrivial coset of `Gal(Ω/E)`. -/
lemma ofGalPlus_mul (g h : Gal(Ω/maximalRealSubfield E)) :
    ofGalPlus (g * h) = ofGalPlus g *
      (if g ∈ (toGalPlus E).range then ofGalPlus h else conjGal (ofGalPlus h)) := by
  classical
  have h_mem : g * h ∈ (toGalPlus E).range ↔
      (g ∈ (toGalPlus E).range ↔ h ∈ (toGalPlus E).range) :=
    mul_mem_iff_of_index_two index_range_toGalPlus
  have h_cancel (σ : Gal(Ω/maximalRealSubfield E)) : conjPlus E * (conjPlus E * σ) = σ := by
    simp [← mul_assoc, conjPlus_mul_self]
  -- The first equation holds for `g ∈ G`, the second one for `g ∈ G c`; we compare in `G_F`.
  by_cases hg : g ∈ (toGalPlus E).range
  · apply isOpenEmbedding_toGalPlus.injective
    simp [-MonoidHom.mem_range, toGalPlus_ofGalPlus, h_mem, hg, mul_assoc]
  · apply isOpenEmbedding_toGalPlus.injective
    simp [-MonoidHom.mem_range, toGalPlus_conjGal, toGalPlus_ofGalPlus, h_mem, hg, mul_assoc,
      h_cancel, conjPlus_mul_self]

/-- The map `ofGalPlus` from `G_F = G ∪ G c` to `G = Gal(Ω/E)`, which sends `g` and `g c` to `g`,
is multiplicative up to replacing the second factor `s` by `conjGal s = c s c`. Here `c` is the
chosen complex conjugation. -/
lemma ofGalPlus_mul_eq_or (g h : Gal(Ω/maximalRealSubfield E)) :
    ofGalPlus (g * h) = ofGalPlus g * ofGalPlus h ∨
      ofGalPlus (g * h) = ofGalPlus g * conjGal (ofGalPlus h) := by
  classical
  by_cases hg : g ∈ (toGalPlus E).range
  · exact .inl (by simpa only [ite_eq_left hg] using ofGalPlus_mul g h)
  · exact .inr (by simpa only [ite_eq_right hg] using ofGalPlus_mul g h)

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` that contains a primitive `5040`-th
root of unity, and let `F` be its maximal real subfield. Then `E / F` is unramified at the finite
places: the inertia group in `Gal(Ω/F)` of a place `A` of `Ω` above a prime `v` of `F` lies in the
image of the inclusion `toGalPlus E` of `Gal(Ω/E)` in `Gal(Ω/F)`. -/
lemma inertiaGroup_le_range_toGalPlus (A : ClosurePlace) {v : FinPlace (maximalRealSubfield E)}
    (hA : IsPlaceOver A v) :
    inertiaGroup Gal(Ω/maximalRealSubfield E) A ≤ (toGalPlus E).range := by
  intro g hg
  by_contra h_notMem
  -- Otherwise `g` acts on `E` as complex conjugation. There is an integer `y` of `E` such that
  -- `y - star y` is a unit, and this unit would lie in the prime below `A`.
  let w := hA.placeAbove (L := E)
  have hw := (hA.placeAbove_spec (L := E)).1
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let y := HasPrimitiveRoot5040.skewUnitGenerator hζ.toInteger
  have hy : IsUnit (y - star y) := HasPrimitiveRoot5040.skewUnitGenerator_spec hζ.toInteger_isPrimitiveRoot
  have g_star : g (algebraMap E Ω (star (y : E))) = algebraMap E Ω y := by
    have h_fix : toGalPlus E (ofGalPlus g) (algebraMap E Ω y) = algebraMap E Ω y :=
      (ofGalPlus g).commutes y
    rw [toGalPlus_ofGalPlus_of_notMem h_notMem] at h_fix
    simpa [conjPlus] using h_fix
  obtain ⟨-, h_inertia : ∀ z : Ω, A.valuation z ≤ 1 → A.valuation (g • z - z ^ 1) < 1⟩ := hg
  have h_val : A.valuation (algebraMap E Ω (y - star y : 𝓞 E)) < 1 := by
    simpa [g_star] using h_inertia (algebraMap E Ω (star (y : E)))
      (A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A (star y)⟩)
  exact w.asIdeal.notMem_of_isUnit hy ((hw (y - star y)).1 h_val)

/-- Let `F` be the maximal real subfield of `E`, `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`. The map
`ofGalPlus : G_F → G`, a left inverse of the inclusion, sends the inertia groups above a set `W` of
primes of `F` into the inertia groups above the primes of `E` over `W`. -/
lemma ofGalPlus_mem_inertiaAbove {W : Set (FinPlace (maximalRealSubfield E))}
    {g : Gal(Ω/maximalRealSubfield E)} (hg : g ∈ inertiaAbove W) :
    ofGalPlus g ∈ inertiaAbove (primeBelowPlus ⁻¹' W) := by
  obtain ⟨v, hv, A, hA, hgA⟩ := hg
  obtain ⟨s, rfl⟩ : ∃ s : Gal(Ω/E), toGalPlus E s = g := inertiaGroup_le_range_toGalPlus A hA hgA
  let w := hA.placeAbove (L := E)
  obtain ⟨hw, h_below⟩ : IsPlaceOver A w ∧ primeBelowPlus w = v := hA.placeAbove_spec (L := E)
  rw [← h_below] at hv
  exact ⟨w, hv, A, hw, by simpa using toGalPlus_mem_inertiaGroup_iff.1 hgA⟩

variable (p E) in
/-- The character `cyc⁺` of `G_F`: the cyclotomic character times the quadratic character that
cuts out `E`. It is `cyc` on `G` and `1` at `c`. -/
def cyclotomicPlus : Gal(Ω/maximalRealSubfield E) →* ℤ_[p]ˣ :=
  .mk' (fun g : Gal(Ω/maximalRealSubfield E) ↦ cyclotomicChar Ω p (ofGalPlus g)) fun g h ↦ by
    rcases ofGalPlus_mul_eq_or g h with h_mul | h_mul <;> simp [h_mul]

lemma cyclotomicPlus_apply (g : Gal(Ω/maximalRealSubfield E)) :
    cyclotomicPlus p E g = cyclotomicChar Ω p (ofGalPlus g) := rfl

lemma continuous_cyclotomicPlus : Continuous (cyclotomicPlus p E) :=
  ((continuous_cyclotomicChar p).comp continuous_ofGalPlus).congr fun g ↦
    (cyclotomicPlus_apply g).symm

/-- The character `cyc⁺` is unramified off `p`: it is `1` on the inertia groups above the primes of
`F` that do not divide `p`. -/
lemma cyclotomicPlus_eq_one_of_mem_inertiaAbove {g : Gal(Ω/maximalRealSubfield E)}
    (hg : g ∈ inertiaAbove (placesDividing (maximalRealSubfield E) p)ᶜ) :
    cyclotomicPlus p E g = 1 := by
  have h_mem : ofGalPlus g ∈ inertiaAbove (placesDividing E p)ᶜ := by
    simpa [placesDividing] using ofGalPlus_mem_inertiaAbove hg
  exact (cyclotomicPlus_apply g).trans (cyclotomicChar_eq_one_of_mem_inertiaAbove h_mem)

/-- The character `cyc⁺` of `G_F` is `1` at every complex conjugation. -/
lemma cyclotomicPlus_eq_one_of_isComplexConj {c : Gal(Ω/maximalRealSubfield E)}
    (hc : IsComplexConj c) : cyclotomicPlus p E c = 1 := by
  rw [cyclotomicPlus_apply, ← cyclotomicChar_toGalPlus,
    toGalPlus_ofGalPlus_of_notMem (notMem_range_toGalPlus hc), map_mul,
    hc.cyclotomicChar_eq_neg_one p, isComplexConj_conjPlus.cyclotomicChar_eq_neg_one p,
    neg_mul_neg, one_mul]

variable (p E) in
/-- The subgroup `G_ν` of the elements of `G` that fix the `p ^ ν`-th roots of unity, as an open
normal subgroup of `G_F`. -/
def cyclotomicKerPlus (ν : ℕ) : OpenNormalSubgroup Gal(Ω/maximalRealSubfield E) :=
  haveI : (toGalPlus E).range.Normal := normal_of_index_eq_two index_range_toGalPlus
  .mk ⟨(toGalPlus E).range ⊓ (cyclotomicCharMod Ω (p ^ ν)).ker,
    isOpenEmbedding_toGalPlus.isOpen_range.inter isOpen_ker_cyclotomicCharMod.out⟩

@[simp] lemma toGalPlus_mem_cyclotomicKerPlus_iff {ν : ℕ} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ cyclotomicKerPlus p E ν ↔ cyclotomicCharMod Ω (p ^ ν) g = 1 :=
  and_iff_right ⟨g, rfl⟩

variable (p E) in
/-- The character `cyc⁺` of `G_F` modulo `p ^ ν`. -/
def cyclotomicPlusMod (ν : ℕ) : Gal(Ω/maximalRealSubfield E) →* (ZMod (p ^ ν))ˣ :=
  (Units.map (toZModPow ν).toMonoidHom).comp (cyclotomicPlus p E)

/-- Evaluating the character modulo `p ^ ν` reduces the value of `cyc⁺`. -/
lemma cyclotomicPlusMod_apply (ν : ℕ) (g : Gal(Ω/maximalRealSubfield E)) :
    cyclotomicPlusMod p E ν g = cyclotomicCharMod Ω (p ^ ν) (ofGalPlus g) := by
  simp [cyclotomicPlusMod, cyclotomicCharMod_prime_pow_eq, cyclotomicPlus_apply]

lemma cyclotomicKerPlus_le_ker (ν : ℕ) :
    (cyclotomicKerPlus p E ν).toSubgroup ≤ (cyclotomicPlusMod p E ν).ker := by
  intro g hg
  obtain ⟨s, rfl⟩ := (mem_inf.1 hg).left
  simpa [cyclotomicPlusMod_apply] using toGalPlus_mem_cyclotomicKerPlus_iff.1 hg

lemma isOpen_ker_cyclotomicPlusMod (ν : ℕ) :
    IsOpen ((cyclotomicPlusMod p E ν).ker : Set Gal(Ω/maximalRealSubfield E)) :=
  isOpen_mono (cyclotomicKerPlus_le_ker ν) (cyclotomicKerPlus p E ν).isOpen

variable (p E) in
/-- The module `ℤ/p^ν` with `G_F` acting by `(cyc⁺) ^ (-e)`. The abbreviation exposes the
residue ring as the underlying type, so the usual ring operations can be used on the values. -/
abbrev tateTwistPlus (ν e : ℕ) : DiscreteModule (ZMod (p ^ ν)) Gal(Ω/maximalRealSubfield E) :=
  .of (charRep (ZMod (p ^ ν)) (cyclotomicPlusMod p E ν ^ e)⁻¹)
    (((Continuous.of_isOpen_ker _ (isOpen_ker_cyclotomicPlusMod ν)).pow e).inv.fst'.smul
      continuous_snd)

/-- The action on a residue is multiplication by the inverse of `cyc⁺(g) ^ e`. -/
lemma tateTwistPlus_ρ (ν e : ℕ) (g : Gal(Ω/maximalRealSubfield E)) (a : ZMod (p ^ ν)) :
    (tateTwistPlus p E ν e).ρ g a = ((cyclotomicPlusMod p E ν g ^ e)⁻¹).val * a := rfl

/-- An element of the kernel of `cyc⁺` modulo `p ^ ν` acts trivially on `ℤ/p^ν` twisted by
`(cyc⁺) ^ (-e)`. -/
lemma tateTwistPlus_ρ_eq_one {ν : ℕ} (e : ℕ) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : cyclotomicPlusMod p E ν g = 1) : (tateTwistPlus p E ν e).ρ g = 1 :=
  LinearMap.ext fun a ↦ (tateTwistPlus_ρ ν e g a).trans (by simp [hg])

lemma cyclotomicPlusMod_eq_one (ν : ℕ) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : cyclotomicPlus p E g = 1) : cyclotomicPlusMod p E ν g = 1 := by
  simp [cyclotomicPlusMod, hg]

end GoodTwists.Selmer

end
