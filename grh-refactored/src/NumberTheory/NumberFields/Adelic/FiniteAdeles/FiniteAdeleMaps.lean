module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology

/-!
# Maps and base change for finite adeles

Density of the number field verifies identities between adelic maps. Base change along a
finite extension is a homeomorphism, and fixed adeles descend along a Galois extension.

## Relation to the literature

Known; see J. W. S. Cassels, *Global Fields*, in Cassels–Fröhlich, *Algebraic Number Theory*
(1967), ch. II, §§14–16, and A. Weil, *Basic Number Theory*, ch. IV.
-/

@[expose] public section

noncomputable section

/-!
## Functoriality under embeddings of number fields

* `NumberFields.FinPlace.comap_surjective`: every place has a place above it.

Identities between adelic maps are checked on the field, which is dense
(`NumberFields.denseRange_algebraMap_finAdele`).
-/

section AdeleMap

open NumberField

namespace NumberFields

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [Field M]
  [NumberField M] (g : L →+* M) (f : K →+* L)

omit [NumberField K] in
/-- An integer of `K` lies in the place below `w` if and only if its image lies in `w`. -/
@[simp]
lemma FinPlace.mem_comap {w : FinPlace L} {x : 𝓞 K} :
    x ∈ (comap f w).asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := .rfl

/-- The maps of finite adeles induced by embeddings of number fields compose as the embeddings
do. -/
@[simp]
lemma adeleMap_adeleMap [NumberField L] :
    ∀ x : 𝔸f K, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x :=
  denseRange_algebraMap_finAdele.eq fun x : K ↦ by simp

@[simp]
lemma adeleMap_id : ∀ x : 𝔸f K, adeleMap (RingHom.id K) x = x :=
  denseRange_algebraMap_finAdele.eq fun x : K ↦ by simp

omit [NumberField K] in
/-- For an embedding `f: K →+* L`, every finite place of `K` has a place of `L` above it. -/
lemma FinPlace.comap_surjective : Function.Surjective (comap f) := by
  -- Lying over: some prime `P` of `𝓞 L` lies over the given prime `p` of `𝓞 K`.
  rintro ⟨p, p_prime, p_ne_bot⟩
  let : Algebra K L := f.toAlgebra
  obtain ⟨P, P_prime, P_over⟩ := p.nonempty_primesOver (S := 𝓞 L)
  exact ⟨⟨P, P_prime, Ideal.ne_bot_of_liesOver_of_ne_bot p_ne_bot P⟩,
    IsDedekindDomain.HeightOneSpectrum.ext P_over.over.symm⟩

variable [NumberField L]

open scoped Pointwise in
/-- In a Galois extension `L / K`, two finite places `u`, `v` of `L` that lie above the same place
of `K` (`u.below K` is the place below `u`) are conjugate: `v` is the preimage of `u` under an
element of the Galois group. -/
lemma FinPlace.exists_gal_comap_eq [Algebra K L] [IsGalois K L] {u v : FinPlace L}
    (h_below : u.below K = v.below K) : ∃ g : Gal(L/K), u.comap g = v := by
  -- The Galois group is transitive on the primes above a given prime.
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(L/K), u.asIdeal = σ • v.asIdeal :=
    IsGaloisGroup.isInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) v.asIdeal u.asIdeal
      (congr_arg IsDedekindDomain.HeightOneSpectrum.asIdeal h_below.symm)
  use σ
  ext x
  rw [mem_comap, hσ]
  exact Ideal.smul_mem_pointwise_smul_iff

/-- A finite adele of `K` is integral if and only if its image in the finite adeles of `L` is. -/
@[simp]
lemma adeleMap_mem_Ô {x : 𝔸f K} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K := by
  simp [mem_Ô, adeleMap_apply, (FinPlace.comap_surjective f).forall]

variable [IsCMField K] [IsCMField L]

/-- Complex conjugation of the finite adeles of a CM field is the map induced by complex conjugation
of the field. -/
lemma star_eq_adeleMap (x : 𝔸f K) : star x = adeleMap (starRingEnd K) x := rfl

/-- For CM fields, the place below the conjugate of `u` is the conjugate of the place below `u`. -/
lemma below_star [Algebra K L] (u : FinPlace L) : (star u).below K = star (u.below K) := by
  ext x
  have h_star : RingOfIntegers.mapRingHom (algebraMap K L) (star x) =
      star (RingOfIntegers.mapRingHom (algebraMap K L) x) :=
    RingOfIntegers.ext (map_star_CM (algebraMap K L) x)
  simp [h_star]

/-- For CM fields, the map of finite adeles induced by an embedding commutes with complex
conjugation. -/
lemma adeleMap_star : ∀ x : 𝔸f K, adeleMap f (star x) = star (adeleMap f x) :=
  denseRange_algebraMap_finAdele.eq (by simp [map_star_CM])

end NumberFields

end AdeleMap

namespace NumberFields

open AlgEquiv Valued

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)}

/-- The `i`-th iterate of the action of `σ` on finite adeles is the action of `σ ^ i`. -/
lemma adeleMap_gal_pow (i : ℕ) :
    adeleMap (σ : L →+* L) ^ i = adeleMap (↑(σ ^ i) : L →+* L) := by
  induction i with
  | zero =>
    ext1 x
    simp [aut_one]
  | succ i ih =>
    ext1 x
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih, adeleMap_adeleMap, pow_succ]
    rfl

end NumberFields

/-!
## Base change of finite adeles and Galois descent

Base change of finite adeles along an extension `L / K` of number fields.
-/

section AdeleBaseChange

open Algebra Module Basis IsTopologicalAddGroup IsRightUniformAddGroup

namespace NumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The map of finite adeles induced by an embedding of number fields is injective. -/
lemma adeleMap_injective (f : K →+* L) : Function.Injective (adeleMap f) := by
  -- Every place of `K` lies under a place of `L`, and maps of completions are injective.
  intro x y hxy
  ext1 u
  obtain ⟨w, hw⟩ := FinPlace.comap_surjective f u
  exact (locMap f hw).injective (by rw [← adeleMap_apply, ← adeleMap_apply, hxy])

variable [Algebra K L] {ι : Type*} [Fintype ι] (b : Basis ι K L)

/-- The finite adeles `𝔸f L` are an algebra over `𝔸f K`, via the inclusion `finAdeleIncl K L`. -/
instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) := (finAdeleIncl K L).toAlgebra

@[local simp]
lemma algebraMap_eq_finAdeleIncl : algebraMap (𝔸f K) (𝔸f L) = finAdeleIncl K L := rfl

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace

/-- For a finite basis b of L over K, the linear map sending a family (a_i) of finite adeles of
K to the finite adele ∑ a_i b_i of L. -/
abbrev adeleCombination : (ι → 𝔸f K) →ₗ[𝔸f K] 𝔸f L :=
  Fintype.linearCombination (𝔸f K) ((↑) ∘ b : ι → 𝔸f L)

/-- On the coordinates of `x : L` in the basis `b`, viewed as adeles of `K`, the map
`NumberFields.adeleCombination` returns `x`, viewed as an adele of `L`. -/
lemma adeleCombination_repr (x : L) :
    adeleCombination b (Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x)) = (x : 𝔸f L) := by
  conv_rhs => rw [← b.sum_repr x]
  simp [smul_def, Fintype.linearCombination]

lemma continuous_adeleCombination : Continuous (adeleCombination b) := by
  change Continuous fun a : ι → 𝔸f K ↦ ∑ i : ι, finAdeleIncl K L (a i) * (b i : 𝔸f L)
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_adeleMap _).comp (continuous_apply i)).mul_const _

/-- Let `b` be a basis of `L / K` with dual basis `b.traceDual` for the trace form, and let `U` be a
closed set of finite adeles of `K` that contains `N * Ô K`, with `N ≠ 0` (`Ô K` is the ring of
integral finite adeles). If `(∑ a j • b j) * (b.traceDual i / N)` is integral, then `a i ∈ U`. -/
lemma apply_mem_of_adeleCombination_mul_traceDual_mem_Ô [DecidableEq ι] {U : Set (𝔸f K)}
    (hU : IsClosed U) {N : ℕ} (hN : N ≠ 0) (h_sub : ∀ x ∈ Ô K, (N : 𝔸f K) * x ∈ U)
    (i : ι) (a : ι → 𝔸f K)
    (ha_int : adeleCombination b a * algebraMap L (𝔸f L) (b.traceDual i / N) ∈ Ô L) : a i ∈ U := by
  let d : L := b.traceDual i / N
  have h_closed : IsClosed {a : ι → 𝔸f K | adeleCombination b a * d ∈ Ô L → a i ∈ U} :=
    isClosed_imp (isOpen_Ô.preimage ((continuous_adeleCombination b).mul_const _))
      (hU.preimage (continuous_apply i))
  -- By density it suffices to look at the coordinates of an element `x` of `L`.
  refine isClosed_property (DenseRange.piMap fun _ : ι ↦ denseRange_algebraMap_finAdele) h_closed
    (fun c hc ↦ ?_) a ha_int
  obtain ⟨x, rfl⟩ := b.equivFun.surjective c
  have h_int : IsIntegral ℤ (x * d) := by
    simpa [adeleCombination_repr, ← map_mul, algebraMap_mem_Ô] using hc
  -- The `i`-th coordinate of `x` is the trace of `x * b.traceDual i`.
  have h_trace : b.repr x i = N * trace K L (x * d) := by
    rw [← nsmul_eq_mul, ← map_nsmul]
    simp [d, ← mul_div_assoc, ← traceForm_apply, ← Basis.traceDual_repr_apply, hN]
  simpa [h_trace] using h_sub _ (algebraMap_mem_Ô.2 (isIntegral_trace h_int))

/-- For a finite basis `b` of `L / K`, the topology on families of finite adeles of `K` is induced
from the finite adeles of `L` by the map `adeleCombination b`, `(a i) ↦ ∑ a i • b i`. -/
lemma isInducing_adeleCombination : Topology.IsInducing (adeleCombination b) := by
  classical
  -- The map is continuous, so it suffices that each coordinate is small where the sum is small.
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2
    (le_antisymm ((continuous_adeleCombination b).tendsto' 0 0 (map_zero _)).le_comap ?_)
  rw [nhds_pi, Filter.le_pi]
  intro i
  refine (closed_nhds_basis (0 : 𝔸f K)).tendsto_right_iff.2 fun U ⟨hU, hU_closed⟩ ↦ ?_
  obtain ⟨N, hN, h_sub⟩ := mem_nhds_zero_finAdele_iff.1 hU
  have h_nhds : {z : 𝔸f L | z * algebraMap L (𝔸f L) (b.traceDual i / N) ∈ Ô L} ∈ nhds 0 :=
    (isOpen_Ô.preimage (continuous_mul_const _)).mem_nhds (by simp)
  -- Where the sum lies in this neighbourhood of `0`, the `i`-th coordinate lies in `U`.
  filter_upwards [Filter.preimage_mem_comap h_nhds] with a ha
  exact apply_mem_of_adeleCombination_mul_traceDual_mem_Ô b hU_closed hN h_sub i a ha

/-- For a finite basis `b` of `L` over `K`, the map `adeleCombination b`, `(a i) ↦ ∑ a i • b i`,
from families of finite adeles of `K` to the finite adeles of `L` is a homeomorphism.

Known result: base change for the finite adeles of a number field. -/
lemma isHomeomorph_adeleCombination : IsHomeomorph (adeleCombination b) := by
  have h_ind : Topology.IsInducing (adeleCombination b) := isInducing_adeleCombination b
  -- The range is complete, hence closed, and it contains the dense image of `L`.
  have h_closed : IsClosed (Set.range (adeleCombination b)) :=
    (AddMonoidHom.isUniformInducing_of_isInducing h_ind).isComplete_range.isClosed
  have h_surj : Function.Surjective (adeleCombination b) :=
    isClosed_property denseRange_algebraMap_finAdele h_closed fun x ↦ ⟨_, adeleCombination_repr b x⟩
  exact isHomeomorph_iff_isEmbedding_surjective.2 ⟨h_ind.isEmbedding, h_surj⟩

/-- A finite basis of L over K, viewed as a basis of the finite adeles of L over the finite
adeles of K. -/
def adeleBasis : Basis ι (𝔸f K) (𝔸f L) :=
  ofEquivFun
    (LinearEquiv.ofBijective (adeleCombination b) (isHomeomorph_adeleCombination b).bijective).symm

/-- For `L / K` Galois, a finite adele of `L` comes from one of `K` if and only if it is fixed by
the action of the Galois group on finite adeles. -/
lemma mem_range_finAdeleIncl_iff [IsGalois K L] {y : 𝔸f L} :
    y ∈ (finAdeleIncl K L).range ↔ ∀ σ : Gal(L/K), adeleMap σ y = y := by
  have h_fix (σ : Gal(L/K)) : (σ : L →+* L).comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext σ.commutes
  refine ⟨fun ⟨x, hx⟩ σ ↦ by rw [← hx, adeleMap_adeleMap, h_fix], fun hy ↦ ?_⟩
  -- Take `c` of trace one and write `y * c = ∑ a i • e i` in a basis `e`, with adelic `a i`.
  -- Summing over the Galois group gives `y = y * trace c = ∑ trace (e i) • a i`.
  obtain ⟨c, hc⟩ := trace_surjective K L 1
  let e : Basis (Fin (finrank K L)) K L := finBasis K L
  obtain ⟨a, ha⟩ := (isHomeomorph_adeleCombination e).surjective (y * c)
  refine ⟨∑ i, trace K L (e i) • a i, ?_⟩
  calc finAdeleIncl K L (∑ i, trace K L (e i) • a i)
    _ = ∑ i, finAdeleIncl K L (a i) * ∑ σ : Gal(L/K), (σ (e i) : 𝔸f L) := by
      simp [← map_sum (algebraMap L (𝔸f L)), ← trace_eq_sum_automorphisms, smul_def, mul_comm]
    _ = ∑ σ : Gal(L/K), adeleMap (σ : L →+* L) (adeleCombination e a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Fintype.linearCombination, smul_def, h_fix]
    _ = ∑ σ : Gal(L/K), y * σ c := by simp [ha, hy]
    _ = y := by simp [← map_sum _, ← Finset.mul_sum, ← trace_eq_sum_automorphisms, hc]

end NumberFields

end AdeleBaseChange

end
