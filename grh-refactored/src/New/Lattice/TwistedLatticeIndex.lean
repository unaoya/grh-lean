module

public import New.Lattice.Colength
public import New.Lattice.Heights

/-!
# Local indices of twisted lattices

At each p-adic place the integral vectors of a twisted lattice are determined by the images
under the allowed twists. A matrix with integral entries bounds the index of a family by carrying
it into that integral submodule. The signed index keeps track of a scalar power of the prime
separately from the determinant bound.
-/

@[expose] public section

noncomputable section

namespace New

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The isomorphism `ῑ`, with `ῑ z = ι z̄`. -/
abbrev conj : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

/-- The embedding `ℂ → ℂ_p` given by `ι ∣ p`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

/-- The valuation ring `𝒪_ι` of the valuation that `ι` induces on `ℂ`. -/
abbrev integers : ValuationSubring ℂ := (NormedField.valuation.comap ι.place.ιₚ).valuationSubring

lemma conj_snd_apply (z : ℂ) : ι.conj.iso z = ι.iso (starRingEnd ℂ z) := rfl

/-- The embedding `ℂ → ℂ_p` given by `ι ∣ p` induces the same absolute value on `ℂ` as `ι`. -/
lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- Let `ι` consist of the prime `p = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_p`. If `x`
divides `p ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ p ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.integers _).le_of_dvd hx

/-- The square matrix `u` over `𝒪_ι` carries the family `y` into `M` with loss `a`: the combinations
`∑ u_ik y_k` lie in `M`, and the valuation of `det u` at `ι` is at most `a`.
The former name `Carries` referred to sending all vectors of the family into the submodule. -/
structure MapsIntoSubmoduleWithDetNormBound {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ι.integers W]
    (u : Matrix S S ι.integers) (y : S → W) (M : Submodule ι.integers W) (a : ℝ) : Prop where
  /-- `‖ι (det u)‖ ≥ p ^ (-a)`: the valuation of `det u` at `ι ∣ p` is at most `a`. -/
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (u.det : ℂ)‖
  /-- The combinations `∑ u_ik y_k` lie in `M`. -/
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

/-- Let `ι` consist of a prime `p` and an isomorphism `ℂ ≃ ℚ̄_p`, and let `𝒪_ι = ι.integers` be the
ring of complex numbers `x` with `‖ι x‖ ≤ 1`. If `u` carries `y` into `M` with loss `a` and `u'`
carries `y'` into `M` with loss `a'`, then the block diagonal matrix with blocks `u` and `u'`
carries the union of the two families into `M` with loss `a + a'`. -/
lemma MapsIntoSubmoduleWithDetNormBound.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.integers W]
    {M : Submodule ι.integers W} {u : Matrix S S ι.integers} {u' : Matrix S' S' ι.integers}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.MapsIntoSubmoduleWithDetNormBound u y M a) (hu' : ι.MapsIntoSubmoduleWithDetNormBound u' y' M a') :
    ι.MapsIntoSubmoduleWithDetNormBound (fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  constructor
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.prime.prop.pos), MulMemClass.coe_mul,
      map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

end PrimePadicIso

/-- The automorphism `σ'` of `ℂ`, with `σ' z = conj (σ (conj z))`. -/
abbrev conjAut (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut

/-- A twisted lattice on `V`, with twists `ξ : T` and trivial twist `1`: linear maps `Θ_ξ` to inner
product spaces, in each of them a module of vectors integral at `ι`, such that, if `ξ` is allowed at
the prime of `ι`, products of vectors integral at `ῑ` with vectors integral at `ι` are integral at
`ι`, and coordinates for the trivial twist in which the inner product has a rational matrix. -/
structure TwistedLattice (V T : Type) [AddCommGroup V] [Module ℂ V] [One T] where
  /-- The inner product space for the twist `ξ`. -/
  Space : T → Type
  [normedAddCommGroup (ξ : T) : NormedAddCommGroup (Space ξ)]
  [innerProductSpace (ξ : T) : InnerProductSpace ℂ (Space ξ)]
  /-- The map `Θ_ξ`. -/
  lift (ξ : T) : V →ₗ[ℂ] Space ξ
  /-- The twist `ξ` is allowed at the prime `p`. -/
  IsAllowed : ℕ → T → Prop
  /-- The vectors for the twist `ξ` that are integral at `ι`. -/
  lattice (ξ : T) (ι : PrimePadicIso) : Submodule ι.integers (Space ξ)
  /-- For `ξ` allowed at the prime of `ι`, the product of a vector integral at `ῑ` and a vector
  integral at `ι` is integral at `ι`. -/
  norm_inner_le_one {ξ : T} (ι : PrimePadicIso) (hξ : IsAllowed ι.prime ξ) :
    ∀ φ ∈ lattice ξ ι.conj, ∀ φ' ∈ lattice ξ ι, ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1
  /-- The set of coordinates on the space for the trivial twist. -/
  Coord : Type
  [fintypeCoord : Fintype Coord]
  /-- The coordinates of a vector. -/
  coord : Space 1 →ₗ[ℂ] Coord → ℂ
  /-- The rational matrix of the inner product in these coordinates. -/
  gramMatrix : Matrix Coord Coord ℚ
  /-- The matrix defines an inner product on all coordinate vectors. -/
  posDef_gramMatrix : (gramMatrix.map (↑) : Matrix Coord Coord ℂ).PosDef
  /-- The inner product is the one induced from coordinate vectors. -/
  inner_eq (φ φ' : Space 1) : ⟪φ, φ'⟫_ℂ = star (coord φ) ⬝ᵥ gramMatrix.map (↑) *ᵥ coord φ'

namespace TwistedLattice

attribute [instance] normedAddCommGroup innerProductSpace fintypeCoord

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- The vectors of `V` that are integral at `ι ∣ p`: those `y` for which `Θ_ξ y` is integral at `ι`
for every twist `ξ` allowed at `p`. -/
def integralVectors (ι : PrimePadicIso) : Submodule ι.integers V :=
  ⨅ (ξ : T) (_ : L.IsAllowed ι.prime ξ),
    (L.lattice ξ ι).comap ((L.lift ξ).restrictScalars ι.integers)

lemma mem_integralVectors {L : TwistedLattice V T} {ι : PrimePadicIso} {y : V} :
    y ∈ L.integralVectors ι ↔ ∀ ξ : T, L.IsAllowed ι.prime ξ → L.lift ξ y ∈ L.lattice ξ ι := by
  simp [integralVectors]

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- The family `y` has index at most `a` at `ι` if a matrix over `𝒪_ι` whose determinant has
valuation at most `a` carries it into the vectors integral at `ι`. -/
def IndexAtLe (ι : PrimePadicIso) (y : S → V) (a : ℝ) : Prop :=
  ∃ u : Matrix S S ι.integers, ι.MapsIntoSubmoduleWithDetNormBound u y (L.integralVectors ι) a

/-- Complex matrices may carry a family into the integral vectors with a negative determinant
valuation. -/
def SignedIndexAtLe (ι : PrimePadicIso) (y : S → V) (a : ℝ) : Prop :=
  ∃ u : Matrix S S ℂ, ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso u.det‖ ∧
    ∀ i, ∑ j, u i j • y j ∈ L.integralVectors ι

variable {L}

/-- Enlarging the bound at `ι` preserves the same carrying matrix. -/
lemma IndexAtLe.mono {ι : PrimePadicIso} {y : S → V} {a b : ℝ}
    (hy : L.IndexAtLe ι y a) (hab : a ≤ b) : L.IndexAtLe ι y b := by
  obtain ⟨u, hu⟩ := hy
  refine ⟨u, ?_, hu.sum_smul_mem⟩
  exact (rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hab)).trans
    hu.le_norm_det

/-- Enlarging a signed index bound preserves its carrying matrix. -/
lemma SignedIndexAtLe.mono {ι : PrimePadicIso} {y : S → V} {a b : ℝ}
    (hy : L.SignedIndexAtLe ι y a) (hab : a ≤ b) : L.SignedIndexAtLe ι y b := by
  obtain ⟨u, h_det, h_mem⟩ := hy
  exact ⟨u, (rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le)
    (neg_le_neg hab)).trans h_det, h_mem⟩

/-- A matrix that carries the family scaled by `p ^ (-g)` with index at most `a` carries the
original family with signed index at most `a - n * g`, after scaling the matrix by the same factor. -/
lemma IndexAtLe.signedIndexAtLe_of_zpow_smul {ι : PrimePadicIso} {n : ℕ}
    {y : Fin n → V} {a : ℝ} (g : ℤ)
    (hy : L.IndexAtLe ι (fun i ↦ (((ι.prime : ℕ) : ℂ) ^ (-g)) • y i) a) :
    L.SignedIndexAtLe ι y (a - n * (g : ℝ)) := by
  obtain ⟨u, hu⟩ := hy
  let : PadicPlace ι.prime := ι.place
  let p : ℕ := ι.prime
  let c : ℂ := (p : ℂ) ^ (-g)
  let uℂ : Matrix (Fin n) (Fin n) ℂ := u.map ι.integers.subtype
  have hp : 0 < (p : ℝ) := by exact_mod_cast ι.prime.prop.pos
  have h_norm : ‖ι.iso c‖ = (p : ℝ) ^ (g : ℝ) := by
    rw [← ι.norm_place, rpow_intCast]
    simp [c, p, norm_p_eq_inv]
  have h_det : uℂ.det = (u.det : ℂ) := (ι.integers.subtype.map_det u).symm
  refine ⟨c • uℂ, ?_, fun i ↦ ?_⟩
  · rw [det_smul, Fintype.card_fin, map_mul, map_pow, norm_mul, norm_pow, h_norm, h_det]
    calc (p : ℝ) ^ (-(a - n * (g : ℝ))) = ((p : ℝ) ^ (g : ℝ)) ^ n * (p : ℝ) ^ (-a) := by
          rw [← rpow_mul_natCast hp.le, ← rpow_add hp]
          congr 1
          ring
      _ ≤ ((p : ℝ) ^ (g : ℝ)) ^ n * ‖ι.iso (u.det : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hu.le_norm_det (by positivity)
  · have h_sum : (∑ k, (c • uℂ) i k • y k) = ∑ k, u i k • (c • y k) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      simp only [uℂ, Matrix.map_apply, ValuationSubring.subtype_apply, mul_comm c, mul_smul]
      rfl
    rw [h_sum]
    exact hu.sum_smul_mem i

/-- A bijective reindexing preserves the index bound at a fixed place. -/
lemma IndexAtLe.of_comp_equiv {ι : PrimePadicIso} {y : S → V} {a : ℝ} (f : S' ≃ S)
    (hy : L.IndexAtLe ι (y ∘ f) a) : L.IndexAtLe ι y a := by
  obtain ⟨u, hu⟩ := hy
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- At a fixed place, the index bounds of two families add under disjoint union. -/
lemma IndexAtLe.sumElim {ι : PrimePadicIso} {y : S → V} {y' : S' → V} {a a' : ℝ}
    (hy : L.IndexAtLe ι y a) (hy' : L.IndexAtLe ι y' a') :
    L.IndexAtLe ι (Sum.elim y y') (a + a') := by
  obtain ⟨u, hu⟩ := hy
  obtain ⟨u', hu'⟩ := hy'
  exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩

/-- At `ι ∣ p`, a module whose colength in the integral vectors divides `p ^ j` gives
index at most `j` for each finite family in the module. -/
lemma indexAtLe_of_colengthDvd (ι : PrimePadicIso) {n j : ℕ} {y : Fin n → V}
    {M : Submodule ι.integers V} {a : ℝ} (hj : j ≤ a) (hy : ∀ i, y i ∈ M)
    (h_colength : ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) :
    L.IndexAtLe ι y a := by
  obtain ⟨u, hu_dvd, hu_mem⟩ := h_colength n y hy
  set p : ℕ := (ι.prime : ℕ)
  refine ⟨u, ?_, hu_mem⟩
  calc (p : ℝ) ^ (-a) ≤ (p : ℝ) ^ (-(j : ℝ)) :=
        rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj)
    _ = ((p : ℝ) ^ j)⁻¹ := by rw [rpow_neg p.cast_nonneg, rpow_natCast]
    _ ≤ ‖ι.iso (u.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hu_dvd

/-- At a fixed place, a union of `#t` sets that each have index bound `a` for every finite family
gives index bound `#t * a` for every finite family in the union. -/
lemma indexAtLe_card_mul (ι : PrimePadicIso) {y : S → V} {a : ℝ} {κ : Type}
    {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i, z i ∈ A s) → L.IndexAtLe ι z a)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexAtLe ι y (#t * a) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    exact ⟨1, by simp, isEmptyElim⟩
  | cons s t hs ih =>
    classical
    let inSet (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // inSet i}) ≃ {i : S // inSet i} :=
      (Fintype.equivFin _).symm
    have h_mem : L.IndexAtLe ι (fun i : {i : S // inSet i} ↦ y i) a :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.IndexAtLe ι (fun i : {i : S // ¬inSet i} ↦ y i) (#t * a) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, inSet] using hy i
    refine .of_comp_equiv (Equiv.sumCompl inSet) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl inSet)]
    exact h_mem.sumElim h_rest

end Index

end TwistedLattice

end New

end
