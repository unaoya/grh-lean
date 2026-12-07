module

public import GaloisRepresentations.PadicHodge.Kisin.CrystallineDuality
public import KeyTheorems.GoodTwists.LocalLoss.Basic

/-!
# Ranks of crystalline cocycles and the defect from a cup exponent

Bloch–Kato gives the rank as the rank of the lattice plus the negative jumps counted with
multiplicity. The first estimate below reads the jumps at the distinct embeddings of the
completion. If `p ^ k` puts the cocycles in the cup annihilator, the second estimate bounds the
normalized length of the quotient by the rank times the exponent and a rank bound.

## Relation to the literature

Source: new. The bound on the defect from a cup exponent, shown for this proof; the rank formula
used is that of Bloch–Kato.
-/

/-!
## Rank of crystalline cocycles and a length bound

`PadicHodge.Period.HasJumps ρ γ J` says that `J` is the multiset of jumps at the coefficient embedding `γ`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer

export PadicHodge.Lift (InClass)

open Lift Period crysCocycles Module Set Multiset Finset DFunLike Submodule Finite TensorProduct

variable {p : ℕ} [ThePrime p] {O : CoeffRing p} {Γ : Type} {n : Type} [Group Γ] [Fintype n]
  [DecidableEq n] [𝒥 : OverGp Γ p] {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace Γ]
  {L : GalLattice O Γ}

/-- The Γ-lattice on `n → R` with action `actionRep R (n → R) ρ`. The abbreviation lets both
the carrier and the action reduce to those of the matrix representation. -/
noncomputable abbrev matrixLattice (ρ : Γ →* Matrix n n R) : GalLattice R Γ where
  Carrier := n → R
  ρ := actionRep R (n → R) ρ

open scoped Classical in
/-- Let `E` be a CM field containing a primitive `5040`-th root of unity, `e` an embedding of `E`
into `ℚ̄_p`, and let `𝒥.toGp : Γ → G_p` be an open embedding onto the elements of
`G_p = Gal(ℚ̄_p / ℚ_p)` that fix `e E` (`h_group`). Let `O` be the ring of integers of a finite
Galois extension of `ℚ_p` and `L` a potentially crystalline `O`-lattice with action of `Γ`. For `g`
in `G_p`, `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O` into `ℂ_p`, and
`complexEmbeddingOf e g` is the complex embedding `ι⁻¹ ∘ g⁻¹ ∘ e` of `E`, with `ι : ℂ ≃ ℚ̄_p` the
isomorphism fixed by `PadicIso p`. Suppose that for each `g` the Hodge–Tate jumps of `L` at the
first are the multiset `J` at the second. Then the rank of the module of crystalline cocycles of `L`
is `rank L` plus the number of negative jumps, summed over the distinct embeddings `ι⁻¹ ∘ g⁻¹ ∘ e`
of `E`.

A case of the Bloch–Kato rank formula for crystalline cocycles. -/
lemma finrank_crysCocycles_eq_add_neg_jumps {E : Type*} [Field E] [CMFieldWithRoot5040 E]
    {e : E →+* PadicAlgCl p} [PadicIso p] (h_group : IsCompletionGroup e 𝒥.toGp)
    (h_crys : IsPotentiallyCrystalline L.ρ) {J : (E →+* ℂ) → Multiset ℤ}
    (hJ : ∀ g : Gp p, HasJumps L.ρ (coefficientEmbedding O g) (J (complexEmbeddingOf e g))) :
    finrank O (crysCocycles L.ρ) =
      finrank O L + ∑ σ : E →+* ℂ with ∃ g : Gp p, complexEmbeddingOf e g = σ,
        (J σ).countP (· < 0) := by
  -- Apply the rank formula over `ℤ_p`, count the jumps in two ways, and divide by `[O : ℤ_p]`.
  have : Module.Finite O (crysCocycles L.ρ) := fg h_crys
  -- Use the multiset supplied by `hJ` at a representative of each coefficient embedding.
  choose s hs using coefficientEmbedding_surjective (O := O)
  let K (φ : O →ₐ[ℤ_[p]] ℂ_[p]) : Multiset ℤ := J (complexEmbeddingOf e (s φ))
  have hK (φ : O →ₐ[ℤ_[p]] ℂ_[p]) : HasJumps L.ρ φ (K φ) := by
    simpa only [K, hs φ] using hJ (s φ)
  -- `r σ` is an element of the Galois group with `complexEmbeddingOf e (r σ) = σ`.
  let r : range (complexEmbeddingOf e) → Gp p := rangeSplitting (complexEmbeddingOf e)
  -- Over `ℤ_p` the jumps are those at all the embeddings of `O` together.
  have jumps_sum : HasJumps (overZp L.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) (∑ φ, K φ) := fun u ↦ by
    simpa [← h_crys.sum_jump_eq_jump_overZp.1 u, count_sum'] using
      sum_congr rfl fun φ _ ↦ hK φ u
  have K_eq (g : Gp p) : K (coefficientEmbedding O g) = J (complexEmbeddingOf e g) :=
    ext' fun u ↦ (hK (coefficientEmbedding O g) u).symm.trans (hJ g u)
  -- `φ ↦ coefficientEmbedding O (g * s φ)` permutes the embeddings of `O`.
  have sum_K (g : Gp p) : ∑ φ, K (coefficientEmbedding O (g * s φ)) = ∑ φ, K φ := by
    refine (Function.Injective.bijective_of_finite fun φ ψ h_eq ↦ ?_).sum_comp K
    -- Both sides are `g` applied to the values of `s φ` and `s ψ`, and `g` is injective.
    rw [← hs φ, ← hs ψ]
    simpa [coefficientEmbedding, ext_iff] using h_eq
  -- `σ ↦ complexEmbeddingOf e (r σ * g)` permutes the embeddings of the place.
  have sum_J (g : Gp p) :
      ∑ σ, J (complexEmbeddingOf e (r σ * g)) = ∑ σ : range (complexEmbeddingOf e), J σ := by
    let perm (σ : range (complexEmbeddingOf e)) : range (complexEmbeddingOf e) :=
      ⟨complexEmbeddingOf e (r σ * g), r σ * g, rfl⟩
    refine (Function.Injective.bijective_of_finite (f := perm) fun σ τ ↦ ?_).sum_comp (J ·)
    simp [perm, r, Subtype.ext_iff, ← apply_rangeSplitting, h_group.complexEmbeddingOf_eq_iff]
  -- Sum the jumps at `coefficientEmbedding O (r σ * s φ)` first over `φ`, then over `σ`; there are
  -- `𝒥.toGp.range.index` embeddings `σ` and `finrank ℤ_[p] O` embeddings `φ`.
  have double_count :
      𝒥.toGp.range.index • ∑ φ, K φ = finrank ℤ_[p] O • ∑ σ : range (complexEmbeddingOf e), J σ :=
    calc _ = ∑ σ, ∑ φ, K (coefficientEmbedding O (r σ * s φ)) := by
          simp [sum_K, h_group.index_eq_card_range]
      _ = ∑ φ, ∑ σ, K (coefficientEmbedding O (r σ * s φ)) := sum_comm
      _ = _ := by simp [K_eq, sum_J, card_algHom_eq_finrank]
  -- Multiplied by `[O : ℤ_p]`, the ranks become ranks over `ℤ_p`. There `crysCocycles.finrank_eq`
  -- gives the rank of `L` plus the index times the number of negative jumps, which `double_count`
  -- evaluates.
  have h_neg : 𝒥.toGp.range.index * (∑ φ, K φ).countP (· < 0) =
      finrank ℤ_[p] O *
        ∑ σ : E →+* ℂ with ∃ g : Gp p, complexEmbeddingOf e g = σ, (J σ).countP (· < 0) := by
    simpa [← coe_countPAddMonoidHom, sum_set_coe, ← filter_mem_univ_eq_toFinset] using
      congrArg (countP (· < 0)) double_count
  refine Nat.mul_left_cancel (finrank_pos (R := ℤ_[p]) (M := O)) ?_
  rw [mul_add, finrank_mul_finrank, finrank_mul_finrank, (finrank_eq h_crys jumps_sum).2, h_neg]

/-- From an exponent to the defect. Let `L` be potentially crystalline, and let `p ^ k` carry the
crystalline cocycles of `L` into `cupOrthogonal 𝒬 L`, the functions orthogonal to the lattices in
`𝒬` under the cup product (this is `HasCupExponent 𝒬 L k`). The defect `dualDefect 𝒬 L` is the
length of the crystalline cocycles modulo `cupOrthogonal 𝒬 L`. Then this defect, normalised so that
`O / p` has length `1` (`normLength`), is at most `y` times the index of the image of `Γ` under
`𝒥.toGp` in `G_p`, for any `y ≥ 2 k · rank L`. -/
lemma normLength_dualDefect_le_of_hasCupExponent {k : ℕ} (hL : IsPotentiallyCrystalline L.ρ)
    {𝒬 : GalLattice O Γ → Prop} {y : NNReal}
    (hy : finrank O L * (2 * k) ≤ y) (h_exp : HasCupExponent 𝒬 L k) :
    O.normLength (dualDefect 𝒬 L) ≤ 𝒥.toGp.range.index * y := by
  -- The defect is the length of a quotient of `crysCocycles / p ^ k`, that is of `(O / p ^ k) ^ r`,
  -- with `r` the `O`-rank of `crysCocycles`; this has normalised length `r * k`. Bloch–Kato bounds
  -- `r` by `2 * index * rank L`.
  have : Module.Finite O (crysCocycles L.ρ) := fg hL
  obtain ⟨K, hK_card, hK⟩ := hL.exists_hasJumps (ρ := overZp L.ρ) (Algebra.ofId ℤ_[p] ℂ_[p])
  set m : ℕ := 𝒥.toGp.range.index
  have hm : 0 < m := (𝒥.toGp.range.quotient_finite_of_isOpen 𝒥.isOpen_range.out).card_pos
  -- The rank over `ℤ_p`: at most `rank L` of the jumps `K` are negative.
  have h_rankZ : finrank ℤ_[p] (crysCocycles L.ρ) ≤ 2 * (m * finrank ℤ_[p] L) :=
    calc _ = finrank ℤ_[p] L + m * K.countP (· < 0) := (finrank_eq hL hK).2
      _ ≤ finrank ℤ_[p] L + m * finrank ℤ_[p] L := by grw [countP_le_card, hK_card]
      _ ≤ _ := by linarith [Nat.le_mul_of_pos_left (finrank ℤ_[p] L) hm]
  -- The rank over `O`: divide by the degree of `O` over `ℤ_p`.
  have h_rank : finrank O (crysCocycles L.ρ) ≤ 2 * (m * finrank O L) := by
    rw [← finrank_mul_finrank ℤ_[p] O, ← finrank_mul_finrank ℤ_[p] O L] at h_rankZ
    exact le_of_mul_le_mul_left (by linarith) (finrank_pos (R := ℤ_[p]) (M := O))
  let I : Ideal O := Ideal.span {(p : ↑O) ^ k}
  have h_sub : I • ⊤ ≤ (cupOrthogonal 𝒬 L).submoduleOf (crysCocycles L.ρ) := by
    rw [ideal_span_singleton_smul]
    rintro _ ⟨c, -, rfl⟩
    exact h_exp _ c.2
  calc _ ≤ O.normLength (length O (crysCocycles L.ρ ⧸ I • (⊤ : Submodule O _))) := by
        grw [dualDefect, relLength, length_le_of_surjective _ (factor_surjective h_sub)]
    _ = finrank O (crysCocycles L.ρ) * k := by
      rw [← (quotTensorEquivQuotSMul (crysCocycles L.ρ) I).length_eq,
        (equivFinsuppOfBasisRight (M := O ⧸ I) (finBasis O (crysCocycles L.ρ))).length_eq]
      simp [I, Module.length_quotient_span_singleton_eq_addVal]
    _ ≤ m * (finrank O L * (2 * k)) := mod_cast by linarith [Nat.mul_le_mul_right k h_rank]
    _ ≤ m * y := mul_le_mul_right (mod_cast hy) _

end GoodTwists.Selmer
