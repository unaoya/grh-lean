module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.SaturatedLatticeSums

/-!
# Lattices of a given corank in the adelic classes

Combine the discriminant-weighted sum inside a unimodular lattice
with the average over classes and the parameter bounds.

## Relation to the literature

Source: new. Part of the count of the remaining terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section CrudeLattices

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

/-! ### The constants and the sum over all classes -/

omit [HasPrimitiveRoot5040 E] in
/-- The number `S.tailScale = b ^ (k f / 4)` is nonnegative, as the size parameter `b` is. Here
`k = |κ|` and `f` is the number of infinite places of `E`. -/
lemma tailScale_nonneg (S : BesselSeriesData E 𝔰) [S.HasLevelAndSizeBounds] : 0 ≤ S.tailScale := by
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  rw [tailScale]
  positivity

/-- For every natural number `ϱ`, with `n = ϱ + 1`, the number `1 + n ^ 3 (2 ϱ + 6) + 1` is at
most `10 ^ 5 n ^ 9`. This bounds an exponent of the size parameter in
`pow_mul_discriminantBound_pow_le`. -/
lemma add_mul_succ_pow_three_le (ϱ : ℕ) :
    1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := by
  have h_one : 1 ≤ (ϱ + 1) ^ 9 := Nat.one_le_pow _ _ ϱ.succ_pos
  have h_linear : 2 * ϱ + 4 + 2 ≤ 6 * (ϱ + 1) := by lia
  have h_cube : (ϱ + 1) ^ 3 ≤ (ϱ + 1) ^ 8 := by gcongr; lia
  calc 1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1
    _ ≤ (ϱ + 1) ^ 9 + (ϱ + 1) ^ 8 * (6 * (ϱ + 1)) + (ϱ + 1) ^ 9 := by gcongr
    _ = 8 * (ϱ + 1) ^ 9 := by ring
    _ ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)

section

omit [HasPrimitiveRoot5040 E]

/-- Let `S` be filling data that satisfy the standing hypotheses `HasLevelAndSizeBounds`. The product
`b ^ f H ^ (2 ϱ + 6) 2 ^ k` is at most `tailScale = b ^ (k f / 4)`. Here `b` is the size parameter
of `S`, `k = #κ`, `f` is the number of infinite places of `E`, and
`H = discriminantBound = b ^ (n ^ 3 f)` with `n = ϱ + 1`. -/
lemma pow_mul_discriminantBound_pow_le (S : BesselSeriesData E 𝔰) [S.HasLevelAndSizeBounds] :
    S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k ≤ S.tailScale := by
  have hb : 2 ≤ S.b := by linarith [S.thousand_le_b]
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg (zero_le_two.trans hb) _
  have h_two : (2 : ℝ) ^ 𝔰.k ≤ S.b ^ numInfPlaces E :=
    (by gcongr : (2 : ℝ) ^ 𝔰.k ≤ S.b ^ 𝔰.k).trans (pow_le_pow_right₀ S.one_le_b S.k_le_f)
  have h_exponent : 1 + 𝔰.n ^ 3 * (2 * 𝔰.ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * 𝔰.n ^ 9 :=
    add_mul_succ_pow_three_le 𝔰.ϱ
  calc S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k
    _ ≤ S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * S.b ^ numInfPlaces E := by
      gcongr
    _ = S.b ^ ((1 + 𝔰.n ^ 3 * (2 * 𝔰.ϱ + 4 + 2) + 1) * numInfPlaces E) := by
      rw [discriminantBound]
      ring
    _ ≤ S.tailScale := pow_le_tailScale (Nat.mul_le_mul_right _ h_exponent)

/-- Let `S` be filling data that satisfy the standing hypotheses `HasLevelAndSizeBounds`, among them
`N ≤ b ^ (60 (ϱ + 1))`. The product `N ^ f (200 f k rd) ^ (f (k + 1))` is at most
`tailScale = b ^ (k f / 4)`. Here `N` is the prime and `b` the size parameter of `S`, `k = #κ`, `f`
is the number of infinite places and `rd` the root discriminant of `E`. -/
lemma pow_mul_mul_rootDiscr_pow_le_tailScale (S : BesselSeriesData E 𝔰) [S.HasLevelAndSizeBounds] :
    S.N ^ numInfPlaces E *
      (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1)) ≤
      S.tailScale := by
  -- Compare the thousandth powers, which are bounded by powers of `b`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_exponent : 60 * 𝔰.n * 1000 + (𝔰.k + 1) ≤ 250 * 𝔰.k := by
    have hk : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
    have hn : 𝔰.n = 𝔰.ϱ + 1 := rfl
    lia
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) S.tailScale_nonneg ?_
  set X : ℝ := 200 * (numInfPlaces E * 𝔰.k) * rootDiscr E
  have hX : 0 ≤ X := by positivity
  calc (S.N ^ numInfPlaces E * X ^ (numInfPlaces E * (𝔰.k + 1))) ^ 1000
    _ = (S.N ^ 1000 * (X ^ 1000) ^ (𝔰.k + 1)) ^ numInfPlaces E := by
      simp only [mul_pow, ← pow_mul]
      ring_nf
    _ ≤ ((S.b ^ (60 * 𝔰.n)) ^ 1000 * S.b ^ (𝔰.k + 1)) ^ numInfPlaces E := by
      gcongr
      exacts [HasLevelAndSizeBounds.N_le, S.mul_rootDiscr_pow_le]
    _ ≤ (S.b ^ (250 * 𝔰.k)) ^ numInfPlaces E := by
      rw [← pow_mul, ← pow_add]
      gcongr
      exact S.one_le_b
    _ = (S.b ^ (𝔰.k * numInfPlaces E)) ^ 250 := by ring
    _ = S.tailScale ^ 1000 := by rw [← tailScale_pow_four, ← pow_mul]

/-- Let `S` be filling data that satisfy the standing hypotheses `HasLevelAndSizeBounds`, among them
`N ≤ b ^ (60 (ϱ + 1))`. For every `l`, the constant `(N ^ f) ^ l H ^ (2 ϱ + 6) (200 f
k rd) ^ (f (k + 1) l) 2 ^ k` of `sum_tsum_discWeightIfRowVanishes_le` is at most
`tailScale ^ (l + 1) / b ^ f`. Here `N` is the prime and `b` the size parameter of `S`, `k = #κ`,
`f` is the number of infinite places and `rd` the root discriminant of `E`,
`H = discriminantBound = b ^ ((ϱ + 1) ^ 3 f)` and `tailScale = b ^ (k f / 4)`. -/
lemma mul_rootDiscr_pow_le_tailScale_pow_div (S : BesselSeriesData E 𝔰) [S.HasLevelAndSizeBounds] (l : ℕ) :
    (S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
        ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
          2 ^ 𝔰.k) ≤
      S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E := by
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  rw [le_div_iff₀ (by positivity)]
  calc _ = S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k *
        (S.N ^ numInfPlaces E *
          (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1))) ^ l := by
        rw [pow_mul _ _ l]
        ring
    _ ≤ S.tailScale * S.tailScale ^ l := by
      gcongr
      · exact S.pow_mul_discriminantBound_pow_le
      · exact S.pow_mul_mul_rootDiscr_pow_le_tailScale
    _ = S.tailScale ^ (l + 1) := by ring

end

/-- **Lattices of given corank.** Let `S` be filling data, with prime `N = π π̄` and size parameter
`b`, that satisfy the standing hypotheses `HasLevelAndSizeBounds`; those used are the form of the level,
`N ≤ b ^ (60 (ϱ + 1))`, the lower bounds `1000 ≤ b` and `5 ≤ N`, and a lower bound for an index. Let
`k₀ = 𝔰.k₀` be the distinguished index in `κ` given by the shape `𝔰`, and let `r + l = k = #κ`. For
a class `c` in the double coset space `S.Classes` of `U(X₀)`, with chosen representative `g`, the
lattice `classLatticeX₀ c` consists of the adelic vectors `v` such that `g⁻¹ v` is integral with
entry `k₀` divisible by `π̄`. Take the sum of `(disc L) ^ (-k)` over all `c` and all lattices `L` of
rank `r` in that lattice with `disc L ≤ discriminantBound = b ^ ((ϱ + 1) ^ 3 f)`. This sum is at
most `tailScale ^ (l + 1)` times the number of classes divided by `N ^ (k f)`. -/
theorem sum_discriminant_inv_le {S : BesselSeriesData E 𝔰} [S.HasLevelAndSizeBounds] {r l : ℕ}
    (h_rank : r + l = 𝔰.k) :
    ∑ c : S.Classes, ∑' L : {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
        L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound},
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      .ofReal (card S.Classes / S.N ^ (𝔰.k * numInfPlaces E) * S.tailScale ^ (l + 1)) := by
  -- The mean over the classes is a mean over `u` of the mean over the lattice stabilizer cosets
  -- `φ`, of which there are at least `(N ^ k / b) ^ f`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have hN : (0 : ℝ) < S.N := by linarith [S.five_le_N]
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_card : (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤ (Nat.card S.LatticeStabilizerCoset : ℝ) :=
    HasLevelAndSizeBounds.le_relIndex
  have h_card_pos : (0 : ℝ) < Nat.card S.LatticeStabilizerCoset := h_card.trans_lt' (by positivity)
  have : Fintype S.LatticeStabilizerCoset :=
    Subgroup.fintypeOfIndexNeZero (Nat.cast_pos.1 h_card_pos).ne'
  rw [mul_comm_div]
  refine sum_classes_le_of_sum_translates_le (fun φ : S.LatticeStabilizerCoset ↦ φ.out.1) _
    (by positivity) fun u ↦ ?_
  have h_rep : ∀ φ : S.LatticeStabilizerCoset, ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
        (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y :=
    exists_mk_out_eq_embFin_mul u
  choose η y hy h_out using h_rep
  calc ∑ φ : S.LatticeStabilizerCoset, ∑' L :
         S.BoundedDiscSublattice r (S.classLatticeX₀ ⟦u * φ.out⟧),
        ENNReal.ofReal (discriminant r L.1 ^ 𝔰.k)⁻¹
    _ ≤ ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      Finset.sum_le_sum fun φ _ ↦ tsum_discriminant_inv_le_of_out_eq (h_out φ) r
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
          ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
            2 ^ 𝔰.k)) := by
      refine (sum_tsum_discWeightIfRowVanishes_le u hy h_rank).trans_eq ?_
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E) :=
      ENNReal.ofReal_le_ofReal (S.mul_rootDiscr_pow_le_tailScale_pow_div l)
    _ = ENNReal.ofReal ((S.N ^ 𝔰.k / S.b) ^ numInfPlaces E *
          (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      congr 1
      rw [div_pow, ← pow_mul]
      field_simp
    _ ≤ ENNReal.ofReal
          (card S.LatticeStabilizerCoset *
            (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      grw [h_card, Nat.card_eq_fintype_card]

end CrudeLattices

end PoincareMap.BesselSeriesData

end
