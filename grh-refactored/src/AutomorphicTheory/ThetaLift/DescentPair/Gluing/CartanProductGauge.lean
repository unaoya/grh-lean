module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# The p-adic gauge of products on glued lattices

In this section `V` is a divided splitting of the descent pair `O` along `z`, `p` is a prime, `ι` is
a p-adic place (an embedding of ℂ in ℂ_p) and `M` is a nonzero natural number. The bounds assume
that `M` is divisible by `ϖ`.

* `ThetaLift.Rows.DividedSplitting.denominatorExponent`: the exponent of `M` that the change of lattice
  costs. On `V″`, where the columns of the diagram are long, it costs `card a` for each column,
  whatever the height.

The gauge `AutomorphicForm.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a coordinate of `g⁻¹`
applied to `ι ∘ ξ` in the weight `(κ, e)`. The place `ι` is not a positional argument. It comes from
the `PadicPlace p` instance, or it is given by name as `(ι := …)`.

## Relation to the literature

Source: undetermined. The bound uses the Schur action of an integral matrix and of a
diagonal matrix with `M⁻¹` on the affected columns.
-/

open Analysis AutomorphicForm MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

namespace ThetaLift.Rows.DividedSplitting
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Matrix ComplexConjugate Finset Fintype IsUltrametricDist Ideal Modulus

variable {E r n N m a : Type} {l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] [Fintype a] [Fintype l]
  {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p] {M : ℕ} [NeZero M]

/-- The exponent of `M` in the denominator: at each infinite place `τ`, `card a` times the number of
columns of `O.colsPlus` of height below `card N` (a column has distinct entries, so at most `card a`
of them lie in the range of `V.dividedEmb`, the copy of `a` in `N`), plus `card m` times the number
of columns of `O.colsMinus` of height below `card m`, a bound for the number of their boxes. In both
diagrams the entry at `τ h` counts the columns of height `h`. -/
noncomputable def denominatorExponent : ℕ :=
  ∑ τ : NumberField.InfinitePlace E,
    (#(univ.map V.dividedEmb) * ∑ h ∈ range (Fintype.card N), O.colsPlus τ h +
      Fintype.card m * ∑ h ∈ range (Fintype.card m), O.colsMinus τ h)

omit [PadicPlace p] in
/-- For a prime `p`, a natural number `M ≠ 0` and a set `S` of indices, the Schur matrix of weight
`κ` over `ℂ_[p]` of the diagonal matrix that is `M⁻¹` on `S` and `1` elsewhere has entries of p-adic
norm at most `‖M‖⁻¹ ^ (Σ_τ #S · c_τ)`, with c_τ the number of columns of `κ τ` of height below
`card l` (`κ τ h` counts those of height `h`). -/
lemma norm_schur_diagonal_piecewise_inv_le [DecidableEq l] (S : Finset l)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (i j : WeylIndex l κ) :
    ‖schur κ (fun _ : NumberField.InfinitePlace E ↦
        diagonal (S.piecewise (M : l → ℂ_[p])⁻¹ 1)) i j‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^
        (∑ τ : NumberField.InfinitePlace E, #S * (range (card l)).sum (κ τ)) := by
  -- The diagonal entry at a filling `i` is `M⁻¹` to the number of entries of `i` in `S`. These
  -- number at most the boxes in the first `#S` rows, and a row has one box at most in each column.
  simp only [schur_diagonal, diagonal_apply]
  split_ifs with hij
  swap
  · simp
  have h_entry : ∏ τ : NumberField.InfinitePlace E, ∏ b : l,
      S.piecewise (M : l → ℂ_[p])⁻¹ 1 b ^ tableauWeight i τ b =
        (M : ℂ_[p])⁻¹ ^ ∑ τ : NumberField.InfinitePlace E, ∑ b ∈ S, tableauWeight i τ b := by
    simp [piecewise, prod_pow_eq_pow_sum]
  rw [h_entry, norm_pow, norm_inv] -- the exponent is the number of entries in `S`
  gcongr with τ
  · simp [one_le_inv₀, NeZero.ne, norm_natCast_le_one]
  · calc
      _ ≤ ∑ k ∈ range #S, diagramWeight _ κ (τ, k) := (sum_tableauWeight_le i τ S).1
      _ ≤ ∑ _k ∈ range #S, (range (Fintype.card l)).sum (κ τ) := sum_le_sum fun k _ ↦ by
        simpa only [diagramWeight_apply] using sum_le_sum_of_subset fun h hh ↦ by simp_all
      _ = _ := by simp

omit [Fintype a] in
/-- The bound for one block of columns `f : l → n`. Let `ι` be a p-adic place, with map
`ιₚ : ℂ → ℂ_[p]`, and let `M ≠ 0` lie in the ideal `(ϖ) = O.levelModulus 1 false`, the product of
the chosen places of `O`. Let `κ` have no column of height in `[card l, card n)`. Let `γ = L.point`
be a point of the finite adelic unitary group `Gf E n` at the chosen places with `ϖ γ⁻¹` integral,
and `L.reducedScaledInverse` the matrix `ϖ γ⁻¹` modulo `ϖ²`. After applying the column operation `K` to its
`f`-columns, let those with index `j ∉ S` be killed by `O.genResidue`, the class of `ϖ`. Let the
`f`-columns of `g⁻¹` be those of `h⁻¹` placed along `f`. Read the `f`-columns of `(g γ)⁻¹` in
`ℂ_[p]` at each `τ` by the extension (`adeleExtension`) of the embedding `weightEmbedding ιₚ τ` of
`E` to the finite adeles. Then their Schur matrix sends `ιₚ ∘ v` to a vector of norm at most
`‖M‖⁻¹ ^ (Σ_τ #S · c_τ)` times `weylGauge κ 0 h v`, the sup norm of `h⁻¹` applied to `ιₚ ∘ v` in
weight `κ` twisted by the power `0` of the determinant. Here c_τ is the number of columns of `κ τ`
of height below `card l`. Formerly `ThetaLift.Rows.DividedSplitting.norm_schur_inv_cols_le_weylGauge`. -/
lemma _root_.ThetaLift.Rows.DividedLattice.norm_schur_inv_cols_le_weylGauge [DecidableEq l]
    (hM : (M : NumberField.RingOfIntegers E) ∈ (O.levelModulus 1 false).ideal)
    (L : DividedLattice O) {κ : NumberField.InfinitePlace E → ℕ → ℕ} {h : Gf E l}
    {v : WeylIndex l κ → ℂ} {g : Gf E n} {S : Finset l} {f : l → n}
    (hκ_cols : HasColumnsBelow n l κ)
    (K : GL l O.chosenModulusSq.ResidueRing) (hK : L.ColumnsKilledOutside f S K)
    (h_cols : g⁻¹.val.val.submatrix id f = inclMatrix (𝔸f E) f * h⁻¹.val.val) :
    ‖schur κ (fun τ : NumberField.InfinitePlace E ↦
        ((g * L.point)⁻¹.val.val.submatrix id f).map
          (adeleExtension (weightEmbedding ιₚ τ))) *ᵥ ιₚ ∘ v‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^
          (∑ τ : NumberField.InfinitePlace E, #S * (range (Fintype.card l)).sum (κ τ)) *
        weylGauge κ 0 h v := by
  -- Lift `K` to an integral `k` and write `h = h' k⁻¹`; the gauges at `h` and `h'` agree. With
  -- `h'` again called `h`, the `f`-columns of `(g γ)⁻¹` factor as `A * Δ * h⁻¹`, with `A` integral
  -- at all places and `Δ` diagonal (`M⁻¹` on `S`, `1` elsewhere). The Schur matrix of `A` does not
  -- increase norms; that of `Δ` is diagonal.
  obtain ⟨k, rfl⟩ := (reductionGL_surjective (𝔪 := O.chosenModulusSq)) K
  obtain ⟨h, rfl⟩ := mul_right_surjective k⁻¹.val h
  rw [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k⁻¹.2)]
  let A : Matrix n l (𝔸f E) := of fun (i : n) (j : l) ↦
    (L.point⁻¹.val.val.submatrix id f * k.val.val.val) i j * if j ∈ S then (M : 𝔸f E) else 1
  let Δ : Matrix l l ℂ_[p] := diagonal (S.piecewise (M : l → ℂ_[p])⁻¹ 1)
  -- `A` is integral because the integral matrix `ϖ A` vanishes modulo the chosen places: the
  -- columns in `S` are multiples of `M`, and `ϖ` times the others is 0 modulo `ϖ²` by `hK`.
  have hA (i : n) (j : l) : A i j ∈ Ô E := by
    have h_red : (O.levelModulus 1 false).reduction
        ((∑ c : l, ⟨O.genIdele * L.point⁻¹.val.val i (f c), L.mul_inv_mem i (f c)⟩ *
            ⟨k.val.val.val c j, k.2.isIntMatrix c j⟩) *
          if j ∈ S then (M : Ô E) else 1) = 0 := by
      split
      · -- `M` lies in the ideal of the modulus.
        simp_all [← Quotient.eq_zero_iff_mem]
      · -- By `hK`, `ϖ` times the sum is `0` modulo `ϖ²`.
        simp_all [mul_apply, DividedLattice.ColumnsKilledOutside,
          DividedLattice.reducedScaledInverse, DescentPair.genResidue,
          reductionGL, ← map_mul, ← map_sum, reduction_levelModulus_eq_zero_iff, sq, mul_assoc]
    convert reduction_levelModulus_eq_zero_iff.1 h_red
    by_cases hj : j ∈ S <;> simp [A, hj, mul_apply, mul_assoc, ← mul_sum]
  let φ (τ : NumberField.InfinitePlace E) := adeleExtension (E := E) (weightEmbedding ιₚ τ)
  have h_inv : (g * L.point)⁻¹.val.val.submatrix id f =
      L.point⁻¹.val.val.submatrix id f * k.val.val.val * h⁻¹.val.val := by
    simp_all [← Matrix.mul_assoc, mul_inclMatrix, submatrix_mul (e₂ := id)]
  have h_factor (τ : NumberField.InfinitePlace E) :
      ((g * L.point)⁻¹.val.val.submatrix id f).map (φ τ) =
        A.map (φ τ) * Δ * h⁻¹.val.val.map (φ τ) := by
    rw [h_inv, Matrix.map_mul]
    congr 1 with i j
    by_cases hj : j ∈ S <;> simp [A, Δ, hj, NeZero.ne, mul_apply, diagonal_apply]
  -- the vector whose norm is the gauge of `v` at `h`
  let w : WeylIndex l κ → ℂ_[p] :=
    schur κ (fun τ : NumberField.InfinitePlace E ↦ h⁻¹.val.val.map (φ τ)) *ᵥ ιₚ ∘ v
  calc
    _ = ‖schur κ (fun τ ↦ A.map (φ τ)) *ᵥ schur κ (fun _ ↦ Δ) *ᵥ w‖ := by
      simp only [w, mulVec_mulVec, ← Matrix.mul_assoc, hκ_cols.schur_mul_schur, ← h_factor, φ]
    _ ≤ ‖schur κ (fun _ ↦ Δ) *ᵥ w‖ :=
      norm_schur_mulVec_le hκ_cols.1 (fun τ i j ↦ norm_adeleExtension_le_one _ (hA i j)) _
    _ ≤ _ * ‖w‖ := norm_mulVec_le (norm_schur_diagonal_piecewise_inv_le (M := M) S κ) w
    _ = _ := by simp [weylGauge, weylRep, w, φ, -map_inv]

/-- The inverse of a block diagonal unitary point has the inverse of its first block
in the columns indexed by that block. -/
private lemma block_inv_columns_inl [DecidableEq m] [DecidableEq N] (e : N ⊕ m ≃ n)
    (h : Gf E N) (h' : Gf E m) :
    (U.block e (h, h'))⁻¹.val.val.submatrix id (e ∘ .inl) =
      inclMatrix (𝔸f E) (e ∘ .inl) * h⁻¹.val.val := by
  simp [reindex_equiv e, ← ext_iff, Matrix.mul_apply, ← map_inv, Matrix.one_apply]

/-- The inverse of a block diagonal unitary point has the inverse of its second block
in the columns indexed by that block. -/
private lemma block_inv_columns_inr [DecidableEq m] [DecidableEq N] (e : N ⊕ m ≃ n)
    (h : Gf E N) (h' : Gf E m) :
    (U.block e (h, h'))⁻¹.val.val.submatrix id (e ∘ .inr) =
      inclMatrix (𝔸f E) (e ∘ .inr) * h'⁻¹.val.val := by
  simp [reindex_equiv e, ← ext_iff, Matrix.mul_apply, ← map_inv, Matrix.one_apply]

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ι` be a p-adic place, and let `M ≠ 0` lie in the
ideal of `O.levelModulus 1 false`, the product of the chosen places of `O`. Let `γ = L.point` and let
`K` clear the columns of the first block outside `V.dividedEmb` modulo `ϖ`. The diagrams
`O.colsPlus` and `O.colsMinus` count the columns
of each height at each infinite place. The vector `y` has the first weight in the letters `N` and
`η` has the second in the letters `m`. Their product `cartanProduct V.ε 1 y η` includes both in the
letters `n` (it is moved by `1`) and projects their tensor product to the weight with column numbers
`O.columnCount` and determinant exponents `O.detExp`. Then the gauge of the product at
`U.block V.ε (h, h') * γ`, with `U.block` the block diagonal matrix, is at most
`‖M‖⁻¹ ^ V.denominatorExponent` times the gauge of `y` at `h` and the gauge of `star η` at `h'`, the
latter through the conjugate embedding. -/
lemma weylGauge_cartanProduct_le [DecidableEq m] [DecidableEq N]
    (hM : (M : NumberField.RingOfIntegers E) ∈ (O.levelModulus 1 false).ideal)
    {L : DividedLattice O} (K : GL N O.chosenModulusSq.ResidueRing)
    (hK : L.ColumnsKilledOutside (V.ε ∘ .inl) (univ.map V.dividedEmb) K)
    (h : Gf E N) (h' : Gf E m) (y : WeylIndex N O.colsPlus → ℂ)
    (η : WeylIndex m O.colsMinus → ℂ) :
    weylGauge (ι := ι) O.columnCount O.detExp (U.block V.ε (h, h') * L.point)
        (cartanProduct V.ε 1 y η) ≤
      ‖(M : ℂ_[p])‖⁻¹ ^ V.denominatorExponent *
        (weylGauge (ι := ι) O.colsPlus 0 h y *
          weylGauge (ι := ⟨ιₚ.comp conj⟩) O.colsMinus 0 h' (star η)) := by
  -- `cartanProduct` is an integral matrix applied to the tensor product of two Schur images, one
  -- for each block of `V.ε`; so its norm is at most the product of their norms.
  -- `norm_schur_inv_cols_le_weylGauge` bounds each.
  set g : Gf E n := U.block V.ε (h, h') * L.point
  -- The block `N`: only the columns in the image of `V.dividedEmb` cost a power of `M`.
  have h_big : ‖schur O.colsPlus (fun τ : NumberField.InfinitePlace E ↦
        (g⁻¹.val.val.submatrix id (V.ε ∘ .inl)).map
          (adeleExtension (weightEmbedding ιₚ τ))) *ᵥ ιₚ ∘ y‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^ (∑ τ : NumberField.InfinitePlace E,
          #(univ.map V.dividedEmb) * (range (card N)).sum (O.colsPlus τ)) *
        weylGauge (ι := ι) O.colsPlus 0 h y :=
    L.norm_schur_inv_cols_le_weylGauge hM V.hasColumnsBelow.1 K hK
      (block_inv_columns_inl V.ε h h')
  -- The block `m`, read through the conjugate embedding: every column may cost a power of `M`.
  have h_small : ‖schur O.colsMinus (fun τ : NumberField.InfinitePlace E ↦
        (g⁻¹.val.val.submatrix id (V.ε ∘ .inr)).map
          (adeleExtension (weightEmbedding (ιₚ.comp conj) τ))) *ᵥ ιₚ.comp conj ∘ star η‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^ (∑ τ : NumberField.InfinitePlace E,
          card m * (range (card m)).sum (O.colsMinus τ)) *
        weylGauge (ι := ⟨ιₚ.comp conj⟩) O.colsMinus 0 h' (star η) :=
    L.norm_schur_inv_cols_le_weylGauge (ι := ⟨ιₚ.comp conj⟩) (S := univ) hM V.hasColumnsBelow.2
      1 (by simp [DividedLattice.ColumnsKilledOutside]) (block_inv_columns_inr V.ε h h')
  -- Move the action of `g⁻¹` into `cartanProduct` (`weylRep_mulVec_cartanProduct`) and split the
  -- power of `M` by blocks.
  -- `erw`: `O.columnCount` and `O.detExp` are the mixed weight and its twist by unfolding.
  have h_star : ιₚ ∘ η = ιₚ.comp conj ∘ star η :=
    funext fun k ↦ congrArg ιₚ (star_star (η k)).symm
  erw [weylGauge, map_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2 (f := ιₚ),
    h_star, weylRep_mulVec_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2]
  rw [denominatorExponent, sum_add_distrib, pow_add, mul_mul_mul_comm]
  refine (norm_mulVec_le (c := 1) (by simp [norm_intCast_le_one]) _).trans
    ((one_mul _).trans_le ?_)
  -- `g` is unitary, so the transpose of `g` is the conjugate of `g⁻¹`, and conjugation on `E`
  -- turns the conjugate embedding back into the given one.
  have h_transpose (τ : NumberField.InfinitePlace E) :
      ((GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ))
          g⁻¹.val)⁻¹).valᵀ.submatrix id (V.ε ∘ .inr) =
        (g⁻¹.val.val.submatrix id (V.ε ∘ .inr)).map
          (adeleExtension (weightEmbedding (ιₚ.comp conj) τ)) := by
    let F : Gf E n →* GL n ℂ_[p] :=
      (GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ))).comp (Subgroup.subtype _)
    have h_inv : (F g⁻¹)⁻¹ = F g := by rw [← map_inv, inv_inv]
    exact (congrArg (fun A : GL n ℂ_[p] ↦ A.valᵀ.submatrix id (V.ε ∘ .inr)) h_inv).trans
      (congrArg (fun A : GL n ℂ_[p] ↦ A.val.submatrix id (V.ε ∘ .inr))
        (map_inv_weightEmbedding_comp_conj (j := ι) g τ)).symm
  exact norm_mul_le_of_le ((pi_norm_comp_le (_ *ᵥ _) _).trans h_big)
    ((pi_norm_comp_le (_ *ᵥ _) _).trans (by simpa only [h_transpose] using h_small))

end ThetaLift.Rows.DividedSplitting

namespace ThetaLift.DescentPair

open Finset ThetaLift.Rows

/-- The denominator exponent of a divided splitting is bounded by the sum of the two column
counts weighted by the numbers of affected rows, summed over the infinite places. -/
lemma denominatorExponent_le_of_column_counts
    {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
    [Fintype n] [Fintype N] [Fintype m] [Fintype a]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z) {Cplus Cminus : ℕ}
    (h_plus : ∀ τ : NumberField.InfinitePlace E,
      ∑ h ∈ range (Fintype.card N), O.colsPlus τ h ≤ Cplus)
    (h_minus : ∀ τ : NumberField.InfinitePlace E,
      ∑ h ∈ range (Fintype.card m), O.colsMinus τ h ≤ Cminus) :
    V.denominatorExponent ≤
      Fintype.card (NumberField.InfinitePlace E) *
        (Fintype.card a * Cplus + Fintype.card m * Cminus) := by
  simp only [DividedSplitting.denominatorExponent, card_map, card_univ]
  calc
    _ ≤ ∑ _τ : NumberField.InfinitePlace E, (Fintype.card a * Cplus + Fintype.card m * Cminus) :=
      sum_le_sum fun τ _ ↦
        Nat.add_le_add (Nat.mul_le_mul_left _ (h_plus τ)) (Nat.mul_le_mul_left _ (h_minus τ))
    _ = _ := by simp

end ThetaLift.DescentPair

end
