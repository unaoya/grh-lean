module

public import Foundations.LinearAlgebra.General.Groups.IndexOfProduct
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.ThetaLift.DescentPair.FiniteDatum

/-!
# The mass of the finite block datum

`M` is the family `chosenPlace` of chosen places and `Q` the family `twistPlace` of the places of
the twist.

* `ThetaLift.DescentPair.blockFn`: the block datum as a function modulo `π_M Q`.
* `ThetaLift.DescentPair.blockDatum_eq_vacuumDatum`: `ThetaLift.DescentPair.blockDatum` is the vacuum datum of
  `ThetaLift.DescentPair.blockFn`.
* `ThetaLift.DescentPair.isSharpFn_blockFn`, `ThetaLift.DescentPair.gramFactor_div_card`: the block datum is
  sharp, and the index of the level on `V` times its mass `ThetaLift.DescentPair.blockMass` is `c_Q` times
  a factor of the chosen places.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open PoincareMap

noncomputable section

namespace ThetaLift

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

variable {E r n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  (O : DescentPair E r n)

/-- Over a finite commutative ring `R`, the number of `n × r` matrices whose square block on the
rows `ι` is invertible is `card (GL r R) · (card R) ^ ((card n − card r) · card r)`: the block is an
element of `GL r R`, and the other rows are free. -/
lemma card_isUnit_submatrix {R : Type} [CommRing R] [Finite R] (ι : r ↪ n) :
    Nat.card {x : Matrix n r R // IsUnit (x.submatrix ι id)} =
      Nat.card (GL r R) * Nat.card R ^ ((card n - card r) * card r) := by
  let rows : r ⊕ {a : n // a ∉ Set.range ι} ≃ n :=
    (ι.toEquivRange.sumCongr (.refl _)).trans (Equiv.sumCompl fun a : n ↦ a ∈ Set.range ι)
  let blocks : Matrix n r R ≃ Matrix r r R × ({a : n // a ∉ Set.range ι} → r → R) :=
    (rows.symm.arrowCongr (.refl (r → R))).trans (Equiv.sumArrowEquivProdArrow r _ (r → R))
  have card_rows : Nat.card {a : n // a ∉ Set.range ι} = card n - card r := by
    have h_sum := Nat.card_congr rows
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := n)] at h_sum
    lia
  calc Nat.card {x : Matrix n r R // IsUnit (x.submatrix ι id)}
      = Nat.card ({x' : Matrix r r R // IsUnit x'} × ({a : n // a ∉ Set.range ι} → r → R)) :=
        Nat.card_congr ((blocks.subtypeEquiv fun _ ↦ Iff.rfl).trans
          Equiv.prodSubtypeFstEquivSubtypeProd)
    _ = Nat.card {x' : Matrix r r R // IsUnit x'} * Nat.card R ^ ((card n - card r) * card r) := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, card_rows, ← pow_mul, mul_comm (Nat.card r),
          Nat.card_eq_fintype_card (α := r)]
    _ = _ := congrArg (· * _)
        (Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv).symm

/-- The block datum as a function of `n × r` matrices `x` modulo `π_M Q = O.levelModulus 1`: with
`x_w` the reduction of `x` at `w` (`levelResidueAt`), it is `0` unless at every chosen place `x_w`
is the inclusion matrix of `O.incl`, the embedding of the indices of `W` into those of `V`, and then
it is `∏ ψ_w (det x'_w)` over the places `w` of the twist, with `x'_w` the block on the rows
`O.incl` (`ThetaLift.DescentPair.residueBlockDatum`). -/
def DescentPair.blockFn (x : Matrix n r (O.levelModulus 1).ResidueRing) : ℂ :=
  O.residueBlockDatum fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ x.map (levelResidueAt i)

/-- The finite datum `O.blockDatum` of the theta kernel, defined modulo `π_M² Q`, is also the datum
given by the function `O.blockFn` modulo `π_M Q = O.levelModulus 1` and the vacuum elsewhere. -/
lemma DescentPair.blockDatum_eq_vacuumDatum [WeilData E] :
    O.blockDatum = vacuumDatum O.W (stdSpace E n) (O.levelModulus 1) O.blockFn := by
  -- The two moduli have the same places, and both functions factor through the reductions there.
  refine Subtype.ext ?_
  unfold blockDatum vacuumDatum blockFn
  simp only [liftFn_eq_residueDatum places_levelModulus O.residueBlockDatum, places_levelModulus]

/-- For a complex multiplicative character `χ` of a finite field and a square matrix `X` over that
field, the squared modulus of `χ(det X)` is `1` if `X` is invertible and `0` otherwise. -/
lemma star_mulChar_det_mul_self {F : Type} [Field F] [Finite F] (χ : MulChar F ℂ)
    (X : Matrix r r F) [Decidable (IsUnit X)] :
    star (χ X.det) * χ X.det = if IsUnit X then 1 else 0 := by
  rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel]
  split_ifs with hX
  · exact MulChar.one_apply ((isUnit_iff_isUnit_det X).1 hX)
  · exact MulChar.map_nonunit _ (mt (isUnit_iff_isUnit_det X).2 hX)

omit [DecidableEq n] in
/-- Chinese remainder theorem for matrices: a matrix modulo `π_M Q = O.levelModulus 1` is the same
as the family of its reductions at the chosen places and the places of `Q`. -/
lemma DescentPair.bijective_map_levelResidueAt :
    Bijective fun (x : Matrix n r (O.levelModulus 1).ResidueRing)
      (i : O.ChosenIndex ⊕ O.TwistIndex) ↦
      (x.map (levelResidueAt i) : Matrix n r (ResField (O.placeAt i))) := by
  have h_card : Nat.card (∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) ≤
      Nat.card (Matrix n r (O.levelModulus 1).ResidueRing) := by
    simp only [Matrix, Nat.card_pi, card_ResField, Finset.prod_const, card_univ]
    simp [O.card_levelModulus_residueRing, prod_pow]
  exact Injective.bijective_of_nat_card_le (fun x y h ↦ (Modulus.matrix_eq_iff_map_modulusResidue_eq
    O.apart.injective O.ideal_levelModulus_one).2 (congrFun h)) h_card

/-- The squared norm of the block datum `O.blockFn`: the sum of `|O.blockFn x|²` over the `n × r`
matrices `x` modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places
`Q` of the twist, two finite families of places that come with the pair. The function is `0` unless
`x` is the inclusion matrix of `O.incl` at every chosen place, and is then a product over `w ∈ Q` of
characters of the determinant of the block on the rows `O.incl`. So it counts one matrix at each
chosen place; at `w ∈ Q`, of norm `q_w`, it counts the matrices whose block on those rows is
invertible, the other `O.rankDiff` rows being free. The sum is thus the order of
`O.TwistGL r = ∏_w GL_r(k_w)` times `(∏_w q_w) ^ (O.rankDiff * r)`. -/
lemma DescentPair.blockFn_normSq : star O.blockFn ⬝ᵥ O.blockFn =
    Nat.card (O.TwistGL r) * (∏ i : O.TwistIndex, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
  classical
  let e : Matrix n r (O.levelModulus 1).ResidueRing ≃ ∀ i, Matrix n r (ResField (O.placeAt i)) :=
    Equiv.ofBijective _ O.bijective_map_levelResidueAt
  -- The squared modulus of `O.blockFn` is a product of local indicators.
  let ind : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i)) → ℂ
    | .inl _ => fun X ↦ if X = inclMatrix _ O.incl then 1 else 0
    | .inr _ => fun X ↦ if IsUnit (X.submatrix O.incl id) then 1 else 0
  have h_sq (x : Matrix n r (O.levelModulus 1).ResidueRing) :
      star (O.blockFn x) * O.blockFn x = ∏ i, ind i (e x i) := by
    rw [blockFn, residueBlockDatum, prod_sum_type]
    split_ifs with h_chosen
    · have h_one : ∏ i, ind (.inl i) (e x (.inl i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ ite_eq_left (h_chosen i)
      rw [h_one, one_mul, star_prod, ← prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ star_mulChar_det_mul_self _ _
    · obtain ⟨i, hi⟩ : ∃ i : O.ChosenIndex, e x (.inl i) ≠ inclMatrix _ O.incl :=
        not_forall.1 h_chosen
      have h_zero : ∏ i, ind (.inl i) (e x (.inl i)) = 0 :=
        prod_eq_zero (mem_univ i) (ite_eq_right hi)
      rw [mul_zero, h_zero, zero_mul]
  have h_chosen (i : O.ChosenIndex) : ∑ X, ind (.inl i) X = 1 := Fintype.sum_ite_eq' _ fun _ ↦ 1
  have h_twist (i : O.TwistIndex) : ∑ X, ind (.inr i) X =
      Nat.card (GL r (ResField (O.twistPlace i))) * (O.twistPlace i).q ^ (O.rankDiff * card r) := by
    rw [← card_ResField, ← Nat.cast_pow, ← Nat.cast_mul, DescentPair.rankDiff,
      ← card_isUnit_submatrix O.incl, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact sum_boole _ _
  calc star O.blockFn ⬝ᵥ O.blockFn
      = ∑ x : Matrix n r (O.levelModulus 1).ResidueRing, ∏ i, ind i (e x i) :=
        Finset.sum_congr rfl fun x _ ↦ h_sq x
    _ = ∑ X : ∀ i, Matrix n r (ResField (O.placeAt i)), ∏ i, ind i (X i) :=
        e.sum_comp fun X ↦ ∏ i, ind i (X i)
    _ = ∏ i, ∑ X, ind i X := (Fintype.prod_sum ind).symm
    _ = ∏ i : O.TwistIndex, (Nat.card (GL r (ResField (O.twistPlace i))) *
          (O.twistPlace i).q ^ (O.rankDiff * card r) : ℂ) := by
        simp only [prod_sum_type, h_chosen, h_twist, prod_const_one, one_mul]
    _ = Nat.card (O.TwistGL r) * (∏ i, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
        simp only [prod_mul_distrib, prod_pow, TwistGL, Nat.card_pi, Nat.cast_prod]
        rfl

/-- Let `x` be an `n × r` matrix modulo the product `π_M Q = O.levelModulus 1` of the chosen places
`M` and the places `Q` of the twist, and suppose that the block datum `O.blockFn` does not vanish at
`x`: at each chosen place `x` is the inclusion matrix of `O.incl : r ↪ n`, and at each place of the
twist its block on those rows is invertible. Then this block is the reduction modulo `π_M Q`
(`reductionGL`) of an integral point `k` of the finite adelic group of `W` that lies in the level
`J_M = levelOf O.chosenPlace ⊥` of the integral points that reduce to `1` at every chosen place. -/
lemma DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero
    {x : Matrix n r (O.levelModulus 1).ResidueRing} (hx : O.blockFn x ≠ 0) :
    ∃ k : stdLevel E r, k.val ∈ levelOf O.chosenPlace ⊥ ∧
      ((O.levelModulus 1).reductionGL k).val = x.submatrix O.incl id := by
  -- The block is `1` at the chosen places and invertible at the places of `Q`; lift this family.
  classical
  let block (i : O.ChosenIndex ⊕ O.TwistIndex) : Matrix r r (ResField (O.placeAt i)) :=
    (x.map (levelResidueAt i)).submatrix O.incl id
  rw [blockFn, residueBlockDatum, ite_ne_right_iff, prod_ne_zero_iff] at hx
  obtain ⟨hx_chosen, hx_twist⟩ := hx
  have h_chosen (i : O.ChosenIndex) : block (.inl i) = 1 :=
    calc block (.inl i) = (inclMatrix _ O.incl).submatrix O.incl id :=
          congrArg (submatrix · O.incl id) (hx_chosen i)
      _ = 1 := by rw [← inclMatrix_transpose_mul, inclMatrix_transpose_mul_self]
  have h_unit : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, IsUnit (block i)
    | .inl i => by simp only [h_chosen, isUnit_one]
    | .inr i =>
      (isUnit_iff_isUnit_det _).2 (MulChar.apply_ne_zero_iff.1 (hx_twist i (mem_univ i)))
  let A : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt i)) :=
    fun i ↦ (h_unit i).unit
  let k := liftResidue (w := O.placeAt) A
  have hk : stdLevel.reduceFamily O.placeAt k = A := reduceFamily_liftResidue A
  have h_reduce (i : O.ChosenIndex ⊕ O.TwistIndex) :
      (stdLevel.reduceAt (O.placeAt i) k).val = block i := congrArg Units.val (congrFun hk i)
  have h_one : stdLevel.reduceFamily O.chosenPlace k = 1 :=
    funext fun i ↦ Units.ext ((h_reduce (.inl i)).trans (h_chosen i))
  refine ⟨k, mem_levelOf.2 ⟨k.property, h_one⟩, (Modulus.matrix_eq_iff_map_modulusResidue_eq
    O.apart.injective O.ideal_levelModulus_one).2 fun i ↦ ?_⟩
  rw [reductionGL_map_modulusResidue, ← submatrix_map]
  exact h_reduce i

/-- Let `π_M Q = O.levelModulus 1` be the product of the chosen places and the places of the twist.
The block datum `O.blockFn`, which on matrices modulo `π_M Q` is the indicator of the inclusion
matrix at the chosen places times characters of the determinant of the block on the rows `O.incl` at
the places of the twist, is sharp for the level `J_M = levelOf O.chosenPlace ⊥`, principal at the
chosen places and maximal elsewhere. -/
lemma DescentPair.isSharpFn_blockFn [WeilData E] :
    IsSharpFn O.W (stdSpace E n) O.charV (O.levelModulus 1)
    (levelOf O.chosenPlace ⊥) O.blockFn where
  principal_le := by
    rintro _ ⟨k, hk, rfl⟩
    have h_all : stdLevel.reduceFamily O.placeAt k = 1 := O.ker_reductionGL_eq.le hk
    exact mem_levelOf.2 ⟨k.property, funext fun i ↦ congrFun h_all (.inl i)⟩
  le_stdLevel := levelOf_le_stdLevel
  ne_zero h := by
    have h_normSq : star O.blockFn ⬝ᵥ O.blockFn ≠ 0 := by simp [O.blockFn_normSq, prod_eq_zero_iff]
    simp [h] at h_normSq
  fixes k hk := by
    -- This is the transformation law of the datum for the pair `(k, 1)`.
    obtain ⟨hk_int, hk_one⟩ : ∃ hk_int : k ∈ stdLevel E r,
        stdLevel.reduceFamily O.chosenPlace ⟨k, hk_int⟩ = 1 := mem_levelOf.1 hk
    have h_law : O.pairThetaKernel.ω ((1, k), 1, 1) O.blockDatum.val = O.blockDatum.val := by
      simpa [hk_one] using O.omega_blockDatum_eq_smul ⟨k, hk_int⟩ 1 1 (by simp [hk_one])
    simpa [← blockDatum_eq_vacuumDatum, pairWeil_apply, Prod.mk_one_one] using h_law
  exists_mul_eq := ⟨(inclMatrix (O.levelModulus 1).ResidueRing O.incl)ᵀ, fun x hx ↦ by
    simpa only [inclMatrix_transpose_mul] using
      O.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero hx⟩

/-- The mass `c_Ψ` of the block datum: the sum of `|O.blockFn x|²` over the `n × r` matrices `x`
modulo `π_M Q` (`ThetaLift.DescentPair.blockFn_normSq`), divided by the number of these matrices and by
the index `∏_{w ∈ M} |GL_r(k_w)|` of the level `J_M`. -/
def DescentPair.blockMass : ℂ :=
  Nat.card (O.TwistGL r) * (∏ i : O.TwistIndex, (O.twistPlace i).q) ^ (O.rankDiff * card r) /
    card (n × r → (O.levelModulus 1).ResidueRing) / Nat.card (O.ChosenGL r)

/-- Suppose that the signs of `W` agree or that `π_M Q ≠ (1)`. Then the finite datum `O.blockDatum`
is sharp (`ThetaLift.SiegelWeil.IsSharp`) for the level `J_M = levelOf O.chosenPlace ⊥`, off the places of
`π_M Q` and their conjugates, and its mass is `c_Ψ = O.blockMass`. -/
lemma DescentPair.isSharp_blockDatum [WeilData E]
    (hW : (∀ i j : r, O.signs i = O.signs j) ∨ Nonempty (O.levelModulus 1).places) :
    IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val (levelOf O.chosenPlace ⊥)
      O.blockMass := by
  have h_index : stdLevelIndex (levelOf (n := r) O.chosenPlace ⊥) = Nat.card (O.ChosenGL r) :=
    relIndex_levelOf.trans Subgroup.index_bot
  simpa only [blockMass, ← O.blockFn_normSq, ← h_index, blockDatum_eq_vacuumDatum] using
    O.isSharpFn_blockFn.isSharp hW

/-- The index of the level on `V`, times the sum of `|O.blockFn x|²` over the matrices `x` modulo
`π_M Q` (`ThetaLift.DescentPair.blockFn_normSq`), over the index of the level `J_M` on `W`. Divided by the
number of these matrices, it is the index of the level on `V` times the mass `c_Ψ` of the block
datum (`ThetaLift.DescentPair.stdLevelIndex_mul_blockMass`), and this is `c_Q` times a factor of the
chosen places (`ThetaLift.DescentPair.gramFactor_div_card`). -/
def DescentPair.gramFactor : ℂ :=
  stdLevelIndex O.levelGroup * Nat.card (O.TwistGL r) *
    (∏ w : O.TwistIndex, (O.twistPlace w).q : ℕ) ^ (O.rankDiff * card r) / Nat.card (O.ChosenGL r)

/-- The level index on `V` times the block mass is `O.gramFactor` divided by the number of
residue matrices of size `n × r`. -/
lemma DescentPair.stdLevelIndex_mul_blockMass : stdLevelIndex O.levelGroup * O.blockMass =
    O.gramFactor / card (n × r → (O.levelModulus 1).ResidueRing) := by
  rw [blockMass, gramFactor]
  ring

/-- The constant `c_Q = (Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{i = t + 1}^{t + r} (1 - q_w ^ (-i))`. Here `r`
is the rank of `W`, `t = O.rankDiff`, so that `V` has rank `r + t`, `q_w` is the norm of `w`, and
`Nm Q` is the product of the `q_w` over `w ∈ Q`. -/
def DescentPair.twistFactor : ℂ :=
  (∏ w : O.TwistIndex, ((O.twistPlace w).q : ℂ)) ^ (card r * O.rankDiff) *
    ∏ w : O.TwistIndex, ∏ i ∈ Icc (O.rankDiff + 1) (O.rankDiff + card r),
      (1 - ((O.twistPlace w).q : ℂ)⁻¹ ^ i)

/-- The contribution of the chosen places to the norm of one lift: the product over the chosen
places `w` of `∏_{i = t + 1}^{t + r} (1 - q_w ^ (-i))` divided by the order of `GL_r(k_w)`, with
`r` the rank of `W` and `t = O.rankDiff`. -/
def DescentPair.chosenFactor : ℂ :=
  ∏ w : O.ChosenIndex,
    (∏ i ∈ Icc (O.rankDiff + 1) (O.rankDiff + card r), (1 - ((O.chosenPlace w).q : ℂ)⁻¹ ^ i)) /
      Nat.card (GL r (ResField (O.chosenPlace w)))

omit [DecidableEq n] in
/-- The factor of the chosen places is not zero, since `q_w ^ i ≠ 1` for `i ≥ 1`. -/
lemma DescentPair.chosenFactor_ne_zero : O.chosenFactor ≠ 0 := by
  refine prod_ne_zero_iff.2 fun w _ ↦
    div_ne_zero (prod_ne_zero_iff.2 fun i hi ↦ ?_) (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [sub_ne_zero, inv_pow, ne_comm, Ne, inv_eq_one]
  exact_mod_cast (one_lt_pow₀ (O.chosenPlace w).one_lt_q (by grind : i ≠ 0)).ne'

/-- The index of the level on `V`, times the order of `∏_{w ∈ Q} GL_r(k_w)`, is the product over all
places `w` of `M` and `Q` of the index in `GL_n(k_w)` of the group that fixes the basis vectors
indexed by `O.incl`. -/
lemma DescentPair.stdLevelIndex_levelGroup_mul_card :
    stdLevelIndex O.levelGroup * Nat.card (O.TwistGL r) =
      ∏ i : O.ChosenIndex ⊕ O.TwistIndex, (MulAction.stabilizer (GL n (ResField (O.placeAt i)))
        (inclMatrix (ResField (O.placeAt i)) O.incl).col).index := by
  -- The component of the level is this group at a place of `M` and a parabolic at a place of `Q`.
  rw [stdLevelIndex, relIndex_levelOf, descentResidueLevel, Seesaw.index_pi_univ, Nat.card_pi,
    prod_sum_type,
    prod_sum_type, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun w _ ↦ index_rangeParabolic_mul_card_GL O.incl)

/-- The constant `O.gramFactor` of the Gram form of the lift for the descent pair `O`, divided by
the number of `n × r` matrices modulo `π_M Q = O.levelModulus 1`, the product of the chosen places
`M` and the places `Q` of the twist, is `O.chosenFactor * O.twistFactor`. With
`t = O.rankDiff = n - r` and `f(q) = ∏_{i = t + 1}^{t + r} (1 - q ^ (-i))`, the first is
`∏_{w ∈ M} f(q_w) / |GL_r(k_w)|` and the second is `c_Q = (Nm Q) ^ (r t) ∏_{w ∈ Q} f(q_w)`, where
`q_w` is the norm of `w` and `k_w` its residue field. -/
lemma DescentPair.gramFactor_div_card :
    O.gramFactor / card (n × r → (O.levelModulus 1).ResidueRing) = O.chosenFactor *
      O.twistFactor := by
  -- At `w ∈ Q` the index of the parabolic times the order of `GL_r(k_w)` is the index of the group
  -- that fixes `r` basis vectors. This is the number of `n × r` matrices of rank `r` over `k_w`,
  -- and `fullRankProportion w` is their proportion among all `n × r` matrices.
  let fullRankProportion (w : FinPlace E) : ℂ :=
    ∏ i ∈ Icc (O.rankDiff + 1) (O.rankDiff + card r), (1 - (w.q : ℂ)⁻¹ ^ i)
  have h_count (w : FinPlace E) :
      ((MulAction.stabilizer (GL n (ResField w)) (inclMatrix (ResField w) O.incl).col).index : ℂ) =
        w.q ^ (card n * card r) * fullRankProportion w := by
    simp only [cast_index_stabilizer_inclMatrix, card_ResField, fullRankProportion, rankDiff,
      Nat.sub_add_cancel O.rank_lt.le]
  have h_card : card (n × r → (O.levelModulus 1).ResidueRing) =
      ∏ i : O.ChosenIndex ⊕ O.TwistIndex, (O.placeAt i).q ^ (card n * card r) := by
    simp [O.card_levelModulus_residueRing, prod_pow, prod_sum_type, placeAt]
  have h_card_ne :
      (∏ i : O.ChosenIndex ⊕ O.TwistIndex, ((O.placeAt i).q : ℂ) ^ (card n * card r)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.2 (O.placeAt i).one_lt_q.ne_bot)
  calc O.gramFactor / card (n × r → (O.levelModulus 1).ResidueRing)
      = (∏ i : O.ChosenIndex ⊕ O.TwistIndex, fullRankProportion (O.placeAt i)) *
          (∏ w : O.TwistIndex, (O.twistPlace w).q : ℕ) ^ (O.rankDiff * card r) /
          Nat.card (O.ChosenGL r) := by
        rw [gramFactor, ← Nat.cast_mul, stdLevelIndex_levelGroup_mul_card, h_card]
        push_cast [h_count, prod_mul_distrib]
        field_simp [h_card_ne]
    _ = O.chosenFactor * O.twistFactor := by
        rw [chosenFactor, twistFactor, prod_sum_type, prod_div_distrib, Nat.card_pi,
          mul_comm O.rankDiff]
        push_cast [fullRankProportion, placeAt, elim_inl, elim_inr]
        ring

end ThetaLift

end
