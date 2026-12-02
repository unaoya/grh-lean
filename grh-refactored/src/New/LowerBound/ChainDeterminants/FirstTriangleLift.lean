module

public import Lib.SiegelWeil.RallisInner.SharpData
public import New.LowerBound.ChainDeterminants.SignReversedThetaLifts

/-!
# Forms at the base of a triangle and the first-edge Rallis formula

The chosen level on the lower grid and the principal level on the upper grid specify the forms
at the base. Transport them along the opposite-space isometries to each row. The first lift on that
row is injective on these forms, and its inner product is given by the Rallis formula.
-/

@[expose] public section

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

namespace Data

section Nodes

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-! ### The spaces and lifts of the triangle -/

/-- The space of forms on the hermitian space `D.gridSpace i z 0 n` at position `(i, n)` of the
triangle. Their type at infinity is `typeKernel`, the product over the infinite places of the
discrete series kernels, for `D.gridParam z i 0 n`, which is twice the discrete series parameter. -/
abbrev TriangleForm : Type :=
  (D.gridSpace i z 0 n).Form (FormKernel.ofHC (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The action of the finite adelic unitary group by right translation on the forms at position
`(i, n)` of the triangle. -/
abbrev triangleRep : Representation ℂ (Gf D.E (D.GridIndex z 0 n)) (D.TriangleForm z i n) :=
  formRep (D.gridSpace i z 0 n) (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- Right translation at a triangle node is the action of its form representation. -/
lemma triangleRep_apply (g : Gf D.E (D.GridIndex z 0 n)) (y : D.TriangleForm z i n) :
    D.triangleRep z i n g y =
      formRep (D.gridSpace i z 0 n) (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n)) g y :=
  rfl

/-- The theta lift from the forms at position `(i, n)` of the triangle to those at `(i, n + 1)`,
for the twist `ϑ`. It adds the block `n + i + 1`. Its character `gridChar ϑ (!z) (n + i)` is the
character `liftChar` of index `n + i + 1`, twisted by `ϑ ^ (n + i + 1)` if `z` is false, times a
power of `upsilonU1`. Its polynomial at infinity `gridHarmonic` is the joint harmonic for the
weights of this character and the parameters of the two nodes, not negated (flag `false`). Its
finite datum is the point datum `New.Exchange.pointDatum` modulo `New.Data.triangleModulus`. -/
def triangleLift : D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modLift (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1)) (D.gridChar ϑ (!z) (n + i))
    (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))
    (pointDatum (triangleModulus z ϑ).ResidueRing)
    (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

/-- For each `i`, the linear isometric isomorphism from forms at `(0, 0)` to forms at `(i, 0)`,
composed of `i` passages `New.formNegEquiv` to the opposite hermitian space. -/
def triangleNegEquiv : ∀ i : ℕ, D.TriangleForm z 0 0 ≃ₗᵢ[ℂ] D.TriangleForm z i 0
  | 0 => LinearIsometryEquiv.refl ℂ (D.TriangleForm z 0 0)
  -- each row is the opposite space of the row before it
  | i + 1 => (triangleNegEquiv i).trans (formNegEquiv (D.gridSpace i z 0 0) (D.gridParam z i 0 0))

/-- The isometry to row `i + 1` is the one to row `i` followed by passage to the opposite space. -/
lemma triangleNegEquiv_succ_apply (y : D.TriangleForm z 0 0) :
    D.triangleNegEquiv z (i + 1) y =
      formNegEquiv (D.gridSpace i z 0 0) (D.gridParam z i 0 0) (D.triangleNegEquiv z i y) :=
  rfl

/-- The level at the base corner of the triangle: the level `D.chosenLevel` on Y₀ if `z` is false;
if `z` is true, the principal level of `D.gridLevelGen`, the power `ϖ ^ D.natB` of the generator `ϖ`
of the product of the chosen places. -/
abbrev triangleBaseLevel : ∀ z : Bool, Subgroup (Gf D.E (D.GridIndex z 0 0))
  | false => D.chosenLevel
  | true => principalLevel (D.GridIndex true 0 0) D.gridLevelGen

/-- On the lower chain, the base level is the chosen level. -/
lemma triangleBaseLevel_false : D.triangleBaseLevel false = D.chosenLevel := rfl

/-- On the upper chain, the base level is the principal level of `gridLevelGen`. -/
lemma triangleBaseLevel_true :
    D.triangleBaseLevel true = principalLevel (D.GridIndex true 0 0) D.gridLevelGen := rfl

/-- The space of forms at the base corner of the triangle that are fixed by the level
`New.Data.triangleBaseLevel`. -/
def triangleBase : Submodule ℂ (D.TriangleForm z 0 0) :=
  levelSpace (D.triangleRep z 0 0) (D.triangleBaseLevel z)

lemma mem_triangleBase_iff (v : D.TriangleForm z 0 0) :
    v ∈ D.triangleBase z ↔ ∀ u ∈ D.triangleBaseLevel z, D.triangleRep z 0 0 u v = v := by
  change (∀ u : D.triangleBaseLevel z, D.triangleRep z 0 0 u.val v = (1 : ℂ) • v) ↔ _
  simp

/-- The isometric embedding of `New.Data.triangleBase` in the forms at `(i, 0)`, through
`New.Data.triangleNegEquiv`. -/
abbrev triangleEmbedding : D.triangleBase z →ₗᵢ[ℂ] D.TriangleForm z i 0 :=
  (D.triangleNegEquiv z i).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ

/-- The embedding sends a base form to its copy at `(i, 0)` by `triangleNegEquiv`. -/
lemma triangleEmbedding_apply (y : D.triangleBase z) :
    D.triangleEmbedding z i y = D.triangleNegEquiv z i y := rfl

/-- The isometries `New.Data.triangleNegEquiv` commute with right translation by the finite adelic
group. -/
theorem triangleNegEquiv_triangleRep (k : Gf D.E (D.GridIndex z 0 0)) (y : D.TriangleForm z 0 0)
    (i : ℕ) :
    D.triangleNegEquiv z i (D.triangleRep z 0 0 k y) = D.triangleRep z i 0 k
      (D.triangleNegEquiv z i y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [triangleNegEquiv_succ_apply, triangleNegEquiv_succ_apply, ih]
    exact formNegEquiv_formRep (D.gridSpace i z 0 0) (D.gridParam z i 0 0) k
      (D.triangleNegEquiv z i y)

/-! ### The first lift -/

lemma triangleBaseLevel_le_stdLevel : D.triangleBaseLevel z ≤ stdLevel D.E (D.GridIndex z 0 0) := by
  cases z
  · exact levelOf_le_stdLevel
  · exact principalLevel_le_stdLevel

/-- For a form `y` of `New.Data.triangleBase`, its image `D.triangleNegEquiv z i y` in row `i` is
fixed by `D.triangleRep z i 0 u` for every `u` in `New.Data.triangleBaseLevel`. -/
lemma triangleRep_triangleNegEquiv_of_mem_triangleBaseLevel (y : D.triangleBase z)
    {u : Gf D.E (D.GridIndex z 0 0)} (hu : u ∈ D.triangleBaseLevel z) :
    D.triangleRep z i 0 u (D.triangleNegEquiv z i y) = D.triangleNegEquiv z i y := by
  rw [← triangleNegEquiv_triangleRep, (D.mem_triangleBase_iff z y).mp y.prop u hu]

/-- The principal level of the modulus of the triangle is contained in the base level. -/
lemma levelOfSubgroup_bot_le_triangleBaseLevel :
    (triangleModulus z ϑ).levelOfSubgroup ⊥ ≤ D.triangleBaseLevel z := by
  rintro _ ⟨u, hu_one : (triangleModulus z ϑ).reductionGL u = 1, rfl⟩
  cases z
  · exact D.levelY_le_chosenLevel ϑ 0 ⟨u, (LevelPlaces.ker_reductionGL_eq _).le hu_one, rfl⟩
  · exact (mem_principalLevel_iff gridModulus_one_ideal _).mpr hu_one

/-- The copy in row `i` of a form of `New.Data.triangleBase` is fixed by the principal level of the
modulus `New.Data.triangleModulus z ϑ`. -/
lemma hasLevel_triangleNegEquiv (y : D.triangleBase z) :
    HasLevel (D.triangleNegEquiv z i y).val ((triangleModulus z ϑ).levelOfSubgroup ⊥) :=
  fun _ hu ↦ congrFun <| congrArg Subtype.val <|
    D.triangleRep_triangleNegEquiv_of_mem_triangleBaseLevel z i y
    (D.levelOfSubgroup_bot_le_triangleBaseLevel z ϑ hu)

end Nodes

/-- Extend an integral point at the start of the first triangle lift by the identity on the
new block. -/
def triangleFirstLiftPoint {P : Parameters} (D : Data P) (z : Bool)
    (u : Gf D.E (D.GridIndex z 0 0)) : Gf D.E (D.GridIndex z 0 (0 + 1)) :=
  U.blockSumOne (u, 1)

/-- The character factor of the pair consisting of a point and its block extension. -/
def triangleFirstLiftPointFactor {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (u : Gf D.E (D.GridIndex z 0 0)) : ℂ :=
  pairChar (s := D.gridSigns z i 0 0) (s' := D.gridSigns z i 0 (0 + 1))
    (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 0))
    (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
    ((1, u), (1, D.triangleFirstLiftPoint z u))

/-- Let `i < D.m`, the number of lifts of the data `D`, and let `triangleLift z ϑ i 0` be the theta
lift, for the twist `ϑ`, from forms at the node `(i, 0)` of the triangle `z` to forms at `(i, 1)`.
The lift intertwines right translation by an integral point `u` at `(i, 0)` with right translation
by its block extension at `(i, 1)`, up to the character factor of absolute value `1`. -/
lemma triangleFirstLiftPoint_spec {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (u : stdLevel D.E (D.GridIndex z 0 0)) :
    let g := D.triangleFirstLiftPoint z u.val;
    let c := D.triangleFirstLiftPointFactor z ϑ i u.val;
    ‖c‖ = 1 ∧ ∀ f : D.TriangleForm z i 0,
      D.triangleRep z i (0 + 1) g (D.triangleLift z ϑ i 0 f) =
        c • D.triangleLift z ϑ i 0 (D.triangleRep z i 0 u.val f) := by
  -- The integral block extension `g` reduces to `u ⊕ 1`. The pair `(u, g)` fixes `x₀`,
  -- the support of `pointDatum`, so it acts on the datum through the character `pairChar`.
  let 𝔪 : Modulus D.E := triangleModulus z ϑ
  let B : Type := Fin (D.t - z.toNat)
  let g : stdLevel D.E (D.GridIndex z 0 0 ⊕ B) :=
    ⟨D.triangleFirstLiftPoint z u.val, mem_stdLevel.2 (by
      rintro (i | i) (j | j)
      · exact mem_stdLevel.1 u.prop i j
      · exact zero_mem _
      · exact zero_mem _
      · change (1 : Matrix B B (𝔸f D.E)) i j ∈ Ô D.E
        rw [Matrix.one_apply]
        split <;> simp)⟩
  have hg : 𝔪.reductionGL g = blockGL (𝔪.reductionGL u, (1 : GL B 𝔪.ResidueRing)) := by
    apply Units.ext
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rfl
    · exact map_zero 𝔪.reduction
    · exact map_zero 𝔪.reduction
    · have h_entry : ((1 : Matrix B B (Ô D.E)) i j : 𝔸f D.E) =
          (1 : Matrix B B (𝔸f D.E)) i j := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have h_mem : (1 : Matrix B B (𝔸f D.E)) i j ∈ Ô D.E :=
        h_entry ▸ ((1 : Matrix B B (Ô D.E)) i j).property
      change 𝔪.reduction ⟨(1 : Matrix B B (𝔸f D.E)) i j, h_mem⟩ =
        (1 : Matrix B B 𝔪.ResidueRing) i j
      rw [show (⟨_, h_mem⟩ : Ô D.E) = (1 : Matrix B B (Ô D.E)) i j from
        Subtype.ext h_entry.symm]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
  let x₀ : Matrix (D.GridIndex z 0 0 ⊕ B) (D.GridIndex z 0 0) 𝔪.ResidueRing := inclMatrix _ .inl
  have h_fix : x₀ = (𝔪.reductionGL g)⁻¹.val * x₀ * (𝔪.reductionGL u).val := by
    rw [hg, ← map_inv]
    simp [x₀, inclMatrix_inl, fromBlocks_mul_fromRows]
  -- the data of the lift form an edge, because the parameters at its two ends correspond
  have h_edge := isEdgeFamily_of_paramsCorrespond (fun ϑ : D.MFoldTwist ↦ D.gridChar ϑ (!z) (0 + i))
    false (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (0 + i) _)
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (0 + i) _)
    (D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega) (.inr rfl))
  exact ⟨Circle.norm_coe _, (h_edge.isArrow_lift _ _ (pointDatum _)
    ϑ).formRep_formLift_of_eq_smul (pairWeil_modDatum_single u g h_fix)⟩

/-- Let `F` be the finite datum of the theta lift from the hermitian space `gridSpace` at the node
`(i, 0)` of the triangle `z` to that at `(i, 1)`: the indicator function `pointDatum` of the
inclusion matrix modulo `𝔪 = triangleModulus z ϑ`, and the vacuum off `𝔪` (`vacuumDatum`). For the
character `gridChar` of the lift on the target, `F` is sharp for the principal level
`J = 𝔪.levelOfSubgroup ⊥`: at the places of `𝔪` its matrix coefficient is `⟨F, F⟩` times the
indicator function of `J`. Its mass `⟨F, F⟩ / [K₀ : J]`, with `K₀ = stdLevel` the integral points,
is the inverse of the number of matrices of this size modulo `𝔪`, divided by `triangleGLCard z ϑ 0`,
the order of the general linear group of the source modulo `𝔪`. -/
lemma isSharp_pointDatum {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ) :
    IsSharp (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
      (triangleModulus z ϑ).places.conjClosure
      (vacuumDatum (D.gridSpace i z 0 0) (D.gridSpace i z 0 (0 + 1)) (triangleModulus z ϑ)
        (pointDatum (triangleModulus z ϑ).ResidueRing)).val
      ((triangleModulus z ϑ).levelOfSubgroup ⊥)
      (1 / card (D.GridIndex z 0 (0 + 1) × D.GridIndex z 0 0 → (triangleModulus z ϑ).ResidueRing) /
        triangleGLCard z ϑ 0) := by
  let 𝔪 : Modulus D.E := triangleModulus z ϑ
  let M : Type := Matrix (D.GridIndex z 0 0 ⊕ Fin (D.t - z.toNat)) (D.GridIndex z 0 0) 𝔪.ResidueRing
  let x₀ : M := inclMatrix _ .inl
  let F : M → ℂ := Pi.single x₀ 1
  -- on the support of the datum, the transpose of the inclusion is a left inverse
  have h_left_inv (x : M) (hx : F x ≠ 0) : x₀ᵀ * x = 1 := by
    obtain rfl : x = x₀ := by simpa [F, Pi.single_apply] using hx
    exact inclMatrix_transpose_mul_self .inl
  have h_norm : star F ⬝ᵥ F = 1 := by simp [F]
  rw [← h_norm]
  refine isSharp_vacuumDatum_of_mul_eq_one (D.gridSpace i z 0 (0 + 1)) _
    (.inr nonempty_modulus_places) x₀ᵀ
    h_left_inv (fun w hw ↦ ?_) (h_norm.trans_ne one_ne_zero)
  -- the character has trivial tame part off the modulus
  cases z <;> exact (descentPair ..).tame_eq_one w fun hw' ↦ hw (places_levelModulus.ge hw')

/-- The first lift of row `i`, read on forms at the base corner: the copy of `y` at `(i, 0)`
(`New.Data.triangleNegEquiv`) is lifted to `(i, 1)`. -/
abbrev triangleFirstLift {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    (y : D.TriangleForm z 0 0) : D.TriangleForm z i (0 + 1) :=
  D.triangleLift z ϑ i 0 (D.triangleNegEquiv z i y)

/-- The cosets, in the finite adelic group at the base corner, of the points that are integral off
the places of `New.Data.triangleModulus z ϑ` and their conjugates. -/
abbrev TriangleCoset {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) : Type :=
  Gf D.E (D.GridIndex z 0 0) ⧸
    localLevel (D.GridIndex z 0 0) (triangleModulus z ϑ).places.conjClosureᶜ

/-- The term at the coset `γ` of the series for the inner product of two first lifts of row `i`.
It is `New.SiegelWeil.cosetTerm M b`, the number `⟪x, g y⟫` times `vacuumCoeff M b g` at the
representative `g` of `γ`, for the rank `M` and the character `b` of the target of the lift, divided
by the number of maps from `GridIndex z 0 1 × GridIndex z 0 0` to the residue ring of the
modulus. -/
abbrev triangleRallisTerm {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    (x y : D.TriangleForm z 0 0) (γ : D.TriangleCoset z ϑ) : ℂ :=
  cosetTerm (card (D.GridIndex z 0 1)) (D.gridChar ϑ (!z) i (D.GridIndex z 0 1))
      (triangleModulus z ϑ).places.conjClosureᶜ x y γ /
    card (D.GridIndex z 0 1 × D.GridIndex z 0 0 → (triangleModulus z ϑ).ResidueRing)

/-- For either grid `z`, the index set `D.GridIndex z 0 1` of the node `(0, 1)` has more than twice
as many elements as the index set of the node `(0, 0)`, so Rallis' formula applies to the first lift
of each row. -/
lemma two_mul_card_gridIndex_zero_lt {P : Parameters} (D : Data P) (z : Bool) :
    2 * card (D.GridIndex z 0 0) < card (D.GridIndex z 0 1) := by
  rw [card_gridIndex, card_gridIndex]
  grind [Bool.toNat_le]

/-- Let `i < D.m`, the number of lifts of the data `D`. Let `a = triangleFirstLift z ϑ i` copy a
form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lift it to `(i, 1)`, and let `y`
lie in `triangleBase`, the forms at the corner fixed by `triangleBaseLevel`. A form `v` at the
corner with `⟪v, x⟫ = ⟪a y, a x⟫` for all `x` lies in `triangleBase`. -/
lemma mem_triangleBase_of_inner_eq_inner_triangleFirstLift {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (y : D.triangleBase z) {v : D.TriangleForm z 0 0}
    (hv : ∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y,
      D.triangleFirstLift z ϑ i x⟫) :
    v ∈ D.triangleBase z := by
  -- Test `u v = v` against all translates `u x`, and move `u` across the lift.
  refine (D.mem_triangleBase_iff z v).mpr fun u hu ↦ ?_
  let g := D.triangleFirstLiftPoint z u
  let c := D.triangleFirstLiftPointFactor z ϑ i u
  obtain ⟨hc, h_law⟩ :=
    D.triangleFirstLiftPoint_spec z ϑ i hi ⟨u, D.triangleBaseLevel_le_stdLevel z hu⟩
  change ‖c‖ = 1 at hc
  let a : D.TriangleForm z 0 0 → D.TriangleForm z i (0 + 1) := D.triangleFirstLift z ϑ i
  let π : Representation ℂ (Gf D.E (D.GridIndex z 0 0)) (D.TriangleForm z 0 0) :=
    D.triangleRep z 0 0
  have h_move (x : D.TriangleForm z 0 0) : D.triangleRep z i (0 + 1) g (a x) = c • a (π u x) := by
    rw [h_law, ← triangleNegEquiv_triangleRep]
  have h_fixed : π u y = y := (D.mem_triangleBase_iff z y).mp y.prop u hu
  -- `π u` is surjective, so it is enough to test against the translates `π u x`
  refine ext_inner_right ℂ ((π.apply_bijective u).surjective.forall.mpr fun x ↦ ?_)
  calc ⟪π u v, π u x⟫ = ⟪a y, a x⟫ := by rw [inner_formRep, hv]
    _ = ⟪c • a (π u y), c • a (π u x)⟫ := by rw [← h_move, ← h_move, inner_formRep]
    _ = ⟪a y, a (π u x)⟫ := by
      simp [h_fixed, mul_comm _ (conj c), ← mul_assoc, conj_mul', hc]
    _ = ⟪v, π u x⟫ := (hv _).symm

/-- For `i < D.m`, the first lift of row `i` is injective on `New.Data.triangleBase`. -/
lemma eq_zero_of_triangleFirstLift_eq_zero {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (y : D.triangleBase z)
    (hy : D.triangleFirstLift z ϑ i y = 0) : y = 0 := by
  -- The point datum `pointDatum` is sharp for a level that fixes the copy of `y`.
  have h_rallis :=
    (rallis_inner_product_cosetTerm_spec (S := D.gridSpace i z 0 0) (T := D.gridSpace i z 0 (0 + 1))
      (D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega)
        (.inr rfl)).isEdge_jointHarmonic
      (D.two_mul_card_gridIndex_zero_lt z)).2
  have h_copy : D.triangleNegEquiv z i y = 0 :=
    (h_rallis _ _ (D.isSharp_pointDatum z ϑ i) _ (D.hasLevel_triangleNegEquiv z ϑ i y)).1 hy
  simpa using h_copy

/-- The first edge's Rallis factor is the Petersson factor of its joint harmonic `v`,
with the two grid weights and the form type of the source. -/
noncomputable def triangleFirstLiftRallisFactor {P : Parameters} (D : Data P) (z : Bool) (i : ℕ) : ℂ :=
  let γ := D.gridWeight (!z) (0 + i) (D.GridIndex z 0 0)
  let γ' := D.gridWeight (!z) (0 + i) (D.GridIndex z 0 (0 + 1))
  let e := typeKernel (D.gridParam z i 0 0) (D.gridSigns z i 0 0)
  let v := jointHarmonic γ γ' (D.gridParam z i 0 0) (D.gridParam z i 0 (0 + 1))
    (D.gridSigns z i 0 0) (D.gridSigns z i 0 (0 + 1))
  rallisPeterssonFactor (D.gridSpace i z 0 (0 + 1)) γ γ' e v

/-- The inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner
`(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of
lifts of the data `D`. Put `C = triangleFirstLiftRallisFactor z i`. For every twist `ϑ` and form `y` at the
corner fixed by the base level (`triangleBase`) and every form `x` at the corner, the series of the
terms `C * triangleRallisTerm` converges to `triangleGLCard z ϑ 0 * ⟪a x, a y⟫`; the first factor is
the order of the general linear group of the corner modulo `𝔪 = triangleModulus z ϑ`. -/
lemma hasSum_triangleRallisTerm {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∀ (ϑ : D.MFoldTwist) (y : D.triangleBase z) (x : D.TriangleForm z 0 0),
      HasSum (fun γ : D.TriangleCoset z ϑ ↦
        D.triangleFirstLiftRallisFactor z i * D.triangleRallisTerm z ϑ i x y γ)
        (triangleGLCard z ϑ 0 * ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫) := by
  -- Apply Rallis' inner product formula to the first edge of row `i` with the point datum
  -- `pointDatum`, which is sharp for a level that fixes the copy of `y`.
  intro ϑ y x
  let C := D.triangleFirstLiftRallisFactor z i
  have h_rallis :=
    (rallis_inner_product_cosetTerm_spec (S := D.gridSpace i z 0 0) (T := D.gridSpace i z 0 (0 + 1))
      (D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega)
        (.inr rfl)).isEdge_jointHarmonic
      (D.two_mul_card_gridIndex_zero_lt z)).2
  let term (γ : D.TriangleCoset z ϑ) : ℂ :=
    cosetTerm (card (D.GridIndex z 0 (0 + 1))) (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
      (triangleModulus z ϑ).places.conjClosureᶜ (D.triangleNegEquiv z i x)
        (D.triangleNegEquiv z i y) γ
  have h_sum : HasSum
      (fun γ : D.TriangleCoset z ϑ ↦ C * (1 / card (D.GridIndex z 0 (0 + 1) × D.GridIndex z 0 0 →
        (triangleModulus z ϑ).ResidueRing) / triangleGLCard z ϑ 0) * term γ)
      ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫ :=
    (h_rallis _ _ (D.isSharp_pointDatum z ϑ i) _ (D.hasLevel_triangleNegEquiv z ϑ i y)).2 _
  -- multiply by `triangleGLCard z ϑ 0`, which cancels against the mass of the datum
  refine (h_sum.mul_left (triangleGLCard z ϑ 0 : ℂ)).congr_fun fun γ ↦ ?_
  simp [term, cosetTerm, ← triangleNegEquiv_triangleRep, field, -Bool.cond_eq_ite]

/-- Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form
from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`,
the number of lifts of the data `D`. Put `C = triangleFirstLiftRallisFactor z i`. For every twist `ϑ` and every
form `y` at the corner fixed by `triangleBaseLevel` (`triangleBase`) two statements hold. (a) If `v`
satisfies `⟪v, x⟫ = ⟪a y, a x⟫` for all `x`, then `v` lies in `triangleBase`, and `v = 0` implies
`y = 0`. (b) For every form `x` at the corner, the series of the terms `C * triangleRallisTerm`,
multiples of `⟪x, g y⟫`, over the cosets `TriangleCoset` of the finite points `g` modulo those
integral off `𝔪 = triangleModulus z ϑ` and its conjugate, converges to
`triangleGLCard z ϑ 0 * ⟪a x, a y⟫`; the first factor is the order of the general linear group of
the corner modulo `𝔪`. -/
theorem triangleFirstLiftRallis_spec {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∀ (ϑ : D.MFoldTwist) (y : D.triangleBase z),
      (∀ v : D.TriangleForm z 0 0,
        (∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y,
          D.triangleFirstLift z ϑ i x⟫) →
          v ∈ D.triangleBase z ∧ (v = 0 → y = 0)) ∧
      ∀ x : D.TriangleForm z 0 0,
        HasSum (fun γ : D.TriangleCoset z ϑ ↦
        D.triangleFirstLiftRallisFactor z i * D.triangleRallisTerm z ϑ i x y γ)
          (triangleGLCard z ϑ 0 * ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫) := by
  intro ϑ y
  refine ⟨fun v hv ↦ ⟨?_, fun hv_zero ↦ ?_⟩, D.hasSum_triangleRallisTerm z i hi ϑ y⟩
  · exact D.mem_triangleBase_of_inner_eq_inner_triangleFirstLift z ϑ i hi y hv
  · -- if `v = 0` then the lift of `y` has norm zero
    apply D.eq_zero_of_triangleFirstLift_eq_zero z ϑ i hi y
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hv, hv_zero, inner_zero_left]

end Data

end New

end TriangleArrows

end
