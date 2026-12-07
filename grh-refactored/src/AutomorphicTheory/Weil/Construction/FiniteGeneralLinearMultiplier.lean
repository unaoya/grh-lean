module

public import NumberTheory.CyclotomicTower.Weil.Construction.WeilData
public import NumberTheory.ClassField.SplittingCharacters.TraceOneAdele
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import AutomorphicTheory.Weil.Construction.FiniteHeisenbergVacuum
public import AutomorphicTheory.Weil.Construction.SaturatingMatrices

/-!
# The finite multiplier on the general linear group

The character of the determinant of a saturating matrix gives the multiplier. Its squared
modulus is a lattice index.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

namespace UnitaryGroups.Gf
end UnitaryGroups.Gf
namespace Weil.stdLattice
end Weil.stdLattice

@[expose] public section


noncomputable section

namespace Weil

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  IsSaturating

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilArithmeticData E]

/-! ### The multiplier on `GL_ι(𝔸_f)` -/

/-- The homomorphism x ↦ υ(x)|x|^(−1/2) from the ideles of E to ℂ, with υ the splitting
character and |x| the idele norm. -/
@[local simp]
def chiAdelic : (𝔸 E)ˣ →* ℂ where
  toFun x := υ.1 x * (↑√(ideleAbs x))⁻¹
  map_one' := by simp
  map_mul' := by simp [field]

/-- The character x ↦ υ(x)|x|^(−1/2) of the finite ideles of E, x being extended by 1 at
infinity. -/
def chiFin : (𝔸f E)ˣ →* ℂ := chiAdelic (E := E).comp finIdeleIncl

/-- The character `χ_f = υ |·|^(-1/2)` of the finite ideles (`Weil.chiFin`) takes the same value on
two finite ideles that have the same valuation at every finite place. -/
private lemma chiFin_congr {x y : (𝔸f E)ˣ} (h_val : ∀ w : FinPlace E, v (x.val w) = v (y.val w)) :
    chiFin x = chiFin y := by
  simp [chiFin, upsilon_eq_prod_mul_of_v_eq y, ideleAbs, FinitePlace.norm_def, h_val]

/-- For g in GL_ι(𝔸_f), Δ_f(g) = χ_f(det u), where u is the matrix `Weil.saturatingElem` chosen for
g, with uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι. -/
def glMultiplier : ℂ := chiFin (GeneralLinearGroup.det (saturatingElem g).val)

lemma IsSaturating.glMultiplier_eq (h : IsSaturating (Ô E).matrix b u) :
    glMultiplier b = chiFin u.det := by
  refine chiFin_congr fun w ↦ ?_
  simpa [← evalAt_apply, RingHom.map_det] using (h.map_evalAt w).v_det_saturatingElem

private lemma chiFin_det_eq_one_of_mem (hk : k ∈ intGL ι (Ô E)) : chiFin k.det = 1 := by
  refine (chiFin_congr fun w ↦ ?_).trans chiFin.map_one
  simpa [← evalAt_apply, RingHom.map_det] using (mem_intGL_iff_det.1 (mem_intGL_Ô.1 hk w)).2

/-- Let `g`, `k`, `k'` be in `GL_ι(𝔸_f)` for the finite adeles of `E`, with `k` and `k'` in the
integral subgroup `GL_ι(Ô)`. Then the multiplier `Δ_f` (`Weil.glMultiplier`) takes the same value
at `k * g * k'` and at `g`. -/
lemma glMultiplier_mul_of_mem (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E)) :
    glMultiplier (k * g * k') = glMultiplier g := by
  obtain ⟨u, h⟩ := IsSaturating.exists_isSaturating g
  rw [(h.mul_of_mem_intGL hk hk').glMultiplier_eq, h.glMultiplier_eq, map_mul, map_mul,
    chiFin_det_eq_one_of_mem (inv_mem hk'), one_mul]

/-! ### The formula in the elementary divisors, and the laws -/

/-- The multiplier in terms of elementary divisors: if `k`, `k'` lie in `GL_ι(Ô)`, the multiplier of
`k * diag(d) * k'` is the product of `χ_f` at the denominators of the `d i`. As `χ_f` depends only
on orders (`Weil.chiFin_congr`), this is `∏_w χ_f(ϖ_w) ^ (∑_i max 0 (-μ_{w,i}))`, where `μ_{w,i}` is
the order of `d i` at `w`. -/
private theorem glMultiplier_mul_diagGL_mul (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E))
    (d : ι → (𝔸f E)ˣ) :
    glMultiplier (k * diagGL d * k') = ∏ i : ι, chiFin (denominatorIdele (d i)) := by
  have h_det : (diagGL fun i : ι ↦ denominatorIdele (d i)).det = ∏ i : ι, denominatorIdele (d i) :=
    Units.ext (by simp)
  rw [glMultiplier_mul_of_mem _ hk hk', (isSaturating_diagGL d).glMultiplier_eq, h_det, map_prod]

/-- Let `den x` be the denominator of a finite idele `x` (`Weil.denominatorIdele`). Then
`χ_f (den x⁻¹) = χ_f x * χ_f (den x)` for `χ_f = υ |·|^(-1/2)`: this is the identity
`max 0 μ = μ + max 0 (-μ)` for the orders `μ` of `x`. -/
private lemma chiFin_denominatorIdele_inv (x : (𝔸f E)ˣ) :
    chiFin (denominatorIdele x⁻¹) = chiFin x * chiFin (denominatorIdele x) := by
  refine (chiFin_congr fun w ↦ ?_).trans (chiFin.map_mul x (denominatorIdele x))
  have h_inv : x⁻¹.val w = (x.val w)⁻¹ := map_units_inv (evalAt w) x
  have h_ne : v (x.val w) ≠ 0 := by simpa using (x.isUnit.map (evalAt w)).ne_zero
  have h_max : max 1 (v (x.val w))⁻¹ = (v (x.val w))⁻¹ * max 1 (v (x.val w)) := by
    rw [mul_max, mul_one, inv_mul_cancel₀ h_ne, max_comm]
  simp [v_denominatorIdele, h_inv, h_max, mul_comm]

/-- The character `χ_f = υ |·|^(-1/2)` of the finite ideles turns the conjugation of `E` into
complex conjugation, as `υ (star x)` is the inverse of `υ x` on the unit circle. -/
private lemma chiFin_star (x : (𝔸f E)ˣ) : chiFin (star x) = conj (chiFin x) := by
  have h_incl : finIdeleIncl (star x) = star (finIdeleIncl x) :=
    Units.ext (Prod.ext (star_one _).symm rfl)
  simp [chiFin, h_incl, chiAdelic, ← Circle.coe_inv_eq_conj, ← υ_star]

/-- For a finite idele `x`, the value of `χ_f = υ |·|^(-1/2)` at the denominator
(`Weil.denominatorIdele`) of `star x` is the complex conjugate of its value at the denominator of
`x`. -/
private lemma chiFin_denominatorIdele_star (x : (𝔸f E)ˣ) :
    chiFin (denominatorIdele (star x)) = conj (chiFin (denominatorIdele x)) := by
  rw [← chiFin_star]
  exact chiFin_congr fun w ↦ by simp only [v_denominatorIdele, Units.coe_star, v_star_apply]

/-- For an invertible matrix `g` over the finite adeles of `E`, Δ_f(g⁻¹) = υ(det g)|det g|^(−1/2)
Δ_f(g), where `chiFin` is the character x ↦ υ(x)|x|^(−1/2) with υ the splitting character of the
Weil data. Here Δ_f(g) = χ_f(det u) (`Weil.glMultiplier`), where `u` is the chosen matrix with
uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι. -/
lemma glMultiplier_inv : glMultiplier g⁻¹ = chiFin g.det * glMultiplier g := by
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul g
  have h_inv : (k * diagGL d * k')⁻¹ = k'⁻¹ * diagGL d⁻¹ * k⁻¹ := by simp [map_inv, mul_assoc]
  have h_det : chiFin (k * diagGL d * k').det = ∏ i : ι, chiFin (d i) := by
    have h_diag : (diagGL d).det = ∏ i : ι, d i := Units.ext (by simp)
    simp [chiFin_det_eq_one_of_mem hk, chiFin_det_eq_one_of_mem hk', h_diag]
  rw [h_inv, glMultiplier_mul_diagGL_mul (inv_mem hk') (inv_mem hk), h_det,
    glMultiplier_mul_diagGL_mul hk hk', ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ chiFin_denominatorIdele_inv (d i)

/-- An invertible matrix `g` over the finite adeles and its transpose have the same elementary
divisors, hence the same multiplier `Δ_f` (`Weil.glMultiplier`). -/
private lemma glMultiplier_transposeGL : glMultiplier (transposeGL g) = glMultiplier g := by
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul g
  have h_transpose : transposeGL (k * diagGL d * k') = transposeGL k' * diagGL d * transposeGL k :=
    Units.ext (by simp [mul_assoc])
  rw [h_transpose, glMultiplier_mul_diagGL_mul hk hk', glMultiplier_mul_diagGL_mul
    ((transposeGL_mem_intGL_iff k').2 hk') ((transposeGL_mem_intGL_iff k).2 hk)]

/-- If `u` saturates `b`, then `Weil.glMultiplier` of the transpose of `b` is also `χ_f (det u)`. -/
lemma IsSaturating.glMultiplier_transpose (h : IsSaturating (Ô E).matrix b u)
    (h_transpose : b'.val = bᵀ) : glMultiplier b' = chiFin u.det := by
  have hb' : b' = transposeGL b := Units.ext h_transpose
  rw [hb', glMultiplier_transposeGL, h.glMultiplier_eq]

/-- For `γ` in `GL_ι` over the finite adeles of the CM field `E`, applying the conjugation of `E`
entrywise to `γ` replaces its multiplier Δ_f(γ) (`Weil.glMultiplier`) by the complex conjugate. Here
Δ_f(γ) = χ_f(det u), where χ_f(x) = υ(x)|x|^(−1/2) (`Weil.chiFin`) and `u` is the chosen matrix with
uÔ^ι = Ô^ι ∩ γ⁻¹Ô^ι. -/
private lemma glMultiplier_map_star (γ : GL ι (𝔸f E)) :
    glMultiplier (γ.map (starRingEnd (𝔸f E))) = conj (glMultiplier γ) := by
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul γ
  have h_mem {x : GL ι (𝔸f E)} (hx : x ∈ intGL ι (Ô E)) :
      x.map (starRingEnd (𝔸f E)) ∈ intGL ι (Ô E) :=
    mem_intGL.2 ⟨fun i j ↦ star_mem_Ô ((mem_intGL.1 hx).1 i j),
      fun i j ↦ star_mem_Ô ((mem_intGL.1 hx).2 i j)⟩
  have h_diag : (diagGL d).map (starRingEnd (𝔸f E)) = diagGL fun i : ι ↦ star (d i) :=
    Units.ext (diagonal_map (star_zero _))
  rw [map_mul, map_mul, h_diag, glMultiplier_mul_diagGL_mul (h_mem hk) (h_mem hk')]
  simp [glMultiplier_mul_diagGL_mul hk hk', chiFin_denominatorIdele_star]

/-- Let E be a CM field with Weil data and `b` an element of `GL_ι(𝔸_f)`. The multiplier `Δ_f`
(`Weil.glMultiplier`) of the conjugate transpose `star b` is the complex conjugate of `Δ_f b`. Here
Δ_f(b) = χ_f(det u), where u is the chosen matrix with uÔ^ι = Ô^ι ∩ b⁻¹Ô^ι, χ_f = υ|·|^(−1/2), and
υ is the splitting character of the Weil data. -/
lemma glMultiplier_star : glMultiplier (star b) = conj (glMultiplier b) := by
  have h_star : star b = transposeGL (b.map (starRingEnd (𝔸f E))) := Units.ext rfl
  rw [h_star, glMultiplier_transposeGL, glMultiplier_map_star]

/-- Let `b`, `b'` be invertible `ι × ι` matrices over the finite adeles of `E` such that at every
finite place at least one of them has component `1`. Then the multiplier `Δ_f` (`Weil.glMultiplier`)
satisfies `Δ_f (b * b') = Δ_f b * Δ_f b'`. Here `Δ_f g = χ_f (det u)`, where `u` is a chosen matrix
with `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`. -/
lemma glMultiplier_mul_of_map_evalAt_eq_one
    (h_supp : ∀ x : FinPlace E, b.map (evalAt x) = 1 ∨ b'.map (evalAt x) = 1) :
    glMultiplier (b * b') = glMultiplier b * glMultiplier b' := by
  -- The valuation at `w` of the determinant of the chosen matrix depends only on the component at
  -- `w`, and it is `1` for the component `1`.
  rw [glMultiplier, glMultiplier, glMultiplier, ← map_mul]
  refine chiFin_congr fun w ↦ ?_
  have h_local {x y : GL ι (𝔸f E)} (hxy : x.map (evalAt w) = y.map (evalAt w)) :
      v ((saturatingElem x).val.val.det w) = v ((saturatingElem y).val.val.det w) := by
    obtain ⟨u, hu⟩ : ∃ u : GL ι (𝔸f E), IsSaturating (Ô E).matrix y u := exists_isSaturating y
    have h_sat : IsSaturating (LocInt w).matrix (x.map (evalAt w)) (u.map (evalAt w)) := by
      simpa only [hxy] using hu.map_evalAt w
    rw [h_sat.v_det_saturatingElem, (hu.map_evalAt w).v_det_saturatingElem]
  obtain hb | hb' := h_supp w
  · have h_comp : (b * b').map (evalAt w) = b'.map (evalAt w) := by rw [map_mul, hb, one_mul]
    simp [h_local h_comp, v_det_saturatingElem_eq_one hb]
  · have h_comp : (b * b').map (evalAt w) = b.map (evalAt w) := by rw [map_mul, hb', mul_one]
    simp [h_local h_comp, v_det_saturatingElem_eq_one hb']

omit [WeilArithmeticData E] in
/-- For a bijection `e : n ≃ ι ⊕ κ` and `x`, `y` in `GL_ι(Ô)`, `GL_κ(Ô)`, the block diagonal
matrix of `x` and `y`, relabelled along `e`, lies in `GL_n(Ô)`. -/
private lemma reindexGL_blockGL_mem_intGL [DecidableEq κ] {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ ι ⊕ κ) {x : GL ι (𝔸f E)} {y : GL κ (𝔸f E)} (hx : x ∈ intGL ι (Ô E))
    (hy : y ∈ intGL κ (Ô E)) : reindexGL e.symm (blockGL (x, y)) ∈ intGL n (Ô E) := by
  simp only [mem_intGL, ← map_inv] at hx hy ⊢
  -- Without `-coe_units_inv` the entries of `x⁻¹` become those of a matrix inverse.
  simp [hx, hy, e.forall_congr_left, -coe_units_inv]

/-- For an invertible finite adelic matrix h over the CM field E with Weil data, write
Δ_f(h) = `glMultiplier h`, which is χ_f(det u) for a matrix u with uÔ^ι = Ô^ι ∩ h⁻¹Ô^ι, where
χ_f = υ|·|^(-1/2). Δ_f is multiplicative on blocks: if an invertible finite adelic matrix G is,
after reindexing by a bijection e, block diagonal with invertible blocks g and g′, then
Δ_f(G) = Δ_f(g)Δ_f(g′). -/
lemma glMultiplier_fromBlocks [DecidableEq κ] (g' : GL κ (𝔸f E)) {n : Type*} [Fintype n]
    [DecidableEq n] (e : n ≃ ι ⊕ κ) {G : GL n (𝔸f E)}
    (h_block : G.val = (fromBlocks g.val 0 0 g'.val).submatrix e e) :
    glMultiplier G = glMultiplier g * glMultiplier g' := by
  -- The elementary divisors of `G` are those of `g` together with those of `g'`.
  obtain ⟨k₁, hk₁, l₁, hl₁, d₁, rfl⟩ := exists_eq_mul_diagGL_mul g
  obtain ⟨k₂, hk₂, l₂, hl₂, d₂, rfl⟩ := exists_eq_mul_diagGL_mul g'
  let block : GL ι (𝔸f E) × GL κ (𝔸f E) →* GL n (𝔸f E) :=
    (reindexGL e.symm).toMonoidHom.comp blockGL
  have h_diag : block (diagGL d₁, diagGL d₂) = diagGL (Sum.elim d₁ d₂ ∘ e) :=
    Units.ext (by simp [block, fromBlocks_diagonal, e.forall_congr_left])
  have hG : G = block (k₁, k₂) * diagGL (Sum.elim d₁ d₂ ∘ e) * block (l₁, l₂) := by
    rw [← h_diag, ← map_mul, ← map_mul]
    exact Units.ext (h_block.trans (by simp [block]))
  rw [hG, glMultiplier_mul_diagGL_mul (k := block (k₁, k₂)) (k' := block (l₁, l₂))
      (reindexGL_blockGL_mem_intGL e hk₁ hk₂) (reindexGL_blockGL_mem_intGL e hl₁ hl₂),
    glMultiplier_mul_diagGL_mul hk₁ hl₁, glMultiplier_mul_diagGL_mul hk₂ hl₂]
  -- The product over `n` is the product over `ι ⊕ κ`, which splits into two products.
  simpa using e.prod_comp fun j : ι ⊕ κ ↦ chiFin (denominatorIdele (Sum.elim d₁ d₂ j))

/-- Let E be a CM field with Weil data and `b` an element of `GL_ι(𝔸_f)`. Let `Δ_f b` = χ_f(det u),
where u is the chosen matrix with uÔ^ι = Ô^ι ∩ b⁻¹Ô^ι, `χ_f = υ |·|^(-1/2)` on finite ideles
(extended by 1 at infinity), and υ is the splitting character of the Weil data. The product of `Δ_f`
at the conjugate transpose of `b⁻¹` and `Δ_f b` is `‖Δ_f b‖ ^ 2` times the complex conjugate of
`χ_f (det b)`. -/
lemma glMultiplier_star_inv_mul :
    glMultiplier (star b⁻¹) * glMultiplier b = ‖glMultiplier b‖ ^ 2 * conj (chiFin b.det) := by
  rw [glMultiplier_star, glMultiplier_inv, map_mul, mul_assoc, Complex.conj_mul', mul_comm]

/-- Let `b` in `GL_ι(𝔸_f)` be `1` away from the place `w`, and let `y` saturate the component of
`b` at `w` over `O_w`, so that `det y` has order `n = -log (v (det y))`, which is not negative.
Then `Δ_f b = (υ.atUniformizer w * √q) ^ n`, where `υ.atUniformizer w` is the value of `υ` at a
uniformiser of `w` and `q = w.q` is the size of the residue field. -/
lemma glMultiplier_eq_pow_of_local {y : (Matrix ι ι (LocField w))ˣ}
    (h_away : ∀ x : FinPlace E, x ≠ w → b.map (evalAt x) = 1)
    (h_sat : IsSaturating (LocInt w).matrix (b.map (evalAt w)) y) :
    glMultiplier b = (υ.atUniformizer w * √w.q) ^ (-(v y.val.det).log).toNat := by
  set n : ℕ := (-(v y.val.det).log).toNat
  -- The determinant of the chosen matrix has the valuations of the idele that is ϖ_w ^ n at w
  -- and 1 elsewhere.
  have h_val (x : FinPlace E) :
      v ((det (saturatingElem b).val).val x) = v ((locIdele w (uniformizer w) ^ n).val x) := by
    obtain rfl | hx := eq_or_ne x w
    · have h_le : v y.val.det ≤ 1 := (v.mem_integer_iff _).1 (IsIntMatrix.det_mem h_sat.val_mem)
      simp [h_sat.v_det_saturatingElem, n, det_ne_zero, WithZero.log_le_iff_le_exp, h_le]
    · simpa [hx] using v_det_saturatingElem_eq_one (h_away x hx)
  -- At the local idele of ϖ_w the character `χ_f` has the value `υ(ϖ_w) √q_w`, as |ϖ_w|⁻¹ = q_w.
  have h_norm : ‖(uniformizer w).val‖⁻¹ = w.q := by simp [norm_locField_eq_q_zpow]
  have h_unif : chiFin (locIdele w (uniformizer w)) = υ.atUniformizer w * √w.q := by
    change υ.atUniformizer w * (↑√(ideleAbs (locFullIdele w (uniformizer w))))⁻¹ = υ.atUniformizer w
      * √w.q
    rw [ideleAbs_locFullIdele, ← h_norm, Real.sqrt_inv, Complex.ofReal_inv]
  rw [glMultiplier, chiFin_congr h_val, map_pow, h_unif]

omit [WeilArithmeticData E] in
/-- Let `g`, `u` be invertible `ι × ι` matrices over the finite adeles `𝔸f E`, with `u` saturating
`g` over integral matrices (`Weil.IsSaturating`): `u` and `g u` have entries in `Ô`, and
`u⁻¹ = l + m g` for some matrices `l`, `m` over `Ô`. Then the vectors `x` of the lattice `Ô^ι`
(`Weil.stdLattice`) with `g x` in `Ô^ι` are exactly those with `u⁻¹ x` in `Ô^ι`, that is,
`Ô^ι ∩ g⁻¹ Ô^ι = u Ô^ι`. -/
private lemma IsSaturating.setOf_mulVec_mem_stdLattice (h : IsSaturating (Ô E).matrix g u) :
    {x : ι → 𝔸f E | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} =
      u⁻¹.val.mulVec ⁻¹' stdLattice E ι := by
  ext x
  refine ⟨fun ⟨hgx, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨-, -, l, hl, m, hm, hlm⟩ := h
    have h_eq : u⁻¹.val *ᵥ x = l *ᵥ x + m *ᵥ g.val *ᵥ x := by rw [hlm, add_mulVec, mulVec_mulVec]
    rw [Set.mem_preimage, h_eq]
    exact add_mem (IsIntMatrix.mulVec hl hx) (IsIntMatrix.mulVec hm hgx)
  · have h_gx : (g.val * u.val) *ᵥ u⁻¹.val *ᵥ x ∈ stdLattice E ι :=
      IsIntMatrix.mulVec h.mul_val_mem hx
    have h_x : u.val *ᵥ u⁻¹.val *ᵥ x ∈ stdLattice E ι := IsIntMatrix.mulVec h.val_mem hx
    exact ⟨by simpa using h_gx, by simpa using h_x⟩

/-- For `g` in `GL_ι(𝔸_f)` with multiplier `Δ_f g` (`Weil.glMultiplier`), the set of `x` in `Ô^ι`
with `g x` in `Ô^ι` has volume `(‖Δ_f g‖ ^ 2)⁻¹` for `Weil.latticeMeasure`, the Haar measure giving
the lattice `Ô^ι` mass one. -/
lemma latticeMeasure_inter_eq_glMultiplier :
    (latticeMeasure E ι).real {x : ι → 𝔸f E | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} =
      (‖glMultiplier g‖ ^ 2)⁻¹ := by
  -- The set is `u • stdLattice E ι` for a saturating `u`, so its volume is `|det u|`.
  obtain ⟨u, h⟩ := IsSaturating.exists_isSaturating g
  rw [Measure.real, h.setOf_mulVec_mem_stdLattice, h.glMultiplier_eq,
    ← Measure.map_apply (by fun_prop) isOpen_stdLattice.measurableSet, map_mulVec_haar_finAdele]
  -- Both sides are `|det u|`: the modulus of `χ_f` is `|·|^(-1/2)`.
  simp [chiFin, finIdeleAbs, Circle.norm_coe]

/-- For an invertible `ι × ι` matrix `γ` over the finite adeles of `E` the squared modulus of the
multiplier `Δ_f γ` (`Weil.glMultiplier`) is the index of `Ô^ι ∩ γ⁻¹ Ô^ι` in `Ô^ι`, where `Ô^ι` is
the lattice `stdLattice E ι` of integral vectors. -/
lemma norm_glMultiplier_sq (γ : GL ι (𝔸f E)) :
    ‖glMultiplier γ‖ ^ 2 = ((stdLattice E ι).comap γ.val.mulVecLin).relIndex (stdLattice E ι) := by
  -- Both sides are the inverse of the volume of `γ⁻¹ Ô^ι ∩ Ô^ι`.
  let Λ : AddSubgroup (ι → 𝔸f E) := (stdLattice E ι).comap γ.val.mulVecLin.toAddMonoidHom
  have h_vol : latticeMeasure E ι (Λ ∩ stdLattice E ι) = (↑(Λ.relIndex (stdLattice E ι)))⁻¹ :=
    measure_inter_eq_inv_relIndex_add isCompact_stdLattice
      (isOpen_stdLattice.preimage (f := γ.val.mulVec) (by fun_prop)) _ latticeMeasure_stdLattice
  apply inv_injective
  calc (‖glMultiplier γ‖ ^ 2)⁻¹ = (latticeMeasure E ι (Λ ∩ stdLattice E ι)).toReal :=
      (latticeMeasure_inter_eq_glMultiplier γ).symm
    _ = (Λ.relIndex (stdLattice E ι) : ℝ)⁻¹ := by simp [h_vol]

end Weil

end
