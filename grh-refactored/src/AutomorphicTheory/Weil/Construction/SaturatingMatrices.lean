module

public import NumberTheory.CyclotomicTower.Weil.Construction.WeilData
public import NumberTheory.ClassField.SplittingCharacters.TraceOneAdele
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus

/-!
# Saturating matrices over the finite adeles

A saturating matrix sends the standard lattice to its intersection with the inverse translate.
Elementary divisors construct such a matrix and determine the local determinant valuations.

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

section

variable {E ι κ B B' : Type*} [Ring B] [Ring B'] {S : Subring B} {g u : Bˣ}

/-! ### Saturating matrices -/

/-- Units `g`, `u` of a ring satisfy this relation over a subring `S` when `u` and `g u` lie in `S`
and `u⁻¹ = l + m g` for some `l`, `m` in `S`. For matrices and the lattice `Λ` of vectors with
entries in the subring this implies `u Λ = Λ ∩ g⁻¹ Λ`. -/
def IsSaturating (S : Subring B) (g u : Bˣ) : Prop :=
  ↑u ∈ S ∧ g.val * u ∈ S ∧ ∃ l ∈ S, ∃ m ∈ S, ↑u⁻¹ = l + m * g

private lemma IsSaturating.inv_mul_mem (h : IsSaturating S g u) {x : B} (hx : x ∈ S)
    (hgx : g.val * x ∈ S) : u⁻¹.val * x ∈ S := by
  obtain ⟨-, -, l, hl, m, hm, hlm⟩ := h
  simpa [hlm, add_mul, mul_assoc] using add_mem (mul_mem hl hx) (mul_mem hm hgx)

/-- A ring homomorphism `f` that maps the subring `S` into `S'` carries a unit `u` that saturates
`g` over `S` (`Weil.IsSaturating`) to a unit that saturates `f g` over `S'`. -/
lemma IsSaturating.map_of_le_comap (h : IsSaturating S g u) (f : B →+* B') {S' : Subring B'}
    (h_le : S ≤ Subring.comap f S') : IsSaturating S' (g.map f) (u.map f) := by
  obtain ⟨hu, hgu, l, hl, m, hm, hlm⟩ := h
  exact ⟨h_le hu, by simpa using h_le hgu, f l, h_le hl, f m, h_le hm, by simp [hlm]⟩

/-- If `u` saturates `g`, and `k`, `k'` and their inverses lie in `S`, then `k'⁻¹ u` saturates
`k g k'`. -/
private lemma IsSaturating.mul_of_mem (h : IsSaturating S g u) {k k' : Bˣ} (hk : k.val ∈ S)
    (hk_inv : k⁻¹.val ∈ S) (hk' : k'.val ∈ S) (hk'_inv : k'⁻¹.val ∈ S) :
    IsSaturating S (k * g * k') (k'⁻¹ * u) := by
  obtain ⟨hu, hgu, l, hl, m, hm, hlm⟩ := h
  exact ⟨mul_mem hk'_inv hu, by simpa [mul_assoc] using mul_mem hk hgu, l * k', mul_mem hl hk',
    m * k⁻¹, mul_mem hm hk_inv, by simp [hlm, add_mul, mul_assoc]⟩

lemma IsSaturating.of_mem (hg : ↑g ∈ S) : IsSaturating S g 1 :=
  ⟨one_mem S, by simpa using hg, 1, one_mem S, 0, zero_mem S, by simp⟩

lemma IsSaturating.val_mem (h : IsSaturating S g u) : u.val ∈ S := h.1

lemma IsSaturating.mul_val_mem (h : IsSaturating S g u) : g.val * u.val ∈ S := h.2.1

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  IsSaturating

variable [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] [Fintype κ]
  (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E}

@[local simp]
lemma mem_subring_matrix_iff {x : Matrix ι ι B} : x ∈ S.matrix ↔ ∀ i j : ι, x i j ∈ S := .rfl

/-- If `u` saturates `b` over integral matrices (`Weil.IsSaturating`), then at every finite place
`w` the component of `u` saturates the component of `b` over `O_w`. -/
lemma IsSaturating.map_evalAt (h : IsSaturating (Ô E).matrix b u) (w : FinPlace E) :
    IsSaturating (LocInt w).matrix (b.map (evalAt w)) (u.map (evalAt w)) :=
  h.map_of_le_comap (evalAt w).mapMatrix fun _ hx i j ↦ mem_Ô.1 (hx i j) w

/-- Two matrices that saturate the same matrix `x` over the integers `O_w` of the completion at
`w` (`Weil.IsSaturating`) have determinants of the same valuation. -/
private lemma IsSaturating.v_det_eq {x y z : GL ι (LocField w)}
    (hy : IsSaturating (LocInt w).matrix x y) (hz : IsSaturating (LocInt w).matrix x z) :
    v y.val.det = v z.val.det := by
  -- They differ by an element of GL(O_w), whose determinant has valuation 1.
  have h_mem : y⁻¹ * z ∈ intGL ι (LocInt w).toSubring := by
    rw [mem_intGL, _root_.mul_inv_rev, inv_inv]
    exact ⟨hy.inv_mul_mem hz.val_mem hz.mul_val_mem, hz.inv_mul_mem hy.val_mem hy.mul_val_mem⟩
  exact eq_of_inv_mul_eq_one (by simpa using (mem_intGL_iff_det.1 h_mem).2)

/-- If `u` saturates `b` over integral matrices and `k`, `k'` lie in `GL_ι(Ô)`, then `k'⁻¹ * u`
saturates `k * b * k'`. -/
lemma IsSaturating.mul_of_mem_intGL (h : IsSaturating (Ô E).matrix b u) (hk : k ∈ intGL ι (Ô E))
    (hk' : k' ∈ intGL ι (Ô E)) : IsSaturating (Ô E).matrix (k * b * k') (k'⁻¹ * u) :=
  h.mul_of_mem (mem_intGL.1 hk).1 (mem_intGL.1 hk).2 (mem_intGL.1 hk').1 (mem_intGL.1 hk').2

/-! ### Elementary divisors -/

/-- The integral factors and diagonal ideles in the ordered Smith reduction of a finite
adelic invertible matrix. -/
def finiteElementaryDivisors {r : ℕ} (e : Fin r ≃ ι) (g : GL ι (𝔸f E)) :
    GL ι (𝔸f E) × GL ι (𝔸f E) × (ι → (𝔸f E)ˣ) :=
  let split := ValuationPairOps.finAdele (E := E)
  let f := split.smithOfEquiv e g.val
  let k := f.left.map (Ô E).subtype
  let k' := f.right.map (Ô E).subtype
  let q := k⁻¹ * g * k'⁻¹
  have hq : q.val = diagonal f.diag := by
    have hg : g.val = k.val * diagonal f.diag * k'.val := split.smithOfEquiv_spec e g.val
    change k⁻¹.val * g.val * k'⁻¹.val = _
    rw [hg, ← Matrix.mul_assoc k⁻¹.val, ← Matrix.mul_assoc k⁻¹.val, k.inv_mul, one_mul,
      Matrix.mul_assoc, k'.mul_inv, mul_one]
  ⟨k, k', fun i ↦ Units.mkOfMulEqOne (f.diag i) (q⁻¹.val i i) (by
    simpa [hq, diagonal_mul] using congrFun₂ q.mul_inv i i)⟩

/-- The Smith factors are integral and reconstruct the given invertible matrix. -/
private lemma finiteElementaryDivisors_spec {r : ℕ} (e : Fin r ≃ ι) :
    let f := finiteElementaryDivisors e g
    f.1 ∈ intGL ι (Ô E) ∧ f.2.1 ∈ intGL ι (Ô E) ∧ g = f.1 * diagGL f.2.2 * f.2.1 := by
  let split := ValuationPairOps.finAdele (E := E)
  let f := split.smithOfEquiv e g.val
  refine ⟨⟨f.left, rfl⟩, ⟨f.right, rfl⟩, Units.ext ?_⟩
  change g.val = (f.left.map (Ô E).subtype).val * (diagGL (finiteElementaryDivisors e g).2.2).val *
    (f.right.map (Ô E).subtype).val
  rw [coe_diagGL]
  exact split.smithOfEquiv_spec e g.val

/-- Elementary divisors over `Ô`: every `g` in `GL_ι(𝔸_f)` is `k * diag(d) * k'` with `k`, `k'` in
`GL_ι(Ô)` and ideles `d i`. -/
lemma exists_eq_mul_diagGL_mul :
    ∃ k ∈ intGL ι (Ô E), ∃ k' ∈ intGL ι (Ô E), ∃ d : ι → (𝔸f E)ˣ, g = k * diagGL d * k' := by
  refine (Fintype.truncEquivFin ι).induction_on fun e ↦ ?_
  obtain ⟨hk, hk', hg⟩ := finiteElementaryDivisors_spec g e.symm
  exact ⟨_, hk, _, hk', _, hg⟩

/-- The denominator of a finite idele `x`: the idele with component `1` where `x` is integral and
`x⁻¹` elsewhere. If `x` has order `μ` at `w`, its denominator has order `max 0 (-μ)` there. -/
def denominatorIdele (x : (𝔸f E)ˣ) : (𝔸f E)ˣ where
  val := idem {w : FinPlace E | v (x.val w) ≤ 1} +
    idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x⁻¹.val
  inv := idem {w : FinPlace E | v (x.val w) ≤ 1} + idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x.val
  val_inv := by grind [idem_compl, idem_mul_self, Units.inv_mul]
  inv_val := by grind [idem_compl, idem_mul_self, Units.inv_mul]

/-- The inverse of the denominator of `x` is `1` where `x` is integral and `x` elsewhere. -/
private lemma coe_inv_denominatorIdele (x : (𝔸f E)ˣ) :
    (denominatorIdele x)⁻¹.val =
      idem {w : FinPlace E | v (x.val w) ≤ 1} + idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x.val :=
      rfl

/-- The valuation of the denominator of `x` at `w` is the inverse of `max 1 |x_w|`. -/
lemma v_denominatorIdele (x : (𝔸f E)ˣ) (w : FinPlace E) :
    v ((denominatorIdele x).val w) = (max 1 (v (x.val w)))⁻¹ := by
  have h_inv : x⁻¹.val w = (x.val w)⁻¹ := map_units_inv (evalAt w) x
  by_cases h_int : v (x.val w) ≤ 1 <;> simp [denominatorIdele, h_int, h_inv, le_of_not_ge]

/-- For finite ideles `d i`, the diagonal matrix of their denominators (`Weil.denominatorIdele`)
saturates the diagonal matrix of the `d i` over integral matrices (`Weil.IsSaturating`). -/
lemma isSaturating_diagGL (d : ι → (𝔸f E)ˣ) :
    IsSaturating (Ô E).matrix (diagGL d) (diagGL fun i : ι ↦ denominatorIdele (d i)) := by
  have h_diag {a : ι → 𝔸f E} (ha : ∀ i : ι, a i ∈ Ô E) : diagonal a ∈ (Ô E).matrix :=
    fun i j ↦ by simp [diagonal_apply, ite_mem, ha]
  -- The inverse of the denominator of `d i` is `1` on the set `S i` and `d i` off it.
  let S (i : ι) : Set (FinPlace E) := {w : FinPlace E | v ((d i).val w) ≤ 1}
  have h_integral (i : ι) : (denominatorIdele (d i)).val ∈ Ô E :=
    mem_Ô.2 fun w ↦ (v_denominatorIdele (d i) w).trans_le (inv_le_one_of_one_le₀ (le_max_left _ _))
  refine ⟨h_diag h_integral, ?_, _, h_diag fun i ↦ idem_mem_Ô (S i),
    _, h_diag fun i ↦ idem_mem_Ô (S i)ᶜ, ?_⟩
  · rw [coe_diagGL, coe_diagGL, diagonal_mul_diagonal]
    refine h_diag fun i ↦ mem_Ô.2 fun w ↦ ?_
    have h_le : v ((d i).val w) * (max 1 (v ((d i).val w)))⁻¹ ≤ 1 :=
      mul_inv_le_one_of_le₀ (le_max_right _ _) zero_le
    simpa [v_denominatorIdele] using h_le
  · rw [← map_inv, coe_diagGL, coe_diagGL, diagonal_mul_diagonal, diagonal_add]
    exact congrArg diagonal (funext fun i ↦ coe_inv_denominatorIdele (d i))

/-! ### The chosen saturating matrix -/

/-- The saturating matrix from the ordered elementary divisors. -/
def saturatingMatrix {r : ℕ} (e : Fin r ≃ ι) (g : GL ι (𝔸f E)) : GL ι (𝔸f E) :=
  let f := finiteElementaryDivisors e g
  f.2.1⁻¹ * diagGL (fun i ↦ denominatorIdele (f.2.2 i))

/-- The matrix computed from the elementary divisors saturates the input. -/
private lemma saturatingMatrix_spec {r : ℕ} (e : Fin r ≃ ι) :
    IsSaturating (Ô E).matrix g (saturatingMatrix e g) := by
  let f := finiteElementaryDivisors e g
  obtain ⟨hk, hk', hg⟩ := finiteElementaryDivisors_spec g e
  have h : IsSaturating (Ô E).matrix (f.1 * diagGL f.2.2 * f.2.1) (saturatingMatrix e g) :=
    (isSaturating_diagGL f.2.2).mul_of_mem_intGL hk hk'
  rwa [← hg] at h

/-- Let `g` be an invertible `ι × ι` matrix over the finite adeles of the number field `E`. Some
invertible `u` saturates `g` over the matrices with entries in `Ô E` (`Weil.IsSaturating`): `u` and
`g * u` are integral and `u⁻¹ = l + m * g` for integral `l`, `m`. Thus `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`. -/
lemma IsSaturating.exists_isSaturating :
    ∃ u : (Matrix ι ι (𝔸f E))ˣ, IsSaturating (Ô E).matrix g u := by
  refine (Fintype.truncEquivFin ι).induction_on fun e ↦ ?_
  exact ⟨_, saturatingMatrix_spec g e.symm⟩

/-- For g in GL_ι(𝔸_f), a chosen u in GL_ι(𝔸_f) that saturates g over integral matrices
(`Weil.IsSaturating`): u and gu are integral, and u⁻¹ = l + mg for some integral matrices l, m. -/
def saturatingElem : Subtype (IsSaturating (Ô E).matrix g) :=
  (nonempty_subtype.mpr (IsSaturating.exists_isSaturating g)).some

/-- Let u be the matrix `Weil.saturatingElem` chosen for b, with uÔ^ι = Ô^ι ∩ b⁻¹Ô^ι. If y saturates
the component of b at w over O_w (`Weil.IsSaturating`), then det u at w and det y have the same
valuation. -/
lemma IsSaturating.v_det_saturatingElem {b : GL ι (𝔸f E)} {w : FinPlace E} {y : GL ι (LocField w)}
    (h : IsSaturating (LocInt w).matrix (b.map (evalAt w)) y) :
    v ((saturatingElem b).val.val.det w) = v y.val.det := by
  simpa [← evalAt_apply, RingHom.map_det] using
    ((saturatingElem b).property.map_evalAt w).v_det_eq h

/-- If the component of `b` at `w` is `1`, then the determinant of the matrix `Weil.saturatingElem`
chosen for `b` has valuation `1` at `w`. -/
lemma v_det_saturatingElem_eq_one (hb : b.map (evalAt w) = 1) :
    v ((saturatingElem b).val.val.det w) = 1 := by
  have h_sat : IsSaturating (LocInt w).matrix (b.map (evalAt w)) 1 := .of_mem (by simp [hb])
  simpa using h_sat.v_det_saturatingElem

end

end Weil

end
