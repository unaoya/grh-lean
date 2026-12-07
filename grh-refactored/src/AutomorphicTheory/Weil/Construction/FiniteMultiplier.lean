module

public import NumberTheory.CyclotomicTower.Weil.Construction.WeilData
public import NumberTheory.ClassField.SplittingCharacters.TraceOneAdele
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import AutomorphicTheory.Weil.Construction.FiniteHeisenbergVacuum
public import AutomorphicTheory.Weil.Construction.SaturatingMatrices
public import AutomorphicTheory.Weil.Construction.FiniteGeneralLinearMultiplier

/-!
# The multiplier on the finite adelic unitary group

The restriction of the finite general linear multiplier gives the finite unitary multiplier.
It has the inversion and integrality properties used in the finite cocycle calculation.

## Relation to the literature

Source: undetermined.

See `AutomorphicTheory.Weil.MixedModel.ZeroTerm` for the
references for the adelic model.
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

attribute [local simp] chiAdelic

/-! ### The multiplier on the finite unitary group -/

/-- For g in the finite adelic unitary group, Δ_f(g) is `Weil.glMultiplier` of its underlying
invertible matrix. -/
def finMultiplier (g : Gf E ι) : ℂ := glMultiplier g.val

/-- Let `g` be in the finite adelic unitary group `Gf E ι`, that is, `g` is in `GL_ι(𝔸_f)` with
`gᴴ g = 1`. The multiplier `Δ_f` (`finMultiplier`, which is `glMultiplier` of the underlying matrix)
satisfies `Δ_f g⁻¹ = conj (Δ_f g)`, the complex conjugate of `Δ_f g`. -/
lemma finMultiplier_inv (g : Gf E ι) : finMultiplier g⁻¹ = conj (finMultiplier g) := by
  -- The inverse of a unitary matrix is its conjugate transpose.
  have h_inv : g⁻¹.val = star g.val := Units.ext (U.inv_val_eq_conjTranspose g)
  rw [finMultiplier, h_inv, glMultiplier_star, finMultiplier]

/-- The multiplier is `1` on the stabiliser `stdLevel E ι` of the standard lattice. -/
lemma finMultiplier_eq_one_of_mem {k : Gf E ι} (hk : k ∈ stdLevel E ι) : finMultiplier k = 1 := by
  have h_sat : IsSaturating (Ô E).matrix k.val 1 := .of_mem (mem_stdLevel.1 hk)
  simp [finMultiplier, h_sat.glMultiplier_eq]

lemma finMultiplier_ne_zero (g : Gf E ι) : finMultiplier g ≠ 0 := (chiFin.toHomUnits _).ne_zero

/-- Let E be a CM field with Weil data and g an element of the finite adelic unitary group (gᴴg = 1
in GL_ι(𝔸_f)). Let Δ_f(g) = χ_f(det u), where u is the chosen matrix with uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι,
χ_f = υ|·|^(−1/2), and υ is the splitting character of the Weil data. Then |Δ_f(g)|² equals the
index of Ô^ι ∩ g⁻¹Ô^ι in Ô^ι. -/
lemma norm_finMultiplier_sq (g : Gf E ι) :
    ‖finMultiplier g‖ ^ 2 =
      ((stdLattice E ι).comap g.val.val.mulVecLin).relIndex (stdLattice E ι) :=
  norm_glMultiplier_sq g.val

open UnitaryGroups.Gf in
variable {E : Type*} [Field E] [NumberField E] [IsCMField E] in
lemma _root_.UnitaryGroups.Gf.finIdeleAbs_det (g : Gf E ι) : finIdeleAbs g.val.det = 1 := by
  have h_det : (g.val.det : 𝔸f E) ∈ unitary (𝔸f E) := (U.det (by simp) g).prop
  -- The idele with finite part `det g` is `1` at the infinite places, so it is unitary too.
  exact ideleAbs_eq_one_of_mem_unitary ⟨Prod.ext ((mul_one _).trans (star_one _)) h_det.1,
    Prod.ext ((one_mul _).trans (star_one _)) h_det.2⟩

/-- Let E be a CM field with Weil data and g an element of the finite adelic unitary group G_f
(matrices g in GL_ι(𝔸_f) with gᴴg = 1). Let Δ_f(g) = χ_f(det u), where u is the chosen matrix with
uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι, χ_f = υ|·|^(−1/2) on finite ideles, and υ is the splitting character of the
Weil data. Then υ(det g)·Δ_f(g) is the complex conjugate of Δ_f(g), where det g is read as an idele
with component 1 at the infinite places. -/
lemma upsilon_mul_finMultiplier (g : Gf E ι) :
    υ.val (finIdeleIncl g.val.det) * finMultiplier g = conj (finMultiplier g) := by
  -- Both sides are `Δ_f(g⁻¹) = χ_f(det g) Δ_f(g)`, as `det g` has idele norm `1`.
  have h_abs : ideleAbs (finIdeleIncl g.val.det) = 1 := g.finIdeleAbs_det
  rw [← finMultiplier_inv g]
  simp [finMultiplier, glMultiplier_inv, chiFin, h_abs]

/-- Let E be a CM field with Weil data, S a set of finite places disjoint from its conjugate S̄, and
g an element of the finite adelic unitary group G_f (matrices g in GL_ι(𝔸_f) with gᴴg = 1) whose
component is 1 at every place outside S ∪ S̄. Let `a = cutGL _ g` be the invertible matrix equal to
g at the places of S and to 1 elsewhere. Then `finMultiplier g` (that is, Δ_f of g viewed in
GL_ι(𝔸_f)) equals |Δ_f(a)|² · conj χ_f(det a), where Δ_f(h) = `glMultiplier h` is χ_f(det u) for a
matrix u with uÔ^ι = Ô^ι ∩ h⁻¹Ô^ι, and χ_f = υ|·|^(-1/2) is `Weil.chiFin`, with υ the splitting
character of the Weil data. -/
lemma finMultiplier_eq_of_supportedOn {S : Set (FinPlace E)} (hS : Set.IsConjDisjoint S)
    {g : Gf E ι} (hg : g ∈ Gf.supportedOn ι S) :
    let a : GL ι (𝔸f E) := cutGL (idem_mul_self S) g.val
    finMultiplier g = ‖glMultiplier a‖ ^ 2 * conj (chiFin a.det) := by
  classical
  -- `g = star a⁻¹ * a`, where `a` lives above `S` and `star a⁻¹` above the conjugate places.
  intro a
  have h_disj (w : FinPlace E) (hw : w ∈ S) : star w ∉ S := Set.disjoint_left.1 hS hw
  have h_a (w : FinPlace E) : a.map (evalAt w) = if w ∈ S then g.atPlace w else 1 :=
    map_evalAt_cutGL w S _
  -- Unitarity determines `g` at `w` from `g` at `star w`.
  have h_star (w : FinPlace E) :
      (star a⁻¹).map (evalAt w) = if star w ∈ S then g.atPlace w else 1 := by
    by_cases hw : star w ∈ S <;> simp [h_a, hw, Units.ext_iff, evalAt_star_GL (star_star _),
      g.atPlace_star (star_star w), -star_inv, -coe_units_inv]
  have h_supp (w : FinPlace E) : (star a⁻¹).map (evalAt w) = 1 ∨ a.map (evalAt w) = 1 := by
    grind
  have h_eq : g.val = star a⁻¹ * a := by
    refine GL_ext_evalAt fun w ↦ ?_
    change g.atPlace w = (star a⁻¹ * a).map (evalAt w)
    rw [map_mul, h_star, h_a]
    by_cases hw : w ∈ S <;> simp +contextual [hw, h_disj, Gf.mem_supportedOn.1 hg]
  rw [finMultiplier, h_eq, glMultiplier_mul_of_map_evalAt_eq_one h_supp, glMultiplier_star_inv_mul]

end Weil

namespace Weil.stdLattice

end Weil.stdLattice

end
