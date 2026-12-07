module

public import NumberTheory.CyclotomicTower.Weil.Construction.WeilData
public import NumberTheory.ClassField.SplittingCharacters.TraceOneAdele
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus

/-!
# The finite Heisenberg datum and its vacuum

The standard lattice, its self-dual character and the corresponding Haar measure determine
the finite Heisenberg datum. A twisted lattice indicator gives the vacuum.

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

namespace Weil.stdLattice

/-!
## The standard lattice, the character ψ₀ and the finite Heisenberg datum

* `Weil.stdLattice.semichar`, `Weil.stdLattice.finVac`: the function `x ↦ ψ₀ (c₀ x* x / 2)`, and the
  same function set to `0` off the lattice.
-/

section FiniteHeisenberg

open NumberField Matrix AddChar Circle WeilData

variable (E ι : Type*) [Field E] [CMType E] [WeilArithmeticData E] [Fintype ι]

/-! ### The lattice and the character -/

/-- The standard lattice Ô^ι, as an additive subgroup of the finite adelic vectors indexed by ι. -/
def _root_.Weil.stdLattice (E ι : Type*) [Field E] [NumberField E] :
    AddSubgroup (ι → 𝔸f E) := (intVectors (Ô E) ι).toAddSubgroup

/-- The character `z ↦ ψf (j α ᾱ z)` of the finite adeles, with complex values. -/
def selfDualAddChar : AddChar (𝔸f E) ℂ :=
  coeHom.compAddChar ((ψf E).mulShift (algebraMap E (𝔸f E) j * α.1 * star α.1))

variable {E ι}

/-- The number ½, viewed as a finite adele of E. -/
def half {E : Type*} [Field E] [NumberField E] : 𝔸f E := (2⁻¹ : E)

lemma selfDualAddChar_apply (z : 𝔸f E) : selfDualAddChar E z = ψf E
  (algebraMap E (𝔸f E) j * α.val * star α.val * z) :=
  rfl

@[simp]
lemma norm_selfDualAddChar (z : 𝔸f E) : ‖selfDualAddChar E z‖ = 1 := norm_coe _

@[fun_prop]
lemma continuous_selfDualAddChar : Continuous (selfDualAddChar E) :=
  continuous_ψf.subtype_val.comp (continuous_const_mul _)

/-- Let E be a CM field with Weil data (ȷ = −ȷ̄, finite idele α). Let ψ₀ = `selfDualAddChar E` be
the complex character z ↦ ψ_f(ȷαᾱz) of the finite adeles. Then ψ₀(z̄) = ψ₀(−z) for every finite
adele z, because `ȷ α ᾱ` is purely imaginary. -/
lemma selfDualAddChar_star (z : 𝔸f E) : selfDualAddChar E (star z) = selfDualAddChar E (-z) := by
  rw [selfDualAddChar_apply, selfDualAddChar_apply, ← ψf_star]
  simp [mul_right_comm]

/-- The ring `Ô E` of integral finite adeles is its own dual for the pairing
`selfDualAddChar E (z * u)`. -/
lemma forall_selfDualAddChar_mul_eq_one_iff (z : 𝔸f E) :
    (∀ u ∈ Ô E, selfDualAddChar E (z * u) = 1) ↔ z ∈ Ô E := by
  -- The left side says that `d j α ᾱ z` is integral for all `d` in the different.
  simp_rw [selfDualAddChar_apply, ← mul_assoc, coe_eq_one, mul_comm (_ * z),
    forall_ψf_mul_eq_one_iff]
  -- The different is generated in `Ô E` by an idele `t`, and `t j α ᾱ` is a unit at every place.
  obtain ⟨-, -, -, t, -, h_val, h_gen⟩ :=
    exists_reduction_and_idele_generator (I := differentIdeal ℤ (𝓞 E)) differentIdeal_ne_bot
  refine (h_gen _).trans ?_
  set c : 𝔸f E := algebraMap E (𝔸f E) j * α.1 * star α.1
  have h_dual (w : FinPlace E) : Valued.v (c w) =
      WithZero.exp (multiplicity w.1 (differentIdeal ℤ (𝓞 E)) : ℤ) := WeilData.self_dual w
  -- At each place `w` the valuations of `t` and of `c = j α ᾱ` cancel.
  have h_unit (w : FinPlace E) : Valued.v (t.val w) * Valued.v (c w) = 1 := by
    rw [h_val, h_dual, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  simp [mem_Ô, ← mul_assoc, h_unit]

omit [WeilArithmeticData E] in
lemma two_mul_half : 2 * half = (1 : 𝔸f E) := by norm_num [half, two_mul, ← map_add]

omit [WeilArithmeticData E] in
lemma star_half : star (half : 𝔸f E) = half := by simp [half]

attribute [grind .] two_mul_half star_half

lemma selfDualAddChar_eq_one_of_mem {o : 𝔸f E} (ho : o ∈ Ô E) : selfDualAddChar E o = 1 := by
  simpa using (forall_selfDualAddChar_mul_eq_one_iff o).2 ho 1 (one_mem _)

/-- If `a = b + (t + star t) + o` with `o` integral, then `selfDualAddChar E` takes the same value
at `a` and `b`: it does not see a trace `t + star t` or an integral summand. -/
lemma selfDualAddChar_congr {a b o : 𝔸f E} (t : 𝔸f E) (ho : o ∈ Ô E)
    (h_eq : a = b + (t + star t) + o) :
    selfDualAddChar E a = selfDualAddChar E b := by
  have h_trace : selfDualAddChar E t * selfDualAddChar E (star t) = 1 := by
    simp [selfDualAddChar_star, ← map_add_eq_mul]
  simp [h_eq, map_add_eq_mul, h_trace, selfDualAddChar_eq_one_of_mem ho]

/-! ### The vacuum and the Heisenberg datum -/

/-- For a finite adelic vector x, the complex number ψ₀(c₀ x* x / 2). It equals ψ_f(−y* y / 4) at
y = αx and is a sign on the lattice Ô^ι. -/
def semichar (x : ι → 𝔸f E) : ℂ := selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x)

lemma isOfFinOrder_semichar (x : ι → 𝔸f E) : IsOfFinOrder (semichar x) := by
  simpa only [semichar, selfDualAddChar_apply] using isOfFinOrder_ψf _

lemma semichar_eq_one_of_dotProduct_self_eq_zero {x : ι → 𝔸f E} (hx : star x ⬝ᵥ x = 0) :
    semichar x = 1 := by simp [semichar, hx]

open scoped Classical in
/-- The finite vacuum: `semichar x = ψ₀ (c₀ x* x / 2)` on the lattice `Ô ^ ι` and `0` off it. -/
def finVac (x : ι → 𝔸f E) : ℂ :=
  if x ∈ stdLattice E ι then selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x) else 0

lemma finVac_of_mem {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) : finVac x = semichar x :=
  ite_eq_left hx

lemma finVac_of_notMem {x : ι → 𝔸f E} (hx : x ∉ stdLattice E ι) : finVac x = 0 := ite_eq_right hx

variable (E ι)

/-- The Heisenberg datum on finite adelic vectors with bicharacter `β x y = ψ₀ (y* x / 2)`. -/
def finHeisenberg : Heisenberg (ι → 𝔸f E) where
  β x y := selfDualAddChar E (half * star y ⬝ᵥ x)
  add_left := by simp [mul_add, map_add_eq_mul]
  add_right := by simp [mul_add, map_add_eq_mul]
  self_eq_one x := by
    -- As `traceOneAdele + star traceOneAdele = 1`, the self-conjugate `half * star x ⬝ᵥ x` is a
    -- trace `t + star t`.
    rw [selfDualAddChar_congr (b := 0) (traceOneAdele * half * star x ⬝ᵥ x) (zero_mem _),
      map_zero_eq_one]
    simp [half, ← star_dotProduct, ← add_mul]
  norm_eq_one x y := norm_selfDualAddChar (half * star y ⬝ᵥ x)
  cont := by fun_prop

end FiniteHeisenberg

/-!
## The twisted lattice indicator as a vacuum

* `Weil.stdLattice.mem_stdLattice_iff_selfDualAddChar`, `Weil.integral_selfDualAddChar_stdLattice`:
  the lattice is self-dual for `selfDualAddChar (y* x)`, so `y ↦ selfDualAddChar (x* y)` integrates
  over it to `1` or `0` as `x` lies in it or not.
-/

section FiniteVacuum

open NumberField MeasureTheory Measure Matrix AddChar Heisenberg

section

variable {E ι : Type*} [Field E] [NumberField E]

/-! ### The lattice and its measure -/

open scoped Classical in
lemma isOpen_stdLattice [Finite ι] : (stdLattice E ι).IsOpen := isOpen_intVectors isOpen_Ô

end

variable {E ι : Type*} [Field E] [CMType E]

lemma mem_stdLattice {x : ι → 𝔸f E} : x ∈ stdLattice E ι ↔ ∀ i : ι, x i ∈ Ô E := .rfl

lemma isCompact_stdLattice : IsCompact (stdLattice E ι).carrier :=
  isCompact_pi_infinite fun _ ↦ isCompact_Ô

variable [Fintype ι]

variable (E) in
/-- The Haar measure on n-tuples of finite adeles of E that gives the lattice Ô^n mass one. -/
noncomputable def _root_.Weil.latticeMeasure (n : Type*) [Fintype n] : Measure (n → 𝔸f E) :=
  addHaarMeasure ⟨⟨stdLattice E n, isCompact_stdLattice⟩, by simp [isOpen_stdLattice.interior_eq]⟩
  deriving IsAddHaarMeasure

/-- For a CM field E, the Haar measure `latticeMeasure` on ι-tuples of finite adeles of E, which is
normalised so that Ô^ι has mass one, gives the standard lattice Ô^ι (`stdLattice E ι`) measure 1. -/
@[simp]
lemma _root_.Weil.latticeMeasure_stdLattice : latticeMeasure E ι (stdLattice E ι) = 1 :=
  addHaarMeasure_self

/-- An element `g` of the finite unitary group `UnitaryGroups.Gf` preserves the form `x* y`. -/
@[simp]
lemma star_mulVec_dotProduct_mulVec [DecidableEq ι] (g : Gf E ι) (x y : ι → 𝔸f E) :
    star (g.val.val *ᵥ x) ⬝ᵥ g.val.val *ᵥ y = star x ⬝ᵥ y := by
  simpa using U.form_mulVec_mulVec g x y

omit [Fintype ι] in
lemma smul_mem_stdLattice {x : ι → 𝔸f E} {r : 𝔸f E} (hr : r ∈ Ô E) (hx : x ∈ stdLattice E ι) :
    r • x ∈ stdLattice E ι := fun i ↦ mul_mem hr (hx i)

/-- For `y` and `z` in the lattice `Ô ^ ι`, the product `z* y` is integral. -/
lemma star_dotProduct_mem {y z : ι → 𝔸f E} (hy : y ∈ stdLattice E ι) (hz : z ∈ stdLattice E ι) :
    star z ⬝ᵥ y ∈ Ô E := sum_mem fun i _ ↦ mul_mem (star_mem_Ô (hz i)) (hy i)

/-! ### The vacuum and self-duality -/

variable [WeilArithmeticData E]

/-- Let ψ₀(z) = ψ_f(ȷαᾱz) be the self-dual character of the finite adeles
(`Weil.stdLattice.selfDualAddChar`), and let `c₀` be the integer of the Weil data with c₀ + c̄₀ = 1
(`traceOneAdele`). For finite adelic vectors `x` and `y`, `semichar x * semichar y * β x y = ψ₀ (c̄₀
y* x) * semichar (x + y)`, where `semichar x = ψ₀ (c₀ x* x / 2)` and `β x y = ψ₀ (y* x / 2)` is the
bicharacter of `Weil.stdLattice.finHeisenberg`. -/
lemma semichar_add (x y : ι → 𝔸f E) :
    semichar x * semichar y * (finHeisenberg E ι).β x y =
      selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) * semichar (x + y) := by
  -- Both sides are values of `selfDualAddChar E`; the arguments differ by a trace `t + star t`,
  -- which `selfDualAddChar E` kills.
  simp only [semichar, finHeisenberg, ← map_add_eq_mul, star_add, dotProduct_add, add_dotProduct]
  apply selfDualAddChar_congr (-traceOneAdele * half * star x ⬝ᵥ y) (zero_mem _)
  -- The terms in `star x ⬝ᵥ y` cancel; for `star y ⬝ᵥ x` use `2 * half = 1` and
  -- `traceOneAdele + star traceOneAdele = 1`.
  grind [star_half, star_dotProduct, star_neg, star_mul']

/-- For `y` in the lattice `Weil.stdLattice E ι` and any `x`,
`finVac x * finVac y * β x y = finVac (x + y)`, where `β` is the bicharacter of
`Weil.stdLattice.finHeisenberg`. -/
private lemma finVac_add {y : ι → 𝔸f E} (x : ι → 𝔸f E) (hy : y ∈ stdLattice E ι) :
    finVac x * finVac y * (finHeisenberg E ι).β x y = finVac (x + y) := by
  by_cases hx : x ∈ stdLattice E ι
  · -- On the lattice the factor in `semichar_add` is `selfDualAddChar E` of an integral element,
    -- hence `1`.
    have h_one : selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) = 1 :=
      selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem)
        (star_dotProduct_mem hx hy))
    simp [finVac_of_mem, hx, hy, add_mem hx hy, semichar_add, h_one]
  · have h_add : x + y ∉ stdLattice E ι := mt (add_mem_cancel_right hy).1 hx
    rw [finVac_of_notMem hx, finVac_of_notMem h_add, zero_mul, zero_mul]

lemma semichar_mul_self {y : ι → 𝔸f E} (hy : y ∈ stdLattice E ι) :
    semichar y * semichar y = 1 := by
  -- This is `finVac_add` for `-y` and `y`, as `β y y = 1`.
  simpa [hy, semichar, finVac, self_eq_one] using finVac_add (-y) hy

/-- The lattice `Ô ^ ι` is its own dual for the pairing `ψ₀ (y* x)`: `x` lies in it if and only if
the pairing of `x` with every lattice vector `y` is trivial. -/
lemma mem_stdLattice_iff_selfDualAddChar {x : ι → 𝔸f E} :
    x ∈ stdLattice E ι ↔ ∀ y ∈ stdLattice E ι, selfDualAddChar E (star y ⬝ᵥ x) = 1 := by
  classical
  refine ⟨fun hx y hy ↦ selfDualAddChar_eq_one_of_mem (star_dotProduct_mem hx hy), fun h i ↦ ?_⟩
  -- Test against `y = star (Pi.single i u)` and use that `Ô E` is its own dual for
  -- `selfDualAddChar E`.
  refine (forall_selfDualAddChar_mul_eq_one_iff _).1 fun u hu ↦ ?_
  have h_mem : star (Pi.single i u) ∈ stdLattice E ι := by
    simp [mem_stdLattice, Pi.single_apply, ite_mem, hu, star_mem_Ô]
  simpa [mul_comm] using h _ h_mem

open scoped Classical in
/-- The integral of `y ↦ selfDualAddChar (x* y)` over the lattice `Weil.stdLattice E ι`, for
`Weil.latticeMeasure`, is `1` if `x` lies in the lattice and `0` otherwise. -/
lemma _root_.Weil.integral_selfDualAddChar_stdLattice (x : ι → 𝔸f E) :
    ∫ y : ι → 𝔸f E in stdLattice E ι, selfDualAddChar E (star x ⬝ᵥ y) ∂latticeMeasure E ι =
      if x ∈ stdLattice E ι then 1 else 0 := by
  -- The integrand is a character, trivial on the lattice exactly when `x` lies in it; apply
  -- orthogonality of characters (`setIntegral_char`).
  have h_triv : (∀ y ∈ stdLattice E ι, selfDualAddChar E (star x ⬝ᵥ y) = 1) ↔ x ∈ stdLattice E
    ι := by
    simp [star_dotProduct x, selfDualAddChar_star, map_neg_eq_inv,
      ← mem_stdLattice_iff_selfDualAddChar]
  rw [setIntegral_char isOpen_stdLattice fun y y' ↦ by rw [dotProduct_add, map_add_eq_mul]]
  simp [h_triv, real_def]

open scoped Classical in
/-- The function `Weil.stdLattice.finVac` is a vacuum for the Heisenberg datum
`Weil.stdLattice.finHeisenberg` with respect to the measure `Weil.latticeMeasure`. -/
instance isVacuum_finVac : (finHeisenberg E ι).IsVacuum (latticeMeasure E ι) finVac := by
  have even (x : ι → 𝔸f E) : finVac (-x) = finVac x := by simp [finVac]
  have cont : Continuous (finVac : (ι → 𝔸f E) → ℂ) :=
    IsClopen.continuous_indicator ⟨isCompact_stdLattice.isClosed, isOpen_stdLattice⟩ (by fun_prop)
  have vac_sq (x : ι → 𝔸f E) (hx : x ∈ stdLattice E ι) : finVac x * finVac x = 1 := by
    rw [finVac_of_mem hx, semichar_mul_self hx]
  -- `finVac` is real because its values are `0` and `±1`.
  have real (x : ι → 𝔸f E) : starRingEnd ℂ (finVac x) = finVac x := by
    by_cases hx : x ∈ stdLattice E ι
    · obtain h | h := mul_self_eq_one_iff.1 (vac_sq x hx) <;> simp [h]
    · simp [finVac_of_notMem hx]
  refine ⟨cont, by simp [finVac], even, real, fun y x ↦ ?_,
    cont.integrable_of_hasCompactSupport (.intro isCompact_stdLattice fun x ↦ finVac_of_notMem)⟩
  -- On the lattice the integrand is a constant times the character
  -- `z ↦ selfDualAddChar E (star x ⬝ᵥ z)`: expand `finVac (x - y - z)` by `finVac_add`; the factors
  -- `β z y` and `β y z` cancel.
  set H : Heisenberg (ι → 𝔸f E) := finHeisenberg E ι
  have integrand (z : ι → 𝔸f E) (hz : z ∈ stdLattice E ι) :
      finVac z * (H.β z y * (H.β (z + y) x * finVac (x - (z + y)))) =
        finVac (x - y) / H.β x y * selfDualAddChar E (star x ⬝ᵥ z) := by
    have h_shift : finVac (x - (z + y)) = finVac (x - y) * finVac z * H.β (x - y) (-z) := by
      rw [← even z, finVac_add (x - y) (neg_mem hz), ← sub_eq_add_neg, sub_sub, add_comm y z]
    have β_sq : H.β z x ^ 2 = selfDualAddChar E (star x ⬝ᵥ z) := by
      simp [H, finHeisenberg, sq, ← map_add_eq_mul, ← two_mul, ← mul_assoc, two_mul_half]
    rw [h_shift, ← β_sq, H.add_left z y x, sub_eq_add_neg x y, add_left, beta_neg_right x z,
      beta_neg_right (-y) z, beta_neg_right z y, div_eq_mul_inv,
        inv_eq_of_mul_eq_one_right (beta_mul_beta x y)]
    calc _ = finVac z * finVac z * (H.β z y * H.β y z) *
          (finVac (x + -y) * H.β y x * H.β z x ^ 2) := by ring
      _ = finVac (x + -y) * H.β y x * H.β z x ^ 2 := by simp [vac_sq z hz, beta_mul_beta]
  -- Off the lattice it vanishes, and the character integrates to `1` or `0` as `x` is in it or not.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [finVac_of_notMem hz],
    setIntegral_congr_fun isOpen_stdLattice.measurableSet integrand, integral_const_mul,
    integral_selfDualAddChar_stdLattice x]
  -- For `x` in the lattice this is `finVac_add` for `-y` and `x`; otherwise both sides are `0`.
  split_ifs with hx
  · rw [mul_one, ← neg_add_eq_sub, ← finVac_add (-y) hx, even, beta_neg_left,
      mul_div_cancel_right₀ _ (beta_ne_zero x y)]
  · simp [finVac_of_notMem hx]

end FiniteVacuum

end Weil.stdLattice

end
