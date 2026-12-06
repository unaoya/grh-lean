module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.SignedFrames
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import Representations.UnitaryGroups.Adelic.Unitary.FiniteRationalEmbedding
public import NumberTheory.NumberFields.Adelic.Hecke.Basic
public import Foundations.LinearAlgebra.General.LinearAlgebra.Eigenvalues

/-! # Neat levels, rigidity of signed frames, and class stabilisers -/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`UnitaryGroups.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`UnitaryGroups.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `UnitaryGroups.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

section NeatLevel

open NumberField Fintype Matrix Multiset Ideal ComplexOrder AddMonoidHom Rat RingHom Module Algebra

namespace UnitaryGroups.Variety
open MatrixAlgebra.Variety NumberFields.Variety

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {x : GL n (𝔸f E)} {β : Matrix n n E} {𝔑 : 𝓞 E}

/-- If `xᴴ x` is the scalar matrix of a finite idele `a` of `ℚ`, then the idele norm
`finIdeleAbs a` is a rational number `c`, and `x` is a frame for the positive scalar form `c • 1`.
-/
lemma exists_isScalarFrame_of_gram_eq (a : (𝔸f ℚ)ˣ)
    (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1) :
    ∃ c : ℚ, (c : ℝ) = finIdeleAbs a ∧ IsScalarFrame x c := by
  -- As `ℚ` has class number one, `a = s * u` with `s` rational and `u` a unit at every place; then
  -- `finIdeleAbs a = |s|⁻¹` by the product formula, and `|s|⁻¹ * a = ± u` is a unit of `Ô ℚ`.
  have h_split : a ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by
    simpa [classNumber_eq] using pow_classNumber_mem_principal_sup a
  -- `a = principalIdele s * u` with `s ∈ ℚˣ` and `u` a unit at every place
  obtain ⟨_, ⟨s, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 h_split
  -- `u` as a unit of `Ô ℚ`
  let ν : (Ô ℚ)ˣ := (Ô ℚ).unitsEquivUnitsType ⟨u, idelesUnitOff_empty.le hu⟩
  have h_unit : finIdeleAbs u = 1 := by
    simp [finIdeleAbs, ideleAbs_eq_prod_of_v_eq_one, mem_idelesUnitOff.1 hu]
  have h_abs : finIdeleAbs (principalIdele s * u) = (|(s : ℚ)|⁻¹ : ℚ) := by
    rw [map_mul, h_unit, mul_one, finIdeleAbs_principalIdele]
    push_cast
    -- The goal's instance `Algebra ℚ ℚ` agrees with `Algebra.id ℚ` only after unfolding.
    exact congrArg (fun q : ℚ ↦ |(q : ℝ)|⁻¹)
      (show Algebra.norm ℚ (s : ℚ) = s by simp [Algebra.norm_self])
  refine ⟨|(s : ℚ)|⁻¹, h_abs.symm, inv_pos.2 (abs_pos.2 s.ne_zero), ?_⟩
  -- With `c = |s|⁻¹`, `xᴴ (c • 1) x = c • s • u`, which is `u` or `-u` by the sign of `s`.
  rcases abs_choice (s : ℚ) with hs | hs
  · exact ⟨ν, by simp [h_gram, hs, ν, principalIdele, mul_smul, map_smul']⟩
  · exact ⟨-ν, by simp [h_gram, hs, ν, principalIdele, Matrix.map_neg, mul_smul, map_smul']⟩

/-- A matrix `x` with `xᴴ x` the scalar matrix of a finite idele of `ℚ` is a similitude. -/
lemma mem_GU_of_gram_eq (a : (𝔸f ℚ)ˣ) (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1) :
    x ∈ GU E n :=
  let ⟨c, _, h_frame⟩ := exists_isScalarFrame_of_gram_eq a h_gram
  ⟨c, h_frame⟩

/-- If `xᴴ x` is the scalar matrix of a finite idele `a` of `ℚ` and the rational `c` is the idele
norm `finIdeleAbs a`, then `x` is a frame for the positive scalar form `c • 1`. -/
lemma isScalarFrame_of_gram_eq (a : (𝔸f ℚ)ˣ) (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1)
    {c : ℚ} (hc : (c : ℝ) = finIdeleAbs a) :
    IsScalarFrame x c := by
  obtain ⟨c', hc', h_frame⟩ := exists_isScalarFrame_of_gram_eq a h_gram
  rwa [show c = c' by exact_mod_cast hc.trans hc'.symm]

/-! ### Frames and their multipliers -/

/-- An element of the principal level is a similitude whose inverse has integral entries. -/
lemma mem_GUPlus_of_mem_levelGU (hx : x ∈ levelGU n 𝔑) : x ∈ GUPlus E n := by
  obtain ⟨h_sim, h_int, -⟩ := Subgroup.mem_inf.1 hx
  exact ⟨h_sim, h_int.isIntMatrix_inv⟩

/-- If `x` is a frame for the form `β`, the image of `β` under every complex embedding is
hermitian. -/
lemma IsFrameFor.isHermitian_map {f : E →+* ℂ} : IsFrameFor β x → (β.map f).IsHermitian := by
  rintro ⟨ε, hx⟩
  -- Over the adeles `β = ε • x⁻¹ᴴ * x⁻¹`, and conjugation fixes the rational adele `ε`.
  have hε_star : star (finAdeleIncl ℚ E ε) = finAdeleIncl ℚ E ε := by
    simp [star_eq_adeleMap, Subsingleton.elim ((starRingEnd E).comp _) (algebraMap ℚ E)]
  refine IsHermitian.map ?_ _ (map_star_complex f)
  apply Matrix.map_injective (algebraMap E (𝔸f E)).injective
  simp [conjTranspose_map _ fun a ↦ (star_algebraMap_finAdele a).symm, ← gram_inv_of_gram_eq hx,
    hε_star]

end

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

omit [Nonempty n] in
/-- A point `g` of the finite adelic unitary group `Gf E n` (so `gᴴ g = 1`) is a signed frame for
the identity form, with `ℓ = 1` at the base place. -/
lemma isSignedFrameFor_one (g : Gf E n) : IsSignedFrameFor g.val 1 1 :=
  ⟨⟨1, by simpa [U] using g.property⟩, by simp [PosDef.one]⟩

/-- If `x` is a similitude whose inverse has integral entries (`x ∈ GUPlus E n`) and `x` is a frame
for the scalar form `c • 1`, then the rational number `c` is an integer. -/
lemma IsFrameFor.exists_intCast_eq (hx : x ∈ GUPlus E n) (h : IsFrameFor ((c : E) • 1) x) :
    ∃ z : ℤ, z = c := by
  obtain ⟨ε, hframe⟩ := h
  obtain ⟨-, h_inv_int⟩ : x ∈ GU E n ∧ ∀ i j : n, x⁻¹ i j ∈ Ô E := hx
  -- `c • 1 = ε • x⁻¹ᴴ * x⁻¹` has integral diagonal entries, because `x⁻¹` and `ε` are integral.
  have h_diag_mem (i : n) : ((c : E) • (1 : Matrix n n E)).map (algebraMap E (𝔸f E)) i i ∈ Ô E := by
    rw [← gram_inv_of_gram_eq hframe]
    refine sum_mem ?_
    -- `coe_units_inv` is left out: it would turn `x⁻¹` into the matrix inverse, unlike `h_inv_int`.
    simp [mul_mem, adeleMap_mem_Ô, star_mem_Ô (h_inv_int _ _), h_inv_int, -coe_units_inv]
  -- A rational number that is integral at every place of `E` is an integer.
  simpa [isIntegral_ratCast_iff, IsIntegrallyClosed.isIntegral_iff] using h_diag_mem
    (Classical.arbitrary n)

/-- If `x` lies in the principal level `levelGU n 𝔑` and `x⁻¹` is a frame for the positive scalar
form `c • 1`, then `c = 1`. -/
lemma IsScalarFrame.eq_one_of_mem_levelGU (hx : x ∈ levelGU n 𝔑) (hframe : IsScalarFrame x⁻¹ c) :
    c = 1 := by
  -- Both `x` and `x⁻¹` lie in `GUPlus E n`, so `c` and `c⁻¹` are integers; and `c` is positive.
  obtain ⟨hc_pos, h_frame⟩ := hframe
  -- `x⁻¹ * x = 1` is a frame for `c⁻¹ • c • 1 = 1`, so `x` is one for `c⁻¹ • 1`.
  have h_inv_frame : IsFrameFor (((c⁻¹ : ℚ) : E) • 1) x :=
    h_frame.mul_iff.1 ⟨1, by simp [hc_pos.ne']⟩
  -- `c⁻¹ = k` and `c = z` for integers `k` and `z`
  obtain ⟨k, hk⟩ := h_inv_frame.exists_intCast_eq (mem_GUPlus_of_mem_levelGU hx)
  obtain ⟨z, rfl⟩ := h_frame.exists_intCast_eq (mem_GUPlus_of_mem_levelGU (inv_mem hx))
  have hzk : z * k = 1 := by
    qify
    rw [hk, mul_inv_cancel₀ hc_pos.ne']
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (by exact_mod_cast hc_pos.le) hzk

/-- The inverse of an element of the principal level is a frame for the identity form. -/
lemma levelGU.isScalarFrame_inv_one (h : x ∈ levelGU n 𝔑) : IsScalarFrame x⁻¹ 1 := by
  obtain ⟨⟨c, hc⟩, -⟩ := Subgroup.mem_inf.1 (inv_mem h)
  rwa [hc.eq_one_of_mem_levelGU h] at hc

/-! ### Uniqueness of the form, and automorphisms -/

/-- A frame determines its form: let `x` in GL_n of the finite adeles of the CM field `E` be a frame
for both `β` and `β'` (`IsFrameFor`: xᴴβx = ε • 1 and xᴴβ'x = δ • 1 for units ε and δ of Ẑ). If
both forms are positive definite at the infinite place `w` (mapped to `ℂ` by the chosen embedding
`Φ w`), then `β' = β`. -/
lemma IsFrameFor.unique (w : InfinitePlace E) (h : IsFrameFor β x) (h' : IsFrameFor β' x)
    (hpos : (β.map (Φ w)).PosDef) (hpos' : (β'.map (Φ w)).PosDef) :
    β' = β := by
  -- The multipliers differ by a unit `u` of `Ô ℚ`, so `β' = u • β` over the adeles. Taking traces
  -- shows that `u` is a rational `s`; it is positive and a unit everywhere, hence `1`.
  obtain ⟨ε, hβ⟩ := h
  obtain ⟨δ, hβ'⟩ := h'
  obtain ⟨u, rfl⟩ : ∃ u : (Ô ℚ)ˣ, u * ε = δ := mul_right_surjective ε δ
  have h_adelic :
      finAdeleIncl ℚ E u • β.map (algebraMap E (𝔸f E)) = β'.map (algebraMap E (𝔸f E)) := by
    simp [← gram_inv_of_gram_eq hβ, ← gram_inv_of_gram_eq hβ', mul_smul]
  -- The trace of `β` is not zero, so one of its coordinates in a basis of `E / ℚ` is not zero;
  -- comparing that coordinate of the traces gives `u` as a quotient of two rationals.
  obtain ⟨s, hs⟩ : ∃ s : ℚ, ((u : Ô ℚ) : 𝔸f ℚ) = algebraMap ℚ (𝔸f ℚ) s := by
    let b : Basis (Free.ChooseBasisIndex ℤ (𝓞 E)) ℚ E := integralBasis E
    obtain ⟨k, hk⟩ : ∃ k : Free.ChooseBasisIndex ℤ (𝓞 E), b.repr β.trace k ≠ 0 := by
      simpa [← map_trace, b.ext_elem_iff] using hpos.trace_pos.ne'
    have h_coord :
        (adeleBasis b).repr (trace (finAdeleIncl ℚ E u • β.map (algebraMap E (𝔸f E)))) k =
          (adeleBasis b).repr (trace (β'.map (algebraMap E (𝔸f E)))) k := by
      rw [h_adelic]
    -- In coordinates over `ℚ` this says `u * b.repr β.trace k = b.repr β'.trace k`.
    use (b.repr β.trace k)⁻¹ • b.repr β'.trace k
    simpa [← adeleCombination_repr b, adeleBasis, algebraMap_eq_smul_one, ← map_trace,
      ← smul_toAlgebra, ← eq_inv_smul_iff₀ hk, mul_smul] using h_coord
  -- So multiplying by `u` over the adeles is multiplying by `s` over `E`, and `β' = s • β`.
  have h_smul (A : Matrix n n E) :
      ((s : E) • A).map (algebraMap E (𝔸f E)) =
        finAdeleIncl ℚ E u • A.map (algebraMap E (𝔸f E)) := by
    simp [hs, map_smul']
  obtain rfl : (s : E) • β = β' :=
    map_injective (algebraMap E (𝔸f E)).injective ((h_smul β).trans h_adelic)
  -- The trace of `s • β` at `w` is `s` times the positive trace of `β`.
  have hs_pos : 0 < s := by
    simpa [← Complex.ofReal_ratCast, hpos.trace_pos, map_smul'] using hpos'.trace_pos
  -- The identity matrix, of level `0`, is a frame for `s • 1` with multiplier `u`.
  have h_one_frame : IsScalarFrame (1 : GL n (𝔸f E))⁻¹ s :=
    ⟨hs_pos, u, by simpa using h_smul 1⟩
  have hs_one : s = 1 :=
    IsScalarFrame.eq_one_of_mem_levelGU (levelGU n (0 : 𝓞 E)).one_mem h_one_frame
  rw [hs_one, Rat.cast_one, one_smul]

/-- Let `E` have a base place `v₀` (`CMBase`, so at least two infinite places), let `(x, ℓ, β)` and
`(x', ℓ', β')` be signed frames (`IsSignedFrameFor`), and let `y ∈ GL_n(E)`. If `(x'⁻¹ y x)⁻¹` is a
frame for the scalar form `c • 1` with `c > 0` rational, then `yᴴ β' y = c β`. -/
lemma IsSignedFrameFor.conjTranspose_mul_mul_eq_smul (h : IsSignedFrameFor x ℓ β)
    (h' : IsSignedFrameFor x' ℓ' β') (h_frame : IsScalarFrame (x'⁻¹ * toFinGL y * x)⁻¹ c) :
    yᴴ * β' * y.val = (c : E) • β := by
  -- Both forms have the frame `(toFinGL y)⁻¹ * x'` and are positive at a place `w ≠ v₀`, so they
  -- agree.
  obtain ⟨h_frame_x, h_pos_x⟩ := h
  obtain ⟨h_frame_x', h_pos_x'⟩ := h'
  obtain ⟨hc_pos, h_frame_c⟩ := h_frame
  obtain ⟨w, hw⟩ := exists_ne (v₀ : InfinitePlace E)
  have h_prod : toFinGL y * (x * (x'⁻¹ * toFinGL y * x)⁻¹) = x' := by group
  -- the common frame of the two forms
  set x₁ : GL n (𝔸f E) := x * (x'⁻¹ * toFinGL y * x)⁻¹
  have h_frame_conj : IsFrameFor (y.valᴴ * β' * y.val) x₁ := by
    rwa [IsFrameFor.conj_iff, h_prod]
  have hβ_pos : (β.map (Φ w)).PosDef := by simpa [hw] using h_pos_x w
  have hβ'_pos : (β'.map (Φ w)).PosDef := by simpa [hw] using h_pos_x' w
  have h_frame_smul : IsFrameFor ((c : E) • β) x₁ := h_frame_x.mul_iff.2 h_frame_c
  refine h_frame_smul.unique w h_frame_conj ?_ ?_
  · -- At `w` the form `c • β` is `c` times the positive definite `β`.
    have h_map_smul : ((c : E) • β).map (Φ w) = c • β.map (Φ w) := by
      simp [← Matrix.ext_iff, Rat.smul_def]
    simpa only [h_map_smul] using hβ_pos.smul hc_pos
  · -- At `w` the form `yᴴ β' y` is the positive definite `β'` transported by `y`.
    rw [map_conjTranspose_mul_mul (Φ w) (map_star_complex (Φ w))]
    simpa [star_eq_conjTranspose] using
      (y.map (Φ w)).isUnit.posDef_star_left_conjugate_iff.2 hβ'_pos

/-- Let `(x, ℓ, β)` be a signed frame (`IsSignedFrameFor`) and let `y ∈ GL_n(E)` fix `ℓ` under
`ratConj`, with `(x⁻¹ y x)⁻¹` a frame for the scalar form `c • 1`; so `y` is an automorphism of the
object given by `x`. Then `y` is a similitude of `β` with multiplier `c` (`yᴴ β y = c β`), and each
root `r` of the characteristic polynomial of `y` mapped by `Φ w`, at each infinite place `w`, has
`r * star r = c`. -/
lemma IsSignedFrameFor.similitude_and_root_norm (h : IsSignedFrameFor x ℓ β)
    (h_frame : IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ c) (hℓ : ratConj y ℓ = ℓ) :
    yᴴ * β * y.val = (c : E) • β ∧
    ∀ w : InfinitePlace E, ∀ r ∈ (y.val.charpoly.map (Φ w)).roots, r * star r = c := by
  -- Uniqueness of the form of a frame gives `yᴴ β y = c β`. So `Φ w y` scales the positive
  -- form `Φ w β * J` by `c`, and evaluating this on an eigenvector gives `r * star r = c`.
  have h_form : y.valᴴ * β * y.val = (c : E) • β := h.conjTranspose_mul_mul_eq_smul h h_frame
  refine ⟨h_form, fun w r hr ↦ ?_⟩
  obtain ⟨-, h_pos_all⟩ := h
  let J : Matrix n n ℂ := if w = v₀ then ℓ else 1
  have h_pos : (β.map (Φ w) * J).PosDef := h_pos_all w
  -- `J` is `ℓ` at `v₀`, which `y` fixes by `hℓ`, and `1` at the other places.
  have hJ_fixed : ConjAct.toConjAct (y.map (Φ w)) • J = J := by
    rcases eq_or_ne w v₀ with rfl | hw
    · simpa [J, ratConj] using hℓ
    · simp [J, hw]
  have h_comm : y.val.map (Φ w) * J = J * y.val.map (Φ w) :=
    (y.map (Φ w)).mul_inv_eq_iff_eq_mul.1 hJ_fixed
  obtain ⟨u, hu_ne, hu⟩ : ∃ u : n → ℂ, u ≠ 0 ∧ r • u = y.val.map (Φ w) *ᵥ u := by
    simpa [← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, sub_mulVec,
      sub_eq_zero] using
      Polynomial.isRoot_of_mem_roots hr
  -- Pair `h_form` with `u` and `J u`: the left side is `r * star r` times the positive number
  -- `q = uᴴ (Φ w β * J) u` by `h_comm` and `hu`, and the right side is `c * q`.
  have hq_ne : star u ⬝ᵥ (β.map (Φ w) * J) *ᵥ u ≠ 0 := (h_pos.dotProduct_mulVec_pos hu_ne).ne'
  refine mul_right_cancel₀ hq_ne ?_
  calc r * star r * (star u ⬝ᵥ (β.map (Φ w) * J) *ᵥ u)
      = star u ᵥ* (y.valᴴ * β * y.val).map (Φ w) ⬝ᵥ J *ᵥ u := by
        rw [mul_assoc]
        symm
        simp [map_conjTranspose_mul_mul (Φ w) (map_star_complex (Φ w)), ← vecMul_vecMul,
          ← star_mulVec, ← dotProduct_mulVec, ← J.mulVec_mulVec, ← hu, h_comm, mulVec_smul]
    _ = star u ᵥ* ((c : E) • β).map (Φ w) ⬝ᵥ J *ᵥ u := by rw [h_form]
    _ = c * (star u ⬝ᵥ (β.map (Φ w) * J) *ᵥ u) := by
        simp [map_smul', ← dotProduct_mulVec, smul_mulVec]

variable {E : Type} [Field.{0} E] [NumberField E] {x : GL n (𝔸f E)} {y : GL n E} in
omit [Nonempty n] Ψ in
/-- If `x⁻¹ y x` is congruent to `1` modulo the ideal `J` of `Ô E`, and `J` meets `𝓞 E` inside the
ideal `I`, then the trace of `y - 1` is an algebraic integer `t` that lies in `I`. -/
private lemma exists_eq_trace_sub_one_mem_of_mem_congruenceGL {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) :
    ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I := by
  obtain ⟨-, h_row⟩ := h_cong
  -- The trace is invariant under conjugation by `x`, and the diagonal entries lie in `J`.
  have h_conj : ((x⁻¹ * toFinGL y * x).val - 1).trace ∈
      Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J :=
    Submodule.sum_mem _ fun i _ ↦ h_row i i
  have h_mem : algebraMap E (𝔸f E) (y.val - 1).trace ∈
      Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J := by
    simpa [map_trace, trace_mul_cycle] using h_conj
  obtain ⟨⟨a, ha_int⟩, ha_mem, ⟨⟩⟩ := h_mem
  exact ⟨⟨(y.val - 1).trace, algebraMap_mem_Ô.1 ha_int⟩, rfl, hJI ha_mem⟩

omit [Nonempty n] in
/-- If every complex eigenvalue `r` of `y` at the infinite place `v` has `r * star r = 1`, then the
image of the trace of `y - 1` under `Φ v` has modulus at most `2 * card n`. -/
private lemma norm_trace_sub_one_le_of_mul_star_eq_one (v : InfinitePlace E)
    (h_root : ∀ r ∈ (y.val.charpoly.map (Φ v)).roots, r * star r = 1) :
    ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n := by
  have h_unit (r : ℂ) (hr : r ∈ (y.val.charpoly.map (Φ v)).roots) : ‖r‖ ≤ 1 := by
    simpa [← sq] using (congrArg norm (h_root r hr)).le
  have h_sum : Φ v (y.val - 1).trace = (y.val.charpoly.map (Φ v)).roots.sum - card n := by
    simp [map_trace, trace_eq_sum_roots_charpoly, charpoly_map]
  grw [h_sum, norm_sub_le, norm_multiset_sum_le, sum_map_le_sum_map _ 1 h_unit]
  simp [IsAlgClosed.card_roots_eq_natDegree, two_mul]

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {x : GL n (𝔸f E)} {y : GL n E}
  {β : Matrix n n E}

omit Ψ in
/-- An algebraic integer `t` of `E` whose images under all the embeddings `Φ v` have modulus at
most `B` has norm at most `B ^ [E : ℚ]` in absolute value. -/
private lemma abs_norm_le_pow_finrank_of_forall_norm_le {E : Type} [Field.{0} E] [CMType E]
    {t : 𝓞 E} {B : ℝ} (h_le : ∀ v : InfinitePlace E, ‖Φ v (t : E)‖ ≤ B) :
    |(Algebra.norm ℤ t : ℝ)| ≤ B ^ finrank ℚ E := by
  -- `|N t| = ∏ v, ‖Φ v t‖ ^ 2`, and `[E : ℚ]` is twice the number of places `v`.
  rw [← Rat.cast_intCast, Algebra.coe_norm_int, abs_norm_eq_prod_norm_sq]
  calc ∏ v : InfinitePlace E, ‖Φ v (t : E)‖ ^ 2
      ≤ ∏ _v : InfinitePlace E, B ^ 2 := by
        gcongr with v
        exact h_le v
    _ = B ^ finrank ℚ E := by
        simp [finrank_eq_two_mul_card_infinitePlace, pow_mul]

omit [Nonempty n] Ψ in
/-- Let `x⁻¹ y x` be congruent to `1` modulo the ideal `J` of `Ô E`, where `J` meets `𝓞 E` inside an
ideal `I` of norm above `(2 * card n) ^ [E : ℚ]`. If the images of the trace of `y - 1` under all
the embeddings `Φ v` have modulus at most `2 * card n`, then the trace of `y` is `card n`. -/
private lemma trace_eq_card_of_mem_congruenceGL {E : Type} [Field.{0} E] [CMType E]
    {x : GL n (𝔸f E)} {y : GL n E} {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (h_conj_le : ∀ v : InfinitePlace E, ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n) :
    y.val.trace = card n := by
  obtain ⟨t, ht_eq, ht_mem⟩ : ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I :=
    exists_eq_trace_sub_one_mem_of_mem_congruenceGL h_cong hJI
  have h_norm_lt : |Algebra.norm ℤ t| < absNorm I := by
    rify at h_large ⊢
    rw [← ht_eq] at h_conj_le
    exact (abs_norm_le_pow_finrank_of_forall_norm_le h_conj_le).trans_lt h_large
  -- The norm of `t` is a multiple of `absNorm I` and smaller in absolute value, hence `0`.
  have h_zero : t = 0 := Algebra.norm_eq_zero_iff.1
    (Int.eq_zero_of_abs_lt_dvd (absNorm_dvd_norm_of_mem ht_mem) h_norm_lt)
  simpa [h_zero, sub_eq_zero] using ht_eq.symm

omit [Nonempty n] Ψ in
/-- Let `β` be positive definite at the infinite place `w`. If `y` preserves `β` (`yᴴ β y = β`) and
the trace of `y` is `card n`, then `y = 1`: the positive definite form `A ↦ tr (β⁻¹ Aᴴ β A)` at
`w` takes the value `n - n - n + n = 0` at `A = y - 1`. -/
private lemma eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq {E : Type} [Field.{0} E] [CMType E]
    {y : GL n E} {β : Matrix n n E} (w : InfinitePlace E)
    (h_pos : (β.map (Φ w)).PosDef) (h_form : y.valᴴ * β * y.val = β)
    (h_trace : y.val.trace = card n) :
    y = 1 := by
  refine Units.ext (map_injective (Φ w).injective ?_)
  -- `vec_sub` is left out: it would split `vec (y - 1)` before the form is evaluated.
  simpa [kronecker_mulVec_vec, star_vec_dotProduct_vec, sub_mul, ← mul_assoc,
    ← map_conjTranspose_mul_mul, -vec_sub, h_pos.det_pos.ne', ← map_trace, h_form, h_trace,
    sub_eq_zero, trace_mul_cycle] using
    (h_pos.inv.transpose.kronecker h_pos).dotProduct_mulVec_pos (x := vec (y.map (Φ w) - 1))

end

/-- Let `(x, ℓ, β)` be a signed frame, let `y ∈ GL_n(E)` fix `ℓ` under `ratConj`, and let
`(x⁻¹ y x)⁻¹` be a frame for the identity form (so `y` is an automorphism of the object given by
`x`). If `x⁻¹ y x` is congruent to `1` modulo an ideal `J` of `Ô E`, and `J` meets `𝓞 E`
inside an ideal `I` of norm above `(2 * card n) ^ [E : ℚ]`, then `y = 1`. -/
lemma IsSignedFrameFor.eq_one_of_congr_large_norm (h : IsSignedFrameFor x ℓ β) {I : Ideal (𝓞 E)}
    (J : Ideal (Ô E)) (h_frame : IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ 1)
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hℓ : ratConj y ℓ = ℓ) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (hJI : under (𝓞 E) J ≤ I) :
    y = 1 := by
  -- The eigenvalues of `y` have modulus `1`, so the conjugates of `tr y - n` have modulus at most
  -- `2 * n`. This number lies in `I`, so its norm is a multiple of `absNorm I` and smaller, hence
  -- `0`. An isometry of a positive form whose trace is `n` is the identity.
  obtain ⟨h_form, h_root⟩ := h.similitude_and_root_norm h_frame hℓ
  obtain ⟨-, h_pos_all⟩ := h
  have h_conj_le (v : InfinitePlace E) : ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n :=
    norm_trace_sub_one_le_of_mul_star_eq_one v fun r hr ↦ by exact_mod_cast h_root v r hr
  have h_trace : y.val.trace = card n :=
    trace_eq_card_of_mem_congruenceGL h_cong hJI h_large h_conj_le
  have h_isom : y.valᴴ * β * y.val = β := by simpa using h_form
  obtain ⟨w, hw⟩ := exists_ne (v₀ : InfinitePlace E)
  have h_pos : (β.map (Φ w)).PosDef := by simpa [hw] using h_pos_all w
  exact eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq w h_pos h_isom h_trace

/-! ### Neat levels and freeness -/

variable (n 𝔑) in
/-- The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for some form
(`UnitaryGroups.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes ℓ under
`UnitaryGroups.Variety.ratConj` equals 1. -/
def IsNeat : Prop :=
  𝔑 ≠ 0 ∧
  ∀ {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E}, IsSignedFrame x ℓ →
    x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑 → ratConj y ℓ = ℓ → y = 1

omit [Nonempty n] in
lemma IsNeat.ne_zero (h_neat : IsNeat n 𝔑) : 𝔑 ≠ 0 :=
  h_neat.1

omit [Nonempty n] in
/-- On a neat level automorphisms are trivial: if `x` is a signed frame with `ℓ`, and `y ∈ GL_n(E)`
has `x⁻¹ y x` in `levelGU n 𝔑` and fixes `ℓ` under `ratConj`, then `y = 1`. -/
lemma IsNeat.eq_one_of_mem_levelGU (h_neat : IsNeat n 𝔑) {x : GL n (𝔸f E)}
    {ℓ : Matrix n n ℂ} {y : GL n E} (hx : IsSignedFrame x ℓ)
    (h_level : x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑) (hℓ : ratConj y ℓ = ℓ) : y = 1 :=
  h_neat.2 hx h_level hℓ

/-- Let `E` have a base place (`CMBase`, so at least two infinite places) and let `n` be nonempty.
For all but finitely many finite places `w` of `E`, every nonzero `𝔑 : 𝓞 E` that lies in `w` is a
neat level (`IsNeat n 𝔑`). -/
lemma eventually_isNeat :
    ∀ᶠ w : FinPlace E in Filter.cofinite, ∀ 𝔑 ≠ (0 : 𝓞 E), 𝔑 ∈ w.asIdeal → IsNeat n 𝔑 := by
  -- All but finitely many places have norm above `(2 * n) ^ [E : ℚ]`; there
  -- `IsSignedFrameFor.eq_one_of_congr_large_norm` applies.
  filter_upwards [(Northcott.finite_le (h := FinPlace.q)
    ((2 * Fintype.card n) ^ Module.finrank ℚ E)).compl_mem_cofinite] with w hw 𝔑 h𝔑 h𝔑w
  have hw_large : (2 * card n) ^ finrank ℚ E < w.q := not_le.1 hw
  refine ⟨h𝔑, fun {x ℓ y} h_signed h_level hℓ ↦ ?_⟩
  obtain ⟨β, hx⟩ := h_signed
  -- The level `𝔑` as an ideal of `Ô E`.
  let J : Ideal (Ô E) := span {algebraMap (𝓞 E) (Ô E) 𝔑}
  obtain ⟨-, h_cong_𝔑⟩ := Subgroup.mem_inf.1 h_level
  have h_algebraMap :
      algebraMap (Ô E) (𝔸f E) (algebraMap (𝓞 E) (Ô E) 𝔑) = algebraMap (𝓞 E) (𝔸f E) 𝔑 := rfl
  have h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id := by
    simpa [J, Submodule.map_span, h_algebraMap] using h_cong_𝔑
  -- An integer divisible by `𝔑` in `Ô E` is divisible by `𝔑` in `𝓞 E`, so lies in `w`.
  have hJI : under (𝓞 E) J ≤ w.asIdeal := fun a ha ↦
    mem_of_dvd _ ((dvd_iff_Ô h𝔑).1 (mem_span_singleton.1 ha)) h𝔑w
  exact hx.eq_one_of_congr_large_norm J (levelGU.isScalarFrame_inv_one h_level) h_cong hℓ hw_large
    hJI

omit [Nonempty n] Ψ

/-- Freeness for the definite space `stdSpace E n`: let `E` be a CM field with at least two infinite
places, and let the `w i` be distinct finite places whose norms have product above
`(2 * card n) ^ [E : ℚ]`. Let `γ` be a rational unitary element and `g` lie in G_f. If the conjugate
`g⁻¹ γ g` (with γ embedded in G_f) lies in the integral level `stdLevel E n`, which is
G_f ∩ GL_n(Ô E) (hypothesis `hk`), and reduces to `1` modulo every `w i`, then `γ = 1`. -/
lemma eq_one_of_reduceAt_eq_one {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {γ : U (stdSpace E n).J} {g : Gf E n}
    (hk : g⁻¹ * (stdSpace E n).embFin γ * g ∈ stdLevel E n)
    (h_red : ∀ i : ι, stdLevel.reduceAt (w i) ⟨g⁻¹ * (stdSpace E n).embFin γ * g, hk⟩ = 1) :
    γ = 1 := by
  -- The number `tr (γ - 1) = tr (g⁻¹ γ g - 1)` lies in the product of the `w i`, and its conjugates
  -- have modulus at most `2 * card n`. Comparing norms shows that it is `0`, and then
  -- `tr (γ - 1)ᴴ (γ - 1) = 0`.
  let y : GL n E := γ
  have h_isom : y.valᴴ * (1 : Matrix n n E) * y.val = 1 := mem_U.1 γ.property
  have h_conj_le (v : InfinitePlace E) : ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n := by
    -- The image of `y` under `Φ v` is unitary, so its entries have modulus at most `1`.
    have h_unitary : y.val.map (Φ v) ∈ unitaryGroup n ℂ := by
      simpa [mem_unitaryGroup_iff', star_eq_conjTranspose,
        ← conjTranspose_map (Φ v) (map_star_complex (Φ v))] using
        congrArg (fun A : Matrix n n E ↦ A.map (Φ v)) h_isom
    have h_entry (i : n) : ‖Φ v (y.val i i) - 1‖ ≤ 1 + 1 :=
      norm_sub_le_of_le (entry_norm_bound_of_unitary h_unitary i i) norm_one.le
    calc ‖Φ v (y.val - 1).trace‖
      _ = ‖∑ i : n, (Φ v (y.val i i) - 1)‖ := by simp [Matrix.trace]
      _ ≤ ∑ _i : n, (1 + 1 : ℝ) := norm_sum_le_of_le _ fun i _ ↦ h_entry i
      _ = 2 * card n := by simp [two_mul]
  -- The kernel `J` of reduction at all the `w i` meets `𝓞 E` in the product of the `w i`.
  let J : Ideal (Ô E) := ⨅ i : ι, ker (reduceAt (w i))
  have h_cong : g.val⁻¹ * toFinGL y * g.val ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id := by
    rw [← stdSpace_embFin γ]
    -- The entries of `g⁻¹ γ g - 1` reduce to `0` at every `w a`, so they lie in `J`.
    refine ⟨hk, fun i j ↦ ?_⟩
    let k : intGL n (Ô E) := ⟨(g⁻¹ * (stdSpace E n).embFin γ * g).val, hk⟩
    have h_entry_mem : intGL.toMatrix k i j - intGL.toMatrix (1 : intGL n (Ô E)) i j ∈ J :=
      mem_iInf.2 fun a ↦ intGL.map_eq_one.1 (h_red a) i j
    exact Submodule.mem_map_of_mem h_entry_mem
  have h_under : under (𝓞 E) J ≤ ∏ i : ι, (w i).asIdeal := by
    simp [J, IsConcreteLE.le_iff, mem_prod_finPlace_iff hw]
  have h_trace : y.val.trace = card n :=
    trace_eq_card_of_mem_congruenceGL h_cong h_under (by rwa [map_prod]) h_conj_le
  obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h_pos : ((1 : Matrix n n E).map (Φ v)).PosDef := by simpa using PosDef.one
  exact Subtype.ext (eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq v h_pos h_isom h_trace)

/-- Let `E` be a CM field with at least two infinite places. Let the `w i` be distinct finite places
whose norms have product above `(2 * card n) ^ [E : ℚ]`. Let `K` be a subgroup of the finite adelic
unitary group `Gf E n` whose elements are integral and reduce to `1` modulo every `w i`. Then for
`g` in `Gf E n`, the stabiliser of the coset `g K` is trivial. The stabiliser is taken in the
unitary group over `E` of the definite form `stdSpace E n` (identity matrix, sum of norms of
coordinates), embedded in `Gf E n`. A case of Minkowski's lemma on integral matrices of finite
order. -/
lemma classAut_eq_bot {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {K : Subgroup (Gf E n)} (hK : K ≤ levelOf w ⊥) (g : Gf E n) :
    classAut (stdSpace E n).Γf K g = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨⟨γ, rfl⟩, hγ⟩
  obtain ⟨hk, h_red⟩ := mem_levelOf.1 (hK hγ)
  simp [eq_one_of_reduceAt_eq_one hw h_large hk fun a ↦ congrFun h_red a]

end UnitaryGroups.Variety

end NeatLevel

end
