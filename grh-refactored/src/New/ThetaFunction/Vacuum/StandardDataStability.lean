module

public import New.ThetaFunction.Vacuum.IntegralVacuumLattice
public import Lib.Weil.Construction.AlgebraicMultiplier
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import Lib.Weil.DualPair.TwoEdges

/-! # Stability of standard data under the finite Weil action -/

@[expose] public section

noncomputable section

namespace New

variable {E : Type} [Field E] [CMType E] {p : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  [Fact p.Prime]

/-- Let the automorphic character `a` of the norm-one adeles have weight `e` (its exponents at the
infinite places) and tame part `ψ` (its characters of the residue fields), and let the finite adelic
unitary point `g` be integral above `p`. Then the value of `a` at `New.detFin s g`, the determinant
of `(1, g)` in the unitary group of signature `s`, has norm `1` under every ring homomorphism
`ι : ℂ → ℂ_p`. -/
lemma AutChar.HasWeight.norm_apply_detFin_eq_one {ι : ℂ →+* ℂ_[p]} {g : Gf E n} {a : AutChar E}
    {e : NumberField.InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {s : n → ℤˣ} [ha : a.HasWeight e ψ] (hg : g ∈ integralAbove n p) :
    ‖ι (a.val (detFin s g))‖ = 1 := by
  -- By `norm_padic_eq_prod` the norm is a product of powers of the norms of `det g` at primes above
  -- `p`, where `det g` is a unit.
  have h_unit (τ : NumberField.InfinitePlace E) :
      ‖adeleExtension (ι.comp (Φ τ)) (detFin s g).val.2‖ = 1 := by
    let w : FinPlace E := placeOfEmb (ι.comp (Φ τ))
    have h_val : Valued.v ((detFin s g).val.2 w) = Valued.v ((1 : 𝔸f E) w) := by
      simp [mem_intGL_iff_det.1 (hg w (natCast_mem_placeOfEmb _))]
    simpa using (norm_adeleExtension_eq_iff _ 1).2 h_val
  simp only [ha.norm_padic_eq_prod ι (detFin s g) (by simp [funext_iff]), h_unit, one_zpow,
    Finset.prod_const_one]

end New

namespace New.Parameters

open Finset Complex Matrix Space Submodule NumberField

open Valued in
/-- Let `E` be a CM field with Weil data, of which only the splitting character `υ` (a Hecke
character of `E`) is used. For `g` in the finite adelic unitary group `New.Gf E n` of matrices
indexed by `n`, the multiplier `New.finMultiplier g` is `υ(det u) |det u|^(-1/2)`, where `u` is a
chosen invertible finite adelic matrix with `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. If `g` and `g⁻¹` are integral at
the places above the prime `p`, its image under every ring homomorphism `ι : ℂ → ℂ_p` has norm
`1`. -/
lemma norm_finMultiplier_eq_one {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    {n : Type} [Fintype n] [DecidableEq n] {ι : ℂ →+* ℂ_[p]} {g : Gf E n} [WeilData E]
    (hg : g ∈ integralAbove n p) : ‖ι (finMultiplier g)‖ = 1 := by
  -- The factor is the value of the algebraic character `υ |·|^(-1/2)` at `det u`, with `u` the
  -- saturating matrix chosen by `saturatingElem`, so it is enough that `det u` is a unit above `p`.
  -- At such a place `g` is integral, so `1` is saturating as well, and `det u` has the valuation
  -- of `det 1` (`IsSaturating.v_det_saturatingElem`).
  rw [finMultiplier, glMultiplier, ← WeilData.chiFinAlgebraic_apply]
  refine WeilData.chiFinAlgebraic.norm_padic_eq_one _ ι fun w hw ↦ ?_
  have h_one : IsSaturating (LocInt w).matrix (g.atPlace w) 1 :=
    .of_mem (mem_subring_matrix_iff.2 (mem_intGL.1 (hg w hw)).1)
  simpa using IsSaturating.v_det_saturatingElem (b := g.val) h_one

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {p : ℕ} [Fact p.Prime]
  [PadicPlace p] {f : 𝒮 V}

/-- Standard data are a submodule of the space `𝒮 V` of the Weil representation of the hermitian
space `V` over `embValRing`, the ring of complex numbers whose image under `ιₚ` has norm at most
`1`. So they are stable under multiplication by such numbers. -/
lemma smul_mem_standardData_of_norm_le_one {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (hf : f ∈ standardData V δ) : c • f ∈ standardData V δ :=
  smul_mem _ (⟨c, hc⟩ : embValRing) hf

/-- Let `V` be a hermitian space over the cyclotomic extension `P.E s` of the imaginary quadratic
field `P.K`, and let `δ` be an integer of `P.K`. The integral vacuum `intVacuum V` is the vacuum
vector of `𝒮 V` times the power `vacuumScale ^ card n` of a fixed nonzero scalar. Its translate by
the Heisenberg operator of a finite adelic vector `x` with `δ x` integral above `p` is one of the
generators of the standard data of level `δ`. -/
lemma finHeisenbergOp_intVacuum_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    V.finHeisenbergOp x (intVacuum V) ∈ standardData V δ :=
  subset_span ⟨x, hx, rfl⟩

/-- The standard data `standardData V δ` are the span of the translates of the integral vacuum by
the points that `δ` makes integral above `p`. The integral vacuum is the vacuum of `𝒮 V` times
`vacuumScale ^ card n`. These data are stable under the Heisenberg operator `V.finHeisenbergOp x` of
a finite adelic vector `x` such that `δ x` is integral at the places above `p`. -/
lemma finHeisenbergOp_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (hf : f ∈ standardData V δ) : V.finHeisenbergOp x f ∈ standardData V δ := by
  induction hf using span_induction with
  | mem _ h_gen =>
    -- The operators of `x` and `y` compose to that of `x + y` up to a root of unity.
    obtain ⟨y, hy, rfl⟩ := h_gen
    rw [finHeisenbergOp_finHeisenbergOp]
    exact smul_mem_standardData_of_norm_le_one (norm_map_selfDualAddChar ιₚ _).le
      (finHeisenbergOp_intVacuum_mem_standardData (add_mem hx hy))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul c f _ hf => simpa using smul_mem _ c hf

omit [Fact p.Prime] [PadicPlace p] in
/-- Let `g` be a finite unitary point in `integralAbove n p`, that is, integral at the places above
`p`. If `δ x` is integral above `p`, then so is `δ g x`. -/
lemma mulVec_mem_integralAfter {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    (g : Matrix n n (𝔸f (P.E s))) *ᵥ x ∈
      integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal := by
  intro i w hw
  -- At the place `w`, the vector `δ g x` is the integral matrix `g` applied to `δ x`.
  let a : 𝔸f (P.E s) := algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) δ)
  have h_eq : evalAt w (a * ((g : Matrix n n (𝔸f (P.E s))) *ᵥ x) i) =
      ((Gf.atPlace w g).val *ᵥ fun j : n ↦ evalAt w (a * x j)) i := by
    have h_entry (j : n) :
        (Gf.atPlace w g).val i j = evalAt w ((g : Matrix n n (𝔸f (P.E s))) i j) := rfl
    simp [mulVec, dotProduct, mul_sum, mul_left_comm a, h_entry]
  rw [h_eq]
  exact (mulVec_mem_intVectors_iff (hg w hw)).2 (fun j ↦ hx j w hw) i

/-- The Weil operator `ω(1, g)` takes the translate by `x` of the integral vacuum `intVacuum V` to
`(finMultiplier g⁻¹)⁻¹` times the translate by `g x` of the sum of the translates of the integral
vacuum by the `g y`, where `y` runs over integral vectors modulo those that `g` keeps integral. Here
`finMultiplier` is the finite part of the scalar factor `weilMultiplier` in the definition of the
Weil operators. -/
lemma omega_finHeisenbergOp_intVacuum (g : Gf (P.E s) n) (x : n → 𝔸f (P.E s)) :
    let L : AddSubgroup (n → 𝔸f (P.E s)) := stdLattice (P.E s) n
    let M : Matrix n n (𝔸f (P.E s)) := g
    V.ω (1, g) (V.finHeisenbergOp x (intVacuum V)) =
      (finMultiplier g⁻¹)⁻¹ • V.finHeisenbergOp (M *ᵥ x)
        (∑ᶠ y : L ⧸ (L.comap M.mulVecLin).addSubgroupOf L,
          V.finHeisenbergOp (M *ᵥ y.out.val) (intVacuum V)) := by
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  simp [← h_coeff, intVacuum, omega_vacElem_sum, ← smul_finsum,
    smul_comm (P.vacuumScale s ^ Fintype.card n)]

/-- Standard data of level `δ` are stable under the Weil operator `ω(1, g)` of a finite unitary
point `g` in `integralAbove n p`. -/
lemma omega_mem_standardData {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    (hf : f ∈ standardData V δ) : V.ω (1, g) f ∈ standardData V δ := by
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, hx, rfl⟩ := h_gen
    -- The image is a multiple of the translate by `g x` of a sum of translates of the vacuum by the
    -- `g y`, with `y` integral. The factor is a unit, as `g⁻¹` is integral above `p` too.
    have h_unit : ‖ιₚ (finMultiplier g⁻¹)⁻¹‖ = 1 := by
      simp [norm_finMultiplier_eq_one (inv_mem hg)]
    rw [omega_finHeisenbergOp_intVacuum]
    refine smul_mem_standardData_of_norm_le_one h_unit.le
      (finHeisenbergOp_mem_standardData (mulVec_mem_integralAfter hg hx) ?_)
    exact finsum_induction (· ∈ standardData V δ) (zero_mem _) (fun _ _ ↦ add_mem) fun y ↦
      finHeisenbergOp_intVacuum_mem_standardData
        (mulVec_mem_integralAfter hg (integralAfter.stdLattice_le y.out.property))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul c f _ hf => simpa using smul_mem _ c hf

end New.Parameters

namespace New.Parameters

open New.G Matrix

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

/-- Let `a`, `b` be automorphic characters of the CM field `E = P.E s` with exponents `ea`, `eb` at
the infinite places and tame parts `ψ`, `ψ'` at the finite ones (`AutChar.HasWeight`). The standard
data for `δ` on the space of maps between the standard definite hermitian spaces `stdSpace E n`,
`stdSpace E n'` are the combinations, with coefficients `z` such that `‖ιₚ z‖ ≤ 1`, of the
translates of the integral vacuum (`intVacuum`) by the vectors that `δ` makes integral above `p`.
The Weil action `New.pairWeil` of a pair `(g, h)` of finite adelic points integral above `p`
preserves these data. Here `(1, g)` is the adelic point with trivial infinite part and finite part
`g`. -/
lemma pairWeil_mem_standardData {a b : AutChar (E P s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : NumberField.RingOfIntegers P.K}
    {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ')
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) {g : Gf (P.E s) n}
    {h : Gf (P.E s) n'} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
    pairWeil (stdSpace (E P s) n) (stdSpace (E P s) n') a b ((1, g), 1, h) f ∈
      standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ := by
  -- `pairWeil` is `ω` at a point that is finite (`onHom_fin`) and integral above `p`, times values
  -- of the characters `a` and `b`, which are `p`-adic units.
  have h_char :
      ‖ιₚ (pairChar a b (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) 1))‖ ≤ 1 := by
    simp [ha.norm_apply_detFin_eq_one hh, hb.norm_apply_detFin_eq_one hg]
  have h_int : (onHom (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ))).2 ∈
      integralAbove (n' × n) p := by
    simp_all [localLevel]
  change (⟨pairChar a b ((1, g), 1, h), h_char⟩ : embValRing) •
    ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).ω (onHom ((1, g), 1, h)) f ∈ _
  refine Submodule.smul_mem _ _ ?_
  rw [onHom_fin g h]
  exact omega_mem_standardData h_int hf

end New.Parameters

end
