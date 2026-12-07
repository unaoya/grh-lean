module

public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel
public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import GaloisRepresentations.PadicHodge.Kisin.Modules
public import NumberTheory.NumberFields.ClassField.Places.TameInertia

/-!
# Tame Kummer charts and their existence

A tame chart equips a Kummer chart with an inertia generator and a fixed root of a uniformizer.
The subgroup fixes both the unramified constants and that root. If `Γ` maps onto `Gp p`, a chart
of ramification index `e` exists whenever `e ∣ p ^ f - 1` for a positive `f` prime to `p`.

## Relation to the literature

Source: new. Tame Kummer charts and their existence, as used in the local bounds of this proof.
-/

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

namespace PadicHodge.Lift
open ClassField.Lift NumberFields.Lift

section TameChartStructure

open KummerChart JumpLattice Period WittVector Submodule FrobGroup Module Finset Polynomial
  LinearMap algebraMap

/-- A tame Kummer chart for `Γ → G_p`. A Kummer chart gives constants `Λ = W(𝔽_{p^f})`, a
coordinate `z = chart.z ∈ A_inf`, an exponent `e` and a subgroup `Γ'` of `Γ` that fixes `Λ` and
`θ(z)`. A tame chart has `Γ'` normal and `p ∤ e`, an element `ϖ ∈ ℚ̄_p` fixed by `Γ'` with
`ϖ ^ e = p`, and an element `s ∈ Γ` with image in inertia (`IsWeilPair (toGp s) 0`) whose powers fix
`Λ` pointwise in `A_inf` (`FixesLambda`), such that `s ^ k` multiplies `z` by `ξ ^ k`. Here `ξ ∈ Λ`
is, modulo `p`, a primitive `e`-th root of unity. -/
class TameChart {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p)) extends
    KummerChart Γ where
  /-- The element ξ of Λ = W(𝔽_{p^f}) by which the tame generator multiplies z. -/
  tameMultiplier : WittFq f
  /-- The tame generator s, an element of Γ. -/
  tameGen : Γ
  /-- Modulo p, ξ is a primitive e-th root of unity, e the exponent of the chart. -/
  isPrimitiveRoot_tameMultiplier : IsPrimitiveRoot (tameMultiplier.coeff 0) e
  /-- s^k z = ξ^k z. -/
  tameGen_pow_smul_z (k : ℕ) : toGp (tameGen ^ k) • chart.z.val = ↑(tameMultiplier ^ k) * chart.z
  /-- s lies in inertia. -/
  isWeilPair_tameGen : IsWeilPair (toGp tameGen) 0
  /-- Every power of s fixes Λ. -/
  fixesLambda_tameGen_pow (k : ℕ) : FixesLambda f (toGp (tameGen ^ k))
  /-- An element ϖ, an e-th root of p. -/
  ϖ : PadicAlgCl p
  /-- Every element of Γ' fixes ϖ. -/
  apply_varpi (g : subgroup) : toGp g.val ϖ = ϖ
  /-- ϖ^e = p. -/
  varpi_pow_eq : ϖ ^ e = p
  /-- p does not divide e. -/
  tame : ¬p ∣ e
  /-- Γ' is normal in Γ. -/
  [normal : subgroup.Normal]

end TameChartStructure

/-!
## Existence of tame Kummer charts of given ramification index
-/

section TameChartExists

open Period WittVector Selmer NeZero Function PadicComplex QuotientGroup

/-- The common fixer of the unramified constants and the chosen ramification root. -/
noncomputable def ramificationRootFixer {p : ℕ} [ThePrime p] (f : ℕ+) (ϖ : PadicAlgCl p) :
    OpenSubgroup (Gp p) :=
  ⟨(cyclotomicCharMod (Γ := Gp p) (PadicAlgCl p) (p ^ f.val - 1)).ker,
    isOpen_ker_cyclotomicCharMod.out⟩ ⊓
  ⟨MulAction.stabilizer (Gp p) ϖ, isLocalGalois_padic.isOpen_stabilizer ϖ⟩

/-- Let `f` be a positive integer prime to `p`, let `e` divide `p ^ f - 1`, and let `ϖ ^ e = p` in
`ℚ̄_p`. The elements of `Gp p = Gal(ℚ̄_p/ℚ_p)` that fix `ϖ` and the image of the Witt vectors
`W(𝔽_{p^f})` in `A_inf` (`FixesLambda f`) form an open normal subgroup of index prime to `p`. -/
lemma ramificationRootFixer_spec {p e : ℕ} [hp : ThePrime p] {f : ℕ+} (hf : ¬p ∣ f)
    (he : e ∣ p ^ f.val - 1) {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) :
    (∀ g : Gp p, g ∈ ramificationRootFixer f ϖ ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧
      (ramificationRootFixer f ϖ).Normal ∧ (ramificationRootFixer f ϖ).index.Coprime p := by
  -- `U` is the stabiliser of `ϖ` in the fixer `V` of the `N`-th roots of unity, `N = p ^ f - 1`.
  -- The exponent of `G_p / U` divides `f * N`, which is prime to `p`.
  have hN : ¬p ∣ p ^ f.val - 1 := not_dvd_pow_sub_one
  have ϖ_ne : ϖ ≠ 0 :=
    ne_zero_pow (ne_zero_of_dvd_ne_zero (NeZero.ne _) he) (hϖ.trans_ne (NeZero.ne _))
  set N : ℕ := p ^ f.val - 1
  have quot_pow (g : Gp p) : (g ϖ / ϖ) ^ N = 1 := by
    obtain ⟨m, hm⟩ := he
    simp [hm, hϖ, pow_mul, div_pow, ← map_pow, hp.out.ne_zero]
  let V : Subgroup (Gp p) := (cyclotomicCharMod (Γ := Gp p) (PadicAlgCl p) N).ker
  have mem_V {g : Gp p} : g ∈ V ↔ ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → g ζ = ζ := by
    simpa [V, Units.val_eq_one] using
      cyclotomicCharMod_eq_iff (Ω := PadicAlgCl p) (N := N) (g := g) (a := 1)
  let U := ramificationRootFixer f ϖ
  have mem_U {g : Gp p} : g ∈ U ↔ g ∈ V ∧ g ϖ = ϖ := .rfl
  -- An element `n` of `U` fixes `ϖ` and the root of unity `g⁻¹ ϖ / ϖ`, so it fixes `g⁻¹ ϖ`.
  have U_normal : U.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨hn_V, hn_ϖ⟩ := mem_U.mp hn
    have h_fix : n (g.symm ϖ / ϖ) = g.symm ϖ / ϖ := mem_V.mp hn_V _ (quot_pow g.symm)
    refine mem_U.mpr ⟨(MonoidHom.normal_ker _).conj_mem n hn_V g, ?_⟩
    simpa [← g.eq_symm_apply, hn_ϖ, ϖ_ne] using h_fix
  -- An element of `V` multiplies `ϖ` by the root of unity `g ϖ / ϖ`, which it fixes.
  have pow_mem_U {g : Gp p} (hg : g ∈ V) : g ^ N ∈ U := by
    have pow_apply_varpi (n : ℕ) : (g ^ n) ϖ = (g ϖ / ϖ) ^ n * ϖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, mem_V.mp hg _ (quot_pow g),
          pow_succ, mul_assoc, div_mul_cancel₀ _ ϖ_ne]
    exact mem_U.mpr ⟨pow_mem hg N, by rw [pow_apply_varpi, quot_pow, one_mul]⟩
  -- Every `g` raises a root of unity `ζ` to some power `p ^ n`, and `p ^ f ≡ 1`, so `g ^ f ∈ V`.
  have pow_mem_V (g : Gp p) : g ^ f.val ∈ V := by
    refine mem_V.mpr fun ζ hζ ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g ζ = ζ ^ p ^ n := exists_apply_eq_pow hN hζ g
    have pow_apply (j : ℕ) : (g ^ j) ζ = ζ ^ (p ^ j) ^ n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hn, map_pow, ih, ← pow_mul, pow_succ, mul_pow]
    have h_mod : (p ^ f.val) ^ n ≡ 1 ^ n [MOD N] := (Nat.modEq_sub one_le).pow n
    rw [pow_apply, pow_eq_pow_of_modEq h_mod hζ, one_pow, pow_one]
  -- `f * N` kills the finite group `G_p / U`, whose order then divides a power of `f * N`.
  have h_exp (x : Gp p ⧸ U.toSubgroup) : x ^ (f.val * N) = 1 := by
    obtain ⟨g, rfl⟩ := mk_surjective x
    rw [← mk_pow, eq_one_iff, pow_mul]
    exact pow_mem_U (pow_mem_V g)
  have h_pgroup : IsPGroup (f * N) (Gp p ⧸ U.toSubgroup) := fun x ↦ ⟨1, by simpa using h_exp x⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, U.index ∣ (f * N) ^ m := by
    simpa [Subgroup.index_eq_card] using h_pgroup.exists_card_dvd_pow
  have h_coprime : p.Coprime (f * N) := hp.out.coprime_iff_not_dvd.2 (hp.out.not_dvd_mul hf hN)
  refine ⟨fun g ↦ ?_, U_normal, .of_dvd_left hm (h_coprime.symm.pow_left m)⟩
  rw [mem_U, mem_V, fixes_roots_iff_fixesLambda]

/-- A chart is given by constants `W(𝔽_{p^f})`, an exponent `e` and an element `ϖ^♭` of the tilt of
`O_{ℂ_p}`, with coordinate `z = [ϖ^♭]`. If `ϖ ^ e = p`, some chart with the given `f` and `e` has
a `ϖ^♭` that untilts to `ϖ`. -/
lemma exists_chart_untilt_varpiFlat_eq {p e : ℕ} [ThePrime p] (f : ℕ+) {ϖ : OC} (hϖ : ϖ ^ e = p) :
    ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ := by
  obtain ⟨_, -, charts⟩ := exists_chart_of_pow_mul_eq_neg f (x := ϖ) (e := e) (-1) (by simp [hϖ])
  obtain ⟨c, hc_f, -, hc_untilt, hc_e, -⟩ := charts (-1) (by simp)
  exact ⟨c, hc_f, hc_e, hc_untilt⟩

/-- Inertia is transitive on towers of roots of `p`: if `ϖ^♭` of a chart `c` (with coordinate
`z = [ϖ^♭]`) and `x` both untilt to `e`-th roots of `p`, an element of inertia maps `z` to `[x]`. -/
lemma exists_inertia_smul_z_eq_teichmuller {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {x : OFlat}
    (hx_untilt_pow : x.untilt ^ c.e = p) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p), s • c.z.val = teichmuller p x := by
  have h_trans {a b : PadicAlgCl p} {n : ℕ} (hn : 0 < n) (ha : a ^ n = p) (hb : b ^ n = a ^ n) :
      ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), g • a = b :=
    isLocalGalois_padic.exists_inertia_smul_eq_of_pow_eq isUniformiser_ell hn (by simpa) hb
  rw [c.z_eq_teichmuller]
  exact exists_smul_teichmuller_eq _ h_trans c.varpiFlat x c.e (by simp [hc_untilt_pow])
    (hx_untilt_pow.trans hc_untilt_pow.symm)

/-- An element of inertia fixes the constants `W(𝔽_{p^f})`. -/
lemma fixesLambda_of_mem_inertiaGroup {p : ℕ} [ThePrime p] (f : ℕ+) {g : Gp p}
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) : FixesLambda f g :=
  (fixes_roots_iff_fixesLambda g).1 (apply_eq_self_of_mem_inertiaGroup not_dvd_pow_sub_one hg)

/-- Let `ϖ^♭` of the chart `c` (with coordinate `z = [ϖ^♭]` and exponent `e`) untilt to an `e`-th
root of `p`, and let `a ∈ 𝔽_{p^f}` be an `e`-th root of unity. Then an element of inertia multiplies
`z` by the constant `[a]`. -/
lemma exists_inertia_smul_z_eq_teichmuller_mul {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {a : flatFq c.f} (ha : a ^ c.e = 1) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p),
      s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val := by
  have h_root : (a * c.varpiFlat : OFlat).untilt ^ c.e = p := by
    simp [← hc_untilt_pow, ← map_pow, mul_pow, ← Subring.coe_pow, ha]
  have h_teich :
      algebraMap (WittFq c.f) Ainf (teichmuller p a) = teichmuller p (a : OFlat) := by
    change _ = teichmuller p (algebraMap (flatFq c.f) OFlat a)
    simp [RingHom.algebraMap_toAlgebra]
  simpa [h_teich, map_mul, c.z_eq_teichmuller] using
    exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow h_root

/-- If `g` fixes the constants `W(𝔽_{p^f})` of the chart `c` and multiplies its coordinate `z` by a
constant `ξ`, then `g ^ n` multiplies `z` by `ξ ^ n`. -/
lemma pow_smul_z_eq_pow_mul {p : ℕ} [ThePrime p] {c : Chart} {g : Gp p} {ξ : WittFq c.f}
    (hg : FixesLambda c.f g) (hz : g • c.z.val = algebraMap (WittFq c.f) Ainf ξ * c.z.val)
    (n : ℕ) : g ^ n • c.z.val = algebraMap (WittFq c.f) Ainf (ξ ^ n) * c.z.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, smul_mul', hg, hz, pow_succ, map_mul, mul_assoc]

/-- An `e`-th root `ϖ` of `p` in `ℚ̄_p`, `e ≠ 0`, is an element of the ring of integers of `ℂ_p`. -/
lemma ramificationRoot_integral {p e : ℕ} [ThePrime p] (he : e ≠ 0) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : ‖ϖ‖ ≤ 1 := by
  simpa [← pow_le_one_iff_of_nonneg (norm_nonneg ϖ) he, ← norm_pow, hϖ] using norm_p_lt_one.le

/-- The root `ϖ` of `ϖ ^ e = p`, viewed as an element of the ring of integers. -/
noncomputable def integralRamificationRoot {p e : ℕ} [ThePrime p] (he : e ≠ 0) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : OC :=
  ⟨ϖ, PadicComplexInt.mem_iff_norm_le_one.mpr (by simpa using ramificationRoot_integral he hϖ)⟩

/-- The integral root has value `ϖ` and its `e`-th power equals `p`. -/
lemma integralRamificationRoot_spec {p e : ℕ} [ThePrime p] (he : e ≠ 0) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) :
    (integralRamificationRoot he hϖ).val = ϖ ∧ integralRamificationRoot he hϖ ^ e = p :=
  ⟨rfl, Subtype.ext (by simp [integralRamificationRoot, coe_eq, ← map_pow, hϖ])⟩

/-- Let the structure map `Γ → G_p = Gal(ℚ̄_p/ℚ_p)` be surjective and `f` a positive integer prime
to `p`. Let `e` divide `p ^ f - 1`, so that `𝔽_{p^f}` contains a primitive `e`-th root of unity.
Then there is a tame chart for `Γ` of exponent (ramification index) `e`. -/
lemma exists_tameChart {p e : ℕ} [hp : ThePrime p] [Γ : GroupOverGp p]
    (hsurj : Surjective Γ.overGp.toGp) (f : ℕ+) (hf : ¬p ∣ f) (he : e ∣ p ^ f.val - 1) :
    ∃ d : TameChart Γ, d.e = e := by
  -- Idea: take the chart at a root `ϖ` of `X ^ e - p` and let `U` be the fixer of `ϖ` and of the
  -- constants. Inertia permutes the towers of roots of `p`; this gives the Kummer elements and the
  -- tame generator `s`.
  have : NeZero e := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne (p ^ f.val - 1)) he⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : PadicAlgCl p, ϖ ^ e = p := IsSepClosed.exists_pow_nat_eq _ e
  obtain ⟨a, ha⟩ : ∃ a : flatFq f, IsPrimitiveRoot a e :=
    (HasEnoughRootsOfUnity.of_dvd (flatFq f) he).prim
  let U := ramificationRootFixer f ϖ
  have ⟨hU, U_normal, index_coprime⟩ := ramificationRootFixer_spec hf he hϖ
  have spec := integralRamificationRoot_spec (NeZero.ne e) hϖ
  set ϖ' := integralRamificationRoot (NeZero.ne e) hϖ
  obtain ⟨h_coe, hϖ'⟩ := spec
  obtain ⟨c, rfl, rfl, h_untilt⟩ : ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ' :=
    exists_chart_untilt_varpiFlat_eq f hϖ'
  have hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p := by rw [h_untilt, hϖ']
  have mem_U {g : Gp p} : g ∈ U ↔ c.FixesThetaZ g := by
    rw [hU g]
    exact and_congr_right' (by simp [c.z_eq_teichmuller, h_untilt, h_coe, Subtype.ext_iff])
  -- An inertial `t` with `t z = [ε] ^ l z` fixes the constants, and `θ z` since `θ [ε] = 1`.
  have exists_kummer (l : ℕ) :
      ∃ t : Γ, toGp t ∈ U ∧ toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z := by
    obtain ⟨t, ht_inertia, ht⟩ := hsurj.exists.1
      (exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow
        (x := epsTilt ^ l * c.varpiFlat) (by simp [hc_untilt_pow]))
    have hz : toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z := by
      rw [ht, map_mul, map_pow, c.z_eq_teichmuller]
    exact ⟨t, mem_U.2 ⟨fixesLambda_of_mem_inertiaGroup c.f ht_inertia,
      by simp [← theta_smul, hz]⟩, hz⟩
  let kummer : KummerChart Γ :=
    { chart := c
      subgroup := .comap toGp U
      index_coprime := by rwa [U.index_comap_of_surjective hsurj]
      fixes g := mem_U.1 g.property
      isChartOf := hsurj.forall.2 fun g hg ↦ ⟨⟨g, mem_U.2 hg⟩, rfl⟩
      nearOne_le := by
        rw [Filter.map_top, Filter.le_principal_iff, Subgroup.coe_subtype, Subtype.range_coe]
        exact Filter.preimage_mem_comap U.mem_nhds_one
      exists_smul_z l := by simpa using exists_kummer l }
  -- The tame generator `s` multiplies `z` by the root of unity `[a]` of order `e`.
  obtain ⟨s, hs_inertia, hz⟩ : ∃ s : Γ, toGp s ∈ inertiaGroup (Gp p) (intQpBar p) ∧
      toGp s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val :=
    hsurj.exists.1 (exists_inertia_smul_z_eq_teichmuller_mul c hc_untilt_pow ha.pow_eq_one)
  have h_pow_z (n : ℕ) :
      toGp (s ^ n) • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a ^ n) * c.z.val := by
    simpa using pow_smul_z_eq_pow_mul (fixesLambda_of_mem_inertiaGroup c.f hs_inertia) hz n
  exact ⟨{ kummer with
    tameMultiplier := teichmuller p a
    tameGen := s
    isPrimitiveRoot_tameMultiplier := ha
    tameGen_pow_smul_z := h_pow_z
    isWeilPair_tameGen := isWeilPair_zero_iff.2 hs_inertia
    fixesLambda_tameGen_pow n := by
      rw [map_pow]
      exact fixesLambda_of_mem_inertiaGroup c.f (pow_mem hs_inertia n)
    ϖ := ϖ
    apply_varpi g := ((hU (toGp g.val)).1 g.property).2
    varpi_pow_eq := hϖ
    tame h := not_dvd_pow_sub_one (h.trans he)
    normal := U_normal.comap _ }, rfl⟩

end TameChartExists

end PadicHodge.Lift
