module

public import NumberTheory.ClassField.Grunwald
public import NumberTheory.ClassField.SplittingCharacters.WeilData

/-! # CM steps with Weil data and a prescribed local character -/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace Selmer.GaloisRep
end Selmer.GaloisRep

@[expose] public section

/-!
## Lifting Weil data to CM extensions unramified at non-split places

Weil data (`Weil.WeilData E`) on a CM field `E` consist of an element `j = -j̄` with positive
imaginary part under the CM type `Φ` and with `(1 - j⁻¹) / 2` integral, a finite idele `α` such that
`j α ᾱ` generates the inverse different, and a splitting character `υ` (`ClassField.SplittingChar`) that is
`-1` at the uniformisers of the places fixed by conjugation.
-/

section WeilDataExtension

open NumberField WithZero Valued Ideal IsDedekindDomain HeightOneSpectrum FiniteMultiplicity Finset
 WeilData RingHom

/-- Let the CM type of `L` restrict to that of `E` (`ClassField.CMTypeOver E L`). Then the embedding `Φ u`
of `L` into `ℂ` that the CM type chooses at the infinite place `u` extends the embedding chosen at
the place of `E` below `u`. -/
lemma Selmer.Φ_algebraMap_eq_Φ_comap {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMTypeOver E L] (u : InfinitePlace L) (r : E) :
    Φ u (algebraMap E L r) = Φ (u.comap (algebraMap E L)) r := by
  have h_comp : (Φ u).comp (algebraMap E L) = Φ (u.comap (algebraMap E L)) := by
    simpa only [mk_Φ] using (h.eq_chosen_iff (Φ u)).mp (by rw [mk_Φ])
  exact RingHom.congr_fun h_comp r

/-- Let the CM type of `L` restrict to that of `E` (`ClassField.CMTypeOver E L`), and let `w` be an
infinite place of `E`. The embeddings `Φ u` chosen at the places `u` of `L` above `w` are exactly
the embeddings of `L` that extend `Φ w`; so for `x` in `L` the product of the `Φ u x` is `Φ w` of
the norm of `x` from `L` to `E`. -/
lemma Selmer.prod_Φ_eq_Φ_norm {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMTypeOver E L] (w : InfinitePlace E) (x : L) :
    ∏ u : InfinitePlace L with u.comap (algebraMap E L) = w, Φ u x = Φ w (Algebra.norm E x) := by
  algebraize [Φ w]
  -- with `ℂ` an `E`-algebra through `Φ w`, the norm is the product over the `E`-embeddings
  have h_norm : Φ w (Algebra.norm E x) = ∏ σ : L →ₐ[E] ℂ, σ x :=
    Algebra.norm_eq_prod_embeddings E ℂ x
  rw [h_norm]
  have h_chosen (σ : L →ₐ[E] ℂ) : Φ (InfinitePlace.mk σ) = (σ : L →+* ℂ) := by
    rw [eq_comm, h.eq_chosen_iff]
    simp [algebraMap_toAlgebra]
  -- the bijection sends `u` to `Φ u` as an `E`-embedding, and an `E`-embedding `σ` to its place
  refine prod_bij' (fun u hu ↦ ⟨Φ u, fun r ↦ ?_⟩) (fun σ _ ↦ .mk σ) ?_ ?_ ?_
    (fun σ _ ↦ AlgHom.toRingHom_injective (h_chosen σ)) ?_
  · simp_all [algebraMap_toAlgebra, Φ_algebraMap_eq_Φ_comap] -- `Φ u` extends `Φ w`
  · simp
  · simp_all [algebraMap_toAlgebra] -- the place of an `E`-embedding lies above `w`
  · simp
  · simp

/-- Let the CM type of `L` restrict to that of `E` (`ClassField.CMTypeOver E L`), and let `E` carry a
splitting character `υ` (`ClassField.SplittingChar`: a unitary Hecke character with `υ x̄ = (υ x)⁻¹` that
is `∏ x_τ / |x_τ|` on ideles whose finite part is a unit of `Ô`). Then `L` has a splitting
character: `υ` composed with the norm of ideles from `L` to `E`, which at an infinite place `w` of
`E` is the product of the components at the places of `L` above `w`. -/
lemma Selmer.nonempty_splittingChar_of_cmTypeOver {E L : Type} [Field E] [CMType E] [Field L]
    [Algebra E L] [CMTypeOver E L] [SplittingChar E] :
    Nonempty (SplittingChar L) := by
  -- the norm of adeles: at an infinite place, the product over the places above it
  let Nm : 𝔸 L →* 𝔸 E :=
    .prodMap (.pi fun w ↦ ∏ u with u.comap (algebraMap E L) = w, Pi.evalMonoidHom _ u)
      (adeleNorm E L)
  have hNm : Continuous Nm := by
    -- the finite part is the adele norm; the infinite part is a product of coordinate maps
    simp only [Nm, MonoidHom.coe_prodMap, continuous_prodMap_iff, continuous_adeleNorm, and_true,
      MonoidHom.pi, MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply, MonoidHom.coe_mk,
      OneHom.coe_mk]
    fun_prop
  refine ⟨{ υ := ⟨υ.val.comp ⟨Units.map Nm, hNm.units_map _⟩, fun y ⟨x, hx⟩ ↦ ?_⟩
            υ_unit := fun y hy ↦ ?_
            υ_star := fun y ↦ ?_ }⟩
  · -- trivial on `Lˣ`, as the norm of a principal idele is principal
    refine υ.prop _ ⟨Algebra.norm E x, .symm ?_⟩
    ext w <;> simp [Nm, ← hx, prod_Φ_eq_Φ_norm]
  · -- the value on ideles whose finite part is a unit of `Ô L`
    have h_unit_Nm :
        (Units.map Nm y).map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units := by
      simp_all [Nm, adeleNorm_mem_Ô, Submonoid.mem_units_iff]
    change (υ.val (Units.map Nm y) : ℂ) = _
    rw [υ_unit (Units.map Nm y) h_unit_Nm]
    -- the infinite places of `L`, grouped by the place of `E` below them
    simp [Nm, prod_fiberwise]
  · -- the norm commutes with conjugation
    have h_star : Units.map Nm (star y) = star (Units.map Nm y) := by
      ext <;> simp [Nm, adeleNorm_star]
    exact (congrArg υ.val h_star).trans (υ_star _)

/-- The different of a CM field `L` is invariant under complex conjugation: a finite place `u`
and its conjugate `star u` have the same multiplicity in it. -/
lemma Selmer.multiplicity_star_differentIdeal {L : Type} [Field L] [CMType L] (u : FinPlace L) :
    multiplicity (star u).asIdeal (differentIdeal ℤ (𝓞 L)) =
      multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by
  -- Take an idele `g` with the order of the different at every place; `g y` is integral exactly
  -- when the different times `y` is, that is (`forall_ψf_mul_eq_one_iff`), when `ψf` is trivial on
  -- `Ô L * y`. As `ψf` is invariant under conjugation, `g * star g⁻¹` is integral, which bounds
  -- the multiplicity at `star u` by the one at `u`; the other bound is this one at `star u`.
  obtain ⟨g, hg_val, hg_dual⟩ : ∃ g : (𝔸f L)ˣ,
      (∀ u' : FinPlace L,
        v (g.val u') = exp (-(multiplicity u'.asIdeal (differentIdeal ℤ (𝓞 L)) : ℤ))) ∧
      ∀ y : 𝔸f L, (∀ c ∈ differentIdeal ℤ (𝓞 L), c • y ∈ Ô L) ↔ g.val * y ∈ Ô L := by
    obtain ⟨-, -, -, g, -, hg_val, hg_dual⟩ :=
      exists_reduction_and_idele_generator (E := L) (differentIdeal_ne_bot (A := ℤ))
    exact ⟨g, hg_val, hg_dual⟩
  have hg_star : g.val * star g⁻¹.val ∈ Ô L := by
    -- `ψf (a * g⁻¹) = 1` for integral `a`, as `g * g⁻¹ = 1` is integral
    have h_inv_dual : ∀ a ∈ Ô L, ψf L (a * g⁻¹.val) = 1 :=
      forall_ψf_mul_eq_one_iff.mpr ((hg_dual g⁻¹.val).mpr (by simp))
    refine (hg_dual _).mp (forall_ψf_mul_eq_one_iff.mp fun a ha ↦ ?_)
    -- conjugation: `ψf (a * star g⁻¹) = ψf (g⁻¹ * star a)`, and `star a` is integral
    rw [← ψf_star, star_mul', star_star]
    exact h_inv_dual (star a) (star_mem_Ô ha)
  have h_star_le (u' : FinPlace L) : multiplicity (star u').asIdeal (differentIdeal ℤ (𝓞 L)) ≤
      multiplicity u'.asIdeal (differentIdeal ℤ (𝓞 L)) := by
    simpa [hg_val, ← evalAt_apply _ g⁻¹.val, ← log_le_log] using mem_Ô.mp hg_star u'
  exact (h_star_le u).antisymm (by simpa only [star_star] using h_star_le (star u))

/-- Let `u` be a finite place of `L` that does not divide the relative different of `L / E`. Then
the multiplicity of `u` in the different of `L` is the ramification index of `u` over the place
`w` of `E` below it times the multiplicity of `w` in the different of `E`. -/
lemma Selmer.multiplicity_differentIdeal_eq_ramificationIdx'_mul_of_not_dvd {E L : Type} [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra E L] (u : FinPlace L)
    (h_not_dvd : ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) =
      (u.below E).asIdeal.ramificationIdx' u.asIdeal *
        multiplicity (u.below E).asIdeal (differentIdeal ℤ (𝓞 E)) := by
  -- the different of `L` is that of `E`, pushed to `L`, times the relative one, which is prime
  -- to `u`; the first factor has multiplicity `e * ord_w` at `u`
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E) (𝓞 L),
    emultiplicity_mul u.prime, emultiplicity_eq_zero.mpr h_not_dvd]
  simp [emultiplicity_eq_multiplicity, ne_bot,
    emultiplicity_map_eq_ramificationIdx'_mul _ (u.below E).irreducible u.irreducible, prime,
    differentIdeal_ne_bot, of_prime_left]

open Selmer in
/-- Let `E` carry Weil data and let the finite place `w` be fixed by complex conjugation. Then the
log of the valuation of `j` at `w` is the multiplicity of `w` in the different of `E` minus twice
the log of the valuation of `α` at `w` (this is the condition `self_dual` at `w`, where `α` and
`star α` have the same order). -/
lemma Weil.WeilData.log_valuation_j_of_star_eq {E : Type} [Field E] [CMType E] [WeilData E]
    (w : FinPlace E) (hw_fix : star w = w) :
    (w.valuation E j).log =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) - 2 * (v (α.val w)).log := by
  have hα : v (α.val (star w)) = v (α.val w) := by rw [hw_fix]
  have h_ne : v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w) ≠ 0 := by
    rw [self_dual w]
    exact exp_ne_zero
  have h_log : (v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w)).log =
      (exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)).log := by rw [self_dual w]
  -- `log` turns the self-duality at `w` into a sum of orders; `star α` has the order of `α` at `w`
  have h_sum : (w.valuation E j).log + (v (α.val w)).log + (v (α.val w)).log =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) := by
    -- no factor vanishes, by `h_ne`
    have hα_ne : v (α.val w) ≠ 0 := by simp_all
    simpa [j_ne_zero, log_mul, hα, hα_ne] using h_log
  linarith

/-- Let `L / E` be an extension of CM fields with compatible CM types, where `E` carries Weil data
and `L` contains a primitive 5040th root of unity. Weil data consist of such a root of unity, an
element `ȷ = −ȷ̄` with `Im τȷ > 0` and `(1 − ȷ⁻¹)/2` integral, a finite idele making the integers
self-dual for the standard additive character, and a splitting character equal to `−1` at
uniformisers of places fixed by conjugation. If no finite prime of `L` fixed by complex conjugation
divides the relative different ideal of `𝓞 L` over `𝓞 E`, then `L` also carries Weil data. -/
lemma Selmer.nonempty_weilData_of_not_dvd_differentIdeal {E L : Type} [Field E] [CMType E] [Field L]
    [Algebra E L] [h : CMTypeOver E L] [WeilData E] [HasPrimitiveRoot5040 L]
    (h_unram : ∀ u : FinPlace L, star u = u → ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    Nonempty (WeilData L) := by
  -- Keep `j`, compose the splitting character with the norm, and choose a new idele `β`. With `g` a
  -- generator of the different, `s = j * g` has the same order at `u` and at `star u`, and an even
  -- order if `u = star u`; `β` cancels half of it at each of the two places, so `s * β * star β`
  -- has order `0` everywhere, which is the condition `self_dual`. The condition `υ_inert` holds
  -- for every splitting character, by class field theory for `L / L⁺`.
  -- `g`: an idele generating the different of `L` (`hg_val`: its order at each place)
  obtain ⟨-, -, -, g, -, hg_val, -⟩ :=
    exists_reduction_and_idele_generator (E := L) (differentIdeal_ne_bot (A := ℤ))
  obtain ⟨s, hs⟩ : IsUnit (algebraMap L (𝔸f L) (algebraMap E L j) * g.val) := by simp [j_ne_zero]
  have hs_ord (u : FinPlace L) : (v (s.val u)).log =
      (u.valuation L (algebraMap E L j)).log -
        multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by
    simp [hs, hg_val, j_ne_zero, sub_eq_add_neg]
  have hs_star (u : FinPlace L) : (v (s.val (star u))).log = (v (s.val u)).log := by
    have hj : (star u).valuation L (algebraMap E L j) = u.valuation L (algebraMap E L j) := by
      simpa [← map_star_CM] using valuation_star u (algebraMap E L j)
    rw [hs_ord, hs_ord, hj, multiplicity_star_differentIdeal u]
  have hs_even (u : FinPlace L) (hu_fix : star u = u) : 2 ∣ (v (s.val u)).log := by
    let w : FinPlace E := u.below E
    have hw_fix : star w = w := by rw [← below_star, hu_fix]
    have hj : (w.valuation E j).log =
        multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) - 2 * (v (α.val w)).log :=
      WeilData.log_valuation_j_of_star_eq w hw_fix
    have h_tower : multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) =
        w.asIdeal.ramificationIdx' u.asIdeal * multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) :=
      multiplicity_differentIdeal_eq_ramificationIdx'_mul_of_not_dvd u (h_unram u hu_fix)
    refine ⟨-(w.asIdeal.ramificationIdx' u.asIdeal * (v (α.val w)).log), ?_⟩
    rw [hs_ord, h_tower, ← w.valuation_liesOver L, log_pow, hj,
      ← w.1.ramificationIdx'_eq_ramificationIdx u.1 w.ne_bot]
    push_cast
    ring
  -- an auxiliary order decides which of `u`, `star u` gets the larger half
  obtain ⟨h_linearOrder, -⟩ : ∃ _ : LinearOrder (FinPlace L), WellFoundedLT (FinPlace L) :=
    exists_wellFoundedLT (FinPlace L)
  -- `log v` of `β` at `u`: `(1 - log v (s u)) / 2` if `u < star u` in the auxiliary order, else
  -- `(-log v (s u)) / 2` (integer division)
  let halfOrder (u : FinPlace L) : ℤ := ((if u < star u then 1 else 0) - (v (s.val u)).log) / 2
  have h_half_eq_zero (u : FinPlace L) (h_one : v (s.val u) = 1) : halfOrder u = 0 := by
    grind [log_one]
  obtain ⟨β, hβ⟩ : ∃ β : (𝔸f L)ˣ, ∀ u : FinPlace L,
      β.val u = ↑((uniformizer u)⁻¹ ^ halfOrder u) :=
    exists_idele_eq_uniformizer_zpow halfOrder
      ((finite_setOf_valued_val_ne_one s).subset fun u h_ne_zero h_one ↦
        h_ne_zero (h_half_eq_zero u h_one))
  obtain ⟨h_splittingChar⟩ : Nonempty (SplittingChar L) :=
    nonempty_splittingChar_of_cmTypeOver (E := E)
  have h_star_j : star (algebraMap E L j) = -algebraMap E L j := by simp [← map_star_CM]
  have h_im_pos (u : InfinitePlace L) : 0 < (Φ u (algebraMap E L j)).im := by
    simp [Φ_algebraMap_eq_Φ_comap, im_pos]
  have h_integral : IsIntegral ℤ ((1 - (algebraMap E L j)⁻¹) / 2) := by
    simpa [map_ofNat] using map_isIntegral_int (algebraMap E L) isIntegral_traceOne
  refine ⟨{ j := algebraMap E L j, α := β, self_dual u := ?_
            star_j := h_star_j
            im_pos := h_im_pos
            isIntegral_traceOne := h_integral
            υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }⟩
  rw [← exp_log (x := v ((algebraMap L (𝔸f L) (algebraMap E L j) * β.val * star β.val) u))
    (by simp [j_ne_zero, hβ]), exp_inj]
  -- `log v` of `j β β̄` at `u` is that of `j` plus the two halves at `u` and `star u`
  have h_log_eq : (v ((algebraMap L (𝔸f L) (algebraMap E L j) * β.val * star β.val : 𝔸f L) u)).log =
      (u.valuation L (algebraMap E L j)).log + halfOrder u + halfOrder (star u) := by
    simp [hβ, j_ne_zero]
  -- the two halves add up to `-(v (s u)).log`: exactly one gets the `1` if `u ≠ star u`, and the
  -- order is even if `u = star u`
  have h_halves : halfOrder u + halfOrder (star u) = -(v (s.val u)).log := by
    grind [star_star]
  rw [h_log_eq]
  linarith [h_halves, hs_ord u]

end WeilDataExtension

/-! ## A CM step of prime degree with prescribed completion at a split place -/

section GrunwaldStep

open NumberField Valued QZChar

open ClassField.GaloisRep NumberFields.GaloisRep in
/-- Let `A` be a place of the algebraic closure `Ω` (a valuation subring), `w` a finite place of
`E`, `χ` a character of `E_wˣ` (`LocField w`) with values in `ℚ/ℤ`, `ν` a Galois character of `E`
with `E' = stepField ν` the fixed field of the kernel of `symmetrise ν`, and `u` a finite place of
`E'`. The predicate says that `E' / E` is a step (`CyclotomicTower.IsStep`: CM, Galois of prime degree, an
integer of trace `1`, for `ideleChar ν = exp (2πi ν ∘ Art)`) of degree `p` and `E'` has Weil data,
that `u` is split, lies below `A` and is the only place of `E'` above `w`, and that under the local
Artin map at `w` the character `ν` is trivial and `symmetrise ν` is `χ`. -/
structure Selmer.GaloisRep.IsStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E] [CMType E]
    {w : FinPlace E} (A : ClosurePlace) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)) : Prop where
  /-- The field `E'` has Weil data. -/
  nonempty_weilData : Nonempty (WeilData (stepField ν))
  /-- The extension `E' / E`, with the idele character of `ν`, is a step. -/
  isStep : IsStep (stepField ν) (ideleChar ν)
  /-- The extension `E' / E` has degree `p`. -/
  finrank_eq : Module.finrank E (stepField ν) = p
  /-- The place `u` is split. -/
  isSplit : u.IsSplit
  /-- The place `u` is the only place of `E'` above `w`. -/
  below_eq_iff (u' : FinPlace (stepField ν)) : u'.below E = w ↔ u' = u
  /-- The place `u` lies below `A`. -/
  isPlaceOver : IsPlaceOver A u
  /-- Under the local Artin map at `w`, the character `ν` is trivial. -/
  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1
  /-- Under the local Artin map at `w`, the character `symmetrise ν` is `χ`. -/
  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x

open ClassField.GaloisRep NumberFields.GaloisRep in
/-- Let `χ` be a character of `E_wˣ` (`LocField w`) with values in `ℚ/ℤ` that is killed by `p` and
kills the `(q - 1)`-th powers of units, `q = w.q` being the norm of `w`. If `w` lies above `p`,
then `χ` kills the units of `E_w`, since `p` divides `q` and so is prime to `q - 1`. -/
lemma Selmer.GaloisRep.apply_eq_one_of_natCast_mem_asIdeal {E : Type} [Field E] [NumberField E]
    {w : FinPlace E} {p : ℕ} (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ)
    (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1)
    (hpw : (p : 𝓞 E) ∈ w.asIdeal) (x : (LocField w)ˣ) (hx : v x.val = 1) : χ x = 1 := by
  have h_fact : Fact p.Prime := ⟨hp⟩
  have h_dvd : p ∣ w.q := (w.natCast_mem_iff_dvd hpw).mp w.asIdeal.absNorm_mem
  have h_cop : p.Coprime (w.q - 1) := .of_dvd_left h_dvd (by simp)
  exact (pow_eq_one_iff_of_coprime h_cop).mp ⟨hχ_pow x, by rw [← map_pow, h_tame x hx]⟩

open ClassField.GaloisRep NumberFields.GaloisRep in
/-- The local behaviour of the Galois character `ν` of `E` that Grunwald's theorem gives in the
proof of `Selmer.GaloisRep.exists_isStepOfLocalChar`, for a character `χ` of `E_wˣ` (`LocField w`)
and a number `p`: `ν` is killed by `p`; under the local Artin map at `w` it is trivial and
`symmetrise ν` is `χ`; and it kills the local units at every finite place that is fixed by
complex conjugation or lies above `p`. -/
private structure Selmer.GaloisRep.IsGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] (w : FinPlace E) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) : Prop where
  /-- The character `ν` is killed by `p`. -/
  nsmul_eq_zero : p • ν = 0
  /-- Under the local Artin map at `w`, the character `ν` is trivial. -/
  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1
  /-- Under the local Artin map at `w`, the character `symmetrise ν` is `χ`. -/
  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x
  /-- At a place `u` fixed by conjugation or above `p`, the character `ν` kills the local units. -/
  abelianLift_artinMap_locIdele (u : FinPlace E) (x : (LocField u)ˣ)
    (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal) (hx : v x.val = 1) :
    abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = 1

open ClassField.GaloisRep NumberFields.GaloisRep in
/-- Let `w` be a split finite place of the CM field `E`, `p` a prime, and `χ` a character of `E_wˣ`
killed by `p` that kills the `(w.q - 1)`-th powers of units (`E` also satisfies
`NumberFields.HasPrimitiveRoot5040`). Then some Galois character of `E` has the local behaviour of
`Selmer.GaloisRep.IsGrunwaldChar`. -/
private lemma Selmer.GaloisRep.exists_isGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [HasPrimitiveRoot5040 E] {w : FinPlace E} {p : ℕ} (hw : w.IsSplit) (hp : p.Prime)
    (χ : (LocField w)ˣ →* Multiplicative QZ) (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ ν : QZChar Gal(Ω/E), IsGrunwaldChar w χ p ν := by
  -- Grunwald's theorem for the character `ψ : b ↦ χ ((star b) w)` and the places `w`, `star w` and
  -- those above `p` gives `ν`. As `ψ` only sees the place `star w`, `ν` is trivial at `w`, and at
  -- the places `u = star u` (whose norm is not prime) and above `p` it kills the local units.
  have h_fact : Fact p.Prime := ⟨hp⟩
  have h_neZero : NeZero p := ⟨hp.ne_zero⟩
  let ψ : (𝔸f E)ˣ →* Multiplicative QZ := .mk' (fun b ↦ χ (ideleAt w (star b))) (by simp)
  have hχ_open : χ.ker.IsOpen :=
    isOpen_of_forall_pow_mem hp.ne_zero fun x ↦ by simpa using hχ_pow x
  let S : Set (FinPlace E) := insert (star w) (insert w {u | (p : 𝓞 E) ∈ u.asIdeal})
  have hS : S.Finite := ((finite_natCast_mem p).insert w).insert (star w)
  obtain ⟨ν, hν, h_grun⟩ : ∃ ν : QZChar Gal(Ω/E), p • ν = 0 ∧
      ∀ (u : FinPlace E) (x : (LocField u)ˣ), u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 →
        abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = ψ (locIdele u x) :=
    grunwald hp hS ψ hχ_open.preimage_of_continuous fun b ↦ hχ_pow (ideleAt w (star b))
  -- on ideles at `w` the character `ψ` is trivial, and `ψ ∘ star` is `χ` there
  have hν_w (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1 := by
    simpa [ψ, star_locIdele, hw.symm] using h_grun w x (.inl (by simp [S]))
  have h_sym_w (x : (LocField w)ˣ) :
      abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x := by
    have h_conj :
        abelianLift ν (artinMap Gal(Ω/E) (star (locIdele w x))) = ψ (star (locIdele w x)) := by
      rw [star_locIdele, h_grun _ _ (.inl (by simp [S]))]
    simpa [ψ, hν_w, h_conj] using abelianLift_symmetrise ν (locIdele w x)
  have hν_unit (u : FinPlace E) (x : (LocField u)ˣ) (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal)
      (hx : v x.val = 1) : abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = 1 := by
    have h_place : u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 := by
      rcases hu with h_fixed | h_above
      · exact .inr ⟨fun hq ↦ isSplit_of_q_prime hq h_fixed, hx⟩
      · exact .inl (by simp [S, h_above])
    rw [h_grun u x h_place]
    change χ (ideleAt w (star (locIdele u x))) = 1
    rw [star_locIdele]
    by_cases hwu : w = star u
    · subst hwu
      have hpu : (p : 𝓞 E) ∈ u.asIdeal :=
        hu.resolve_left fun h_fixed ↦ hw (by rw [h_fixed, h_fixed])
      rw [ideleAt_locIdele]
      exact apply_eq_one_of_natCast_mem_asIdeal hp χ hχ_pow h_tame (by simpa using hpu) _
        ((v_conjLoc rfl x.val).trans hx)
    · rw [ideleAt_locIdele_of_ne hwu, map_one]
  exact ⟨ν, hν, hν_w, h_sym_w, hν_unit⟩

open ClassField.GaloisRep NumberFields.GaloisRep in
/-- Grunwald's theorem for CM extensions of prime degree. Let `E` be a CM field with Weil data. Let
`w` be a split finite place of `E` (one that differs from its conjugate) lying below the place `A`
of `Ω`. Let `χ ≠ 1` be a character of `E_wˣ` that is killed by the prime `p` and kills the
`(q - 1)`-th powers of units, `q = w.q` being the norm of `w`. Then there are a Galois character `ν`
of `E` and a place `u` of `stepField ν` (the fixed field of the kernel of `g ↦ ν g + ν gᶜ`) forming
a step of degree `p` with local character `χ` at `w` (`Selmer.GaloisRep.IsStepOfLocalChar`). This says
that `stepField ν / E` is a step of degree `p`, `stepField ν` has Weil data, and `u` is split. -/
lemma Selmer.GaloisRep.exists_isStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [WeilData E] {w : FinPlace E} {A : ClosurePlace} {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ) (hχ_ne : χ ≠ 1)
    (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)), IsStepOfLocalChar A χ p ν u := by
  -- Grunwald's theorem gives `ν` (`exists_isGrunwaldChar`). Then `symmetrise ν` is `χ` at `w` and
  -- unramified at the places `u = star u` and above `p`, which gives the step and the Weil data;
  -- only one place lies above `w`, since `symmetrise ν` is non-trivial there and the degree is
  -- prime.
  obtain ⟨ν, hν⟩ : ∃ ν : QZChar Gal(Ω/E), IsGrunwaldChar w χ p ν :=
    exists_isGrunwaldChar hw hp χ hχ_pow h_tame
  -- hence `symmetrise ν` is unramified at these places, a set that is stable under `star`
  have h_unram {B : ClosurePlace} {u : FinPlace E} (hB : IsPlaceOver B u)
      (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal) :
      inertiaGroup Gal(Ω/E) B ≤ ker (symmetrise ν) := by
    have hu_star : star (star u) = star u ∨ (p : 𝓞 E) ∈ (star u).asIdeal :=
      hu.imp (fun h_fixed ↦ by rw [h_fixed, h_fixed]) fun h_above ↦ by simpa using h_above
    refine (hB.artinAt_units_trivial_iff_inertiaGroup_le (symmetrise ν)).mp fun x hx ↦ ?_
    have hx_star : v (x.map (conjLoc (rfl : star u = star u)).toMonoidHom).val = 1 := by
      simpa using hx
    rw [← artinMap_locIdele, abelianLift_symmetrise, star_locIdele,
      hν.abelianLift_artinMap_locIdele u x hu hx,
      hν.abelianLift_artinMap_locIdele (star u) _ hu_star hx_star, one_mul]
  -- some `g₀` in the decomposition group of `A` has `symmetrise ν g₀ = χ x₀ ≠ 1`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (LocField w)ˣ, χ x₀ ≠ 1 := DFunLike.ne_iff.mp hχ_ne
  obtain ⟨g₀, hg₀, hg₀_eq⟩ : ∃ g₀ ∈ decompGroup Gal(Ω/E) A, toHom (symmetrise ν) g₀ = χ x₀ :=
    (hA.range_abelianLift_comp_artinAt (symmetrise ν)).le ⟨x₀, hν.abelianLift_symmetrise_artinAt x₀⟩
  have h_sym_g₀_ne : toHom (symmetrise ν) g₀ ≠ 1 := hg₀_eq.trans_ne hx₀
  have h_sym_ne : symmetrise ν ≠ 0 := fun h_zero ↦
    h_sym_g₀_ne (congrArg (fun s : QZChar Gal(Ω/E) ↦ toHom s g₀) h_zero)
  let u := hA.placeAbove (L := stepField ν)
  obtain ⟨hAu, hu_below⟩ := hA.placeAbove_spec (L := stepField ν)
  obtain ⟨h_step, h_deg⟩ :
      IsStep (stepField ν) (ideleChar ν) ∧ Module.finrank E (stepField ν) = p :=
    isStep_stepField ν hp hν.nsmul_eq_zero h_sym_ne fun hB hu ↦ h_unram hB (.inr hu)
  -- (number of places above `w`) * (index of the kernel in the decomposition group) = `p`, and
  -- `g₀` shows that the index is not `1`: so `u` is the only place above `w`
  have h_index : (ker (symmetrise ν)).relIndex (decompGroup Gal(Ω/E) A) ≠ 1 := fun h_one ↦
    hx₀ (hg₀_eq.symm.trans (Subgroup.relIndex_eq_one.mp h_one hg₀))
  have h_count : {u' : FinPlace (stepField ν) | u'.below E = w}.ncard = 1 := by
    have h_prime_mul : ({u' : FinPlace (stepField ν) | u'.below E = w}.ncard *
        (ker (symmetrise ν)).relIndex (decompGroup Gal(Ω/E) A)).Prime := by
      rwa [hA.ncard_above_mul_relIndex_eq_finrank (ker (symmetrise ν)), h_deg]
    rcases Nat.prime_mul_iff.mp h_prime_mul with ⟨-, h_index_eq_one⟩ | ⟨-, h_ncard_eq_one⟩
    · exact absurd h_index_eq_one h_index
    · exact h_ncard_eq_one
  obtain ⟨u₁, h_set_eq⟩ : ∃ u₁ : FinPlace (stepField ν),
      {u' : FinPlace (stepField ν) | u'.below E = w} = {u₁} :=
    Set.ncard_eq_one.mp h_count
  have h_unique (u' : FinPlace (stepField ν)) : u'.below E = w ↔ u' = u₁ := by
    simpa using Set.ext_iff.mp h_set_eq u'
  obtain rfl : u = u₁ := (h_unique u).mp hu_below
  have hu_split : u.IsSplit := fun hu_fix ↦ hw (by rw [← hu_below, ← below_star, hu_fix])
  -- the relative different is prime to the places fixed by conjugation, where `symmetrise ν` is
  -- unramified
  have h_relDiff (u' : FinPlace (stepField ν)) (hu'_fix : star u' = u') :
      ¬u'.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 (stepField ν)) :=
    not_dvd_differentIdeal_stepField ν fun hB ↦
      h_unram hB (.inl (by rw [← below_star, hu'_fix]))
  have h_data : Nonempty (WeilData (stepField ν)) :=
    nonempty_weilData_of_not_dvd_differentIdeal h_relDiff
  exact ⟨ν, u,
    { nonempty_weilData := h_data, isStep := h_step, finrank_eq := h_deg, isSplit := hu_split,
      below_eq_iff := h_unique, isPlaceOver := hAu,
      abelianLift_artinAt := hν.abelianLift_artinAt,
      abelianLift_symmetrise_artinAt := hν.abelianLift_symmetrise_artinAt }⟩

open ClassField.GaloisRep NumberFields.GaloisRep in
/-- `Selmer.GaloisRep.exists_isStepOfLocalChar` with `χ ≠ 1` given by a point `x₀` where `χ x₀ ≠ 1`. -/
lemma Selmer.GaloisRep.exists_step_of_local_char {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] {w : FinPlace E} {A : ClosurePlace} [WeilData E] {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ)
    {x₀ : (LocField w)ˣ} (hx₀ : χ x₀ ≠ 1) (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)), IsStepOfLocalChar A χ p ν u := by
  exact exists_isStepOfLocalChar hw hA hp χ (DFunLike.ne_iff.mpr ⟨x₀, hx₀⟩) hχ_pow h_tame

end GrunwaldStep
