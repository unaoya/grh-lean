module

public import NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters
public import NumberTheory.ClassField.Global.IdelicPowerIndices
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.CommutingHeckeFamilies
public import NumberTheory.NumberFields.Adelic.Adeles.CMFields

/-!
## The Hasse principle for ideles in one CM field

The Hasse principle behind `Selmer.exists_global_root`, in a single CM field `L`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

namespace MatrixAlgebra.U
end MatrixAlgebra.U

@[expose] public section

section IdeleHassePrinciple

open Subgroup NumberField Algebra IntermediateField ClassField.Cohomology CyclotomicTower.Cohomology NumberFields.Cohomology IsGalois ComplexEmbedding Finset

/-- Let `L` be a CM field. If the finite adele `w` satisfies `w = x * star w` with `x` in `L`, then
`y * w` is invariant under conjugation for some `y` in `Lˣ`. -/
lemma Selmer.exists_isSelfAdjoint_principalIdele_mul {L : Type*} [Field L] [NumberField L]
    [IsCMField L] (x : L) {w : 𝔸f L} (hw : w = (x : 𝔸f L) * star w) :
    ∃ y : Lˣ, IsSelfAdjoint ((principalIdele y : (𝔸f L)ˣ) * w) := by
  -- Take `y = star (z + x * star z)` with `z + x * star z ≠ 0`. Since `star x * w = star w`,
  -- `y * w = star z * w + z * star w`, which is invariant under conjugation.
  have h_star : algebraMap L (𝔸f L) (star x) * w = star w := by simpa using (congrArg star hw).symm
  obtain ⟨z, hz⟩ : ∃ z : L, IsUnit (z + x * star z) := by
    -- `z = 1` works unless `x = -1`, and then any `z ≠ star z` works
    by_cases hx : x = -1
    · simpa [hx, sub_eq_add_neg] using exists_isUnit_sub_star (E := L)
    · refine ⟨1, Ne.isUnit fun h ↦ hx ?_⟩
      rw [star_one, mul_one] at h
      exact eq_neg_of_add_eq_zero_right h
  have h_mul : (principalIdele hz.star.unit : (𝔸f L)ˣ) * w =
      star (z : 𝔸f L) * w + (z : 𝔸f L) * star w := by
    -- with `star w = star x * w`, both sides are `(star z + star x * z) * w`
    have h_ring : (algebraMap L (𝔸f L) (star z) +
          algebraMap L (𝔸f L) (star x) * algebraMap L (𝔸f L) z) * w =
        algebraMap L (𝔸f L) (star z) * w +
          algebraMap L (𝔸f L) z * (algebraMap L (𝔸f L) (star x) * w) := by
      ring
    simpa [← h_star] using h_ring
  refine ⟨hz.star.unit, ?_⟩
  rw [h_mul]
  simp [IsSelfAdjoint, add_comm, mul_comm]

/-- The norm from `L` to the fixed field of `g` is the product of the conjugates under the powers
of `g`. -/
lemma Selmer.finAdeleIncl_adeleNorm_fixedField_zpowers {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] (g : Gal(L/E)) (w : 𝔸f L) :
    finAdeleIncl (fixedField (zpowers g)) L (adeleNorm (fixedField (zpowers g)) L w) =
      ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) w := by
  have : IsGalois (fixedField (zpowers g)) L := of_fixed_field L (zpowers g)
  let e : Fin (orderOf g) ≃ Gal(L/fixedField (zpowers g)) :=
    (finEquivZPowers (isOfFinOrder_of_finite g)).trans (subgroupEquivAlgEquiv (zpowers g)).toEquiv
  rw [finAdeleIncl_adeleNorm, prod_range]
  exact (e.prod_comp fun σ ↦ adeleMap (σ : L →+* L) w).symm

/-- Let `K` be the fixed field of `g ∈ Gal(L/E)`, and let `t` be a finite idele of `L` whose norm to
`K` is the principal idele of a totally positive `k`. Then `z / t * g c = c` for some `z` in `Lˣ`
and some invertible finite adele `c`. -/
lemma Selmer.exists_principalIdele_div_mul_adeleMap_eq {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] {g : Gal(L/E)} {t : (𝔸f L)ˣ} {k : (fixedField (zpowers g))ˣ}
    (hk_pos : IsTotallyPositive (k : fixedField (zpowers g)))
    (hk : principalIdele k = t.map (adeleNorm (fixedField (zpowers g)) L)) :
    ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      ↑(principalIdele z / t) * adeleMap (g : L →+* L) c = c := by
  let K : IntermediateField E L := fixedField (zpowers g)
  have : IsGalois K L := of_fixed_field L (zpowers g)
  have : IsCyclic Gal(L/K) := (subgroupEquivAlgEquiv (zpowers g)).isCyclic.mp (isCyclic_zpowers g)
  -- `k` is the norm of an idele of `L`, so a local norm everywhere, so a norm from `L`
  obtain ⟨z, rfl⟩ : ∃ z : Lˣ, z.map (norm K) = k := by
    refine hasse_norm k (fun v ↦ ?_) hk_pos
    have hk_v : algebraMap K (LocField v) k = adeleNorm K L t v :=
      congrArg (fun x : (𝔸f K)ˣ ↦ (x : 𝔸f K) v) hk
    rw [hk_v]
    exact adeleNorm_mem_closure
  -- `z / t` has norm one, so Hilbert 90 for ideles applies
  refine ⟨z, hilbert90_finite_idele ?_⟩
  rw [← finAdeleIncl_adeleNorm_fixedField_zpowers, ← Units.coe_map, map_div, ← hk,
    map_adeleNorm_principalIdele, div_self', Units.val_one, map_one]

/-- Let `L` be a CM field and `g` an automorphism of `L` over the CM field `E`. Then the fixed field
of `g` is a CM field: it is stable under conjugation, which commutes with `g`. -/
lemma Selmer.isCMField_fixedField_zpowers {E L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field L] [NumberField L] [IsCMField L] [Algebra E L] (g : Gal(L/E)) :
    IsCMField (fixedField (zpowers g)) := by
  refine isCMField_of_forall_exists_conj E fun y : fixedField (zpowers g) ↦
    ⟨⟨star y.val, fun a ↦ ?_⟩, fun φ ↦ ?_⟩
  · -- `star y` is fixed by `g`, as `y` is and conjugation commutes with `g`
    exact (map_star_CM a.val.toRingHom y).trans (congrArg star (y.property a))
  · simp [← lift_algebraMap_apply L φ]

/-- Hasse principle in one CM field. Let `E'/E` be a step with character `μ` (`IsStep`): `E`
contains a primitive 5040th root of unity, `E'` is a CM field Galois over `E` of prime degree, and
`μ` is a finite idele character of `E` with open kernel, trivial on `Eˣ`. Let `L = E'[x]` be a CM
field, and let `g ∈ Gal(L/E)` fix `x` and have order `n`. Let `u` be a finite idele of `L` with
`μ (N_{L/E} u) = 1` whose norm `N = ∏_{i < n} g ^ i u` satisfies `N = x * star N`. Then
`star c * (z * u * g c)` is self-adjoint for `star` for some `z` in `Lˣ` and some invertible finite
adele `c`. -/
lemma CyclotomicTower.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm {E E' L : Type} [Field E] [NumberField E]
    [IsCMField E] [Field E'] [NumberField E'] [IsCMField E'] [Field L] [NumberField L] [IsCMField L]
    [Algebra E E'] [Algebra E' L] [Algebra E L] [IsScalarTower E E' L]
    {μ : (𝔸f E)ˣ →* ℂˣ} (hμ : IsStep E' μ) {g : Gal(L/E)} {x : L}
    (hx : g x = x) (hL : E'[x] = ⊤) (u : (𝔸f L)ˣ) (hu : u ∈ kerCompNorm L μ)
    (hN :
      let N : 𝔸f L := ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) u
      N = (x : 𝔸f L) * star N) :
    ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      IsSelfAdjoint (star c * (↑(principalIdele z * u) * adeleMap (g : L →+* L) c)) := by
  -- Let `K` be the fixed field of `g`. The norm of `u` to `K` is `a / y * (w * star w)`; class
  -- field theory shows that `w` is a norm from `L` up to `Kˣ`, say of `s`. Hasse's norm theorem
  -- and Hilbert 90 for ideles then write `z * u / (s * star s)` as a coboundary.
  let K : IntermediateField E L := fixedField (zpowers g)
  -- an embedding of `L` into `Ω` places all four fields inside `Ω`
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap E L),
    (Ω.fieldEmb L).comp (algebraMap E' L)]
  have : IsScalarTower E E' Ω := IsScalarTower.to₁₂₄ E E' L Ω
  lift x to K using fun a ↦ smul_eq_self_of_mem_zpowers a.property hx
  have : IsGalois K L := of_fixed_field L (zpowers g)
  have h_cyc : IsCyclic Gal(L/K) :=
    (subgroupEquivAlgEquiv (zpowers g)).isCyclic.mp (isCyclic_zpowers g)
  have : IsCMField K := isCMField_fixedField_zpowers g
  have h_norm : finAdeleIncl K L (adeleNorm K L u) =
      ∏ i ∈ range (orderOf g), adeleMap (↑(g ^ i) : L →+* L) u :=
    finAdeleIncl_adeleNorm_fixedField_zpowers g u
  -- the hypothesis on the norm, pulled back from `L` to `K`
  have hN_map : adeleMap (algebraMap K L) (adeleNorm K L u) =
      adeleMap (algebraMap K L) (x * star (adeleNorm K L u)) := by
    simpa [adeleMap_star, h_norm] using hN
  have hN' : adeleNorm K L u = x * star (adeleNorm K L u) :=
    adeleMap_injective (algebraMap K L) hN_map
  -- `y` times the norm of `u` is invariant under conjugation, and such an idele of the CM field `K`
  -- has the form `a * (w * star w)` (`exists_eq_principalIdele_mul_mul_star_of_star_eq`)
  obtain ⟨y, hy⟩ := exists_isSelfAdjoint_principalIdele_mul x hN'
  let : CMType K := {}
  obtain ⟨a, w, hw⟩ : ∃ (a : Kˣ) (w : (𝔸f K)ˣ),
      principalIdele y * u.map (adeleNorm K L) = principalIdele a * (w * star w) :=
    exists_eq_principalIdele_mul_mul_star_of_star_eq hy
  -- the characters `χ`, `ψ` cut out `E' / E` and `L / K`
  obtain ⟨χ, hχ⟩ : ∃ χ : QZChar Gal(Ω/E), IsProGalois (QZChar.ker χ) E' Ω :=
    exists_isProGalois_ker_of_isCyclic (isCyclic_of_prime_card (card_aut_eq_finrank E E'))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : QZChar Gal(Ω/K), IsProGalois (QZChar.ker ψ) L Ω :=
    exists_isProGalois_ker_of_isCyclic h_cyc
  -- `μ` kills `Eˣ` and the norm of `u`, hence the norm of `w * star w`; by the definition of a step
  -- the norm of `w` to `E` is then a norm from `E'` up to `Eˣ`
  have h_step : ∃ (b : Eˣ) (v : (𝔸f E')ˣ), IsTotallyPositive (b : E) ∧
      w.map (adeleNorm E K) = principalIdele b * v.map (adeleNorm E E') := by
    have h_tower : (adeleNorm E K).comp (adeleNorm K L) = adeleNorm E L :=
      MonoidHom.ext adeleNorm_adeleNorm
    -- the norm of `u` to `E` is that of `w * star w` times principal ideles, which `μ` kills
    have h_ww : μ (w.map (adeleNorm E K) * star (w.map (adeleNorm E K))) = 1 := by
      simpa [← h_tower, hμ.apply_principal, map_adeleNorm_principalIdele,
        units_map_adeleNorm_star, eq_inv_mul_of_mul_eq hw] using hu
    obtain ⟨b, v, hbv⟩ := (hμ.apply_norm_eq_one_iff _).mp h_ww
    exact ⟨b, v, isTotallyPositive_of_isTotallyComplex _, hbv⟩
  -- the Artin symbol `f` of `w` fixes `E'` and `x`, hence all of `L = E'[x]`
  have h_art : ClassField.QZChar.abelianLift ψ (artinMap Gal(Ω/K) w) = 1 := by
    obtain ⟨f, hf⟩ := Quot.exists_rep (artinMap Gal(Ω/K) w)
    -- `f` is also the symbol of the norm of `w` to `E`, so it lies in the kernel of `χ`, the
    -- subgroup that fixes `E'`
    have hf_norm : artinMap Gal(Ω/E) (w.map (adeleNorm E K)) = f.restrictScalars E :=
      artinMap_map_adeleNorm hf.symm 1 (fun _ ↦ rfl) fun _ ↦ rfl
    have hf_ker : ClassField.QZChar.abelianLift χ ↑(f.restrictScalars E) = 1 := by
      rwa [← hf_norm, abelianLift_artinMap_eq_one_iff]
    obtain ⟨χ_ker, -⟩ : QZChar.ker χ = fixingSubgroup Gal(Ω/E) (Set.range (algebraMap E' Ω)) ∧
        (QZChar.ker χ).index = Module.finrank E E' :=
      eq_fixingSubgroup_of_isProGalois (J := hχ)
    obtain ⟨ψ_ker, -⟩ : QZChar.ker ψ = fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) ∧
        (QZChar.ker ψ).index = Module.finrank K L :=
      eq_fixingSubgroup_of_isProGalois (J := hψ)
    have hf_E' (t : E') : f (algebraMap E' Ω t) = algebraMap E' Ω t :=
      χ_ker.le hf_ker ⟨algebraMap E' Ω t, Set.mem_range_self t⟩
    let f' : L →ₐ[E'] Ω := ⟨f.toRingHom.comp (algebraMap L Ω), hf_E'⟩
    have hf_L (t : L) : f (algebraMap L Ω t) = algebraMap L Ω t :=
      AlgHom.adjoin_le_equalizer f' (algHom E' L Ω) (forall_eq.mpr (f.commutes x)) (hL.ge trivial)
    rw [← hf]
    exact ψ_ker.ge fun ⟨_, t, rfl⟩ ↦ hf_L t
  -- so `w = b * N s` with `b` in `Kˣ` and `s` an idele of `L`, and `N (s * star s / u)` is in `Kˣ`
  obtain ⟨b, s, -, rfl⟩ := (abelianLift_artinMap_eq_one_iff ψ w).mp h_art
  obtain ⟨k, hk⟩ : ∃ k : Kˣ, principalIdele k = (s * star s / u).map (adeleNorm K L) := by
    refine ⟨y / (a * b * star b), ?_⟩
    -- after substituting `hw`, the two sides in `𝔸f K` differ by the order of the factors
    have h_vals : algebraMap K (𝔸f K) a * (algebraMap K (𝔸f K) b * adeleNorm K L s *
        (algebraMap K (𝔸f K) (star (b : K)) * star (adeleNorm K L s))) =
        adeleNorm K L s * star (adeleNorm K L s) *
          (algebraMap K (𝔸f K) a * algebraMap K (𝔸f K) b * algebraMap K (𝔸f K) (star (b : K))) := by
      ring
    simpa [div_eq_div_iff_mul_eq_mul, hw, Units.ext_iff] using h_vals
  obtain ⟨z, c, hc, h_cob⟩ : ∃ (z : Lˣ) (c : 𝔸f L), IsUnit c ∧
      ↑(principalIdele z / (s * star s / u)) * adeleMap (g : L →+* L) c = c :=
    exists_principalIdele_div_mul_adeleMap_eq (isTotallyPositive_of_isTotallyComplex _) hk
  -- `z * u * g c = s * star s * c`, so the product is `star c * (s * star s * c)`
  have h_split : principalIdele z * u = s * star s * (principalIdele z / (s * star s / u)) := by
    rw [div_div_eq_mul_div, mul_div_cancel]
  refine ⟨z, c, hc, ?_⟩
  rw [h_split, Units.val_mul, mul_assoc, h_cob]
  -- `star c * (s * star s * c)` is its own adjoint, as `𝔸f L` is commutative
  simp only [IsSelfAdjoint, star_mul, star_star, Units.val_mul, Units.coe_star]
  ring

end IdeleHassePrinciple
