module

public import NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters
public import NumberTheory.ClassField.Global.Chebotarev
public import NumberTheory.ClassField.Global.IdelicPowerIndices
public import NumberTheory.ClassField.Global.LocalCharacterApproximation
public import NumberTheory.ClassField.Global.ExistenceTheorem
public import NumberTheory.CyclotomicTower.ClassField.Places.CMBaseChangeSteps
public import NumberTheory.NumberFields.Adelic.Adeles.CMFields
public import NumberTheory.NumberFields.General.NumberTheory.FrobeniusOrbits

/-!
# Grunwald's theorem in prime degree and the associated CM step

The file studies continuous characters `χ : Γ → ℚ/ℤ` of absolute Galois groups `Γ = Gal(Ω/E)` (`Ω`
the algebraic closure; `NumberFields.EmbeddedNumberField E`: a number field with an embedding into `Ω`) of CM
fields `E` that are killed by a prime `p`, and the cyclic extensions of degree `p` they cut out.
Grunwald's theorem in prime degree produces such characters with prescribed local behaviour. If `E`
is stably unramified (here: `NumberFields.HasPrimitiveRoot5040 E`, a primitive 5040th root of unity lies in
`E`) and the symmetrised character is nonzero and kills inertia above `p`, the field cut out by the
symmetrised character is a step of degree `p` over `E`.

## Main definitions and results

* `ClassField.grunwald`: a character of the finite ideles of a totally complex field, killed by `p`, agrees
  with a Galois character killed by `p` at finitely many given places, and on the units at every
  place whose norm is not prime.
* `ClassField.QZChar.symmetrise`, `ClassField.QZChar.abelianLift_symmetrise`: for a CM field, the character
  `g ↦ χ g + χ (gᶜ)`; on the Artin symbol of an idele `a` it is `χ a + χ (star a)`.
* `ClassField.QZChar.stepField`: the fixed field of the kernel of `ClassField.QZChar.symmetrise χ`. Instances show
  that it is CM, that a CM type of `E` extends to it (`ClassField.CMTypeOver`) and that it inherits
  `NumberFields.HasPrimitiveRoot5040`.
* `ClassField.isStep_stepField`: it is a step of degree `p` over `E` if `NumberFields.HasPrimitiveRoot5040 E` holds,
  `χ` is killed by a prime `p`, and `ClassField.QZChar.symmetrise χ` is not zero and kills inertia above
  `p`.

Notions from other files:
* `NumberFields.locIdele`: The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
  elsewhere; `NumberFields.ideleAt v` takes the component at v.
* `ClassField.CMTypeOver`: a CM type of L that restricts to the given CM type of E; the embedding chosen at
  a place extends the one chosen at the place below.

## Relation to the literature

Known result: Grunwald–Wang theorem in prime exponent. It is proved over a totally complex field,
and the character also agrees with the given one on units at all primes of degree above one. It
yields a CM extension of prime degree with prescribed tame completion at a split place. Source:
Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an effective version,
arXiv 1401.0389 (2014).

See also `AutomorphicTheory.Weil.MixedModel.ZeroTerm`.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section


namespace ClassField

/-!
## Grunwald's theorem in prime degree and the symmetrised character

`ClassField.QZChar Γ` is the group of continuous characters `Γ → ℚ/ℤ`, `ClassField.QZChar.abelianLift χ` the
induced map on `Γ^ab` (written multiplicatively), `ClassField.artinMap` the global Artin map on finite
ideles.
-/

section Grunwald

open NumberField QuotientGroup Subgroup QZChar Valued QZ Algebra Nat SUnit MonoidHom Fact

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

/-- Let `p` be prime, `x ∈ Eˣ` not the `p`-th power of an element of `Eˣ`, and `r ∈ Ω` a `p`-th root
of `x`. Then some element of the absolute Galois group of `E` that fixes the `p`-th roots of unity
(it lies in the kernel of the cyclotomic character `NumberFields.cyclotomicCharMod Ω p`) moves `r`. -/
private lemma exists_mem_ker_cyclotomicCharMod_smul_ne_of_forall_pow_ne {p : ℕ} [Fact p.Prime]
    {x : Eˣ} (hx : ∀ z : Eˣ, z ^ p ≠ x) {r : Ω} (hr : r ^ p = algebraMap E Ω x) :
    ∃ g : Gal(Ω/E), g ∈ (cyclotomicCharMod Ω p).ker ∧ g • r ≠ r := by
  -- Otherwise `r` lies in the field `E(μ_p)` fixed by the kernel, whose degree over `E` is prime
  -- to `p`; the norm of `r` then shows that `x` is a `p`-th power in `E`.
  by_contra! h_fix
  have hp : p.Prime := Fact.out
  let H : Subgroup Gal(Ω/E) := (cyclotomicCharMod Ω p).ker
  have h_coprime : (Module.finrank E (fixedFieldOf H)).Coprime p := by
    have h_dvd : Module.finrank E (fixedFieldOf H) ∣ p - 1 :=
      calc Module.finrank E (fixedFieldOf H)
        _ = Nat.card (cyclotomicCharMod Ω p).range := by rw [finrank_fixedFieldOf, index_ker]
        _ ∣ Nat.card (ZMod p)ˣ := card_subgroup_dvd_card _
        _ = p - 1 := by rw [card_units, Nat.card_zmod]
    exact .of_dvd_left h_dvd (by simp [hp.one_le])
  let root : fixedFieldOf H := ⟨r, fun g ↦ h_fix g g.prop⟩
  have h_root : root ^ p = algebraMap E (fixedFieldOf H) x := Subtype.ext hr
  have h_norm : norm E root ^ p = (x : E) ^ Module.finrank E (fixedFieldOf H) := by
    rw [← map_pow, h_root, Algebra.norm_algebraMap]
  obtain ⟨z, hz : z ^ p = (x : E)⟩ :=
    (pow_mem_range_pow_of_coprime h_coprime (x : E)).mp ⟨norm E root, h_norm⟩
  exact hx (x.ofPow z hp.ne_zero hz) (Units.ext hz)

/-- Let `E` be totally complex and `ψ` a character of the finite ideles with values in `ℚ/ℤ`
(written multiplicatively), with open kernel and killed by `p`. Let `T` be a set of finite places
such that the principal ideles and the ideles that are units outside `T` (`NumberFields.idelesUnitOff T`)
generate all finite ideles, and let `U` be an open subgroup of the finite ideles that contains the
`p`-th powers of the ideles that are units outside `T`. If `ψ` is trivial on the principal ideles
in `U`, then some continuous character `χ` of the absolute Galois group, killed by `p`, has
`χ ∘ Art = ψ` on `U`. -/
private lemma exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one
    [IsTotallyComplex E] {p : ℕ} (ψ : (𝔸f E)ˣ →* Multiplicative QZ) (hψ_open : ψ.ker.IsOpen)
    (hψ_pow : ∀ a : (𝔸f E)ˣ, ψ a ^ p = 1) {T : Set (FinPlace E)}
    (h_sup : principalIdele.range ⊔ idelesUnitOff T = ⊤) {U : Subgroup (𝔸f E)ˣ}
    (hU_open : U.IsOpen) (h_pow_mem : ∀ b ∈ idelesUnitOff T, b ^ p ∈ U)
    (h_principal : ∀ x : Eˣ, principalIdele x ∈ U → ψ (principalIdele x) = 1) :
    ∃ χ : ↥(QZChar Gal(Ω/E)),
      p • χ = 0 ∧ ∀ a ∈ U, abelianLift χ (artinMap Gal(Ω/E) a) = ψ a := by
  -- As `ℚ/ℤ` is divisible, `ψ` on `U` extends to a character `θ` of the finite ideles that kills
  -- the principal ideles; by the existence theorem `θ` comes from a Galois character.
  have h_kill (a : U) (ha : U.subtype a ∈ principalIdele.range) : ψ.domRestrict U a = 1 := by
    obtain ⟨x, hx : principalIdele x = a⟩ := ha
    show ψ a = 1
    simpa [hx] using h_principal x (by simp [hx])
  obtain ⟨θ, hθ_rat : principalIdele.range ≤ θ.ker, hθ : ∀ a : U, θ a = ψ a⟩ :=
    -- the instance `DivisibleBy QZ ℤ` is not found for `Additive (Multiplicative QZ)`: pass it
    exists_monoidHom_extend (C := Multiplicative QZ) (d := instDivisibleByQZInt) U.subtype
      (ψ.domRestrict U) principalIdele.range h_kill
  -- `θ` is continuous: its kernel contains the open subgroup `ker ψ ⊓ U`.
  have h_le_ker : ψ.ker ⊓ U ≤ θ.ker := fun a ⟨ha_ker, ha_U⟩ ↦ (hθ ⟨a, ha_U⟩).trans ha_ker
  have hθ_cont : Continuous θ :=
    .of_isOpen_ker _ ((ψ.ker ⊓ U).isOpen_mono h_le_ker (hψ_open.inter hU_open))
  have hθ_principal (x : Eˣ) : θ (principalIdele x) = 1 := hθ_rat ⟨x, rfl⟩
  let μ := artinMapLiftOfPrincipal Gal(Ω/E) θ hθ_cont hθ_principal
  obtain ⟨hμ_cont, hμ⟩ := artinMapLiftOfPrincipal_spec Gal(Ω/E) θ hθ_cont hθ_principal
  -- `θ ^ p` kills the principal ideles and the ideles that are units outside `T` (their `p`-th
  -- powers lie in `U`), and these two subgroups generate all finite ideles.
  have hθ_pow (a : (𝔸f E)ˣ) : θ a ^ p = 1 := by
    have h_rat : principalIdele.range ≤ (θ ^ p).ker := fun b hb ↦ by
      simp [mem_ker.mp (hθ_rat hb)]
    have h_units : idelesUnitOff T ≤ (θ ^ p).ker := fun b hb ↦ by
      have hθ_b : θ (b ^ p) = ψ (b ^ p) := hθ ⟨b ^ p, h_pow_mem b hb⟩
      simpa [hψ_pow] using hθ_b
    simpa using sup_le h_rat h_units (h_sup.ge (mem_top a))
  refine ⟨⟨μ, hμ_cont, μ.map_mul⟩, ?_, fun a ha ↦ ?_⟩
  · -- at `g`, `p • χ` takes the value `θ a ^ p = 1`, for an idele `a` whose Artin symbol is `g`
    refine Subtype.ext (funext fun g ↦ ?_)
    obtain ⟨a, ha⟩ := artinMap_surjective _ (g : TopologicalAbelianization Gal(Ω/E))
    change μ g ^ p = 1
    rw [hμ a g ha, hθ_pow]
  · obtain ⟨g, hg⟩ := mk_surjective (artinMap Gal(Ω/E) a)
    calc _ = μ g := (congrArg _ hg.symm).trans (abelianLift_mk _ g)
      _ = θ a := hμ a g hg.symm
      _ = ψ a := hθ ⟨a, ha⟩

omit [Algebra E Ω] in
/-- The idele `NumberFields.locIdele u x`, with single component `x` at `u`, is a unit outside `T` if `u ∈ T`
or if `x` is a local unit (`v x = 1`). -/
private lemma locIdele_mem_idelesUnitOff_of_mem_or_v_eq_one {T : Set (FinPlace E)} {u : FinPlace E}
    {x : (LocField u)ˣ} (hu : u ∈ T ∨ v x.val = 1) : locIdele u x ∈ idelesUnitOff T := by
  rcases hu with hu_T | hx_unit
  · refine mem_idelesUnitOff.mpr fun w hw ↦ ?_
    rw [locIdele_apply_of_ne (ne_of_mem_of_not_mem hu_T hw).symm x, map_one]
  · exact locIdele_mem_idelesUnitOff hx_unit

/-- Grunwald's theorem in prime exponent. Let `E` be totally complex, `p` prime, `S` a finite set of
finite places, and `ψ` a character of the finite ideles with values in `ℚ/ℤ` (written
multiplicatively), with open kernel and killed by `p`; it need not be trivial on `Eˣ`. Then some
continuous character `χ` of the absolute Galois group, killed by `p`, has `χ ∘ Art = ψ` on the
ideles `NumberFields.locIdele u x` with single component `x` at `u`. This holds for all `x` if `u ∈ S`, and
for local units `x` (`v x = 1`) if the norm `u.q` of `u` (the size of its residue field) is not
prime. -/
lemma grunwald [IsTotallyComplex E] {p : ℕ} {S : Set (FinPlace E)} (hp : p.Prime)
    (hS : Set.Finite S) (ψ : (𝔸f E)ˣ →* Multiplicative QZ) (hψ_open : ψ.ker.IsOpen)
    (hψ_pow : ∀ a : (𝔸f E)ˣ, ψ a ^ p = 1) :
    ∃ χ : ↥(QZChar Gal(Ω/E)),
      -- (a) the Galois character `χ` is killed by `p`
      p • χ = 0 ∧
      -- (b) `χ` agrees with `ψ` at places of `S` and on units at places of non-prime norm
      ∀ (u : FinPlace E) (x : (LocField u)ˣ),
        u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 →
        abelianLift χ (artinMap Gal(Ω/E) (locIdele u x)) = ψ (locIdele u x) := by
  -- Enlarge `S` to `T` such that the principal ideles and the units outside `T` generate. For each
  -- class `q` of `T`-units modulo `p`-th powers that `ψ` does not kill, Chebotarev gives a place
  -- `w q` where `q` is not a local `p`-th power. Then `ψ` kills the principal ideles in the open
  -- group `U` of ideles that are units outside `T` and `p`-th powers at every `w q`, and
  -- `exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one` applies to `U`.
  have h_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT_fin, hST, h_sup : principalIdele.range ⊔ idelesUnitOff T = ⊤⟩ :=
    exists_superset_sup_idelesUnitOff_eq_top hS
  -- the `T`-units are finitely generated, so there are finitely many classes `q`
  obtain ⟨h_fg : Module.Finite ℤ (Additive (T.unit E)), -⟩ := dirichlet_unit_theorem hT_fin
  let N : Subgroup (T.unit E) := (powMonoidHom p).range
  obtain ⟨h_index_ne : N.index ≠ 0, -⟩ :=
    index_range_pow_eq (Y := T.unit E) (n := p) (mod_cast cokerKerIndex_eq_pow_finrank)
  have h_N_fin : N.FiniteIndex := N.finiteIndex_iff.mpr h_index_ne
  let H : Subgroup Gal(Ω/E) := (cyclotomicCharMod Ω p).ker
  -- `r a`: a chosen `p`-th root of `a` in `Ω`
  choose r hr using Variety.IsAbsIntegrallyClosed.exists_pow_eq (A := Ω) p
  -- An `x` not killed by `ψ` is no `p`-th power in `E`, so some element of `H` moves its root.
  have h_moves (x : Eˣ) (hx : ψ (principalIdele x) ≠ 1) :
      ((H : Set Gal(Ω/E)) \ {g | g • r (algebraMap E Ω x) = r (algebraMap E Ω x)}).Nonempty := by
    have h_not_pow : ∀ z : Eˣ, z ^ p ≠ x := fun z hz ↦
      hx (by rw [← hz, map_pow, map_pow, hψ_pow])
    exact exists_mem_ker_cyclotomicCharMod_smul_ne_of_forall_pow_ne h_not_pow (hr _)
  -- `Q`: the classes of `T`-units modulo `p`-th powers whose chosen representative `ψ` does not
  -- kill; `ρ q`: the chosen root of that representative; `W q`: the elements of `H` that move it
  let Q : Type := {q : T.unit E ⧸ N // ψ (principalIdele q.out) ≠ 1}
  let ρ (q : Q) : Ω := r (algebraMap E Ω (q.val.out : Eˣ))
  let W (q : Q) : Set Gal(Ω/E) := (H : Set Gal(Ω/E)) \ {g | g • ρ q = ρ q}
  -- Chebotarev: for each `q` a place `w q ∉ T` of prime norm, a place `A q` of `Ω` over it, and a
  -- Frobenius `σ q` at `A q` that lies in `W q`.
  have h_cheb (q : Q) : ∃ w ∉ T, w.q.Prime ∧ ∃ A : ClosurePlace, IsPlaceOver A w ∧
      ∃ σ ∈ W q, IsFrob A w.q σ ∧ ∀ τ : Gal(Ω/E), IsFrob A w.q τ → τ ∈ W q := by
    -- `W q` is open: `H` is open and the set of elements that fix `ρ q` is closed
    have h_H_open : IsOpen (H : Set Gal(Ω/E)) := Fact.out
    exact chebotarev (h_H_open.sdiff (isClosed_setOf_smul (ρ q) fun y ↦ y = ρ q))
      (h_moves _ q.prop) hT_fin
  choose w hwT hw_prime A hA σ hσ h_frob using h_cheb
  -- `R q`: the ideles that are `p`-th powers at `w q`; `U`: the ideles in every `R q` that are
  -- units outside `T`
  let R (q : Q) : Subgroup (𝔸f E)ˣ := (powMonoidHom p).range.comap (ideleAt (w q))
  let U : Subgroup (𝔸f E)ˣ := idelesUnitOff T ⊓ iInf R
  have h_principal (x : Eˣ) (hx : principalIdele x ∈ U) : ψ (principalIdele x) = 1 := by
    by_contra h_ne
    -- The representative of the class of `x` is `x * y ^ p`; it is a `p`-th power at its own place
    -- `w q`, so the decomposition group in `H` fixes its root, against the choice of `σ q`.
    obtain ⟨hx_units, hx_R : principalIdele x ∈ iInf R⟩ := hx
    let xT : T.unit E := ⟨x, principalIdele_mem_idelesUnitOff.mp hx_units⟩
    obtain ⟨⟨_, y, rfl⟩, h_out : (xT : T.unit E ⧸ N).out = xT * y ^ p⟩ := mk_out_eq_mul N xT
    have hq_ne : ψ (principalIdele ((xT : T.unit E ⧸ N).out : Eˣ)) ≠ 1 := by
      simpa [h_out, hψ_pow] using h_ne
    let q : Q := ⟨xT, hq_ne⟩
    have h_loc_pow : principalIdele q.val.out ∈ R q := by
      rw [show (q.val.out : Eˣ) = x * y ^ p from congrArg Subtype.val h_out, map_mul]
      exact mul_mem (mem_iInf.mp hx_R q) (by simp [R])
    obtain ⟨hσ_H : σ q ∈ H, hσ_moves : σ q • ρ q ≠ ρ q⟩ := hσ q
    obtain ⟨⟨hσ_decomp : σ q ∈ decompGroup Gal(Ω/E) (A q), -⟩, -⟩ := h_frob q
    exact hσ_moves
      ((hA q).smul_root_eq_of_local_pow h_loc_pow (hr _) (σ q) hσ_decomp (mem_ker.mp hσ_H))
  have hR_open (q : Q) : (R q).IsOpen :=
    (isOpen_of_forall_pow_mem hp.ne_zero fun y ↦ mem_range.mpr ⟨y, rfl⟩).preimage_of_continuous
  have hU_open : U.IsOpen := by
    simpa [U, Subgroup.IsOpen] using
      (isOpen_idelesUnitOff T).inter (isOpen_iInter_of_finite hR_open)
  have h_pow_mem (b : (𝔸f E)ˣ) (hb : b ∈ idelesUnitOff T) : b ^ p ∈ U := by
    simp [U, R, pow_mem hb]
  obtain ⟨χ, hχ_pow, hχ_eq : ∀ a ∈ U, abelianLift χ (artinMap Gal(Ω/E) a) = ψ a⟩ :=
    exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one ψ hψ_open hψ_pow
      h_sup hU_open h_pow_mem h_principal
  refine ⟨χ, hχ_pow, fun u x hu ↦ hχ_eq (locIdele u x) ?_⟩
  -- `locIdele u x ∈ U`: it is a unit outside `T`, and `u` is none of the `w q`, which lie outside
  -- `T` and have prime norm.
  have h_ne (q : Q) : w q ≠ u := by
    rintro rfl
    rcases hu with hu_S | ⟨hu_not_prime, -⟩
    · exact hwT q (hST hu_S)
    · exact hu_not_prime (hw_prime q)
  refine ⟨locIdele_mem_idelesUnitOff_of_mem_or_v_eq_one (hu.imp (fun hu_S ↦ hST hu_S) And.right),
    mem_iInf.mpr fun q ↦ ?_⟩
  show ideleAt (w q) (locIdele u x) ∈ (powMonoidHom p).range
  rw [ideleAt_locIdele_of_ne (h_ne q) x]
  exact one_mem _

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- For a character `χ` of the absolute Galois group of a CM field, the character
`g ↦ χ g + χ (gᶜ)`, where `gᶜ` is the conjugate of `g` by complex conjugation (`ClassField.conjGal`). -/
noncomputable abbrev QZChar.symmetrise : ↥(QZChar Gal(Ω/E)) :=
  χ + comap ⟨conjGal, continuous_conjGal⟩ χ

/-- For a `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)`, the character `exp (2πi χ ∘ Art)` of the
finite ideles of `E`. -/
noncomputable abbrev QZChar.ideleChar : (𝔸f E)ˣ →* ℂˣ :=
  expUnit.comp ((abelianLift χ).comp (artinMap Gal(Ω/E)))

/-- The value of `ClassField.QZChar.symmetrise χ` at `g` is `χ g + χ (gᶜ)`. -/
private lemma QZChar.symmetrise_val_apply (g : Gal(Ω/E)) :
    (symmetrise χ).val g = χ.val g + χ.val (conjGal g) := rfl

/-- On the Artin symbol of an idele `a`, the symmetrised character `ClassField.QZChar.symmetrise χ` takes
the value of `χ` at `a` times the value of `χ` at the conjugate idele `star a`. -/
lemma QZChar.abelianLift_symmetrise (a : (𝔸f E)ˣ) :
    abelianLift (symmetrise χ) (artinMap Gal(Ω/E) a) =
      abelianLift χ (artinMap Gal(Ω/E) a) * abelianLift χ (artinMap Gal(Ω/E) (star a)) := by
  obtain ⟨g, hg⟩ := mk_surjective (artinMap Gal(Ω/E) a)
  -- the Artin symbol of `star a` is the class of `conjGal g`
  rw [← hg, artinMap_star g hg.symm]
  simp [symmetrise_val_apply, ofAdd_add]

end Grunwald

/-!
## The CM field cut out by the symmetrised character, and when it is a step

`NumberFields.HasPrimitiveRoot5040 E`: `E` contains a primitive root of unity of order `5040`.
`CyclotomicTower.IsStep E' μ`: among other things `[E' : E]` is prime and `μ (z z̄) = 1` exactly when `z` is a
norm from `E'` times an element of `Eˣ`.
-/

section StepField

open NumberField Ideal Algebra ComplexEmbedding Cohomology Subgroup QZChar QZ FractionalIdeal
  RingOfIntegers

variable {E : Type} [Field E] [EmbeddedNumberField E]

section

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The extension of the CM field `E` inside `Ω` cut out by the character `g ↦ χ g + χ (gᶜ)`, that
is, the fixed field of its kernel. -/
noncomputable abbrev QZChar.stepField : IntermediateField E Ω := fixedFieldOf (ker (symmetrise χ))

/-- The field `ClassField.QZChar.stepField χ` is a CM field: the complex conjugation `cmConj` of `Ω` maps
it to itself and restricts on it to complex conjugation under every embedding into `ℂ`. -/
instance : IsCMField (stepField χ) := by
  refine isCMField_of_forall_exists_conj E fun y ↦ ⟨⟨cmConj y, fun g ↦ ?_⟩, fun φ ↦ ?_⟩
  · -- `cmConj y` is fixed by `g`, since `y` is fixed by `conjGal g`, which is again in the kernel
    have h_conj : conjGal g.val ∈ ker (symmetrise χ) := by
      have hg_ker : χ.val g.val + χ.val (conjGal g.val) = 0 := g.prop
      show χ.val (conjGal g.val) + χ.val (conjGal (conjGal g.val)) = 0
      rwa [conjGal_conjGal, add_comm]
    have h_fix : conjGal g.val • (y : Ω) = y := y.prop ⟨conjGal g.val, h_conj⟩
    -- `conjGal g` acts as `cmConj ∘ g ∘ cmConj`
    have h_conjGal_smul : conjGal g.val • (y : Ω) = cmConj (g.val • cmConj (y : Ω)) := rfl
    show g.val • cmConj (y : Ω) = cmConj (y : Ω)
    rw [← cmConj_cmConj (g.val • cmConj (y : Ω)), ← h_conjGal_smul, h_fix]
  · -- Extend `φ` to `J` on `Ω`. Then `J ∘ cmConj` and the conjugate of `J` agree on `E`, so they
    -- differ by some `g`. As `conjGal g * g = 1`, this `g` lies in the kernel and fixes `y`.
    rw [← lift_comp_algebraMap Ω φ]
    let J : Ω →+* ℂ := lift Ω φ
    have h_agree : (J.comp cmConj).comp (algebraMap E Ω) = (star J).comp (algebraMap E Ω) := by
      ext e
      simpa using map_star_complex (J.comp _) _
    let g := galoisOfEmbeddings Gal(Ω/E) (J.comp cmConj) (star J) h_agree
    have hg (x : Ω) : J.comp cmConj (g • x) = star J x :=
      galoisOfEmbeddings_spec Gal(Ω/E) (J.comp cmConj) (star J) h_agree x
    -- by `hg` at `cmConj (g • x)` and at `x`, `J` agrees at `(conjGal g * g) • x` and at `x`
    have h_inv : conjGal g * g = 1 := by
      ext x
      have hg_x := hg x
      have hg_conj := hg (cmConj (g • x))
      simp_all [← J.injective.eq_iff, conjGal]
    have hg_ker : g ∈ ker (symmetrise χ) := map_mul_eq_one (toHom χ) (mul_eq_one_symm h_inv)
    have h_fix : g • (y : Ω) = y := y.prop ⟨g, hg_ker⟩
    have h_conj_emb : J.comp cmConj (g • (y : Ω)) = star J (y : Ω) := hg y
    rwa [h_fix] at h_conj_emb

end

open scoped Classical in
open InfinitePlace in
/-- A CM type of `E` extends to `ClassField.QZChar.stepField χ`: at each infinite place take the embedding
whose restriction to `E` is the embedding chosen at the place below. -/
noncomputable instance [CMType E] (χ : QZChar Gal(Ω/E)) : CMTypeOver E (stepField χ) where
  -- Of the two embeddings at `u`, take the one that restricts to the chosen embedding below.
  Φ u :=
    let e : stepField χ →+* ℂ := u.embedding
    if e.comp (algebraMap E (stepField χ)) = Φ (u.comap (algebraMap E (stepField χ))) then
      e
    else
      star e
  mk_Φ := by aesop
  eq_chosen_iff := by grind [embedding_mk_eq, Φ_mk_eq_or_star_eq, comap_mk, conjugate_comp,
    star_star]

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- `ClassField.QZChar.stepField χ` contains the image of a primitive `5040`-th root of unity of `E`. -/
instance [h : HasPrimitiveRoot5040 E] : HasPrimitiveRoot5040 (stepField χ) where
  exists_primitive_root := by
    obtain ⟨ζ, hζ : IsPrimitiveRoot ζ 5040⟩ := h.exists_primitive_root
    exact ⟨algebraMap E (stepField χ) ζ, hζ.map_of_injective (algebraMap E (stepField χ)).injective⟩

/-- If `ClassField.QZChar.symmetrise χ` kills the inertia groups at the places `A : ClosurePlace` of `Ω`
(valuation subrings) over (`IsPlaceOver`) the prime of `E` below `u`, then `u` does not divide the
different of `ClassField.QZChar.stepField χ` over `E`. -/
lemma QZChar.not_dvd_differentIdeal_stepField {u : FinPlace (stepField χ)}
    (h_inertia : ∀ {A : ClosurePlace},
      IsPlaceOver A (u.below E) → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 (stepField χ)) := by
  -- Take a place of `Ω` over `u`. Its inertia group lies in the kernel of `symmetrise χ`, which
  -- cuts out `stepField χ`, so the ramification index of `u` is one.
  have h_below : IsPlaceOver (placeOver u) (u.below E) := u.isPlaceOver_placeOver.isPlaceOver_below
  obtain ⟨-, h_unram_of_le, -⟩ :=
    h_below.ramification_in_tower (ker (symmetrise χ)) u.isPlaceOver_placeOver
  have h_one : u.asIdeal.ramificationIdx (𝓞 E) = 1 := h_unram_of_le (h_inertia h_below)
  exact not_dvd_differentIdeal_iff.mpr (ramificationIdx_eq_one_iff.mp h_one)

/-- Suppose that `ClassField.QZChar.stepField χ` has degree `p` over `E` and that `ClassField.QZChar.symmetrise χ`
kills the inertia groups at the places above `p`. Then the trace from the integers of
`ClassField.QZChar.stepField χ` to the integers of `E` is onto. -/
private lemma range_intTrace_stepField_eq_top {p : ℕ} (h_rank : Module.finrank E (stepField χ) = p)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ := by
  -- Otherwise all traces lie in a prime `u` of `E`. It contains `tr 1 = p`, so a prime `P` above
  -- `u` is unramified; yet `P` divides the different.
  by_contra h_ne
  obtain ⟨u, hu : LinearMap.range (intTrace (𝓞 E) (𝓞 (stepField χ))) ≤ u.asIdeal⟩ :=
    (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists (not_isField E) _).mp h_ne
  -- `tr 1 = [stepField χ : E] = p`
  have h_trace_one : intTrace (𝓞 E) (𝓞 (stepField χ)) 1 = (p : 𝓞 E) :=
    ext (by simp [algebraMap_intTrace (L := stepField χ), trace_apply, map_one, h_rank])
  have hp_mem : (p : 𝓞 E) ∈ u.asIdeal := hu ⟨1, h_trace_one⟩
  obtain ⟨P, rfl⟩ := FinPlace.comap_surjective (algebraMap E (stepField χ)) u
  refine not_dvd_differentIdeal_stepField χ (fun h_place ↦ h_unram h_place hp_mem)
    (dvd_iff_le.mpr ?_)
  -- `P` contains the different if the traces of `P⁻¹` are integers
  rw [differentialIdeal_le_iff (K := E) (L := stepField χ) P.ne_bot]
  rintro _ ⟨x, hx, rfl⟩
  -- `tr x` is integral: as `u / u = 1`, it suffices that `tr x * u ⊆ u`
  let u : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := (P.below E).asIdeal
  have hu_ne : u ≠ 0 := coeIdeal_ne_zero.mpr (P.below E).ne_bot
  suffices h_div : trace E (stepField χ) x ∈ u / u by
    rw [div_self hu_ne] at h_div
    exact coe_one.le h_div
  -- for `a ∈ u ⊆ P`, `x * a` is an integer `z`, and `tr z = tr x * a` lies in `u`
  refine (mem_div_iff_of_ne_zero hu_ne).mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, -, hz : algebraMap (𝓞 (stepField χ)) (stepField χ) z =
      x * algebraMap (𝓞 (stepField χ)) (stepField χ) (algebraMap (𝓞 E) (𝓞 (stepField χ)) a)⟩ :=
    (mem_inv_iff (coeIdeal_ne_zero.mpr P.ne_bot)).mp hx _ ⟨_, ha, rfl⟩
  refine ⟨_, hu ⟨z, rfl⟩, ?_⟩
  -- `z = x * a`, so `tr z = tr x * a`
  show algebraMap (𝓞 E) E (intTrace (𝓞 E) (𝓞 (stepField χ)) z) =
    trace E (stepField χ) x * algebraMap (𝓞 E) E a
  rw [algebraMap_intTrace (L := stepField χ), hz]
  simp [algebraMap_eq_smul_one]

/-- Let `E` be a CM field containing a primitive 5040th root of unity (`NumberFields.HasPrimitiveRoot5040`),
and let `p` be prime. Write `ClassField.QZChar.symmetrise χ` for the character `g ↦ χ g + χ gᶜ`, where `gᶜ`
is the conjugate of `g` by complex conjugation. Suppose that (a) `p • χ = 0`, (b)
`ClassField.QZChar.symmetrise χ` is not zero, and (c) it kills the inertia groups at the places above `p`.
Then the field `ClassField.QZChar.stepField χ`, the fixed field of the kernel of `symmetrise χ`, has degree
`p` over `E`. It is a step (`CyclotomicTower.IsStep`: a CM field Galois of prime degree over `E`, with an
integer of trace `1`) for the Hecke character `ClassField.QZChar.ideleChar χ = exp (2πi χ ∘ Art)`. This
character has open kernel, is trivial on `Eˣ`, and is `1` at `z z̄` exactly when `z` is a principal
idele times a norm from the field. -/
lemma isStep_stepField [HasPrimitiveRoot5040 E] {p : ℕ} (hp : Nat.Prime p) (hχ : p • χ = 0)
    (hχ_sym_ne : symmetrise χ ≠ 0)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    IsStep (stepField χ) (ideleChar χ) ∧ Module.finrank E (stepField χ) = p := by
  have h_fact : Fact p.Prime := ⟨hp⟩
  -- The degree is the order of the image of `symmetrise χ`, a nontrivial group inside the
  -- `p`-torsion of `ℚ/ℤ`, which is the image of `ZMod p`.
  have h_rank : Module.finrank E (stepField χ) = p := by
    have hχ_apply (g : Gal(Ω/E)) : p • χ.val g = 0 := by
      simpa using congrFun (congrArg Subtype.val hχ) g
    have h_range : (toHom (symmetrise χ)).range ≤ (ofZMod p).toMultiplicative.range := by
      rintro _ ⟨g, rfl⟩
      exact exists_ofZMod (a := χ.val g + χ.val (conjGal g)) (by simp [hχ_apply])
    have h_dvd : (toHom (symmetrise χ)).ker.index ∣ p :=
      calc (toHom (symmetrise χ)).ker.index
        _ = Nat.card (toHom (symmetrise χ)).range := index_ker _
        _ ∣ Nat.card (ofZMod p).toMultiplicative.range := card_dvd_of_le h_range
        _ ∣ Nat.card (Multiplicative (ZMod p)) := card_range_dvd _
        _ = p := Nat.card_zmod p
    have h_ne_one : (toHom (symmetrise χ)).ker.index ≠ 1 := by
      -- otherwise the kernel is everything, and `symmetrise χ` vanishes
      intro h_one
      refine hχ_sym_ne (Subtype.ext (funext fun g ↦ ?_))
      have hg_ker : g ∈ (toHom (symmetrise χ)).ker := (index_eq_one.mp h_one).ge (mem_top g)
      exact ofAdd_eq_one.mp (MonoidHom.mem_ker.mp hg_ker)
    rw [finrank_fixedFieldOf, (hp.dvd_iff_eq h_ne_one).mp h_dvd]
  -- The trace on integers is onto, since the places above `p` are unramified.
  have h_trace : (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ :=
    range_intTrace_stepField_eq_top χ h_rank h_unram
  subst h_rank
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · -- the kernel of `ideleChar χ` contains that of `χ ∘ Art`, which is open
    exact isOpen_mono (expUnit.ker.ker_le_comap _)
      (continuous_iff_forall_isOpen_ker_comp.mp continuous_artinMap χ)
  · -- the Artin map kills principal ideles, total positivity being void in the CM field `E`
    simp [artinMap_principalIdele_eq_one_of_isTotallyPositive,
      isTotallyPositive_of_isTotallyComplex]
  · -- `ideleChar χ (z * star z)` is `expUnit` of `symmetrise χ` at the Artin symbol of `z`; this
    -- is `1` exactly on the norm group of `stepField χ` (`abelianLift_artinMap_eq_one_iff`)
    intro z
    have h_sym : ideleChar χ (z * star z) =
        expUnit (abelianLift (symmetrise χ) (artinMap Gal(Ω/E) z)) := by
      simp [← abelianLift_symmetrise]
    rw [h_sym, expUnit_eq_one_iff, abelianLift_artinMap_eq_one_iff (symmetrise χ)]
    simp [isTotallyPositive_of_isTotallyComplex]
  · -- an integer `c` with `intTrace c = 1`
    obtain ⟨c, hc⟩ := (eq_top_iff_one _).mp h_trace
    exact ⟨c, by simp [← algebraMap_intTrace (A := 𝓞 E), hc]⟩

end StepField

end ClassField
