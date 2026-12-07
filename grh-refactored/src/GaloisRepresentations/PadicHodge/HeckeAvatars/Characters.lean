module

public import NumberTheory.ClassField.Global.ExistenceTheorem
public import NumberTheory.NumberFields.ClassField.Places.FrobeniusFilters
public import NumberTheory.ClassField.HeckeL.EulerProduct
public import NumberTheory.ClassField.Local.GlobalArtinMap
public import NumberTheory.ClassField.Local.LocalArtinRange
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation

/-!
# p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`ClassField.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `ClassField.artinMapLiftOfPrincipal`.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

namespace ClassField.AlgHeckeChar
end ClassField.AlgHeckeChar

@[expose] public section


namespace PadicHodge

open NumberField Subgroup Finset

variable {K : Type} [Field K] [EmbeddedNumberField K] {p : ℕ} [Fact p.Prime] [PadicIso p]
  [IsTotallyComplex K] (θ : AlgHeckeChar K)

/-- There is a homomorphism `av` from algebraic Hecke characters `(θ, n)` to characters of `Γ` with
values in `ℚ̄_pˣ` such that (a) `av θ` is continuous and (b) if `g` maps to the Artin symbol of the
finite idele `x`, then `av θ g = ι (θ x) * ∏ σ, (ι σ x) ^ n σ`. Here `Γ = Gal(Ω/K)` with `Ω` an
algebraic closure of `K`, and `ι` is the fixed isomorphism `ιℓ : ℂ ≃ ℚ̄_p`, `θ x` is
`θ.character x`, `n σ` is `θ.infinityType σ`, and `ι σ x` (written with `adeleExtension`) is the
image of the component of `x` at the prime induced by `ι ∘ σ`.

A case of Weil's construction of Galois characters attached to algebraic Hecke characters, for `K`
totally complex. -/
lemma exists_avatar :
    ∃ av : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ, ∀ θ : AlgHeckeChar K,
      -- (a) the avatar is continuous
      Continuous (av θ) ∧
      -- (b) its value on the Artin symbol of an idele `x`
      ∀ (x : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) x = ⟦g⟧ →
        (av θ g).val = ιℓ (θ.character x) *
          ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ := by
  -- The right-hand side `ψ θ` is a continuous character of the ideles, trivial on `Kˣ`, so it
  -- factors through the Artin map by `artinMapLiftOfPrincipal`.
  let ψ (θ : AlgHeckeChar K) : (𝔸f K)ˣ →* (PadicAlgCl p)ˣ :=
    (Units.map ιℓ).comp θ.character * ∏ σ : K →+* ℂ,
      Units.map (adeleExtension (ιℓ.toRingHom.comp σ)).toMonoidHom ^ θ.infinityType σ
  have hψ_cont (θ : AlgHeckeChar K) : Continuous (ψ θ) := by
    -- `θ` has open kernel, and the embeddings `adeleExtension` are continuous.
    refine .mul (.of_isOpen_ker _ (isOpen_mono (fun x hx ↦ ?_) θ.property.1)) ?_
    · simp [MonoidHom.mem_ker.1 hx]
    · simp only [MonoidHom.coe_finsetProd, Finset.prod_fn]
      exact continuous_finsetProd _ fun σ _ ↦ (continuous_adeleExtension _).units_map.zpow _
  have hψ_rat (θ : AlgHeckeChar K) (x : Kˣ) : ψ θ (principalIdele x) = 1 := by
    -- `θ x = ∏ σ, σ x ^ (-n σ)` cancels the product.
    have h_rat : (θ.character (principalIdele x)).val = ∏ σ : K →+* ℂ, σ x ^ (-θ.infinityType σ) :=
      θ.property.2 x
    simp [ψ, Units.ext_iff, h_rat, prod_eq_zero_iff, zpow_ne_zero]
  let μ (θ : AlgHeckeChar K) := artinMapLiftOfPrincipal Gal(Ω/K) (ψ θ) (hψ_cont θ) (hψ_rat θ)
  have hμ_cont (θ : AlgHeckeChar K) :=
    (artinMapLiftOfPrincipal_spec Gal(Ω/K) (ψ θ) (hψ_cont θ) (hψ_rat θ)).1
  have hμ (θ : AlgHeckeChar K) (x : (𝔸f K)ˣ) (g : Gal(Ω/K))
      (hg : artinMap Gal(Ω/K) x = g) : μ θ g = ψ θ x :=
    (artinMapLiftOfPrincipal_spec Gal(Ω/K) (ψ θ) (hψ_cont θ) (hψ_rat θ)).2 x g hg
  -- The Artin map is onto, so `μ θ` is determined by `ψ θ`, which is multiplicative in `θ`.
  have hμ_mul (θ θ' : AlgHeckeChar K) : μ (θ * θ') = μ θ * μ θ' := by
    ext g : 1
    obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/K) ⟦g⟧
    have hψ_mul : ψ (θ * θ') x = ψ θ x * ψ θ' x := by
      simp [ψ, AlgHeckeChar.character, AlgHeckeChar.infinityType, zpow_add, prod_mul_distrib,
        mul_mul_mul_comm]
    rw [MonoidHom.mul_apply, hμ _ x g hx, hμ θ x g hx, hμ θ' x g hx, hψ_mul]
  exact ⟨.mk' μ hμ_mul, fun θ ↦ ⟨hμ_cont θ, fun x g hg ↦ by simp [ψ, hμ θ x g hg]⟩⟩

end PadicHodge
namespace ClassField.AlgHeckeChar
open PadicHodge
open NumberField Subgroup Finset
variable {K : Type} [Field K] [EmbeddedNumberField K] {p : ℕ} [Fact p.Prime] [PadicIso p]
  [IsTotallyComplex K] (θ : AlgHeckeChar K)

/-- The p-adic avatar: a chosen homomorphism sending the algebraic Hecke character (θ, n) to the
continuous character μ of Γ with μ(Art x) = ι(θ(x)) ∏_σ (ισ)(x)^{n_σ}. Here ι is `ιℓ` and (ισ)(x) is
the image under ισ of the component of x at the prime induced by ισ. Its defining properties are
`continuous_avatar` and `avatar_apply_of_artinMap_eq`. -/
noncomputable def avatar : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ :=
  (exists_avatar (K := K)).choose

/-- Let `θ` be an algebraic Hecke character of the totally complex number field `K`, with infinity
type `n`. Its `p`-adic avatar `avatar θ` is the Galois character `μ` with
`μ(Art x) = ι(θ(x)) ∏_σ (ισ)(x)^{n_σ}`, where `ι` is the chosen isomorphism `ℂ ≅ ℚ̄_p`. This lemma
states that `avatar θ` is continuous. -/
@[fun_prop]
lemma continuous_avatar : Continuous (avatar θ) :=
  (exists_avatar.choose_spec θ).1

/-- The defining formula of the avatar of `(θ, n)`. If the class of `g` is the Artin symbol of the
finite idele `x`, then `avatar θ g = ι (θ x) * ∏ σ, (ι σ x) ^ n σ`. Here `ι` is `ιℓ : ℂ ≃ ℚ̄_p`,
`θ x` and `n σ` are `θ.character x` and `θ.infinityType σ`, and `ι σ x`, written with
`adeleExtension`, is the image under `ι ∘ σ` of the component of `x` at the prime induced by
`ι ∘ σ`. -/
lemma avatar_apply_of_artinMap_eq {x : (𝔸f K)ˣ} {g : Gal(Ω/K)} (hg : artinMap Gal(Ω/K) x = ⟦g⟧) :
    (avatar θ g).val = ιℓ (θ.character x) *
      ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ :=
  (exists_avatar.choose_spec θ).2 x g hg

/-- Let `A` lie over the place `v`, and suppose that `v ∤ p`, or that the exponent
`n σ = θ.infinityType σ` is zero for every `σ` such that `ι ∘ σ` induces `v`. If `g` lies in the
decomposition group of `A` and its class is the local Artin symbol of `x` at `v`, then the avatar of
`(θ, n)` takes at `g` the value `ι (θ x)`, where `x` is viewed as the idele `locIdele v x` supported
at `v`. -/
lemma avatar_localArtin {A : ValuationSubring Ω} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hA : IsPlaceOver A v)
    (hv : ↑p ∉ v.asIdeal ∨ ∀ σ : K →+* ℂ, inducedPrime σ = v → θ.infinityType σ = 0)
    {x : (v.adicCompletion K)ˣ} {g : decompGroup Gal(Ω/K) A}
    (hg : localArtin Gal(Ω/K) A v x = ⟦g⟧) :
    (avatar θ g).val = ιℓ (θ.character (locIdele v x)) := by
  -- The global Artin symbol of `locIdele v x` is the local symbol of `x`.
  have h_artin : artinMap Gal(Ω/K) (locIdele v x) = ⟦g.val⟧ := by
    simp [hA.artinAt_eq_of_localArtin_eq hg]
  -- Each factor of the product in `avatar_apply_of_artinMap_eq` is `1`.
  have h_factor (σ : K →+* ℂ) :
      adeleExtension (ιℓ.toRingHom.comp σ) (locIdele v x) ^ θ.infinityType σ = 1 := by
    rcases eq_or_ne (inducedPrime σ) v with rfl | hσ
    · -- The place induced by `σ` lies above `p`, so the exponent is zero.
      rw [hv.resolve_left (not_not.2 (natCast_mem_placeOfEmb _)) σ rfl, zpow_zero]
    · -- At the place induced by `σ` the idele has component `1`.
      -- (Without excluding the last simp lemma `adeleExtension` does not unfold.)
      simp [adeleExtension, locIdele_apply_of_ne hσ, -RingEquiv.toRingHom_eq_coe]
  rw [θ.avatar_apply_of_artinMap_eq h_artin, prod_eq_one fun σ _ ↦ h_factor σ, mul_one]

end ClassField.AlgHeckeChar
namespace PadicHodge
open NumberField Subgroup Finset
variable {K : Type} [Field K] [EmbeddedNumberField K] {p : ℕ} [Fact p.Prime] [PadicIso p]
  [IsTotallyComplex K] (θ : AlgHeckeChar K)

end PadicHodge

namespace PadicHodge.GaloisRep
open NumberFields.GaloisRep

open NumberField Matrix.GeneralLinearGroup Polynomial Period QuotientGroup AlgHeckeChar

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {w : FinPlace E}
variable [IsTotallyComplex E] (θ : AlgHeckeChar E)

open ClassField.AlgHeckeChar in
/-- If w ∤ ℓ and θ is unramified at w, the ℓ-adic avatar of θ at a geometric Frobenius at A over
w equals ι of the value of θ at the local idele of the chosen uniformiser at w. -/
lemma _root_.ClassField.AlgHeckeChar.avatar_frob (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal)
    (h_unr : ClassField.CharUnramifiedAt θ.character w) {s : Gal(Ω/E)} (hs : IsFrob A w.q s⁻¹) :
    (avatar θ s).val = ιℓ (heckeCoeff θ.character ∅ w) := by
  -- The class of `s` is the local Artin symbol of an `x` with the valuation of a uniformiser.
  obtain ⟨x, hx, hxs⟩ := hA.exists_localArtin_eq_of_isFrob hs
  -- Off `ℓ` the avatar at `s` is `ιℓ (θ x)`, and `θ x` depends only on the valuation of `x`.
  simp [hx, h_unr.apply_locIdele_eq_zpow x, heckeCoeff, θ.avatar_localArtin hA (.inl hℓ) hxs]

open ClassField.AlgHeckeChar in
/-- For most geometric Frobenius elements s at places w (the filter `NumberFields.mostFrobenii`), the avatar
of θ at s is ι of the value of θ at the chosen uniformiser at w. -/
lemma _root_.ClassField.AlgHeckeChar.eventually_avatar_frob :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (avatar θ y.frob).val = ιℓ (heckeCoeff θ.character ∅ y.place) := by
  -- Almost all places are unramified for `θ` and prime to `ℓ`.
  obtain ⟨h_open, -⟩ := θ.property
  have h_good : ∀ᶠ w : FinPlace E in .cofinite, CharUnramifiedAt θ.character w ∧ ↑ℓ ∉ w.asIdeal :=
    (eventually_unramified _ h_open).and (finite_natCast_mem ℓ).compl_mem_cofinite
  exact eventually_mostFrobenii h_good fun y ⟨h_unr, hℓ⟩ ↦
    θ.avatar_frob y.isPlaceOver hℓ h_unr y.isFrob_inv

end PadicHodge.GaloisRep
