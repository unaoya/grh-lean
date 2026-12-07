module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleIdempotents
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.IdeleMaps
public import NumberTheory.ClassField.GaloisCohomology.ContinuousCocycles

/-!
# The global Artin map and algebraic Hecke characters

The local symbols in the abelianised Galois group specify the global Artin map through
their values under continuous characters. An algebraic Hecke character records a character
of the finite ideles together with its infinity type.

## Relation to the literature

Known; see J.-P. Serre, *Local Fields* (1979), XII–XIV, and J. S. Milne,
*Class Field Theory* (v4.03), I and III.2.
-/

open NumberFields

@[expose] public section


noncomputable section

namespace ClassField

/-- The complex conjugate of the idele with component `x` at `v` and `1` elsewhere is the idele
with the conjugate of `x` at the conjugate place `star v` and `1` elsewhere. -/
lemma star_locIdele {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] {v : FinPlace E}
    (x : (LocField v)ˣ) :
    star (locIdele v x) = locIdele (star v) (x.map (conjLoc rfl).toMonoidHom) :=
  Units.ext (by simp [locIdele, star_singleAdele])

variable (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]

/-- The group of algebraic Hecke characters: pairs `(θ, n)` of a character `θ` of the finite
ideles with open kernel and an infinity type `n`, an integer for each embedding `σ : K → ℂ`,
such that `θ x = ∏ σ, σ x ^ (-n σ)` for all `x` in `Kˣ`. The condition is asked of all `x`, not
only of the totally positive ones, so this is the usual notion when `K` is totally complex. -/
def algHeckeChars : Subgroup (((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ)) :=
  Subgroup.ofDiv
    {θ : ((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ) |
      IsOpen (SetLike.coe θ.1.ker) ∧
      ∀ x : Kˣ, θ.1 (principalIdele x) = ∏ σ : K →+* ℂ, σ x ^ (-θ.2.toAdd σ)}
    ⟨1, by simp⟩ fun θ hθ η hη ↦ by
      constructor
      · -- The kernel of the quotient contains the open subgroup `θ.1.ker ⊓ η.1.ker`.
        exact Subgroup.isOpen_mono (H₁ := θ.1.ker ⊓ η.1.ker) (by aesop_cat) (hθ.1.inter hη.1)
      · simp_all [zpow_add₀, field, Finset.prod_mul_distrib]

/-- The type of algebraic Hecke characters of K: pairs (θ, n) of a character of the finite
ideles and its infinity type, as in `ClassField.algHeckeChars`. -/
abbrev AlgHeckeChar : Type := ↥(algHeckeChars K)

/-- The character of the finite ideles of an algebraic Hecke character `θ = (χ, n)`: the map `χ`. -/
abbrev AlgHeckeChar.character {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (𝔸f K)ˣ →* ℂˣ :=
  θ.val.1

/-- The infinity type of an algebraic Hecke character `θ = (χ, n)`: the integer `n σ` for each
embedding `σ : K → ℂ`, with `χ x = ∏ σ, σ x ^ (-n σ)` for `x` in `Kˣ`. -/
abbrev AlgHeckeChar.infinityType {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (K →+* ℂ) → ℤ :=
  θ.val.2.toAdd

variable {K} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- The local Artin map `K_v^× → Γ^ab` at the finite place `v` of `K`: the local Artin map
`ClassField.localArtin` to the abelianised decomposition group of `NumberFields.placeOver v`, the chosen place of
`Ω` above `v`, followed by the map that the inclusion of that group in `Γ` induces. -/
def artinAt (v : FinPlace K) :
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)ˣ →*
      Γ ⧸ (commutator Γ).topologicalClosure :=
  -- The inclusion of the decomposition group maps the closure of its commutator subgroup into
  -- that of `Γ`, so it passes to the abelianisations.
  (QuotientGroup.map _ (commutator Γ).topologicalClosure (decompGroup Γ (placeOver v)).subtype
      (Set.MapsTo.closure (fun g hg ↦
        map_derivedSeries_le_derivedSeries (decompGroup Γ (placeOver v)).subtype 1 ⟨g, hg, rfl⟩)
        (by fun_prop))).comp (localArtin Γ (placeOver v) v)

/-- The global Artin map from the finite ideles to the topological abelianisation of `Γ`: a
homomorphism `f`, chosen by `Classical.epsilon`, such that for every continuous character `χ` of `Γ`
the value of `χ` at `f a` is the product over the finite places `v` of its values at the local Artin
symbols of the components of `a`. This file does not prove that such an `f` exists; when one
does, `ClassField.abelianLift_artinMap_eq_finprod_of_exists` gives that formula for `ClassField.artinMap`. -/
def artinMap : (𝔸f K)ˣ →* TopologicalAbelianization Γ :=
  Classical.epsilon fun f : (𝔸f K)ˣ →* TopologicalAbelianization Γ ↦
    ∀ (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ),
      QZChar.abelianLift χ (f a) =
        ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a))

/-- If some homomorphism from the finite ideles of `K` to the topological abelianisation of `Γ`
takes, on every character `χ` of `Γ`, the product over the finite places `v` of the values of `χ`
at the local Artin symbols (`ClassField.artinAt`), then `ClassField.artinMap` is such a homomorphism. -/
theorem abelianLift_artinMap_eq_finprod_of_exists
    (h_exists : ∃ f : (𝔸f K)ˣ →* TopologicalAbelianization Γ,
      ∀ (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ),
        QZChar.abelianLift χ (f a) =
          ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a)))
    (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ) :
    QZChar.abelianLift χ (artinMap Γ a) =
      ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a)) :=
  Classical.epsilon_spec h_exists χ a

end ClassField

end
