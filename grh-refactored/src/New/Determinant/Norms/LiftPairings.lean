module

public import New.Determinant.Norms.VectorKernel
public import Lib.SiegelWeil.RallisInner.Doubling

/-!
# Pairing of level forms and the Hecke root of a lift

Relate the inner product of level forms to the Petersson pairing and identify the
vanishing of the Hecke polynomial operator at the root supplied by the descent pair.
-/

@[expose] public section

namespace New

section LevelForm

open «GL» MvPolynomial Matrix Fintype Space Exchange Rows DescentPair

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- On a standard space `V` with signs `s`, let `l` be twice the Harish-Chandra parameter of the
weight `(κ, e)`. Let the residue group `H` be a group of families of invertible matrices over the
residue fields at the places `placeAt i`, for `i` in the index set `ChosenIndex ⊕ TwistIndex` of
the chosen places and the places of the twist; the level `levelOf S.placeAt H` is the group of
elements of `stdLevel E n`, the stabilizer of the standard lattice in the finite adelic unitary
group, that reduce into `H`. Let `φ`, `φ'` be algebraic forms of weight `(κ, e)` on which the level
acts by `χ`. Their inner product is the weighted sum, over the double cosets of the rational points
and the level, of the Gram pairings of their values. It equals the index of the level in
`stdLevel E n`, times the dimension `card (WeylIndex n κ)` of the weight, times the Petersson
product of `ofAlgForm l s φ` and `ofAlgForm l s φ'`, the functions on the adelic unitary group that
belong to the forms. -/
lemma LevelPlaces.LevelForm.inner_eq_petersson {s : n → ℤˣ} (V : Space E n s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} [V.IsStd] (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
    (φ φ' : S.LevelForm H χ κ e) :
    inner ℂ φ φ' =
      (levelOf S.placeAt H).relIndex (stdLevel E n) * card (WeylIndex n κ) *
        V.petersson (ofAlgForm l s φ.val) (ofAlgForm l s φ'.val) := by
  -- The inner product is the class sum of the Gram pairings at the level; the character factors
  -- through a finite group.
  rw [show inner ℂ φ φ' = classSum stdRatPoints (levelOf S.placeAt H)
      fun g : Gf E n ↦ gramForm (φ.val.val g) (φ'.val.val g) from
    innerAt_eq_stdClassSum (RingEquiv.refl ℂ) φ φ']
  exact V.classSum_gramForm_eq_mul_petersson h_param _ (χ.comp (levelOf.reduction S.placeAt H))
    (fun _ ↦ χ.isOfFinOrder (isMulTorsion_of_finite _)) φ.prop φ'.prop

end LevelForm

section DescentPairHecke

open DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]

/-- Let `O` be a descent datum from a space `W` of rank `card r` to the standard space `V` of rank
`card n`, and let `w` be a split place of norm `q` with `w` and `star w` off the places of `O`. Let
`y` be an algebraic form on `V` of the weight and level of `O` (`O.FormV`) with the Hecke
polynomials of a lift of the eigensystem `z`: at such places `y` is spherical, and its Hecke
polynomial is `∏_{l < t} (1 - q ^ l ν T)` times a rescaled Hecke polynomial of rank `card r` with
eigenvalues `z w`, where `t = card n - card r` and `ν = O.charW.frobValue r w`. Then the operator
`O.heckePolyOnForms hw hw_level T = ∑_i (-T) ^ i q ^ (i (i - 1) / 2) T_{w,i}` annihilates `y` at
`T = O.liftHeckeRoot w = (ν q ^ (t - 1))⁻¹`, the zero of the factor with `l = t - 1`. -/
lemma DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero {O : DescentPair E r n} {w : FinPlace E}
    (hw : star w ≠ w) (hw_level : w ∉ O.places.conjClosure) [DecidableEq n] {y : O.FormV}
    {z : FinPlace E → ℕ → ℂ} (h_lifts : O.HasLiftHeckePolynomial y z) :
    O.heckePolyOnForms hw hw_level (O.liftHeckeRoot w) y = 0 := by
  -- `O.heckePolyOnForms` acts on `y` by the value of its Hecke polynomial, and `O.liftHeckeRoot w`
  -- is the zero of the last factor `1 - q ^ k * ν * X` of `SiegelWeil.qPochhammer`, where
  -- `O.rankDiff = k + 1`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt O.rank_lt
  have h_zero : SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * O.liftHeckeRoot w) =
    0 := by
    simp [liftHeckeRoot, rankDiff, hk, Finset.prod_range_succ, add_assoc, AutChar.frobValue,
      HeckeChar.atUniformizer, field]
  rw [O.heckePolyOnForms_eq_smul _ _ (h_lifts w hw hw_level), h_zero, zero_mul, zero_smul]

end DescentPairHecke

end New
