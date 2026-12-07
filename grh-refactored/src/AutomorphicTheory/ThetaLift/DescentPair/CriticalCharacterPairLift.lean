module

public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift
public import AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# Galois conjugates of character pair lifts

With no places of the twist and even rank, a conjugate of the lift is, up to simple factors, the
lift of the conjugate character. The semilinear map that conjugates Taylor series of theta
functions is moved past the Weil operators; on the block datum it acts by a central element, which
only permutes the classes of `U(1)`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open NumberField (InfinitePlace)

section CharacterLiftGalois

open Matrix Finset Fintype Space Prod G Rows Parameters

/-- Let `κ τ j` be the number of columns of height `j` of a partition at the index `τ : Φ`, and let
this weight `κ` fit the ranks `1` and `card n`. For a power series `F` in the entries of columns
`z τ` of size `n`, the matrix `schurJet κ F` has the entries `P(∂) F` at `0`, for `P` the entries of
the Schur matrix `schur κ z`. Let `e` be a permutation of `Φ`. If the variables of `F` are renamed
along `e.symm`, this matrix for `κ` is that of `F` for the weight `κ ∘ e.symm`, with rows and
columns permuted by `e`. -/
lemma schurJet_rename_perm {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
    {κ : Φ → ℕ → ℕ} (hκ : FitsRanks (fun _ : Φ ↦ Unit) (fun _ : Φ ↦ n) κ) (e : Equiv.Perm Φ)
    (F : MvPowerSeries (Φ × n × Unit) ℂ) :
    schurJet κ (F.rename (Prod.map e.symm id)) =
      (schurJet (fun τ : Φ ↦ κ (e.symm τ)) F).submatrix (e.piCongrLeft' _) (e.piCongrLeft' _) := by
  classical
  have hκ_perm : FitsRanks (fun _ : Φ ↦ Unit) _ (fun τ : Φ ↦ κ (e.symm τ)) := (hκ <| e.symm ·)
  ext i j
  -- It suffices that the polynomials at `(i, j)` correspond under the renaming of the variables.
  apply jet_rename (Equiv.prodCongr e.symm 1).toEmbedding
  rw [map_schur hκ_perm, schur_apply_eq_prod hκ, ← e.symm.prod_comp, schur_apply_eq_prod hκ_perm]
  simp
  rfl

/-- In `U(1) × U(n)` acting on matrices `n × 1` (`G.onHom`), right translation of `g` by the scalar
`z⁻¹` of `U(1)` is right translation of the image of `(g, h)` by the scalar `z`. -/
lemma onHom_mul_scalarFin_inv {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (g : Gf E Unit) (h : Gf E n) (z : unitary (𝔸f E)) :
    G.onHom (s := 1) (s' := 1) ((1, g * scalarFin Unit z⁻¹), 1, h) =
      G.onHom ((1, g), 1, h) * (1, scalarFin (n × Unit) z) := by
  have h_scalar : G.onHom (s := 1) (s' := 1) ((1, scalarFin Unit z⁻¹), 1, scalarFin n 1) =
      (1, scalarFin (n × Unit) z) := by rw [onHom_scalarFin, one_div, inv_inv]
  simp [← h_scalar, ← map_mul]

/-- The space `Hom(W, V)` from the standard line `W` to the standard space `V` of rank `card n`;
its signs `homSigns 1 1`, the products of those of `W` and `V`, are all `1`. -/
abbrev stdLineHom (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    Space E (n × Unit) (homSigns 1 1) := (stdSpace E Unit).hom (stdSpace E n)

/-- Let `L` be a `σ`-semilinear map on the Schwartz space of `stdLineHom`, the space `Hom(W, V)` of
columns for the standard spaces `W`, `V` of ranks `1` and `card n = 2 * m`. Let `L` scale finite
translations by `b`. Let `X` be data for a lift from `U(1)` with no places of the twist; `X.u1Char`
is its character of adelic `U(1)`. For a Schwartz–Bruhat function `Ψ` at the places of `X`, let
`schrodingerOp X.places Ψ` be the combination of Heisenberg operators that realizes `Ψ` in the
Schrödinger model, and let `vacElem` be the vacuum. For every such `Ψ` let `L` send
`schrodingerOp X.places Ψ vacElem` to `l ω(z)` applied to the same vector for `σ ∘ Ψ`. Let `Y` be
data with the places of `X` whose character agrees with `σ ∘ X.u1Char` on finite points. Let `g` and
`h` be finite points of `U(1)` and `U(n)`. Let `f = X.descentPair.blockDatum` be the block datum: at
the chosen places the indicator of the columns that reduce to a fixed basis vector, and the vacuum
elsewhere. Then `L` carries `ω(g, h) f`, for the Weil action `ω` of the pair, to a multiple of the
same vector for `Y` at `(g z⁻¹, h)`. The factor is the product of `l`, the value at `z⁻¹` of
`Y.descentPair.charV`, and `multiplierRatio σ = σ Δ / Δ`, for the multiplier `Δ` of the Weil
representation, at the finite component of `x ↦ h x`, the image of `(1, 1, h)` under `G.onHom`. -/
lemma LValueData.map_pairWeilFinite_blockDatum {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {σ : Gal(ℂ/K P)} {b : 𝔸f (P.E s)} {l : ℂ} {z : unitary (𝔸f (P.E s))}
    {L : 𝒮 (stdLineHom (P.E s) n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom (P.E s) n)}
    (hL_scale : (stdLineHom (P.E s) n).ScalesTranslations σ b L)
    (X : LValueData (P.E s) n) (h_no_twist : IsEmpty X.TwistIndex)
    (hL_schrodinger : ∀ Ψ : (n × Unit → 𝔸f (P.E s)) → ℂ, IsSchwartzBruhat X.places Ψ →
      L ((stdLineHom (P.E s) n).schrodingerOp X.places Ψ (stdLineHom (P.E s) n).vacElem) =
        l • (stdLineHom (P.E s) n).ω (1, scalarFin (n × Unit) z)
          ((stdLineHom (P.E s) n).schrodingerOp X.places (σ ∘ Ψ) (stdLineHom (P.E s) n).vacElem))
    {m : ℕ} (hm : Fintype.card n = 2 * m)
    (Y : LValueData (P.E s) n) (hY_places : Y.toLevelPlaces = X.toLevelPlaces)
    (hY_char : ∀ u : unitary (𝔸 (P.E s)), (u : 𝔸 (P.E s)).fst = 1 →
      Y.u1Char.val u = σ (X.u1Char.val u))
    (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    L (pairWeilFinite X.descentPair.W (stdSpace (P.E s) n) X.descentPair.charW X.descentPair.charV
        (g, h) X.descentPair.blockDatum) =
      (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹)) *
          multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd) •
        pairWeil (stdSpace (P.E s) Unit) (stdSpace (P.E s) n) Y.descentPair.charW
          Y.descentPair.charV ((1, g * scalarFin Unit z⁻¹), 1, h) Y.descentPair.blockDatum := by
  -- The action of a pair is a character times `ω ∘ G.onHom`. Compute `L` on the block datum
  -- (`h_datum`), move it past `ω` (`h_omega`), and compare the scalars (`h_char`).
  classical
  let V : Space (P.E s) (n × Unit) (homSigns 1 1) := stdLineHom (P.E s) n
  -- The block data realize the functions `ΨX`, `ΨY` of residues. With `TwistIndex` empty both
  -- are the same function with values `0` and `1`, which `σ` fixes.
  let ΨX : (n × Unit → 𝔸f (P.E s)) → ℂ := residueDatum X.placeAt X.descentPair.residueBlockDatum
  let ΨY : (n × Unit → 𝔸f (P.E s)) → ℂ := residueDatum Y.placeAt Y.descentPair.residueBlockDatum
  have hX_block : X.descentPair.blockDatum.val = V.schrodingerOp X.places ΨX V.vacElem := by
    simp only [DescentPair.blockDatum, places_levelModulus, liftFn_eq_residueDatum, V, ΨX]
  have hY_block : Y.descentPair.blockDatum.val = V.schrodingerOp X.places ΨY V.vacElem := by
    rw [← hY_places]
    simp only [DescentPair.blockDatum, places_levelModulus, liftFn_eq_residueDatum, V, ΨY]
  have hΨ_conj : σ ∘ ΨX = ΨY := by
    obtain ⟨S, d, μ, ψ, hμ_weight, h_card, hψ_unramified⟩ := Y
    obtain rfl : S = X.toLevelPlaces := hY_places
    ext x
    simp [ΨX, ΨY, univ_eq_empty, residueDatum, DescentPair.residueBlockDatum, apply_ite σ]
  have h_datum : L X.descentPair.blockDatum.val =
      l • V.ω (1, scalarFin (n × Unit) z) Y.descentPair.blockDatum.val := by
    rw [hX_block, hY_block, ← hΨ_conj]
    exact hL_schrodinger ΨX (isSchwartzBruhat_residueDatum _ X.apart.star_ne)
  -- The images `g'`, `h'` of `g` and `h` act on `V`, and `L` moves past each of them.
  let g' : Gf (P.E s) (n × Unit) := (G.onHom (s := 1) (s' := 1) ((1, g), 1)).snd
  let h' : Gf (P.E s) (n × Unit) := (G.onHom (s := 1) (s' := 1) (1, 1, h)).snd
  have hg' : G.onHom (s := 1) (s' := 1) ((1, g), 1) = (1, g') := onHom_fin g 1
  have hh' : G.onHom (s := 1) (s' := 1) (1, 1, h) = (1, h') := onHom_fin 1 h
  have h_onHom : G.onHom (s := 1) (s' := 1) ((1, g), 1, h) = (1, g') * (1, h') := by
    rw [← hg', ← hh', ← map_mul, mk_mul_mk, mul_one, one_mul]
  let fY : 𝒮 V := V.ω (G.onHom ((1, g * scalarFin Unit z⁻¹), 1, h)) Y.descentPair.blockDatum.val
  have h_omega : L (V.ω (G.onHom ((1, g), 1, h)) X.descentPair.blockDatum.val) =
      (multiplierRatio σ g' * multiplierRatio σ h' * l) • fY := by
    have h_mem : X.descentPair.blockDatum.val ∈ V.finitePart := X.descentPair.blockDatum.prop
    have hfY : fY = V.ω (1, g') (V.ω (1, h')
        (V.ω (1, scalarFin (n × Unit) z) Y.descentPair.blockDatum.val)) := by
      simp only [fY, onHom_mul_scalarFin_inv, h_onHom, map_mul, mul_apply_eq_comp]
    rw [hfY, h_onHom, map_mul, mul_apply_eq_comp,
      hL_scale.map_omega g' (omega_mem_finitePart h' h_mem), hL_scale.map_omega h' h_mem, h_datum]
    simp only [V, map_smul, smul_smul, mul_assoc]
  -- The ratio `σ Δ / Δ` at `g'` is that at `g⁻¹` to the power `2 * m`, and the ratio at `g⁻¹` has
  -- square `σ υ / υ` at `u = det g`.
  let u : unitary (𝔸 (P.E s)) := detFin 1 g
  let v : unitary (𝔸 (P.E s)) := detFin 1 (scalarFin Unit z⁻¹)
  have h_ratio : multiplierRatio σ g' =
      (σ (WeilData.upsilonU1.val u) / WeilData.upsilonU1.val u) ^ m := by
    have h_pow : multiplierRatio σ g' = (multiplierRatio σ g⁻¹ ^ 2) ^ m := by
      rw [← pow_mul, ← hm, multiplierRatio, multiplierRatio, finMultiplier_onHom_left, map_pow,
        div_pow]
    have h_det : detFin 1 g⁻¹ = u⁻¹ := map_inv G.det (1, g)
    rw [h_pow, multiplierRatio_sq, h_det]
    simp [div_eq_mul_inv, mul_comm]
  -- The characters `charV` are `X.u1Char υ ^ m` and `Y.u1Char υ ^ m`, and `hY_char` turns
  -- `σ X.u1Char` into `Y.u1Char`.
  have h_charV_conj :
      σ (X.descentPair.charV.val u) = Y.descentPair.charV.val u * multiplierRatio σ g' := by
    have h_char_u : Y.u1Char.val u = σ (X.u1Char.val u) := hY_char u (by simp [u, funext_iff])
    simp [h_ratio, rankTwist, hm, h_char_u, div_pow, field]
  -- The characters `charW` are trivial, so the characters of the two pairs are inverse values of
  -- `charV`.
  let χX : ℂ := pairChar (s := 1) (s' := 1) X.descentPair.charW X.descentPair.charV ((1, g), 1, h)
  let χY : ℂ :=
    pairChar (s := 1) (s' := 1) Y.descentPair.charW Y.descentPair.charV
      ((1, g * scalarFin Unit z⁻¹), 1, h)
  have hχX : χX = (X.descentPair.charV.val u : ℂ)⁻¹ := by
    simp [χX, X.descentPair_charW_eq_one, u]
  have hχY : χY = (Y.descentPair.charV.val u * Y.descentPair.charV.val v : ℂ)⁻¹ := by
    simp only [χY, pairChar_apply, ← one_mk_mul_one_mk g, map_mul]
    simp [Y.descentPair_charW_eq_one, u, v]
  have h_char : σ χX * multiplierRatio σ g' = Y.descentPair.charV.val v * χY := by
    have h_ratio_ne : multiplierRatio σ g' ≠ 0 := by simp [h_ratio]
    rw [hχX, hχY, map_inv₀, h_charV_conj]
    field_simp
  calc L (χX • V.ω (G.onHom ((1, g), 1, h)) X.descentPair.blockDatum.val)
    _ = (σ χX * multiplierRatio σ g' * (multiplierRatio σ h' * l)) • fY := by
      rw [map_smulₛₗ, h_omega, smul_smul, mul_assoc, mul_assoc]
      rfl
    _ = (l * Y.descentPair.charV.val v * multiplierRatio σ h') • χY • fY := by
      rw [h_char, smul_smul]
      ring_nf

/-- Conjugate the lift data by `σ`: keep the finite places, permute the row lengths, and
conjugate the automorphic character and its tame part. -/
def LValueData.conj {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    (X : LValueData (P.E s) n) (σ : Gal(ℂ/K P)) : LValueData (P.E s) n where
  toLevelPlaces := X.toLevelPlaces
  rowLength τ := X.rowLength ((placePerm s σ).symm τ)
  u1Char := X.hasWeight.conjChar (σ := σ) apply_Phi_eq_Phi_placePerm
  tamePart w := (X.tamePart w).ringHomComp σ
  hasWeight := (X.hasWeight.conjChar_spec (σ := σ) apply_Phi_eq_Phi_placePerm).1
  one_lt_card := X.one_lt_card
  unramified w hw := by simp [X.unramified w hw]

/-- The scaled pair lift is `P.jetScale s ^ (∑ τ, X.rowLength τ) • X.pairLift`.
The exponent is the total order of the derivatives. -/
def LValueData.jetScaledPairLift {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (X : LValueData (P.E s) n) : X.descentPair.FormV :=
  P.jetScale s ^ (∑ τ : InfinitePlace (P.E s), X.rowLength τ) • X.pairLift

end CharacterLiftGalois

end ThetaLift

end
