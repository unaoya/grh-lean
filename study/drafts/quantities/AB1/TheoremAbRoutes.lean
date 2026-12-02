/-
# 定理 A(b) の筋を変える案：(ア) ひねりごと、(オ) 二つの主張、(カ) 直和で一度に

何の案か：
  定理 A(b)（`signedIndexAtLe_projectedPoincare`）の途中と出口を、量で述べ直した主張の並び。
  * (ア) 行き先の整な加群を、全部のひねりの共通部分 `𝒯_ι = integralVectors ι` でなく、
        ひねり一つの `Θ_ξ⁻¹(Λ_{ξ,ι})` にする。`integralVectors` は要らなくなる。
  * (オ) 出口を (i) 元についての主張、(ii) 源の余長 `colen_p`（ひねりによらない数）に分け、
        指数への読み替え (iii) を一般の補題（`indexNorm_image_le`）にする。
  * (カ) 平行移動 `s ∈ t` ごとのブロック対角（`indexAtLe_card_mul`）の代わりに、
        源の側で直和 `M^t ⊇ S_p^t` を取り、余長 `#t · colen_p` を源の側の量として出す。

依存する既存の宣言：
  * `New.Data.signedIndexAtLe_projectedPoincare`、`zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm`、
    `integralRamifiedAt`（New/UpperBound/ProjectedPoincareIndex.lean）
  * `New.Data.localSourceModule`、`localSourceModule_spec`（New/UpperBound/Divisibility/LocalDivisibility.lean）
  * `New.Data.targetLattice`、`classAut_lastResidueLevel_eq_bot`、`injective_lift_targetLattice`
    （New/ThetaLift/TargetLattice.lean ほか）
  * `New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`（New/Lattice/TwistedLattice.lean:231）
  * `New.Data.integral_forms_long_of_signedIndexAtLe`（New/LowerBound/TheoremC.lean:58）
  * この案のフォルダの `PluckerRules.lean`（`LatticeCoord`、`indexNorm`、R1〜R7）、
    `TruncatedColength.lean`（`localSourceColength`）

コンパイルしていない。`sorry` は「書いていない」。証明の筋は注釈に。
-/
import New.UpperBound.ProjectedPoincareIndex
import New.LowerBound.TheoremC
-- import quantAB1.PluckerRules
-- import quantAB1.TruncatedColength

namespace New

open Finset Module
open scoped NNReal

/-! ### 一般の補題（Lattice に置く）：源の格子の対と、整な写像の族から、像の族の指数へ -/

section General

variable {ι : PrimePadicIso} {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
  [Module ℂ W]

/-- **(オ) の読み替え (iii)、(カ) の形。**
* `M ⊆ U`：基底 `b`（`d` 個）と全単射な座標 `cM` を持つ格子（源の整な形式）。
* `S ⊆ U`：部分加群（局所の源の加群）。`cS` は `M ⊓ S` の座標で、`cM` と並べて作ったもの。
* `R ⊆ U`：ℂ 部分空間（分岐する源の形式）。
* `F s : U → W`（`s ∈ t`）：ℂ 線形写像で、`F s (S ⊓ R) ⊆ Λ`（元についての主張 (i)）。
* `Λ ⊆ W`：座標 `cΛ` つきの格子（ひねり一つの、行き先の整な形式の引き戻し）。
* `y i = a⁻¹ • F (s i) (φ i)`、`φ i ∈ M ⊓ R`、`s i ∈ t`。
このとき
    `N_Λ(y) ≤ ‖ι a‖^{-n} · (N_{M⊓S}(b))^{#t}`、
すなわち `ind_Λ(y) ≤ #t · colen(M, S) − n · v(a)`。
証明（紙）：`s` ごとの部分族に分け（R4）、各ブロックで R5（`F s` は `M ⊓ S ⊓ R` から `Λ` へ整）、
`N_{M⊓S⊓R}(φ) = N_{M⊓S}(φ)`（`R` への制限は座標を変えない）、R6、`N_M(φ) ≤ 1`（R3''）、最後に R3。
行列 `u` は主張に出ない。証明の中では R2（クラメル）を R5 の中で一度使うだけ。 -/
theorem indexNorm_image_le {M S : Submodule ι.integers U} {Λ : Submodule ι.integers W}
    (cS : LatticeCoord ι (M ⊓ S)) (cΛ : LatticeCoord ι Λ) {d : ℕ} (b : Fin d → U)
    -- `b` が `M` の基底であること、`cS` が `M` の座標を含むことの仮定（R6 の仮定）を省いて書いた
    (R : Submodule ℂ U) {κ : Type} [DecidableEq κ] (t : Finset κ) (F : κ → U →ₗ[ℂ] W)
    (hF : ∀ s ∈ t, ∀ φ ∈ M ⊓ S, φ ∈ R → F s φ ∈ Λ)
    {n : ℕ} (s : Fin n → κ) (hs : ∀ i, s i ∈ t) (φ : Fin n → U)
    (hφ : ∀ i, φ i ∈ M ∧ φ i ∈ R) (a : ℂ) (ha : a ≠ 0) :
    cΛ.indexNorm (fun i ↦ a⁻¹ • F (s i) (φ i)) ≤
      ‖ι.iso a‖₊⁻¹ ^ n * cS.indexNorm b ^ #t := by
  sorry

end General

/-! ### 目標の側の座標（主張 A。前の調査の案 `IntegralFormCoordinates.lean` を使う） -/

namespace Data

variable {P : Parameters} (D : Data P)

/-- ひねり `ϑ` の行き先の整な形式 `IntegralForm ι.place` の座標：`p` の上で整な代表での値の座標。
`classAut_lastResidueLevel_eq_bot`、`freeLevelEquiv`、`exists_reps_integralAbove`、
`weylGauge_le_one_iff` から（源の側の `range_sourceFormOfValues` の、指標つきの写し）。Lean にはまだ無い。 -/
noncomputable def targetCoord (ϑ : D.MFoldTwist) (ι : PrimePadicIso) :
    LatticeCoord ι (D.targetLattice.lattice ϑ ι) :=
  sorry

/-- (ア) ひねり一つの、`TargetForm` の中の格子 `Θ_ϑ⁻¹(Λ_{ϑ,ι})` の座標：`targetCoord ∘ Θ_ϑ`。
単射は `injective_lift_targetLattice`。 -/
noncomputable def pulledBackCoord (ϑ : D.MFoldTwist) (ι : PrimePadicIso) :
    LatticeCoord ι ((D.targetLattice.lattice ϑ ι).comap
      ((D.targetLattice.lift ϑ).restrictScalars ι.integers)) :=
  sorry

/-- ひねり `ϑ`、素点 `ι` での、族 `y` の量 `N_{ι,ϑ}(y)`。`ind_{ι,ϑ}(y) = log_p N_{ι,ϑ}(y)`。 -/
noncomputable def targetIndexNorm (ϑ : D.MFoldTwist) (ι : PrimePadicIso) {n : ℕ}
    (y : Fin n → D.TargetForm) : ℝ≥0 :=
  (D.pulledBackCoord ϑ ι).indexNorm y

variable {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}

/-- **定理 A(b) の出口 (i)：元についての主張。** `φ ∈ S_p`（分岐する源の形式）、`p ∤ q_ϑ` なら
`p^{-g_p} · Θ_ϑ(射影した平行移動 s の φ)` は `ι` で整。
いまの `zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm` と
`localSourceModule_spec` の 3 番目を合わせただけ。量は出ない。 -/
theorem zpow_smul_lift_projectedPoincare_mem (h_scale : IsSeesawScale t₀ g₀ scale)
    (ι : PrimePadicIso) (s : D.chosenGL) (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ)
    (φ : D.RamifiedSourceForm)
    (hφ : letI := ι.place; (φ : D.SourceForm) ∈ D.localSourceModule ι.prime) :
    (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime)) •
        D.targetLattice.lift ϑ (D.projectedPoincareAt g₀ t₀ scale s φ) ∈
      D.targetLattice.lattice ϑ ι := by
  sorry

/-- **定理 A(b)、量の形（(ア)＋(オ)＋(カ)）。** `p ∤ q_ϑ` のすべての `ϑ` で
`N_{ι,ϑ}(y) ≤ p^{#t · colen_p − n · g_p}`。
`colen_p = localSourceColength`（`TruncatedColength.lean`。ひねりによらない）。
(i)、(ii)（`localSourceColength_le`）と一般の補題 `indexNorm_image_le` から。
`y` の一次独立は仮定しない（一次独立でなければ左辺は 0）。
いまの定理（全部のひねりに共通の `u`）より弱いが、積公式の補題が使うのはこれだけ。 -/
theorem targetIndexNorm_projectedPoincare_le (h_scale : IsSeesawScale t₀ g₀ scale)
    (ι : PrimePadicIso) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _))
    (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
    (D.targetIndexNorm ϑ ι y : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ (#t * (letI := ι.place; D.localSourceColength ι.prime) -
        n * (D.gainExponent ι.prime : ℝ)) := by
  sorry

end Data

/-! ### 使う側：積公式の補題と定理 C の仮定 -/

namespace TwistedLattice

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

/-- **積公式の補題、量の仮定で。** いまの `covolume_add_index_nonneg_of_signedIndexAtLe` の
`he : ∀ ι, L.SignedIndexAtLe ι y (e ι.prime)` を、座標 `c` と、ひねり `θ ι` についての二つの量に替える：
    `N_{Λ_{θι, ι}}(Θ_{θι} y) ≤ p^{e_p}` と `N_{Λ_{θι, ῑ}}(Θ_{θι} y) ≤ p^{e_p}`。
`ῑ` の側も、ひねりは `θ ι`（`θ ῑ` ではない）。証明で変わるのは `h_local` だけで、
`PluckerRules.lean` の `norm_pow_mul_det_gram_le_indexNorm_mul`（R7・R4・R3）を使う。
行列 `u`、`u'` は出ない。 -/
theorem covolume_add_index_nonneg_of_indexNorm_le {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (c : ∀ (ξ : T) (ι : PrimePadicIso), LatticeCoord ι (L.lattice ξ ι))
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c₀ δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c₀)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (he : ∀ ι : PrimePadicIso,
      ((c (θ ι) ι).indexNorm (L.lift (θ ι) ∘ y) : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime ∧
      ((c (θ ι) ι.conj).indexNorm (L.lift (θ ι) ∘ y) : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (h_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U → ∑ p ∈ U, e p * Real.log p ≤ δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ Real.exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c₀ + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  sorry

end TwistedLattice

/-! ### (エ) についての反例（グラム行列式だけを出口にはできない）

`W = ℂ²`、標準のエルミート内積、`Λ_ι = O_ι²`、`Λ_ῑ = O_ῑ²`
（`ῑ` で整なものと `ι` で整なものの内積 `Σ conj(φ_i) φ'_i` は `ι` で整）。
`α = √(p^k − 1)`（実数。`α² = p^k − 1` は単数なので `ι(α)`、`ῑ(α) = ι(α)` も単数）、
`y = (1, α)`、`z = (0, 1)`。
* `Gram(y) = 1 + α² = p^k`：`‖ι Gram(y)‖ = p^{-k}`。
* `Gram(y ⊔ z) = det [[1 + α², α], [α, 1]] = 1`：`‖ι Gram(y ⊔ z)‖ = 1`。
* `N_{Λ_ι}(y) = N_{Λ_ῑ}(y) = 1`（`y` は原始的）。
だから「`‖ι Gram(Θ y)‖ ≤ p^{2e}`」を出口にすると、`e = −k/2` が成り立つのに、
積公式の補題が要る `‖ι Gram(Θ(y ⊔ z))‖ ≤ p^{2e}` は成り立たない。
グラム行列式は指数より小さくなりうる（ι で等方的な方向がある）ので、指数の代わりにならない。
（自分の計算。Lean では確かめていない。） -/

end New
