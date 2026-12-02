/-
案（量への書き換え、定理 A・B の側、調査 2）：定理 A(b) を、途中の段も含めて量で述べる。
道 (ア)（ひねりごと）＋ (イ)（小行列式）＋ (オ)（出口は二つの主張）を合わせたもの。

量（どれも MinorNorm.lean の `minorNorm`・`allMinorNorm` から作る。存在を含まない）：
  ind_{ι,ϑ}(y)   := log_p N_{c_ϑ ∘ Θ_ϑ}(y)        目標の側。ひねり ϑ、素点 ι での族 y の指数
  colen_ι(M, S_p) := log_p κ(M, c_{S_p})           源の側。局所の源の加群 S_p の、整な源の形式 M の中での余長
                                                    （ひねりによらない）

主張：
  (ii) `colengthNorm_localSource_le`   colen_ι(M, S_p) ≤ allowedLoss_p · dim（源の側の量）
  (i)  `gaugeLe_compositeLift_of_mem_localSourceCoords`   S_p ∩ (分岐する形式) の元の持ち上げは
        どのひねりでも p^(gain - allowedLoss) で割れる（元についての主張。今の `localSourceModule_spec`
        の第三項そのまま）
  A(b) `indexNorm_projectedPoincare_le`   p ∤ q_ϑ のすべての ϑ で
          ind_{ι,ϑ}(y) ≤ #t · colen_ι(M, S_p) - n · g_p

A(b) の証明は、行列を一つも書かずに、CoordinateLattice.lean の四つの規則で出る：
  1. スカラー：N(y) = p^(-n g) · N(p^(-g) y)                             （`indexNorm_smul`）
  2. ブロック：N(⊔_s w_s) ≤ ∏_s N(w_s) ≤ ∏_s ν(w_s)                     （`indexNorm_sumElim_le`）
  3. 送る：    ν_{c_ϑ Θ_ϑ}(p^(-g) P_s φ) ≤ ν_{c_S}(φ)（φ は分岐する形式の族） （`integralIndexNorm_map_le`。(i) を使う）
  4. 余長：    ν_{c_S}(φ) ≤ κ(M, c_S)（φ は M の中の族）                  （`integralIndexNorm_le_colengthNorm`）

* コンパイルしていない。型の細部（`D.SourceForm` は `D.FormX 0` の部分空間、`embValRing` と
  `ι.integers` の同一視、`PadicPlace` のインスタンス）は合わせていない。
* 依存する既存の宣言：
  - `New.Data.projectedPoincareAt`、`D.integralRamifiedAt`、`D.gainExponent`、
    `D.zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm`
    （New/UpperBound/ProjectedPoincareIndex.lean:34。ひねり一つ分の形で、すでにある）
  - `New.Data.localSourceModule`、`localSourceModule_spec`、`localSourceColengthExponent`
    （New/UpperBound/Divisibility/LocalDivisibility.lean:98、:115、:90）
  - `New.Data.colengthDvd_integralFormAt_diagPointN`、`upOperator_mem_integralFormAt`、
    `integralFormAt_one_le`（New/AutomorphicForm/Levels/LevelPrimeColength.lean:108、:171、:70）
  - `New.Columns.sourceFormOfValues`、`range_sourceFormOfValues`
    （New/AutomorphicForm/HeckeEdgeCoordinates.lean:299、:327）
  - `New.Data.targetLattice`、`classAut_lastResidueLevel_eq_bot`（New/ThetaLift/TargetLattice.lean:53、:39）
  - 目標の側の座標（`targetCoords`）：Lean に無い。前の調査の案
    `study/drafts/index-quantity/2/IntegralFormCoordinates.lean` の `repCoord`。
* `sorry`：全部（主張の形と、証明の筋を残すのが目的）。

## 仮定と、well-defined であること
* 目標の側：`targetCoords ϑ p` は、`p` の上で整な代表での値の座標。`lattice ι = IntegralForm ι.place`
  が `ι ∣ p` の全部（`ι` と `ῑ` の両方）で成り立つこと（代表の条件 `integralAbove` は `p` だけで決まる）。
  これは仮定として書いた（`TargetCoords`）。Lean で示すには、源の側の `range_sourceFormOfValues` の、
  指標つきの版が要る。
* 族 `y` に一次独立は仮定しない。`indexNorm` は 0 になるだけ。
* `S_p` の座標は、場合ごと（下）。`p = N` では単射でない座標（`Up^(ϱ+1)` の引き戻し）。
  `κ` の定義には、`S_p` が格子であることは要らない。
* 素点 `ι` ごとの量 `colen_ι(M, S_p)` は `ι` によるが、評価 `allowedLoss_p · dim` は `p` だけで決まる。
  積公式の補題は `p` ごとの数 `e_p` を取るので、主不等式では評価の方を使う（今と同じ）。
-/
import New.UpperBound.ProjectedPoincareIndex
-- import MinorNorm、CoordinateLattice、TruncatedColength（案）

noncomputable section

namespace New.Data

open Submodule Module Real Finset NNReal ENNReal LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P) {scale : ℂˣ}
variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

/-! ### 目標の側の座標と、指数 -/

/-- 目標の側の座標系（仮定）。`p` の上で整な代表での値の座標。 -/
structure TargetCoords where
  coords (ϑ : D.MFoldTwist) (p : ℕ) : Coordinates (D.targetLattice.Space ϑ)
  lattice_eq (ϑ : D.MFoldTwist) (ι : PrimePadicIso) :
    (coords ϑ ι.prime).lattice ι = D.targetLattice.lattice ϑ ι

variable {D} (C : D.TargetCoords)

/-- ひねり `ϑ`、素点 `ι` での、族 `y` の指数（乗法的な形）。 -/
def TargetCoords.indexNorm (ι : PrimePadicIso) (ϑ : D.MFoldTwist) {n : ℕ}
    (y : Fin n → D.TargetForm) : ℝ≥0 :=
  ((C.coords ϑ ι.prime).comap (D.Θ ϑ)).indexNorm ι y

/-! ### 源の側：局所の源の加群の座標と、余長

`sourceCoords p`：`p` の上で整な代表での値の座標（`sourceFormOfValues` の逆。全単射）。
`lattice ι = IntegralSourceForm`（`range_sourceFormOfValues`）。

`localSourceCoords p`（`localSourceModule p` に当たる。場合ごと）：
* `p ≠ N` で、分裂するか `x₁` 以上、または `p < x₁` で例外でない：`sourceCoords p`。余長 0。
* `p < x₁` で例外：`B⁻¹ ∘ sourceCoords p`。`B` は `[Y^m | p^(j_p)]` の最大の小行列式の列
  （TruncatedColength.lean の `exists_basis_range_sup_smul`）。`lattice = Y^m M + p^(j_p) M`、
  余長 `= τ(Y^m; p^(j_p))`（等号）。
* `p = N`：`(evCoords.scale δ).comap (Up^(ϱ+1))`。`evCoords` は、二つの点 `δ_0`、`δ_0^∨` に合わせた
  代表での値の座標（`colengthDvd_integralFormAt_diagPointN` の中の `ev`）、
  `δ_(c,w) = N^(-(w の最後の変数の次数))`。`lattice ⊂ UpIntegralForm`。
-/

variable (D) in
/-- 局所の源の加群を切り出す座標系（場合ごと。上の注釈）。 -/
def localSourceCoords (ι : PrimePadicIso) : Coordinates D.SourceForm := sorry

/-- **(ii) 源の側の量。** `S_p` の、整な源の形式の中での余長は `allowedLoss_p · dim` 以下。
ひねりによらない。今の `localSourceModule_spec` の第一・第二項（自然数 `l` と `ColengthDvd`）に当たる。
丸めた自然数 `localSourceColengthExponent`（`⌊loss · dim⌋₊`）は要らなくなる。 -/
theorem colengthNorm_localSource_le (ι : PrimePadicIso) :
    letI := ι.place
    (D.localSourceCoords ι).colengthNorm ι D.IntegralSourceForm ≤
      (((ι.prime : ℕ) : ℝ≥0) : ℝ≥0∞) ^ (D.allowedLoss ι.prime * finrank ℂ D.SourceForm) := by
  -- 場合ごと。
  -- * 余長 0 の二つの場合：`κ(M, c_M) = 1`（`M` の族の座標は整。`minorNorm_le_one`）。
  -- * 例外の素数：`κ = T(Y^m; p^(j_p))⁻¹`（`colengthNorm_eq_integralIndexNorm_basis` と
  --   `allMinorNorm_inv_le`）、`truncNorm_mul_le` を `m · #Λ` 回、一つ一つは単因子の定理。
  -- * `p = N`：下の `colengthNorm_upCoords_le`。
  sorry

/-- **(i) 元についての主張。** 今の `localSourceModule_spec` の第三項。変わらない。 -/
theorem gaugeLe_compositeLift_of_mem_localSourceCoords (ι : PrimePadicIso)
    (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) (hΨ : IsChainDatum ϑ Ψ)
    (hϑ : Nat.Coprime ι.prime ϑ.normQ) {φ : D.SourceForm}
    (hφ : φ ∈ (D.localSourceCoords ι).lattice ι) (h_ram : φ ∈ D.RamifiedSourceForm) :
    letI := ι.place
    GaugeLe 1 (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime - D.gain ι.prime))
      (compositeLift ϑ Ψ φ) := by
  sorry

/-! ### `p = N` の段を、小行列式だけで

今の証明（`colengthDvd_integralFormAt_diagPointN`、`colengthDvd_comap_upOperator_pow`）は
`of_diagonal`（その下は `colengthDvd_inf_comap_span` と `trans` の帰納）、`map`、`comap` ×3、`trans` を使う。量では：

  ν_{c_L}(Up^(i+1) φ) ≤ N^l · ν_{ev}(Up^(i+1) φ)        `indexNorm_scale_le`（対角の取り替え。行列は不要）
  ν_{ev}(Up ψ)        ≤ ν_{c_L}(ψ)                        `integralIndexNorm_map_le`
                                                          （`Up` は `𝒜^L` を `𝒜^∨` に写す：`upOperator_mem_integralFormAt`）
  ν_{ev}(φ)           ≤ 1（φ が整な源の形式の族）         `integralFormAt_one_le` と `minorNorm_le_one`

を `i` について帰納して `ν_{c_L}(Up^i φ) ≤ N^(l (i + 1))`。`c_L := ev.scale δ`、`l = sumDegreeOf (.inr ())`。
-/
theorem colengthNorm_upCoords_le [PadicPlace D.N] (i : ℕ) :
    True := by
  -- 主張の形：`((evCoords.scale δ).comap (Up ^ i)).colengthNorm ι (IntegralFormAt D.SourceForm 1)`
  --            `≤ N ^ (D.sumDegreeOf (.inr ()) * (i + 1))`
  trivial

/-! ### 定理 A(b)（量の形） -/

include h_scale in
/-- **定理 A(b)。** `ι ∣ p`、`p ∤ q_ϑ` のすべての `ϑ` で
`ind_{ι,ϑ}(y) ≤ #t · colen_ι(M, S_p) - n · g_p`。乗法的な形で書く。
`y` に一次独立は仮定しない。行列は、主張にも、この証明にも出ない。 -/
theorem indexNorm_projectedPoincare_le (ι : PrimePadicIso) (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _))
    (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
    letI := ι.place
    (C.indexNorm ι ϑ y : ℝ≥0∞) ≤
      (D.localSourceCoords ι).colengthNorm ι D.IntegralSourceForm ^ #t *
        ((((ι.prime : ℕ) : ℝ≥0) : ℝ≥0∞) ^ (-(n * (D.gainExponent ι.prime : ℝ)))) := by
  -- `c := p^(-g_p)`、`A_s := c • P_s`、`c_ϑ := (C.coords ϑ p).comap (D.Θ ϑ)`。
  -- 1. `N_{c_ϑ}(y) = ‖c‖^(-n) · N_{c_ϑ}(c • y)`、`‖c‖ = p^(g_p)`（`indexNorm_smul`）。
  -- 2. `y` を `s ∈ t` ごとの部分族 `y^(s)` に分ける（今の `indexAtLe_card_mul` と同じ帰納）：
  --    `N_{c_ϑ}(c • y) ≤ ∏_{s ∈ t} ν_{c_ϑ}(c • y^(s))`（`indexNorm_sumElim_le`、
  --    `minorNorm_submatrix_equiv`、`minorNorm_le_allMinorNorm`。空の部分族は 1）。
  -- 3. `c • y^(s) = A_s ∘ φ^(s)`、`φ^(s)` は `integralRamifiedAt ι` の族。
  --    `ν_{c_ϑ}(A_s ∘ φ^(s)) ≤ ν_{c_S}(φ^(s))`：`integralIndexNorm_map_le` を
  --    `f := D.Θ ϑ ∘ A_s`、`U := RamifiedSourceForm` で。仮定 `hf` は (i) と
  --    `zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm`（ひねり `ϑ` 一つ分。今の補題）。
  -- 4. `ν_{c_S}(φ^(s)) ≤ κ(M, c_S)`（`integralIndexNorm_le_colengthNorm`）。
  sorry

/-! ### 主不等式での使い方

今（New/MainInequality/MainInequality.lean の `he`）：
```
have he (ι : PrimePadicIso) : D.targetLattice.SignedIndexAtLe ι y (e ι.prime)
```
量の形：
```
have he (ι : PrimePadicIso) (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
    (C.indexNorm ι ϑ y : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime
```
`e p = #t · (dim · allowedLoss_p) - n · g_p` は今と同じ（`colengthNorm_localSource_le` を入れる。
`SignedIndexAtLe.mono` は、不等式の推移になる）。`he_sum` は変わらない。

定理 C（`integral_forms_long_of_signedIndexAtLe`）の仮定 `he` を同じ形に替える。中で選ぶ `θ` について
`he ι (θ ι) (hθ ι)` と `he ι.conj (θ ι) (hθ ι)`（`ι.conj.prime = ι.prime`）の二つを積公式の補題に渡す。

積公式の補題（`covolume_add_index_nonneg_of_signedIndexAtLe`）の `h_local` は
```
‖ι (‖γ‖^(2n') · Gram(Θ_ξ (y ⊔ z)))‖ ≤ N_{ι,ξ}(y ⊔ γ z) · N_{ῑ,ξ}(y ⊔ γ z) ≤ N_{ι,ξ}(y) · N_{ῑ,ξ}(y)
```
になる。第一の不等式は「グラム行列式の `ι` での大きさ ≤ 二つの指数の積」（`exists_matrix` と、今の
`norm_det_mul_det_gram_le_one`）。第二は `indexNorm_sumElim_le` と、`γ Θ_ξ z` が整なこと。
`y ⊔ z` は基底で `Θ_ξ` は単射なので、`exists_matrix` の仮定（指数 ≠ 0）は満たされる。
-/

end New.Data
