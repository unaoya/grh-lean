module

public import New.Lattice.TwistedLattice
public import New.GoodTwists.Statement

/-!
# 案：共体積と、射影の分母を、量として定義する（調査 1、定理 C の側）

何の案か：
* `New.TwistedLattice.covolume`：`CovolumeLe` の量。`sup_σ det ⟨σ Θ₁ y_i, σ Θ₁ y_k⟩`。
* `New.Data.pairingContent`：試験形式との対の「内容」`sup_Ξ |ι ⟪Ξ, φ⟫|`。
  `HasDenominatorsLe.mainPair` は、「`‖φ‖²` の `ι` での大きさと、内容の積の比」の評価になる。
* `New.Data.projectionIndexNorm`：`ClearsProjection` の量。射影の像の格子の中での、
  整な持ち上げの格子の指数（合同の加群の大きさ）。上限の形で定義する。

依存する既存の宣言：`New.TwistedLattice.CovolumeLe`、`conjCoord`、`formGram`、`normSqAt`
（`New/Lattice/TwistedLattice.lean`）、`New.Data.ClearsProjection`、`HasDenominatorsLe`
（`New/GoodTwists/Statement.lean`）、`New.DescentPair.IsTestForm`、
`IsOrthogonalToFalseLifts`（`New/ThetaLift/Descent/FalseLifts.lean`）。

**コンパイルしていない。**証明は `sorry`。理由は各所の注釈。

## 定義の仮定と well-defined

* `covolume`：値は `ℝ≥0∞`。存在を含まない。グラム行列式は半正定値の行列式で、`0` 以上の実数。
  `y` の座標が代数的なら有限で、最大として実現される。そうでなければ `⊤` になりうる。
  `CovolumeLe y c ↔ covolume y ≤ exp c`（`iSup_le_iff`）。
* `pairingContent`：値は `ℝ≥0∞`。存在を含まない。試験形式の全体は `𝒪` 加群（`ι` で整、かつ線形の条件）
  なので、`{⟪Ξ, φ⟫}` は `ℂ` の `𝒪_ι` 部分加群。有限生成なら単項で、上限は実現される。
  有限生成であること（整な形式が自由なこと。前の調査の主張 A）は、Lean に無い。
* `projectionIndexNorm`：`Λ` についての上限。上限が実現されることと、`ClearsProjection` が
  ちょうど「量 ≥ exp (-d r β)」と同値になることは、`pr (M)` と `Z ∩ (整な形式)` が、どちらも
  `Z` の中の階数 `dim Z` の自由な `𝒪_ι` 加群である時に言える（前の調査の主張 A・B が要る）。
  それが無いと、片向き二つ：`ClearsProjection β → exp (-d r β) ≤ 量`、
  `exp (-d r β) < 量 → ClearsProjection β`。
-/

@[expose] public section

noncomputable section

open Real Matrix
open scoped ENNReal

namespace New.TwistedLattice

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

/-- 族 `y` の共体積（の指数関数）：すべての自己同型 `σ` についての、
`det ⟨σ Θ₁ y_i, σ Θ₁ y_k⟩` の上限。 -/
def covolume (y : S → V) : ℝ≥0∞ :=
  ⨆ σ : ℂ ≃+* ℂ, ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det‖ₑ

/-- ベクトル一つの、すべての共役での長さの二乗の上限。 -/
def normSqSup (y : V) : ℝ≥0∞ := ⨆ σ : ℂ ≃+* ℂ, ENNReal.ofReal (L.normSqAt y σ)

lemma covolumeLe_iff {y : S → V} {c : ℝ} :
    L.CovolumeLe y c ↔ L.covolume y ≤ ENNReal.ofReal (exp c) := by
  sorry -- `iSup_le_iff`、`ofReal_norm_eq_enorm`、`ENNReal.ofReal_le_ofReal_iff`。

/-- アダマール：`covolumeLe_of_normSqAt_le` の量の形。 -/
lemma covolume_le_prod {n : ℕ} (z : Fin n → V) :
    L.covolume z ≤ ∏ i, L.normSqSup (z i) := by
  sorry -- `norm_det_formGram_le` を `σ` ごとに。`⊤` の扱いが要る。

/-- フィッシャー：`CovolumeLe.sumElim` の量の形。 -/
lemma covolume_sumElim_le {y : S → V} {n : ℕ} (z : Fin n → V) :
    L.covolume (Sum.elim y z) ≤ L.covolume y * ∏ i, L.normSqSup (z i) := by
  sorry -- `fischer_det_inequality` を `σ` ごとに。

end New.TwistedLattice

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- 試験形式との対の内容：`ι` の上の `p` での試験形式 `Ξ` 全部についての `|ι ⟪Ξ, φ⟫|` の上限。
`O` は持ち上げのデータ、`φ` は `O.FormV` の元。型の細部は合わせていない。 -/
def pairingContent {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    {E r n : Type} (O : True) (φ : True) : ℝ≥0∞ :=
  sorry -- `⨆ Ξ, ⨆ _ : O.IsTestForm ℓ Ξ, ‖ι (inner ℂ Ξ φ)‖ₑ`

/-
`HasDenominatorsLe.mainPair` の量の形（線 `Z = ℂ φ` の場合）：
  `⟪pr Ξ, pr Ξ'⟫ = ⟪Ξ, φ⟫ ⟪φ, Ξ'⟫ / ‖φ‖²` なので、
  `(∀ Ξ Ξ' 試験形式, ‖ι ⟪pr Ξ, pr Ξ'⟫‖ ≤ exp β)
     ↔ pairingContent ι φ * pairingContent ι.conj φ ≤ exp β * ‖ι (‖φ‖²)‖`。
試験形式の定理（`exists_isTestForm_le_norm_inner_normalizedPairLift`）の量の形：
  `‖ι (c₀ * q₂.ratio ϑ)‖ * p ^ (-localPrimeSumTotal p) ≤ pairingContent ι φ_ϑ`。
二つを掛けると、`TheoremCStatements.lean` の `norm_mul_ratio_sq_div_norm_sq_le`。
`Ξ` の存在は、内容の下からの評価に変わる。
-/

/-- 射影の分母の量：`Z` の自己準同型 `Λ` で、`Λ (pr y)` が、整で偽の持ち上げに直交する
すべての `y` について整になるものの、`|ι (det Λ)|` の上限。 -/
def projectionIndexNorm {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ) :
    ℝ≥0∞ :=
  ⨆ Λ : Module.End ℂ (D.goodLift ϑ j).range,
    ⨆ _ : ∀ y ∈ LevelPlaces.LevelForm.IntegralForm
          ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩,
        (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y →
          (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto y) : (D.descentPair ϑ j).FormV) ∈
            LevelPlaces.LevelForm.IntegralForm
              ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩,
      ‖ι Λ.det‖ₑ

/-- 述語から量へ（片向き。いつでも成り立つ）。 -/
lemma ClearsProjection.le_projectionIndexNorm {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ϑ : D.Twist} {j : ℕ} {β : ℝ} (h : D.ClearsProjection ι ϑ j β) :
    ENNReal.ofReal (exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β)))) ≤
      D.projectionIndexNorm ι ϑ j := by
  sorry -- `Λ` を取り出して `le_iSup₂`。

/-
逆向き（量から述語へ）は、上限が実現される時だけ。実現には、`pr (M)` と `Z ∩ (整な形式)` が
自由な格子であることが要る（Lean に無い）。その時、量は `|ι (det g)|`、`g` は
「`Z ∩ (整な形式)` の基底を、`pr (M)` の基底で書いた行列」の逆で、基底によらない。
-/

end New.Data

end
