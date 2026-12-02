/-
調査 2（定理 C の側）の案 1：高さを二つの量に分ける。

何の案か
* (a) 一つの複素数 `H` の「無限素点での大きさ」`archNorm H = sup_σ ‖σ H‖`（σ ∈ Aut ℂ）。
* (b) 族 `w : PrimePadicIso → ℂ` の「p での大きさ」`localNorm p w = sup_{ι ∣ p} ‖ι (w ι)‖`。
* 乗数を名指しした高さ `heightWith H y`、いまの述語 `HeightLe` との関係。

依存する既存の宣言（grh-snapshot、snap-20261202-10）
* `New.PrimePadicIso`、`New.HeightLe`、`New.HeightLe.of_mul_le`（`New/Lattice/Heights.lean`）
* `New.isAlgebraic_of_norm_complexToCp_le`、`New.exists_ringEquiv_extend`（Lib）

コンパイルしていない。名前・型クラス・`‖·‖ₑ`（enorm）の書き方は確かめていない。

`sorry` の所と理由
* `archNorm_lt_top_iff`：超越数の共役が有界でないこと。Lib には p 進の版しか無い（同じ証明で出るはず）。
* `archNorm_eq_sup_roots`：Aut ℂ が最小多項式の根に推移的に働くこと（`exists_ringEquiv_extend`）。
* `heightLe_iff_exists_heightWith_le`：EReal・ENNReal の対数の細部。筋は注釈に書いた。

well-defined であること
* 値は `ℝ≥0∞`。上限はいつも存在する。有界でない時は `⊤` で、「`≤ exp α`」は偽になる。
  実数の `⨆` は使わない（有界でない時に 0 になり、不等式が偽に真になるため）。
* 乗法的な大きさで持つ。対数にすると `H = 0`・`w ι = 0` で `log 0 = 0`（Lean の約束）が混ざる。
* `archNorm H < ⊤` は `H` が代数的なことと同値（数学として。Lean では片側が `sorry`）。
  代数的なら、上限は共役（有限個）の最大で、実現される。古典的な house に当たる。
* `localNorm p w` は、`ι` が非可算個あり、`w ι` が `ι` ごとに別の数でよいので、実現されるとは限らない。
  `w` が定数の代数的数なら、`p` の上の素点（有限個）での最大で、実現される。
-/
import New.Lattice.Heights

open scoped ENNReal
open Real Finset

namespace New

/-- (a) 無限素点での大きさ：すべての `σ ∈ Aut ℂ` についての `‖σ H‖` の上限。 -/
noncomputable def archNorm (H : ℂ) : ℝ≥0∞ := ⨆ σ : ℂ ≃+* ℂ, ‖σ H‖ₑ

/-- (b) `p` での大きさ：`p` の上のすべての `ι` についての `‖ι (w ι)‖` の上限。 -/
noncomputable def localNorm (p : ℕ) (w : PrimePadicIso → ℂ) : ℝ≥0∞ :=
  ⨆ (ι : PrimePadicIso) (_ : (ι.prime : ℕ) = p), ‖ι.iso (w ι)‖ₑ

/-- 「量 ≤」は、いまの「すべての σ で」の形と同じ。存在は含まない。 -/
lemma archNorm_le_iff {H : ℂ} {α : ℝ} :
    archNorm H ≤ ENNReal.ofReal (exp α) ↔ ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α := by
  simp [archNorm, iSup_le_iff, enorm_le_iff_norm_le]  -- 未確認

/-- 「量 ≤」は、「p の上のすべての ι で一様に」を含む。 -/
lemma localNorm_le_iff {p : ℕ} {w : PrimePadicIso → ℂ} {e : ℝ} :
    localNorm p w ≤ ENNReal.ofReal (exp e) ↔
      ∀ ι : PrimePadicIso, (ι.prime : ℕ) = p → ‖ι.iso (w ι)‖ ≤ exp e := by
  simp [localNorm, iSup_le_iff, enorm_le_iff_norm_le]  -- 未確認

/-! ### 合成：積は劣乗法的（不等式）、冪は等式 -/

lemma archNorm_mul_le (H H' : ℂ) : archNorm (H * H') ≤ archNorm H * archNorm H' := by
  refine iSup_le fun σ ↦ ?_
  rw [map_mul, enorm_mul]
  exact mul_le_mul' (le_iSup (fun σ : ℂ ≃+* ℂ ↦ ‖σ H‖ₑ) σ) (le_iSup (fun σ : ℂ ≃+* ℂ ↦ ‖σ H'‖ₑ) σ)

lemma archNorm_pow (H : ℂ) (n : ℕ) : archNorm (H ^ n) = archNorm H ^ n := by
  -- `x ↦ x ^ n` は `ℝ≥0∞` の上で単調・連続なので、上限と交換する。
  sorry

lemma localNorm_mul_le (p : ℕ) (w w' : PrimePadicIso → ℂ) :
    localNorm p (w * w') ≤ localNorm p w * localNorm p w' := by
  refine iSup₂_le fun ι hι ↦ ?_
  rw [Pi.mul_apply, map_mul, enorm_mul]
  exact mul_le_mul' (le_iSup₂ (f := fun ι (_ : (ι.prime : ℕ) = p) ↦ ‖ι.iso (w ι)‖ₑ) ι hι)
    (le_iSup₂ (f := fun ι (_ : (ι.prime : ℕ) = p) ↦ ‖ι.iso (w' ι)‖ₑ) ι hι)

/-- `p` と素な自然数の有理数乗を掛けても、`p` での大きさは変わらない（いまの `rpow_mul`）。 -/
lemma localNorm_rpow_mul {p : ℕ} (w : PrimePadicIso → ℂ) {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    localNorm p (fun ι ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * w ι) = localNorm p w := by
  -- `HeightLe.rpow_mul` の証明の `h_unit`（`‖ι (N ^ e)‖ = 1`）をそのまま使う。
  sorry

/-! ### 有限になる条件、実現されること -/

/-- 無限素点での大きさが有限なのは、`H` が代数的な時、その時に限る。 -/
lemma archNorm_lt_top_iff {H : ℂ} : archNorm H < ⊤ ↔ IsAlgebraic ℚ H := by
  -- (←) `σ H` は `minpoly ℚ H` の根。根は有限個。
  -- (→) 超越数は、`exists_ringEquiv_extend`（`F = ℂ`）で、ノルムがいくらでも大きい超越数に送れる。
  --     Lib にあるのは p 進の版 `isAlgebraic_of_norm_complexToCp_le` だけ。
  sorry

/-- 代数的なら、上限は最小多項式の複素数の根の絶対値の最大（house）で、実現される。 -/
lemma archNorm_eq_sup_roots {H : ℂ} (hH : IsAlgebraic ℚ H) :
    archNorm H = ((minpoly ℚ H).aroots ℂ).toFinset.sup fun x ↦ ‖x‖ₑ := by
  sorry

/-! ### 乗数を名指しした高さ、いまの述語との関係 -/

/-- 乗数 `H` を名指しした、族 `y` の高さ。素数についての和は、有限和の上限。
`EReal` で持つ（`archNorm H = ⊤`、和が発散、のどちらでも `⊤`）。 -/
noncomputable def heightWith (H : ℂ) (y : PrimePadicIso → ℂ) : EReal :=
  (ENNReal.log (archNorm H)) +
    ⨆ T : Finset Nat.Primes, ∑ p ∈ T, max 0 (ENNReal.log (localNorm p fun ι ↦ H * y ι))

/-- いまの述語は「ある `H ≠ 0` で、名指しした高さが `c` 以下」。
`H` についての下限は `-∞` になりうる（例：`y ι = ι.prime`、`H = 1 / N`、`N` は平方因子の無い自然数。
`archNorm H = 1 / N`、`localNorm p (H * y) ≤ 1`。だから `heightWith H y = - log N`）。
族そのものの高さ（`H` についての下限）は量にならない。`H` を名指しすれば量になる。 -/
lemma heightLe_iff_exists_heightWith_le {c : ℝ} {y : PrimePadicIso → ℂ} :
    HeightLe c y ↔ ∃ H : ℂ, H ≠ 0 ∧ heightWith H y ≤ c := by
  -- (→) `α`、`h p ≥ 0` から、`log archNorm H ≤ α`、`log⁺ localNorm p ≤ h p * log p`。
  -- (←) `α := log archNorm H`（`≤ c` なので有限）、`h p := log⁺ localNorm p / log p` と置く。
  sorry

end New
