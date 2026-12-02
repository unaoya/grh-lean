module

public import New.Lattice.Heights

/-!
# 案：高さを二つの量に分ける（調査 1、定理 C の側）

何の案か：`HeightLe`（乗数 `H`、`α`、`h` の存在）を、名指しした数についての二つの量に分ける。
* `New.archSize H`：一つの複素数 `H` の、無限素点での大きさ `sup_σ |σ H|`（`σ` は `ℂ` の自己同型全部）。
* `New.sizeAt p w`：族 `w` の、`p` の上での大きさ `sup_{ι ∣ p} |ι (w ι)|_p`。
* `New.nonneg_of_two_faces`：積公式。一つの数 `W` が、`ι` ごとに `W = X ι * T ι` と分かれる時の形。
  `HeightLe.neg_le_of_norm_map_le_mul_of_local_norm_le` の代わりで、`HeightLe` を使わない。

依存する既存の宣言：`New.PrimePadicIso`、`New.HeightLe`、
`New.HeightLe.nonneg_of_norm_le_of_sum_mul_log_le`（`New/Lattice/Heights.lean`）、
`New.isAlgebraic_of_norm_complexToCp_le`（`Lib/General/NumberTheory/PadicLimitsValuation.lean`）。

**コンパイルしていない。**`sorry` の所と理由は、各補題の注釈に書いた。

## 定義の仮定と well-defined

* 値は `ℝ≥0∞`。上限が有界でなくても定義される（`ℝ` の `⨆` は、有界でないと `0` になるので使わない）。
* `archSize H < ⊤` は `H` が `ℚ` の上で代数的な時（共役は有限個で、上限は最大として実現される）。
  超越的なら `⊤`（自己同型で、いくらでも大きい超越数に送れる）。`H = 0` なら `0`。
* `sizeAt p w` は、定数の族 `w ι = x` なら、`x` が代数的な時に有限で、最大として実現される。
  `x` の最小多項式の `p` でのニュートン多角形の傾きの最大に当たる。
  族が `ι` で本当に変わる時（ひねった数）は、有界でも、上限が実現されるとは限らない。
  使う側は上からの評価しか要らないので、困らない。
* どちらも存在を含まない。`sizeAt p w ≤ r` は「`p` の上のすべての `ι` で `‖ι (w ι)‖ ≤ r`」と同値
  （`iSup_le_iff`）。「`p` の上のすべての `ι` で一様」は、上限の中に入っている。
* 対数は取らない。`log 0`、`-∞ + ∞` を避けるため。対数にするのは、積公式の補題の中の一度だけ。
-/

@[expose] public section

open Real Finset
open scoped ENNReal

namespace New

/-- 複素数 `H` の、無限素点での大きさ：`ℂ` のすべての自己同型 `σ` についての `|σ H|` の上限。 -/
noncomputable def archSize (H : ℂ) : ℝ≥0∞ := ⨆ σ : ℂ ≃+* ℂ, ‖σ H‖ₑ

/-- 族 `w` の、素数 `p` の上での大きさ：`ι.prime = p` であるすべての `ι` についての
`|ι (w ι)|_p` の上限。 -/
noncomputable def sizeAt (p : ℕ) (w : PrimePadicIso → ℂ) : ℝ≥0∞ :=
  ⨆ ι : PrimePadicIso, ⨆ _ : (ι.prime : ℕ) = p, ‖ι.iso (w ι)‖ₑ

/-- 「量 ≤ 数」は、すべての `σ` についての不等式と同じ。
証明は `iSup_le_iff` と `ofReal_norm_eq_enorm`。細部は確かめていない。 -/
lemma archSize_le_ofReal_iff {H : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    archSize H ≤ ENNReal.ofReal r ↔ ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ r := by
  simp only [archSize, iSup_le_iff, ← ofReal_norm_eq_enorm]
  exact forall_congr' fun σ ↦ ENNReal.ofReal_le_ofReal_iff hr

/-- 「量 ≤ 数」は、`p` の上のすべての `ι` についての不等式と同じ。 -/
lemma sizeAt_le_ofReal_iff {p : ℕ} {w : PrimePadicIso → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    sizeAt p w ≤ ENNReal.ofReal r ↔
      ∀ ι : PrimePadicIso, (ι.prime : ℕ) = p → ‖ι.iso (w ι)‖ ≤ r := by
  simp only [sizeAt, iSup_le_iff, ← ofReal_norm_eq_enorm]
  exact forall_congr' fun ι ↦ forall_congr' fun _ ↦ ENNReal.ofReal_le_ofReal_iff hr

/-- 積。`HeightLe.mul` の無限素点の部分に当たる。 -/
lemma archSize_mul_le (H H' : ℂ) : archSize (H * H') ≤ archSize H * archSize H' := by
  refine iSup_le fun σ ↦ ?_
  rw [map_mul, enorm_mul]
  exact mul_le_mul' (le_iSup (fun σ : ℂ ≃+* ℂ ↦ ‖σ H‖ₑ) σ) (le_iSup (fun σ : ℂ ≃+* ℂ ↦ ‖σ H'‖ₑ) σ)

/-- 積。`HeightLe.mul` の有限素点の部分に当たる。 -/
lemma sizeAt_mul_le (p : ℕ) (w w' : PrimePadicIso → ℂ) :
    sizeAt p (w * w') ≤ sizeAt p w * sizeAt p w' := by
  refine iSup₂_le fun ι hι ↦ ?_
  rw [Pi.mul_apply, map_mul, enorm_mul]
  exact mul_le_mul' (le_iSup₂_of_le ι hι le_rfl) (le_iSup₂_of_le ι hι le_rfl)

/-- 冪。 -/
lemma archSize_pow_le (H : ℂ) (n : ℕ) : archSize (H ^ n) ≤ archSize H ^ n := by
  sorry -- `archSize_mul_le` の帰納法。実は等式（`‖σ (H ^ n)‖ = ‖σ H‖ ^ n`）。

/-- `p` と素な自然数の有理数乗を掛けても、`p` の上の大きさは変わらない。`HeightLe.rpow_mul` の中身。 -/
lemma sizeAt_rpow_mul {p : ℕ} (w : PrimePadicIso → ℂ) {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    sizeAt p (fun ι ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * w ι) = sizeAt p w := by
  sorry -- `HeightLe.rpow_mul` の証明の `h_unit`（`‖ι (N ^ e)‖ = 1`）を `ι` ごとに使う。

/-- 代数的な数の、無限素点での大きさは有限。 -/
lemma archSize_lt_top {H : ℂ} (h_alg : IsAlgebraic ℚ H) : archSize H < ⊤ := by
  sorry -- `σ H` は `H` の最小多項式の根で、有限個。Lean の細部は書いていない。

/-- 定数の族の、一つの素数の上での大きさが有限なら、その数は代数的。
`isAlgebraic_of_norm_complexToCp_le` の言い換え。積公式の補題は、これで代数性を出す。 -/
lemma isAlgebraic_of_sizeAt_lt_top {p : ℕ} (hp : p.Prime) {x : ℂ}
    (h : sizeAt p (fun _ ↦ x) < ⊤) : IsAlgebraic ℚ x := by
  sorry -- `sizeAt` の上限が `c < ⊤` なら、すべての `ι ∣ p` で `‖ι x‖ ≤ c.toReal`。Lib の補題に渡す。

/-- いまの述語との関係：`HeightLe c y` は、「ある `H ≠ 0` について、二つの量の評価の和が `c` 以下」。
存在に残るのは `H` と、評価の数 `α`、`h` だけ。 -/
lemma heightLe_iff {c : ℝ} {y : PrimePadicIso → ℂ} :
    HeightLe c y ↔ ∃ (H : ℂ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧ (∀ p, 0 ≤ h p) ∧
      archSize H ≤ ENNReal.ofReal (exp α) ∧
      (∀ p : ℕ, p.Prime → sizeAt p (fun ι ↦ H * y ι) ≤ ENNReal.ofReal ((p : ℝ) ^ h p)) ∧
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → α + ∑ p ∈ T, h p * log p ≤ c := by
  sorry -- 定義を開いて、上の二つの `iff` で書き換えるだけ。

/-- **積公式、二つの顔の形。**`0` でない数 `W` が、すべての `σ` で `|σ W| ≤ exp a`、
`ι` ごとに `W = X ι * T ι` と分かれ、`|ι (X ι)| ≤ p ^ e p`、`|ι (T ι)| ≤ p ^ t p` なら、
`S` を含む素数の有限集合 `U` についての `a + ∑ (e p + t p) log p` の上界 `c` は `0` 以上。

`HeightLe.neg_le_of_norm_map_le_mul_of_local_norm_le` の代わり。乗数 `H` は `W` の中に入れてある。
素数についての和は、ここで一度だけ取る。代数性は、下の補題が `p = 2` の評価から出す。 -/
lemma nonneg_of_two_faces {W : ℂ} (hW : W ≠ 0) {a c : ℝ}
    (h_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ W‖ ≤ exp a)
    {X T : PrimePadicIso → ℂ} (h_faces : ∀ ι : PrimePadicIso, W = X ι * T ι)
    {e t : ℕ → ℝ}
    (hX : ∀ ι : PrimePadicIso, ‖ι.iso (X ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (hT : ∀ ι : PrimePadicIso, ‖ι.iso (T ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ t ι.prime)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      a + ∑ p ∈ U, (e p + t p) * log p ≤ c) : 0 ≤ c := by
  refine HeightLe.nonneg_of_norm_le_of_sum_mul_log_le (H := W) (α := a) (e := e + t) S hS hW
    h_arch (fun ι ↦ ?_) fun U hU hSU ↦ by simpa using h_sum U hU hSU
  rw [h_faces ι, map_mul, norm_mul, Pi.add_apply, rpow_add (mod_cast ι.prime.prop.pos)]
  exact mul_le_mul (hX ι) (hT ι) (norm_nonneg _) (by positivity)

/-- **積公式、量だけの形**（参考。いまの証明には要らない）。`0` でない代数的数 `w` について、
無限素点での大きさと、すべての素数の上での大きさの積は `1` 以上。
有限個の素数を除いて `sizeAt p (fun _ ↦ w) = 1` なので、積は有限積。 -/
lemma one_le_archSize_mul_finprod_sizeAt {w : ℂ} (hw : w ≠ 0) (h_alg : IsAlgebraic ℚ w) :
    1 ≤ archSize w * ∏ᶠ p : Nat.Primes, sizeAt p (fun _ ↦ w) := by
  sorry -- `nonneg_of_norm_le_of_sum_mul_log_le` の証明（`ℚ` へのノルムと `log_product_formula`）を、
        -- 上限が実現されること（共役は有限個）と合わせる。台が有限なことの証明が要る。書いていない。

end New
