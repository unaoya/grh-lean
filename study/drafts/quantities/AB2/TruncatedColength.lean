/-
案（量への書き換え、定理 A・B の側、調査 2）：`IsOntoUpToColength` を量にする。道 (ウ)。

成分が整な正方行列 `A`（`d × d`）と `a ∈ 𝒪` について

  T(A; a) := N([A | a·1])   （`d × (d ⊕ d)` の行列の、`d` 次の小行列式の絶対値の最大。MinorNorm.lean）
  τ(A; a) := -log_p T(A; a)

読み方（数学。自分の議論で、Lean には無い）：
  (1) `[A | a·1]` の `d` 次の小行列式は、符号を除いて「`A` の `k` 次の小行列式 × a^(d-k)」。だから
        T(A; a) = max_{k ≤ d} max_{Δ : A の k 次の小行列式} ‖Δ‖ · ‖a‖^(d-k)。
  (2) `A = g · diag(d_i) · g'`（スミス標準形）なら
        τ(A; a) = ∑_i min(v(d_i), v(a))。
      「単因子の付値を v(a) で切り詰めた和」。
  (3) 最大の小行列式を与える `d` 本の列を並べた行列を `B` とすると、`B 𝒪^d = A 𝒪^d + a 𝒪^d`
      （クラメル：ほかの列は `B` の列の整な結合）。だから、この加群は基底 `B` を持つ自由な格子で、
        余長（𝒪^d の中での）= v(det B) = τ(A; a)。
      「有限生成でねじれが無ければ自由」という一般論は要らない。
  (4) 述語との関係：`ColengthDvd ⊤ (A 𝒪^d + a 𝒪^d) z ⟺ τ(A; a) ≤ v(z)`。
      だから `IsOntoUpToColength p ⊤ n A c ⟺ A が整 ∧ ∃ l : ℕ、l ≤ c ∧ τ(A; p^n) ≤ l`。
      自然数 `l` は `p^l ∈ 𝒪` と書くためだけのもの。量にすれば要らず、`τ(A; p^n) ≤ c` になる
      （値群が ℚ なので、今の述語は `⌈τ⌉ ≤ c` で、ほんの少し強い。下流は実数の評価しか使わない）。
  (5) 積：`τ(A B; a) ≤ τ(A; a) + τ(B; a)`（`IsOntoUpToColength.prod`）。
      証明は今と同じ筋（族を運ぶ行列を二回取る）。小行列式の計算だけで出す道は、私には見えなかった
      （コーシー・ビネが与えるのは逆向きの `τ(A B; a) ≥ τ(A; a)`）。

* コンパイルしていない。
* 依存：MinorNorm.lean、CoordinateLattice.lean（案）、`New.IsOntoUpToColength`、`New.ColengthDvd`
  （New/Lattice/Colength.lean:108、:39）、`New.ColengthDvd.of_det_dvd`（同 :206）、
  `New.IsOntoUpToColength.prod`（同 :129）、`New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator`
  （New/ElementaryDivisors/ElementaryDivisorTheorem.lean:476）、
  `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`
  （New/AutomorphicForm/HeckeEdgeCoordinates.lean:367）、`New.Columns.range_sourceFormOfValues`（同 :327）。
* `sorry`：全部。主張の形を残すのが目的。証明の筋は注釈に書いた。

## 仮定と、well-defined であること
* `truncNorm` は、どの `A`、`a` にも定義される（有限の最大）。`a ≠ 0` なら `truncNorm ≥ ‖a‖^d > 0`。
* 自由な格子 `M` の自己準同型 `Y`（`Y M ⊂ M`）については、`M` の基底での行列で定義する。
  基底によらない：(4) の左辺が基底を含まないから（または、`GL_d(𝒪)` での共役と
  `minorNorm_mul_left`・`minorNorm_mul_right_le`）。
* 一般の付値整域 `O`（実数値の絶対値が無い。`ElementaryDivisors` の設定）では、量は値群の元になる。
  実数にせずに述べるなら、整除で書く：`∃ e : d → d ⊕ d, ((fromCols A (a • 1)).submatrix id e).det ∣ z`
  （有限の集合の上の存在で、「最小の小行列式が `z` を割る」と同じ）。下の `MinorDvd`。
-/
import New.Lattice.Colength
-- import MinorNorm、CoordinateLattice（案）

noncomputable section

namespace New

open Matrix Finset NNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### 実数値の絶対値がある場合（`𝒪_ι`） -/

/-- `[A | a·1]` の `d` 次の小行列式の最大。`p^(-τ(A; a))`。 -/
def truncNorm (ι : PrimePadicIso) (A : Matrix d d ℂ) (a : ℂ) : ℝ≥0 :=
  minorNorm ι (fromCols A (a • (1 : Matrix d d ℂ)))

variable {ι : PrimePadicIso}

/-- `T(A; a) ≥ ‖a‖^d`（右のブロックだけの小行列式）。 -/
lemma pow_le_truncNorm (A : Matrix d d ℂ) (a : ℂ) :
    ‖ι.iso a‖₊ ^ Fintype.card d ≤ truncNorm ι A a := by
  sorry

/-- `T(A; a) ≥ ‖det A‖`（左のブロックだけ）。`ColengthDvd.of_det_dvd` の量の形の半分。 -/
lemma nnnorm_det_le_truncNorm (A : Matrix d d ℂ) (a : ℂ) :
    ‖ι.iso A.det‖₊ ≤ truncNorm ι A a := by
  sorry

/-- (1)：`A` の `k` 次の小行列式 `Δ`（行 `I`、列 `K`）について `‖Δ‖ · ‖a‖^(d-k) ≤ T(A; a)`。
`A` の列 `K` と、`a·e_i`（`i ∉ I`）を並べた小行列式が、符号を除いて `Δ · a^(d-k)`。 -/
lemma nnnorm_minor_mul_pow_le_truncNorm (A : Matrix d d ℂ) (a : ℂ) {k : ℕ}
    (rows cols : Fin k ↪ d) :
    ‖ι.iso (A.submatrix rows cols).det‖₊ * ‖ι.iso a‖₊ ^ (Fintype.card d - k) ≤ truncNorm ι A a := by
  sorry

/-- (3)：`A` が整、`a ≠ 0` なら、`[A | a·1]` の `d` 本の列からなる `B` で、
`B 𝒪^d = A 𝒪^d + a 𝒪^d`、`‖det B‖ = T(A; a)` となるものがある。
（`MinorNorm.exists_mul_integral` を `[A | a·1]` に当てる。`u = B⁻¹`。`u [A | a·1]` が整なので、
`[A | a·1]` の列は全部 `B` の列の整な結合。） -/
lemma exists_basis_range_sup_smul {A : Matrix d d ℂ} {a : ℂ}
    (hA : ∀ i j, ‖ι.iso (A i j)‖ ≤ 1) (ha : a ≠ 0) (ha_int : ‖ι.iso a‖ ≤ 1) :
    ∃ e : d → d ⊕ d, let B := (fromCols A (a • (1 : Matrix d d ℂ))).submatrix id e
      ‖ι.iso B.det‖₊ = truncNorm ι A a ∧
      (∀ i j, ‖ι.iso ((B⁻¹ * A) i j)‖ ≤ 1) ∧ ∀ i j, ‖ι.iso ((a • B⁻¹) i j)‖ ≤ 1 := by
  sorry

/-- (5)：積。`A`、`A'` が整なら `T(A A'; a) ≥ T(A; a) · T(A'; a)`、
つまり `τ(A A'; a) ≤ τ(A; a) + τ(A'; a)`。
筋（今の `ColengthDvd.comp` と同じ）：`𝒪^d` の族 `φ` を、整な `u₁` で `A 𝒪^d + a 𝒪^d` へ運び
（費用 `τ(A; a)`）、`u₁ φ = A ψ + a χ` と書いて、`ψ` を整な `u₂` で `A' 𝒪^d + a 𝒪^d` へ運ぶ
（費用 `τ(A'; a)`）。`u₂ u₁ φ ∈ A A' 𝒪^d + a 𝒪^d`。これを基底 `φ = 1` に当てる。 -/
theorem truncNorm_mul_le {A A' : Matrix d d ℂ} (a : ℂ)
    (hA : ∀ i j, ‖ι.iso (A i j)‖ ≤ 1) (hA' : ∀ i j, ‖ι.iso (A' i j)‖ ≤ 1) :
    truncNorm ι A a * truncNorm ι A' a ≤ truncNorm ι (A * A') a := by
  sorry

/-- (4)：述語との橋。`O = ι.integers`、`M = ⊤ ⊂ 𝒪^d`。 -/
theorem isOntoUpToColength_top_iff {A : Matrix d d ι.integers} (n : ℕ) (c : ℝ) :
    IsOntoUpToColength (((ι.prime : ℕ) : ι.integers)) (⊤ : Submodule ι.integers (d → ι.integers)) n
        A.mulVecLin c ↔
      ∃ l : ℕ, (l : ℝ) ≤ c ∧
        ((ι.prime : ℕ) : ℝ) ^ (-(l : ℝ)) ≤
          truncNorm ι (A.map ι.integers.subtype) (((ι.prime : ℕ) : ℂ) ^ n) := by
  -- ⇒：述語を標準基底に当てる。`m` の行は `[A | p^n]` の列の整な結合なので、コーシー・ビネで
  --     `det m` は `d` 次の小行列式の整な結合。最大の小行列式の絶対値は `‖det m‖ ≥ p^(-l)` 以上。
  -- ⇐：`exists_basis_range_sup_smul` の `B` に `ColengthDvd.of_det_dvd` を当てる。
  sorry

/-! ### 一般の付値整域（`ElementaryDivisors` の設定） -/

/-- 実数を使わない形：`[A | a·1]` のある `d` 次の小行列式が `z` を割る。
付値整域では「最小の付値の小行列式が `z` を割る」と同じで、
`ColengthDvd ⊤ (A O^d + a O^d) z` と同値（`a ≠ 0` の時）。 -/
def MinorDvd {O : Type*} [CommRing O] (A : Matrix d d O) (a z : O) : Prop :=
  ∃ e : d → d ⊕ d, ((fromCols A (a • (1 : Matrix d d O))).submatrix id e).det ∣ z

theorem colengthDvd_range_sup_smul_top_iff {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    (A : Matrix d d O) {a : O} (ha : a ≠ 0) (z : O) :
    ColengthDvd (⊤ : Submodule O (d → O)) (LinearMap.range A.mulVecLin ⊔ a • ⊤) z ↔
      MinorDvd A a z := by
  sorry

/-! ### 主張の形（今の宣言を、量で述べ直したもの）

今：`New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator`
```
IsOntoUpToColength (T.p : O) ⊤ m (T.edgeHeckeOperator n (Equiv.refl _) 𝓔)
  ((divisorConstant N T.P k n r + 2 * (N * T.multinomialExponent k : ℝ) + θ * m) * (#X * #(Exp × H)))
```
量の形（一般の `O`）：
```
∃ l : ℕ, (l : ℝ) ≤ (c_div + 2 N c₀ + θ m) * (#X * #(Exp × H)) ∧
  MinorDvd (edgeHeckeMatrix T n 𝓔) ((T.p : O) ^ m) ((T.p : O) ^ l)
```
量の形（`O = embValRing`、実数値）：`τ(edgeHeckeMatrix; p^m) ≤ (c_div + 2 N c₀ + θ m) · 階数`、つまり
```
(p : ℝ) ^ (-((c_div + 2 N c₀ + θ m) * (#X * #(Exp × H)))) ≤ truncNorm ι (edgeHeckeMatrix …) (p ^ m)
```
言葉で：「辺のヘッケ作用素の単因子 `d_i` について `∑_i min(v_p(d_i), m) ≤ (c_div + 2 N c₀ + θ m) · 階数`」。

今：`New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`
```
IsOntoUpToColength ↑p D.IntegralSourceForm (D.collisionExponent p)
  (hΛ.scaledHeckeOperatorProduct ^ D.m) (D.loss p * finrank ℂ D.SourceForm)
```
量の形：`Y := hΛ.scaledHeckeOperatorProduct ^ D.m` の、整な代表での値の座標
（`sourceFormOfValues`。`range_sourceFormOfValues` で `IntegralSourceForm ≅ 𝒪^(類 × WeylIndex)`）
での行列 `[Y]` について
```
(p : ℝ) ^ (-(D.loss p * finrank ℂ D.SourceForm)) ≤ truncNorm ι [Y] (p ^ D.collisionExponent p)
```
言葉で：「`Y_Λ^m` の単因子の付値を `j_p` で切り詰めた和は `loss_p · dim` 以下」。
-/

end New
