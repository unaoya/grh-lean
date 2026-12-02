/-
案（調査 2）：余長を量として定義する。付値環 𝒪（離散でなくてよい）の上の、有限階数の自由な
加群（格子）M と、部分加群 N について

  colen(M, N) := v(det g)      （M ∩ N = g · M、g は M の基底についての行列）

M ∩ N が M と同じ階数の自由加群（M の中の格子）の時だけ定義する。

* コンパイルしていない。別の担当が書く時の材料。主張の形を決めるためのもので、証明は無い。
* 依存する既存の宣言（grh-snapshot）：
  - `New.ColengthDvd`、`.of_le`、`.of_dvd`、`.trans`、`.comap`、`.map`、`.comp`、
    `New.IsOntoUpToColength`、`.prod`、`New.ColengthDvd.of_det_dvd`、`.relLength_le`
      （New/Lattice/Colength.lean:39-293）
  - `New.IsValuationPair.smith_normal_form`（Lib/General/LinearAlgebra/IntegralLattices.lean:297）
  - `New.Columns.range_sourceFormOfValues`（New/AutomorphicForm/HeckeEdgeCoordinates.lean）：
      `D.IntegralSourceForm` は 𝒪^(類 × WeylIndex) の同型な像（自由、階数 = 次元）
  - ClaimB.lean（案）：有限生成でねじれのない加群は自由
* `sorry` の所と理由：全部。数学の議論（報告の 6 節）はあるが、Lean で書いていない。
  とくに `colengthDvd_iff_colen_le` の ⇐ は、`ColengthDvd.of_det_dvd` と `.map` で出るはず。

## 仮定と、well-defined であること

* M は有限階数 d の自由な 𝒪 加群（基底 e）。N' := M ∩ N が階数 d の自由加群（基底 f）。
  f = g e（g ∈ M_d(𝒪)、det g ≠ 0）と書いて colen := v(det g)。
* 基底によらない：e、f を取り替えると g は GL_d(𝒪) の元を左右から掛けたものに替わり、
  det g は単数倍。v(det g) は変わらない。
* 値：値群の 0 以上の元。𝒪_ι では ℚ_{≥0}。Lean では、‖ι (det g)‖ ∈ (0, 1] を持つか、
  その −log_p（実数）を持つ。
* N ≤ M でない時：M ∩ N で測る（いまの `ColengthDvd` も `relLength_le` も、そうなっている）。
* 有限生成でない時・階数が落ちる時：定義しない。次の時は M ∩ N は格子になる（報告の 6 節）：
  (a) N が有限生成で、p^k M ≤ N ≤ M（N = Y M + p^k M など）。
  (b) N = f⁻¹(Λ)、f は ℂ 線形、Λ は行き先の空間の格子（張る、有限生成）。N 自身は ker f を
      含むので格子でないが、M ∩ N は格子。
  ならない例：N が無限個の格子の共通部分（𝒯_ι = `integralVectors` の引き戻し）。
* 離散付値環の上では colen(M, N) · length(𝒪/ϖ) = `relLength M N`（長さ）。
  𝒪_ι の上では、長さは無限大になるので（𝒪/p の長さが無限）、長さでは測れない。
-/
import New.Lattice.Colength

noncomputable section

namespace New

open Matrix

variable {O V : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [AddCommGroup V] [Module O V]

/-- M の中の格子 N' ≤ M の、M の中での「指数の元」：det g を、単数倍を除いて。
定義は基底を選ぶ（`Classical.choice`）が、`Associated` の類は基底によらない。 -/
def latticeIndexElt {d : Type*} [Fintype d] [DecidableEq d]
    (M N' : Submodule O V) (e : Module.Basis d O M) (f : Module.Basis d O N') (h : N' ≤ M) : O :=
  (Matrix.of fun i j ↦ e.repr (Submodule.inclusion h (f i)) j).det

/-- 基底によらない。 -/
lemma latticeIndexElt_associated {d : Type*} [Fintype d] [DecidableEq d]
    {M N' : Submodule O V} (e e' : Module.Basis d O M) (f f' : Module.Basis d O N') (h : N' ≤ M) :
    Associated (latticeIndexElt M N' e f h) (latticeIndexElt M N' e' f' h) := by
  sorry

/-- 述語との関係（ちょうど同値）。M が階数 d の自由加群、M ∩ N も階数 d の自由加群なら
`ColengthDvd M N z` ⟺ （M ∩ N の M の中での指数の元）∣ z。
だから、いまの述語は「colen(M, N) ≤ v(z)」という量の不等式そのもの。 -/
lemma colengthDvd_iff_latticeIndexElt_dvd {d : Type*} [Fintype d] [DecidableEq d]
    {M N : Submodule O V} (e : Module.Basis d O M) (f : Module.Basis d O (M ⊓ N : Submodule O V))
    (z : O) :
    ColengthDvd M N z ↔ latticeIndexElt M (M ⊓ N) e f inf_le_left ∣ z := by
  -- ⇒：族 Φ := e（M の基底）に述語を当てる。m e ⊂ M ∩ N なので m = c g（c は整）。
  --     det g ∣ det m ∣ z。
  -- ⇐：`ColengthDvd.of_det_dvd`（A := gᵀ の類）を、座標 𝒪^d ≃ M で `.map` する。
  sorry

/-! ### 規則（量の形）。colen(M, N) を c(M, N) と書く。どれも、両辺が定義される時。

* `of_le`    ：M ≤ N ⟹ c(M, N) = 0。
* `trans`    ：c(M, P) ≤ c(M, N) + c(N, P)。N ≤ M、P ≤ N なら等号（指数の乗法性）。
* `comap`    ：f : U → V、M' ≤ f⁻¹ M、{x ∈ M' | f x ∈ N} ≤ N' ⟹ c(M', N') ≤ c(M, N)。
               M' = f⁻¹ M ∩ (格子)、f が単射、N' = f⁻¹ N なら等号とは限らない（部分商）。
* `map`      ：M' ≤ f M + N'、f N ≤ N' ⟹ c(M', N') ≤ c(M, N)。
* `comp`     ：f M ≤ M ⟹ c(M, f N + a M) ≤ c(M, f M + a M) + c(M, N + a M)。
* `IsOntoUpToColength p M n y c`：y M ≤ M ∧ ⌈c(M, y M + p^n M)⌉ ≤ c。
               c(M, y M + p^n M) = ∑_i min(v(d_i), n·v(p))（d_i は y の M での単因子）。
* `prod`     ：c(M, y y' M + p^n M) ≤ c(M, y M + p^n M) + c(M, y' M + p^n M)。
* `of_det_dvd`：c(𝒪^d, A 𝒪^d) = v(det A)（det A ≠ 0 の時、等号）。
* `relLength_le`：離散付値環では relLength M N = c(M, N)（v を正規化して）。等号。
* `indexAtLe_of_colengthDvd`：y が M の中の一次独立な族なら
               ind_Λ(y) ≤ c(M, Λ) + ind_M(y) ≤ c(M, Λ)（ind_M(y) ≤ 0）。
* `indexAtLe_card_mul`／`sumElim`：ind(y ⊔ y') ≤ ind(y) + ind(y')（y ⊔ y' が一次独立の時）。
* `signedIndexAtLe_of_zpow_smul`：ind(c • y) = ind(y) − n · v(c)（等式）。
-/

end New
