# 読むページ：主不等式からリーマン予想まで（grh 版）

書いたのは Claude、2026-11-27。主張は Lean のソースの文面と docstring から写し、場所を添えた。「解釈」と書いた所は推測を含む。証明の細部（各行の計算）は読んでいない。対象は `grh/src`（コミット 72fead1）。

## 記号

- 法 `q₀`（18480 の倍数）と素数 `d ≡ q₀/2 − 1 (mod q₀)`（`Parameters`）。K = ℚ(√−d)。
- **誤差項** `primeRemainder d q x` ＝ R_q(x) ＝ Σ_{n≤x} λ(n)(1/n − 1/x) − log x / φ(q) − c_q。
  λ(n) = Λ(n)(1 − (n/d))（n ≡ 1 mod q のとき。ほかは 0）、(·/d) はルジャンドル記号、c_q は R_q(x) → 0 となる定数（`Reduction/OneSidedBound.lean` 冒頭）。
  - 係数 1 − (n/d) は 0（K で分解する素数）か 2（分解しない素数）で、**非負**。後の Landau の補題はこの非負性を使う（解釈）。
- **許容データ** `D : Data P`：スケール x ≪ x₁ ≪ b（`(log b)^100 ≤ x`、`x^10⁶ ≤ x₁`、`x₁^10⁶ ≤ b`）、持ち上げの数 m ∈ [√x, 2√x]、CM 体 E の無限素点の集合 Φ_a（a-places）・Φ_b（b-places）、a = x b、f = E の無限素点の数。

## 流れ（下から上へ）

| 段 | 宣言（場所） | 主張 |
|---:|---|---|
| 1 | `New.star_inequality`（`Reduction/MainInequality.lean:87`） | m · rem ≤ f · a · (log b)⁵。rem ＝ `totalRemainder` ＝ Σ_{τ∈Φ_a}（primeSum(a, τ) − mainPrimeSum）。**主不等式**（A・B・C から） |
| 2 | `Data.totalRemainder_eq`（`Reduction/PrimeSums.lean:177`） | rem ＝ a·（#Φ_b·（R_{q₀}(x) − R_{q₀}(x₁)）＋ #Φ_a·R₁(x₁)）。a-places での素数の和を、二つの切り口 x、x₁ での誤差項に組み直す |
| 3 | `Data.primeRemainder_le`（`OneSidedBound.lean:33`） | R_{q₀}(x) ≤ φ(q₀)(log b)⁶/m ＋ \|R_{q₀}(x₁)\| ＋ log b·\|R₁(x₁)\|。段 1 を m·a·#Φ_b で割り、f = φ(q₀)·#Φ_a、#Φ_a ≤ #Φ_b·log b を使う |
| 4 | `eventually_exists_data_scales`（`OneSidedBound.lean:74`） | 0 < ε < 1/100 のとき、十分大きいどの整数 x にも、D.x = x、log b ≤ 2x^ε、√x ≤ m、x^(ε/12) ≤ log x₁ の許容データが在る（`eventually_exists_data`、`Reduction/Data/Existence.lean`） |
| 5 | `eventually_abs_primeRemainder_exp_le`（`OneSidedBound.lean:95`） | 十分大きい x と l ≥ x^(ε/12) で \|R_{q₀}(e^l)\|, \|R₁(e^l)\| ≤ x⁻²。素数定理 `eventually_abs_primeRemainder_le`（\|R_q(y)\| ≤ (log y)^(−B)、`Reduction/Zeros/PrimeNumberTheorem.lean:217`）を、とても大きい x₁ で使う |
| 6 | `eventually_primeRemainder_natCast_le`（`OneSidedBound.lean:125`） | 十分大きい整数 x で R_{q₀}(x) ≤ (64φ(q₀)＋3)·x^(−1/2＋6ε)。段 3 に段 4・5 を入れる：(log b)⁶/m ≤ (2x^ε)⁶/√x |
| 7 | `eventually_primeRemainder_le_rpow`（`OneSidedBound.lean:200`） | **片側の評価**：十分大きい実数 y で R(y) ≤ y^(−1/2＋ε)。整数から実数へは R(y) − R(⌊y⌋) ≤ 26/y |
| 8 | `New.LFunction_ne_zero_of_primeRemainder_le`（`Reduction/Zeros/Criterion.lean`） | **片側の判定法**：q₀ は 8 の倍数、d₀ ≡ 7 (mod 8) は q₀ と素、β > 1/2。d ≡ d₀ (mod q₀) のどの素数 d でも R ≤ x^(β−1) なら、q₀ を法とするどの指標 ψ と、Re ρ > β、ρ ≠ 1 のどの ρ でも L(ρ, ψ) ≠ 0 |
| 9 | `New.grh`（`OneSidedBound.lean:239`） | Re ρ > 1/2 で L(ρ, χ) ≠ 0（主指標の ρ = 1 を除く） |
| 10 | `New.zeros_on_line`、`New.zeta_zeros_on_line`（`Main.lean:28, 47`）、`src/Main.lean` | 関数等式で、零点が臨界線の上にあることと、リーマン予想 |

## 段 8（片側の判定法）の中身

証明（`Criterion.lean`）は四つの段：

1. **d を選ぶ**：`exists_entireL_quadTwist_ne_zero`（`Lib/Analytic/QuadraticTwist.lean:796`）で、類 d₀ の素数 d のうち、ひねった L 関数 L(s, χ·(·/d))（χ は q₀ を法とする指標の全部）が β ≤ Re s、|Im s| ≤ |Im ρ| で消えないものを選ぶ。docstring：悪い素数の数の評価（ポリヤ–ヴィノグラードフによる零点密度）を、類の上の Σ log p / p の発散（ディリクレ）と戦わせる。算術級数の素数定理は要らない。
2. **留数の形**：`isPolar_primeRemainder` で、v ↦ R(e^v) のラプラス変換は Re s > 0 で有理型に延び、極は高々一位（`IsPolar`）。段 1 の d では、Re s > β、|Im s| ≤ |Im ρ| での留数は r(s) = n(s) / (φ(q₀)·s·(1 − s))、n(s) = Σ_χ（`entireL χ` の s での零点の位数）。ひねった側の零点は段 1 で除いてあるので現れない。
3. **符号**：実数 x > β で Re r(x) ≥ 0（x ≤ 1 なら x(1 − x) ≥ 0、x ≥ 1 には零点が無い）。
4. **Landau の補題** `IsPolar.landau`（`Lib/Analytic/Landau.lean:217`）：実軸の上で留数が非負、かつ E(v) ≤ e^((β−1)v)（片側の評価）なら、Re ρ > β で r(ρ) = 0。よって n(ρ) = 0、どの `entireL χ` も ρ で消えない。

解釈：λ(n) の母関数は、(1/φ(q₀))·Σ_χ（−L′/L(s, χ) ＋ L′/L(s, χ·(·/d))）の形になり、L(s, χ) の零点は正の留数、ひねった L の零点は負の留数を与える。ひねった側の零点を d の選び方で除くと、留数が全部同じ符号になり、Landau の型の議論（係数が非負のディリクレ級数の右に極が無い）が使える。1/(s(1 − s)) は重み (1/n − 1/x) から来る。

## 段 9（`New.grh`）の中身

- ρ = 1 はディリクレの定理（`LFunction_ne_zero_of_one_le_re`）。
- 1/2 < β < Re ρ の β を取る。法を q₀ = 18480·q に上げ、d₀ = 9240·q − 1（＝ q₀/2 − 1）とする。
- d ≡ d₀ (mod q₀) の素数 d ごとに、段 7 を ε = β − 1/2 で使う（β − 1 = −1/2 ＋ ε）。
- 段 8 で、q₀ に上げた指標の L(ρ) ≠ 0。上げた L は、元の L(s, χ) に有限個の因子 1 − χ(p)p^(−s) を掛けたもの（`LFunction_changeLevel`）なので、L(ρ, χ) ≠ 0。

## 要点

- 主不等式の誤差の節約 1/m ≈ x^(−1/2) が、片側の評価の指数 −1/2 になる（段 3・6）。これが Re s > 1/2 に対応する。
- 二つの切り口 x と x₁ を使う：段 2 で、主不等式は R(x) を R(x₁) と比べる形になる。x₁ はとても大きく取り、そこでは素数定理で R がほぼ 0（段 5）。
- 判定法（段 8）は、一つの d ではなく、類 d₀ のどの素数 d でも評価が成り立つことを仮定する。d の選び方で、ひねった L の零点を避けるため。

## compact 版との違い（別の議論の例）

- compact（`New/Main.lean` の `eventually_primeError_le_rpow`）は、段 5 の素数定理の代わりに、`IsPolar.exists_window_sub_mul_le`（`New/Endgame/OneSidedCriterion.lean`）で、log x₁ を窓 [t, t²] の中で R_{N₀} − c·R₁ ≤ e^(−t) となる点に動かす。grh は素数定理（タウバー型、またはジーゲル–ウォルフィッツ）で x₁ での誤差を直接小さくする。
- compact は段 2〜6 を一つの補題にまとめている。grh は段ごとに名前の付いた補題に分けている。

## 分からない所・確かめていない所

- `isPolar_primeRemainder` の留数の式の導き方（母関数の計算）は読んでいない。
- `eventually_exists_data`（許容データの存在）の中身：素数・体・場所の選び方。
- 素数定理 `eventually_abs_primeRemainder_le` の証明（タウバー型）の中身。
- Landau の補題の証明（測度のラプラス変換の収束座標の議論、と docstring にある）。
