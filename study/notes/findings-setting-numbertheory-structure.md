# 設定（Setting）と数論（NumberTheory）の構造と配置：下調べ

対象は `grh-snapshot/src`（印 snap-20261202-10）の二つのフォルダです。
- `New/Setting`：10 ファイル、1,856 行、264 宣言。
- `New/NumberTheory`：61 ファイル、10,444 行、859 宣言。

宣言の数は、自動生成の補題を親に寄せたものです。依存のデータは `study/data/grh-snapshot/decls.*.tsv` を使いました。

作ったもの：
- まとまりの表（`thetalift-clusters.json` と同じ形）：
  - `/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/setting-clusters.json`（S1〜S4）
  - `/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/numbertheory-clusters.json`（N1〜N11）
- 作業用のファイルは `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/sn/` の中にあります。
  - 全 New の D への依存：`dd-all.{md,tsv}`、`dd-all-logbound.tsv`。spec は `dd-all.json`。
  - 成分の使われ方：`fields.md`、`usage.json`。
  - 定義が D から使う成分：`defsup-{NT,AutomorphicForm,ThetaLift}.tsv`。
  - 配置の案：`layout-sn2.json`、`layout-sn3.json`（独立の検査つき）、`split-sn.tsv`（40 行）、`split-sn-out.tsv`（49 行）。
  - 出口の一覧：`exports-{setting,nt}.tsv`。
- Lean のソース、git、`study/data`、`study/notes` には書いていません。
  - 途中で一度だけ、作業の出力（`usage.json`）が `/Users/sugakubunka/LEAN_Projects/` の直下にできました。すぐ消して、作業用のフォルダで作り直しました。

文字：D は `Data P`、P は `Parameters`。$s$ は `D.towerExp`、$E=K(\zeta_{q_1})$。$\kappa$ は重さ `D.weight`、$\Delta$ は `D.gap`。$\Phi_b$・$\Phi_a$ は b 素点と a 素点。c は `P.constantBound`。

## 結論（30 行以内）

1. **D は 42 欄。** 中身は数と対象が 15、条件（Prop）が 27 です。P は 5 欄（$q_0$、$d$ と条件 3）。
   - 15 欄のうち 5 欄は、ほかの欄で決まります。$\log x,\log x_1,\log b$ は自然数から、$s$ は $m$ から、$\kappa$ は `weight_eq` から決まります。
   - Setting で定義している派生の量は 28（$k,t,n_j,a,M,\Delta,\kappa_j$ など）。
2. **成分の使われ方。** 体（$s$、$E$、$\Phi$）は約 2,000 宣言が使います。$m$ は 879、$t$ は 791、$n_j$ は 573。
   - 条件の欄の多くは、直接の使い手が 1〜5 個で、ほとんど Setting か NT の中です。
   - 例外は次の三つです。
     - `sparse`：NT.NearPairs と LowerBound の 2。
     - `towerDeg_le_card_bPlaces_mul`：NT と OneSidedBound の 2。
     - `log_N_mem`：BesselPoincare の二次モーメントと NT の素数の和。
3. **D なしのはずの良いひねり（GoodTwists）に、D を取る宣言が 60 残っています**（Statement 11、LocalExponents 28、LiftRepresentations 21）。使い手は LowerBound（355 辺）と MainInequality（1 辺）だけです。PoincareMap は 0 でした（使うのは D なしの一般の補題 6 だけ）。
4. **束は自然に分かれます。** 体、階数、重さ、レベル M、レベル N、尺度、b 素点の七つです。ただし、M と N はほとんど常に一緒に出ます（Jaccard 0.80）。
   - 理由は二つです。`TameChar` の欄 `coprime : (M·N).Coprime (∏ w.q)` と、保型形式のレベルの定義です。
   - 主張に体だけ、または体と階数だけが出る、D を取る宣言は 497 です。
5. **大きさの仕組み `HasLogBound` は D を引数に取りますが、不等式は D によりません**（docstring がそう書いています）。
   - 比べ（`le_of_hasLogBound` など）は、S1〜S5 の五つを全部 grind に渡します。そのため、どの場所がどの不等式を要るかは、機械では分かりません。
   - 比べの場所は 374 です。そのうち $x$ の冪だけのものが 85、$b$ と $x$ が 58、$x_1$ を含むものは約 26 しかありません。
6. **NT には性格の違う七つがあります。**
   - D も P も取らないもの：一般 N1（74）、零点 N11（35）、分裂したレベル N7 の 84/93。
   - P だけのもの：体の算術 N2、ヴェイユのデータ N3。
   - D の当てはめ：レベル M、ひねり・持ち上げの指標、素数の和・損失（主不等式の量）、D の存在。
   - 主不等式からリーマン予想までの側だけが使うものは 161 です（DataExistence 125、Zeros 26、PrimeSumRemainder 10）。
7. **D の存在は、束ごとに段に分けられる見込みです。** 階数 → 尺度 → {b 素点、レベル M} → レベル N の順です。全部をつなぐのは、レベル N の窓 `log_N_mem` だけです（$N_-$ に重さ・$M$・$\mathrm{rd}_E$・$m$ が入るため）。
8. **配置の案**（7 節）。49 宣言を動かすと、逆向きの辺 0、分けた後のファイルの輪 0 になりました。依存のデータの上で確かめただけで、Lean では試していません。
   - 今日の依頼で入ってくるもの（`AdelicMatrices`・`IntegralMatrixScaling`・`AdelicRepresentatives`）と、出ていくもの（`vacuumRoot`、`liftChar` の類）も、この中に入れて確かめました。
9. **丸め**：
   - D の欄：$10^{12}c$、$(\log b)^{100}$、$x^{10^6}$ 二つ、$(\log x_1)^6$、$s\le32\log x$、$[b^{10},b^{11}]$。
   - Setting の定数：`constantBound`（P の四つの定数の和）、`vacuumBoundConst`＝⌈M⌉+2。
   - 仕組みの中：$\log$ の規則が $99\log b$ を使っています。
   - 実際に作る D は $\log x_1\approx x^{\varepsilon/6}$、$\log b\approx x^{\varepsilon}$ です。D の条件は、これを大きく弱めた形です。
10. **使われていない宣言は、ほんとうに使われていないものが約 20 です**（8.2 節）。使い道で付けた名前と文字の重なりは多いです（8.3、8.4 節）。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `Setting/AdmissibleData`、`FieldTower`、`Magnitudes`、`ScaleAndTowerBounds`、`LiftIndices`、`ResidueCharacterOrder`、`CMConstants/*` | 全部（主張と証明） |
| `NumberTheory/Fields/DataExistence/Existence.lean` :1–140、:376–520 | 主張と証明（組み立ての骨組み） |
| `LiftWeightsLevelsAndTwists` :250–400、主な定義 15（`TameChar`、`liftChar`、`chiM`、`CriticalPair`、`targetParameter` ほか） | 主張と定義の中身 |
| NT の 61 ファイル | 冒頭の注釈 |
| 手本の二つ、`code-quality.md` 7 節、`refactor-handoff.md` 候補 122・125・127・128・132、`data-roles.md`、`mainInequality.tex` 6・7 章 | 全部または該当の節 |

## 1. D と P の定義

**読み方：構造体の定義は全部読んだ。数は機械の集計。**

### 1.1 P（`Setting/FieldTower.lean:32`）

| 種類 | 欄 | 式 |
|---|---|---|
| 数 | `q₀`、`d` | 法 $q_0$ と素数 $d$ |
| 条件 | `dvd_q₀`、`d_prime`、`q₀_dvd_and_not_dvd` | $18480\mid q_0$、$d$ は素数、$q_0\mid2(d+1)$ かつ $q_0\nmid d+1$（$d\equiv q_0/2-1$） |

P から作るもの（すべて Setting にある）：
- 体：$K=\mathbb Q(\sqrt{-d})$、$E=P.E\,s=K(\zeta_{q_1})$。
- 法：$q_1=q_0\cdot\mathrm{towerDeg}\,s$、$\mathrm{towerDeg}\,s=3l_0 2^s$、$q_2=(q_0d)^{s+6}$。
- 周期：$\Omega=e^{\gamma-\mathrm{Re}L'/L(1,\chi_K)}2\pi/\mathrm{rd}_E$。
- $\Phi$ の群の構造（$\cong(\mathbb Z/q_1)^\times$）。
- `cmCurve`・`cmPeriod`（`choose` で取る）。
- 定数：$c$ = `constantBound` $=\texttt{vacuumBoundConst}+(2d+6)+q_0+|\gamma-\mathrm{Re}L'/L|+\sum_w|\log|\Phi_{q_0}'(w)||$。

### 1.2 D（`Setting/AdmissibleData.lean:84`）：42 欄

| 種類 | 欄（数・対象） | 条件の欄 |
|---|---|---|
| 尺度（6＋条件 8） | `natX`、`natX₁`、`natB`、`logX`、`logX₁`、`logB` | `exp_log*`（3）。S1：$10^{12}c\le\log\log b$。S2：$100\log\log b\le\log x$。S3：$10^6\log x\le\log x_1$。S4：$10^6\log x_1\le\log b$。S5：$6\log\log x_1\le\log\log b$ |
| 階数と体（3＋条件 6） | `m`、`r`、`towerExp`$=s$ | $m\in[\sqrt x,2\sqrt x]$、$r\in[x^5,3x^5]$、$m=2^{e+1}$ かつ $s=22(e+1)$、$r=3^{e'+1}$、$s\le32\log x$、$q_1x_1\mid b$ |
| 素点と重さ（2＋条件 4） | `bPlaces`$=\Phi_b$、`weight`$=\kappa$ | $\Phi_b$ の類は $\equiv-1\pmod{q_0}$。$\mathrm{towerDeg}\,s\le\#\Phi_b\log b$。$\Phi_b$ は $\ell\le kt$ の素数について疎（`IsSparse`）。$\kappa(\tau)=b$（$\tau\in\Phi_b$）、それ以外は $xb/x_1$ |
| レベル M（2＋条件 5） | `levelPrime`$=(p_0,p_1)$、`piMBar`$=\bar\pi_M\in\mathcal O_K$ | 素数、$\equiv1\pmod{q_2^2}$、$p_0\ne p_1$、$p_i\in[b^{10},b^{11}]$、$\bar\pi_M\pi_M=p_0p_1$ |
| レベル N（2＋条件 4） | `N`、`piN`$=\pi_N\in\mathcal O_E$ | 素数、$\equiv1\pmod{q_2^2}$、$\log N\in[\log N_-,\log N_-+\sqrt{\log b}]$、$\pi_N\bar\pi_N=N$ |

- $N_-=\bar\kappa^{\,m}(M\,\mathrm{rd}_E/2\pi)^{m-1}b^{-15/2}$（`logLevelMin`）。$\bar\kappa$ は重さの幾何平均です。
- 派生の量（Setting、28）：
  - 尺度と体：$x,x_1,b$、$E,\Phi$、$q_1$、$f=\#\Phi$、$\mathrm{rd}_E$、`placeOfInt`。
  - 階数：$k=r+1-m$、$t=5r$、$\Delta/2=r^8$、$\Delta$、`reducedHalfGap`、$n_j=k+j(t+1)$、`posRank`$=k+j-1$。
  - 重さとレベル：$a=xb$、`offWeight`$=a/x_1$、$M=p_0p_1$、$\Phi_a$（類 1）、$\kappa_j=\kappa+(j+\tfrac12)\Delta$、`errorUnit`$=fa(\log b)^3$、`jetSize`$=\log j!+j\log(M/\Omega)$。
  - `LiftIndices`：$\varrho=m/2-1$、`InitIndex`、`X`（$X_j$ の基底の添字）。

### 1.3 D の存在（`DataExistence`、131 宣言）

`eventually_exists_data`：$0<\varepsilon<1/100$ とします。十分大きいすべての整数 $x$ について、次を満たす D があります。
- $x_1=\lfloor\exp(x^{\varepsilon/6})\rfloor$。
- $b$ は、$\exp(x^\varepsilon)$ を超える最小の $q_1x_1$ の倍数。
- $m$ は $\ge\sqrt x$ の最小の 2 の冪。$r$ は $\ge x^5$ の最小の 3 の冪。
- $\log b\in[x^\varepsilon,x^\varepsilon+1]$。

組み立ての順（`IsLargeScale.exists_isAdmissibleData`）：
1. 階数（`reductionRanks_spec`）。
2. 尺度（`firstMultipleAboveExp`）。
3. b 素点（ベーレンドの集合 `sparsePlaces`）。
4. $p_0,p_1,\bar\pi_M$（窓の中の素数と、類群の鳩の巣 `exists_prime_pair_norm`）。
5. $N$（窓 `levelPrimeInLogWindow_spec`）と、$\pi_N$（二平方和 `primeNormElement`）。

素数の窓は Lib の `exists_prime_modEq_one_log_mem`（ジーゲル–ワルフィッシュの系）から取ります。
- 使い手は OneSidedBound だけです。
- OneSidedBound が取り出すのは、$D.x=x$、$\log b\le2x^\varepsilon$、$\sqrt x\le m$、$x^{\varepsilon/12}\le\log x_1$ の四つだけです。

## 2. 成分ごとの使われ方

**読み方：機械の集計。成分を直接使う New の宣言を、使い手のトップのフォルダ別に数えた（`fields.md`）。**

| 成分 | 計 | LB | UB | TL | AF | YD | BP | Jet | GT | TF | MI | OSB | NT | Set |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $x$（natX・logX・x） | 306 | 61 | 22 | 27 | 15 | 16 | 39 | 6 | 10 | 4 | 2 | 3 | 65 | 36 |
| $x_1$ | 282 | 65 | 19 | 17 | 15 | 15 | 31 | 9 | 4 | 4 | 2 | 3 | 74 | 24 |
| $b$ | 380 | 119 | 14 | 16 | 15 | 17 | 41 | 13 | 11 | 6 | 7 | 3 | 78 | 40 |
| `exp_log*` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 3 |
| S1〜S5 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| $a$、offWeight | 154 | 10 | 21 | 0 | 12 | 22 | 14 | 7 | 1 | 0 | 1 | 1 | 54 | 11 |
| $m$ | 879 | 504 | 59 | 97 | 34 | 58 | 19 | 2 | 14 | 0 | 2 | 3 | 61 | 26 |
| $r$ | 360 | 184 | 3 | 20 | 5 | 61 | 34 | 0 | 15 | 0 | 3 | 1 | 12 | 22 |
| m_mem・r_mem | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 5 |
| 冪の条件 2 | 10 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 7 |
| $k$ | 335 | 101 | 12 | 17 | 19 | 76 | 46 | 15 | 12 | 0 | 2 | 0 | 22 | 13 |
| $t$ | 791 | 368 | 115 | 134 | 34 | 87 | 10 | 0 | 18 | 0 | 1 | 0 | 14 | 10 |
| $n_j$ | 573 | 90 | 131 | 108 | 114 | 71 | 39 | 0 | 2 | 0 | 3 | 0 | 10 | 5 |
| posRank | 73 | 56 | 0 | 7 | 1 | 7 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $\Delta$ の類 | 275 | 144 | 7 | 12 | 13 | 60 | 8 | 0 | 11 | 0 | 1 | 0 | 10 | 9 |
| $\kappa_j$ の類 | 214 | 70 | 10 | 19 | 3 | 72 | 8 | 0 | 2 | 0 | 0 | 0 | 26 | 4 |
| $s$ | 1983 | 788 | 162 | 284 | 209 | 38 | 67 | 43 | 35 | 9 | 6 | 1 | 293 | 48 |
| $E,\Phi$ | 2070 | 800 | 163 | 289 | 209 | 111 | 79 | 44 | 34 | 4 | 6 | 1 | 309 | 21 |
| $q_1$ | 55 | 21 | 0 | 0 | 3 | 0 | 0 | 5 | 8 | 7 | 0 | 1 | 5 | 5 |
| $f$ | 216 | 56 | 20 | 28 | 12 | 5 | 26 | 11 | 12 | 3 | 1 | 1 | 36 | 5 |
| rootDisc | 13 | 0 | 0 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 0 | 7 | 0 |
| placeOfInt | 54 | 0 | 4 | 0 | 0 | 1 | 0 | 2 | 0 | 0 | 0 | 0 | 47 | 0 |
| $\Phi_b$ | 40 | 4 | 1 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 1 | 24 | 8 |
| $\Phi_a$ | 83 | 0 | 10 | 0 | 9 | 20 | 3 | 0 | 0 | 0 | 0 | 1 | 40 | 0 |
| $\Phi_b$ の条件 3 | 9 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 5 | 0 |
| $\kappa$ | 129 | 18 | 5 | 0 | 0 | 22 | 3 | 13 | 0 | 0 | 0 | 0 | 59 | 9 |
| $p_i$ | 129 | 30 | 1 | 6 | 14 | 5 | 6 | 2 | 15 | 0 | 0 | 0 | 36 | 14 |
| $p_i$ の条件 | 16 | 3 | 0 | 0 | 0 | 0 | 1 | 1 | 1 | 0 | 0 | 0 | 5 | 5 |
| $\bar\pi_M$ | 76 | 13 | 9 | 21 | 5 | 0 | 0 | 13 | 0 | 0 | 0 | 0 | 14 | 1 |
| $M$ | 180 | 58 | 14 | 35 | 6 | 4 | 4 | 21 | 5 | 2 | 0 | 0 | 27 | 4 |
| $N$ | 291 | 12 | 76 | 47 | 64 | 0 | 27 | 0 | 2 | 0 | 1 | 0 | 58 | 4 |
| $N$ の条件 | 26 | 0 | 1 | 1 | 5 | 0 | 14 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| $\pi_N$ | 39 | 0 | 5 | 7 | 9 | 0 | 3 | 0 | 1 | 0 | 0 | 0 | 13 | 1 |
| errorUnit | 12 | 2 | 3 | 0 | 3 | 0 | 0 | 0 | 2 | 0 | 1 | 0 | 1 | 0 |
| jetSize | 21 | 2 | 3 | 1 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 11 | 0 |

- 表に無いフォルダは 0 です：ElementaryDivisors、Lattice、Exchange、PoincareMap、LinearAlgebra、DiscreteSeries、Criterion、Main。
- **0 でないもの**：GoodTwists。D を取る宣言が 60（定理 33）あり、使い手は LowerBound だけです。候補 122 の段 3 で「LowerBound の正則な族へ移す」とされた当てはめが、この印ではまだ GoodTwists にあります。
- **一か所でしか使われない条件**：
  - `log_N_mem`：直接の使い手は `log_N_mem_Icc_logLevelTarget` だけです。その先は二つです。BesselPoincare の `abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` と、NT の `mul_jetSize_sub_mainPrimeSum_sub_le`（レベルの節約）。
  - `sparse`：`notMem_bPlaces_of_two_partners`（NT.NearPairs）と、`notMem_bPlaces_of_short_arc`（LB）。
  - `towerDeg_le_card_bPlaces_mul`：`directionAmount_mem_Icc` と `primeRemainder_le`。
  - S1〜S5、`m_mem`・`r_mem`、`towerExp_le`、`dvd_natB`、`weight_eq`：Setting の中だけです。そこで `HasLogBound` の原子に直してから、全体で使われます。
- **どこでも使う**：体（$s$・$E$）、$m$、$t$、$n_j$。

D を取る宣言の、主張の台（定義の型と値をたどって届く欄）の束を、フォルダ別に数えました（`bundles.py`）。

| フォルダ | D を取る | 欄なし | 体だけ | 体・階数 | ＋重さ | ＋レベル | ＋尺度の対数 | b 素点 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| LowerBound | 986 | 46 | 25 | 128 | 25 | 593 | 166 | 3 |
| ThetaLift | 319 | 11 | 24 | 32 | 21 | 148 | 83 | 0 |
| NT.Fields | 279 | 12 | 37 | 7 | 6 | 116 | 87 | 14 |
| AutomorphicForm | 216 | 3 | 4 | 12 | 14 | 173 | 10 | 0 |
| UpperBound | 180 | 12 | 7 | 11 | 5 | 97 | 48 | 0 |
| YoungDiagram | 172 | 9 | 13 | 56 | 80 | 8 | 6 | 0 |
| NT.Size | 111 | 20 | 10 | 3 | 13 | 2 | 36 | 27 |
| BesselPoincare | 98 | 1 | 7 | 14 | 7 | 7 | 62 | 0 |
| GoodTwists | 60 | 15 | 7 | 2 | 1 | 19 | 16 | 0 |
| JetEstimates | 50 | 1 | 13 | 0 | 2 | 15 | 15 | 4 |

YoungDiagram は、体・階数・重さで足ります（149/172）。「＋レベル」の多くは、レベル M と N の両方です（次の 6 節）。

## 3. 数の条件

**読み方：仕組み（`Magnitudes`）は証明まで読んだ。使い手の数と比べの場所の分類は機械の集計。分類は式の文字の粗い照合。**

### 3.1 仕組み

- 類 `HasLogBound D u F l`：$u$ が真なら $|F|\le e^l$、偽なら $e^l\le F$。インスタンスの探索で、$F$ の形から $l$ を計算します。
  - 規則：積は和、冪は $A$ 倍、和は max＋1、逆数は符号を変える、√ は半分、⌈⌉。
  - D を取るのは探索のためだけで、不等式そのものは D によりません（docstring）。
- 比べ：`le_of_hasLogBound` など 4 つ。既定の引数 `compare_scale_exponents D` は、文脈を消してから `grind [D.scale_inequalities]` を呼びます。$\log x,\log x_1,\log b,\log\log b,\log\log x_1,c$ の一次の問題です。
- 原子のインスタンスは 58 です：Magnitudes 43、NT.Fields 9、YoungDiagram 2、ThetaLift 1、NT.Size 1、ResidueCharacterOrder 1、BesselPoincare 1。
- 比べの補題を直接使う宣言は 205 です：LB 54、NT 39、BP 38、YD 15、AF 15、TL 14、UB 12、Setting 6、GT 4、TF 4、MI 2、Jet 2。

### 3.2 比べの場所（374）の分類

| 両辺に出る尺度 | 数 | 要る関係（推測） |
|---|---:|---|
| $x$ の冪だけ（$m,r,k,t,n,\Delta,f$） | 85 | $x$ が定数より大きい（S1＋S2） |
| $b$ と $x$ | 58 | $b\ge x^{O(1)}$（S3＋S4） |
| $b$ だけ | 56 | $\log b$ が大きい（S1） |
| $x_1$ を含む | 26 | $x_1\ge x^{O(1)}$、$b\ge x_1^{O(1)}$ |
| $c$・$q_0$・$d$・$s$ を含む | 19 | S1、`towerExp_le` |
| 読めず（推論の引数の中など） | 135 | — |

- フォルダ別では LB 110、BP 89、NT 53、AF 23、YD 22、UB 22、TL 18、MI 15、Setting 9、GT 6、TF 4、Jet 2 です。
- **どの不等式が要るかは、機械では決まりません**（grind は五つを全部受け取るため）。
- 材料として、主不等式の側の分析が `mainInequality.tex` の `sec:MI-exponents` にあります。
  - 要るのは $b\ge x^{93}$、$b\ge x_1$、$b\ge4e^8x^6x_1$、$b\ge9x_1^2$、$x_1\ge x^{101}$ です。
  - S5 の $(\log x_1)^6\le\log b$ は、直接には `x₁_pow_le_sqrt_b`（$x_1^{3l_0^2}\le\sqrt b$）だけが使います。その使い手は `mul_log_pow_five_mul_pow_le_a`（例外的な素数）の 1 つだけです。
- 本当に要る関係を知るには、比べの場所ごとに、S1〜S5 の部分集合で grind を回す実験（Lean）が要ります。まだ行っていません。

### 3.3 丸めた定数の一覧（D と Setting）

| 所 | 丸めた形 | 実際に作る値（存在の証明から） |
|---|---|---|
| S1 | $10^{12}c\le\log\log b$ | $\log b\approx x^\varepsilon$ |
| S2 | $(\log b)^{100}\le x$ | $\varepsilon<1/100$ から |
| S3・S4 | $x^{10^6}\le x_1$、$x_1^{10^6}\le b$ | $\log x_1\approx x^{\varepsilon/6}$、$\log b\approx(\log x_1)^6$ |
| S5 | $(\log x_1)^6\le\log b$ | ほぼ等号 |
| `towerExp_le` | $s\le32\log x$ | $s=22\log_2m\approx15.9\log x+22$ |
| $m$・$r$ | $[\sqrt x,2\sqrt x]$、$[x^5,3x^5]$ | 最小の 2 の冪・3 の冪 |
| $t$、$\Delta$ | $5r$、$2r^8$ | 定義（任意に選んだ数か、意味のある数かは確かめていない） |
| $p_i$ | $[b^{10},b^{11}]$、$\equiv1\pmod{q_2^2}$ | 窓から |
| $N_-$ | $b^{-15/2}$ | — |
| `constantBound` | P の四つの定数の和 | 一つずつ出どころがある（7.3.1 の対象） |
| `vacuumBoundConst` | $\lceil M\rceil+2$ | テータ関数の調査（候補 128）のとおり |
| 仕組みの中 | $\|\log F\|\le\max(99+\log\log b,\ \max(l,-l')-99\log b)+1$、和の $+1$、$\pi\le e^4$ | — |
| 派生（Setting・NT） | $q_2\le x^{33q_0d}$、$q_2\le b^{1/9}$、$b^{101}\le N$、$\log N\in[m\log b,30m\log b]$、$\mathrm{rd}_E\in[x^{10},x^{12}]$、$\Omega\ge x^{-13}$、$m^{594}\le2^{l_0}$ | — |

## 4. 出口と主題の切れ目

**読み方：機械の集計（`folder_exports.py`、`cluster_deps.py`、自作の集計）と、冒頭の注釈。**

### 4.1 外から使われる宣言（使い手別。宣言の数／辺の数）

| 使い手 | Setting から | NT から |
|---|---|---|
| LowerBound | 154 / 9,902 | 126 / 3,316 |
| ThetaLift | 100 / 3,539 | 153 / 1,456 |
| UpperBound | 109 / 2,592 | 145 / 678 |
| AutomorphicForm | 102 / 2,577 | 109 / 595 |
| YoungDiagram | 107 / 1,736 | 33 / 110 |
| ThetaFunction | 79 / 1,645 | 34 / 240 |
| BesselPoincare | 108 / 1,628 | 45 / 114 |
| JetEstimates | 79 / 723 | 43 / 131 |
| GoodTwists | 85 / 558 | 38 / 132 |
| ElementaryDivisors | 0 | 25 / 831（ほぼ `FrobeniusCycle`） |
| MainInequality・OneSidedBound・Criterion | 55・35・0 | 19・8・2 |
| PoincareMap・Lattice・Exchange | 1・0・0 | 5・4・1（どれも D なし） |
| 計（外から使われる宣言） | 235 | 428 |

NT から Setting への辺はありますが、Setting から NT への辺は 0 です。Setting と NT は、どちらも New のほかのフォルダを使いません。

### 4.2 まとまり

| まとまり | ファイル | 行 | 宣言 | D | P だけ | 主題 |
|---|---:|---:|---:|---:|---:|---|
| S1 P と体の塔 | 2 | 572 | 68 | 0 | 60 | $K,E,\Phi$、$q_1,q_2,\Omega$ |
| S2 CM 曲線の定数 | 2 | 66 | 5 | 0 | 5 | `cmCurve`、`torsionValueBound`。使い手は TF・Jet だけ |
| S3 D の定義 | 3 | 398 | 89 | 80 | 4 | D、派生の数、`X` の添字、一般の補題 4 |
| S4 大きさの仕組み | 3 | 820 | 102 | 100 | 1 | 仕組み 37、原子 31、型変換と偶奇 19、階数の関係 7 |
| N1 一般 | 12 | 984 | 74 | 0 | 0 | 周波数の和、`FrobeniusCycle`、多項式、付値環 |
| N2 体の算術 | 6 | 1,164 | 101 | 1 | 98 | 差積、素数の分解、完全分解する素数 |
| N3 ヴェイユのデータ | 1 | 436 | 33 | 0 | 30 | $\alpha$、`instWeilDataE`、$s_0$ = `vacuumRoot` |
| N4 D の存在 | 5 | 1,447 | 131 | 16 | 75 | 1.3 節 |
| N5 D の大きさ | 2 | 177 | 7 | 7 | 0 | $\log h_K$、jetSize、$\log(M/\Omega)$ |
| N6 レベル M | 11 | 1,363 | 103 | 101 | 2 | 選んだ素点、$\chi_M$、$\chi_0$、差積の大きさ |
| N7 レベル N | 7 | 1,006 | 93 | 9 | 0 | 分裂したレベル、行列の還元（ほぼ一般） |
| N8 指標・ひねり・組 | 5 | 827 | 101 | 100 | 0 | 重さの評価、`TameChar`・`Twist`・`MFoldTwist`、`liftChar`、`CriticalPair`、L 値の比 |
| N9 印を付けた素点 | 2 | 855 | 66 | 62 | 0 | 誘導された素点、`IsMarked`、例外的な素数 |
| N10 素数の和・損失 | 6 | 1,499 | 115 | 110 | 0 | $s_{\rm fin}$、$s_{\rm main}$、rem、近い組、利得と損失 |
| N11 零点・素数定理 | 2 | 686 | 35 | 0 | 0 | $\lambda$、$G_q$、$R_q$、極、$R_q\to0$ |

**主不等式の結論に近いもの**（素数の和の側）：N10・N9・N11。**設定に近いもの**：S1〜S4、N2・N3・N6・N7・N8。

### 4.3 まとまりの間の辺（$A\to B$ は「$A$ が $B$ を使う」）

- N3→N2（55）。N6→N2（22）、N7（29）、N8（44）、N9（13）。N8→N6（35）。N10→N2（14）、N8（12）、N11（23）。N9→N10（57）、N2（20）。
- **輪が二つあります。**
  - N6⇄N8：`LevelPrimeCharacters` が `liftChar` を使い、`liftChar` が `chiM` を使います。
  - N6⇄N9：`LevelPrimePlaces` が `inducedPlace` を使います。
- 素数の和の側と、レベル・指標の側の間は細いです。配置の案の上で、違反は 8 本でした（7 節）。

### 4.4 混ざったファイル

| ファイル | 中身 |
|---|---|
| `Setting/AdmissibleData`（84） | P の定義 5（`constantBound`、`IsSparse`、`logLevelMin`、`rankPowerIndex`）、D と派生 75、一般の補題 4（`one_le_rootDiscr`、`rootDiscr_mem_Icc` など） |
| `Setting/Magnitudes`（94） | 仕組み、原子、型変換・偶奇、階数の関係 |
| `Setting/LiftIndices`（4） | $X_j$ の添字の型。$Y_j$ の添字（`Data.Y`、`RowIndex`）は YoungDiagram にあり、分かれている |
| `NT/Fields/LiftWeightsLevelsAndTwists`（57） | 重さの評価 12、`targetParameter` 3、$\Omega$ の大きさ 1、レベル N の大きさと合同 9、ひねりの型 約 15、持ち上げの指標 7 |
| `NT/Fields/ChosenPlaces`（45） | 選んだ素点と $\chi_M$ 40、差積と $\mathrm{rd}_E$ の大きさ 5 |
| `NT/Fields/ChosenIdeles`（11） | M のイデール ／ $\pi_N$ のイデール |
| `NT/Fields/MarkedPlaces`（63） | 誘導された素点（体の事実、約 8）／印と例外的な素数 |
| `NT/Fields/WeilData`（33） | ヴェイユのデータ ／ `vacuumRoot`（テータ） |
| `NT/Size/PrimeSumRemainder`（28） | 主の量・rem（10 は主不等式の後の側）／ `chainSize`（上界） |

サブディレクトリとのずれ：
- `Fields/` には 40 ファイルがあり、存在・レベル・指標・素数の和の部品まで入っています。
- `Size/` は素数の和・損失と、一般の補題 2。
- `PrimeSums.lean` は直下にあり、2 宣言だけです。
- `LValues/TwistRatio` は一般 2 と D 2。`Twist/` は小さいファイルが 2 つ。

## 5. 境目

**読み方：使い手の数は機械の集計。行き先は推測。**

### 5.1 ここにあるが、主題が合わないもの

| 宣言・ファイル | 数 | 使い手 | 行き先の案 |
|---|---:|---|---|
| `FrobeniusCycles` | 26 | ElementaryDivisors 828 辺、UB 16、AF 13 | ElementaryDivisors か Lib（名前も 7.5 の例） |
| `Polynomials/*` | 3 | ElementaryDivisors だけ | ElementaryDivisors か Lib |
| `ValuationRingRowOperations`、`FactorialValuation` | 8 | JetEstimates だけ | LinearAlgebra か Lib |
| `FrequencySums`、`IntegralVectorCounts` | 24 | PoincareMap | NT の一般（今のまま）か Lib |
| `SplitLevel/*` の D なし | 84 | TL 355 辺、AF 164 | NT の一般（レベル N の行列）。AF の `Levels` に置く案もある |
| `one_le_rootDiscr` ほか一般の補題 4（AdmissibleData） | 4 | PoincareMap 1 ほか | Lib |
| `vacuumRoot` ＋2 | 3 | ThetaFunction だけ | ThetaFunction の周期の定数（候補 128） |
| `liftChar`・`chainChar`・`liftTamePart`・`untwistedLiftChar` ほか 2 | 6 | LB・TL・UB | ThetaLift（候補 127）。`LevelPrimeCharacters`（10、使い手 AF・TL・UB）も一緒に動かす必要がある |
| `TameChar`・`Twist`・`MFoldTwist` | 約 15 | TL 170、LB 650、UB 92 | 残してよい。D から使うのは $E$ と整数 $MN$ だけ |
| `CriticalPair` 一式＋L 値の比 | 約 40 | LB 476 辺、TL 165 | ThetaLift の組の持ち上げ（推測） |
| `targetParameter` | 3 | YD 33、LB 20、TL 12 | YoungDiagram（推測） |
| `NearPairs` | 43 | JetEstimates だけ | JetEstimates の鋭さ（候補 124） |
| `PrimeLossBounds`・`ExceptionalPrimeBounds` | 37 | UB 113 辺 | 上界の割り切れ方（推測） |
| `CMConstants` | 5 | TF 60、Jet 18 | ThetaFunction。`constantBound` から `vacuumBoundConst` を外せば動かせる |
| `Setting/LiftIndices` の `X` の添字 | 3 | UB 324、AF 238、TL 231 | AF の空間（`Data.Y` と並べる。候補 127） |

### 5.2 上のフォルダにあるが、ここに降ろす候補

主張が D・P と基礎の対象だけでできている宣言は、ほかのフォルダに 450 あります（LB 148、TF 85、TL 52、YD 44、AF 31、UB 26、GT 24、BP 18、Jet 16）。

7.2 の方針では、これらは降ろすより当てはめの側に置くものです。複数のフォルダが使うのは 131 だけで、目立つものは次のとおりです。
- YD の `Data.RowIndex`（7 フォルダ、694 辺）、`Data.Y`、`shape`、`chosenGL`、`columnCount`。
- AF の `chosenLevel`、`levelPlaces`、`levelX`。

これらは Setting に降ろさず、AF の空間・レベルの層にまとめる案です（推測）。

### 5.3 今日の依頼で入ってくるもの・出ていくもの

| 宣言 | 数 | D・P | 使い手 | 確かめたこと |
|---|---:|---|---|---|
| `Lattice/Sublattices/AdelicMatrices` | 4 | なし | PoincareMap 117、Lattice 36 | NT の一般に入れて、逆向き 0 |
| `Lattice/IntegralMatrixScaling` | 2 | なし | PoincareMap 4、Lattice 1 | 同上 |
| `ThetaFunction/Vacuum/AdelicRepresentatives` | 7 | なし | PoincareMap 14、TF 11 | 同上 |
| 出る：`vacuumRoot` ほか 2 | 3 | P | TF | 逆向き 0 |
| 出る：`liftChar` の類 6 ＋ `LevelPrimeCharacters` 10 | 16 | D | TL・LB・UB・AF | 逆向き 0。NT の中の使い手は `LevelPrimeCharacters` だけ |

## 6. D が外れた後の姿（案）

**読み方：(a) は機械の集計（主張の台の共起と、定義の台）。(b)・(c) は推測。存在の段は証明を読んだ。**

### (a) 自然な束

| 束 | 中身 | 条件 | 主な使い手 | 根拠 |
|---|---|---|---|---|
| 体 | P と $s$（$E,\Phi,q_1,f,\mathrm{rd}_E$） | なし | どこでも | 主張の台が体だけの宣言は 104。ThetaLift には、D を体のためだけに取るものが 35 ある（前の調査） |
| 階数 | $m,r$（$k,t,n_j,\Delta,\varrho$） | 偶奇、$100m\le k$、$k+t+1\le\Delta/2$、$r+6\le t$ など 13 | LB・YD・TL・UB | 体＋階数の Jaccard 0.79 |
| 重さ | $\kappa:\Phi\to\mathbb N$、$\Delta$ | 二つの値 $b$・$a/x_1$ の形、$q_1\mid\kappa$ | YD・NT の素数の和・Jet | YD の 149/172 が体・階数・重さで足りる |
| レベル | $p_0,p_1,\bar\pi_M$（選んだ素点、$\chi_M$、$q_2$）と、$N,\pi_N$ | 素数、合同 | AF・TL・LB・UB | M＋N の Jaccard 0.80。`TameChar` は $E$ と $MN$ だけを使う |
| 尺度 | $x,x_1,b$ と $\log$、S1〜S5 | `HasLogBound` | 比べの 374 か所 | 主張に出るのは 421、証明で使うのは 851 |
| b 素点 | $\Phi_b$ と条件 3 | 類 −1、疎、個数 | NT の素数の和・Jet・LB の正則な族・OSB | 主張は 7、証明は 48 |

M と N を分けるかどうかは、`TameChar` の `coprime` を $(M,N)$ の二つの条件に分けられるかで決まります（推測）。

### (b) Setting に残るもの（案）

- P の定義と、体の塔（S1）。
- D の定義。
- 「D から束を作る」射影（当てはめ）。
- 大きさの仕組み。ただし、添字を D から尺度の束に替えます。類の docstring が言うとおり、不等式は D によらないので、これはできる見込みです（推測。Lean では試していない）。
- 階数の関係（13 補題）は、階数の束の上の補題になります。
- 一般の補題（rootDiscr）は Lib へ出します。`CMConstants` は ThetaFunction へ出します。

### (c) 存在は束ごとに分けられるか

段に分ける形は、もう証明の中にあります。

| 束 | 作り方 | 前に要るもの |
|---|---|---|
| 階数 | `reductionRanks_spec` | $x$ だけ |
| 尺度 | `firstMultipleAboveExp` | $s$（$q_1$）、$W$ |
| b 素点 | `sparsePlaces_ranks_spec` | $s$、$m,r$（$kt$）、$b$ |
| レベル M | `exists_prime_pair_norm` | $s$（$q_2$）、$b$ |
| レベル N | `levelPrimeInLogWindow_spec`、`primeNormElement` | $m$、$\kappa$（b 素点・$b$・$x$・$x_1$）、$M$、$\mathrm{rd}_E$ |

束ごとの存在定理に分けられる見込みです（推測）。全部をつなぐのは $\log N$ の窓だけです。窓の使い手は、レベルの節約と二次モーメントの 2 か所なので、その二つの所で要る関係を仮定として出せば、レベル N の束の条件にできます。

## 7. 配置の案

**読み方：依存のデータの上で `layout_check.py --drop-shared-proofs --split` を使って確かめた。Lean では試していない。**

```
New/Setting/
  Parameters.lean   P、K、E、Φ の群、q₁、q₂、Ω（FieldTower ＋ FieldsAndPlaces）
  Data.lean         D と派生の数（AdmissibleData。一般の補題 4 は Lib へ）
  Sizes/            Magnitudes、ScaleAndTowerBounds、ResidueCharacterOrder、LiftIndices の ϱ、
                    重さの評価（LiftWeights の 12）、差積と rd_E の大きさ（ChosenPlaces の 5）
  CMConstants/      → いずれ ThetaFunction
New/NumberTheory/
  General/     N1 ＋ AdelicMatrices・IntegralMatrixScaling・AdelicRepresentatives（D・P なし）
  Zeros/       λ、G_q、R_q（素数の和の側の土台）
  Field/       N2 ＋ ModulusCardinality ＋ WeilData（vacuumRoot は ThetaFunction へ）
  Places/      誘導された素点（MarkedPlaces から 7、PrimePartners の D の 1）
  Levels/LevelM、Levels/LevelN   選んだ素点と χ_M ／ SplitLevel・LevelPrimePlaces・N の大きさ・π_N のイデール
  Twists/      TameChar・Twist・MFoldTwist・CriticalPair・L 値の比（liftChar の類と LevelPrimeCharacters は ThetaLift へ）
  Sizes/       FieldSizes ＋ not_isChosen_of_N_mem など 3
  PrimeSums/   PrimeSums、Size/*（素数の和・損失）
  Marked/      MarkedPlaces の残り、ExceptionalPrimeBounds
  DataExistence/
  順：General, Zeros < Setting.Parameters < Field < Setting.Data < Setting.Sizes < Places < LevelM < LevelN
      < Twists < Sizes < PrimeSums < Marked < DataExistence < 上のフォルダ
```

確かめたこと（`layout-sn2.json`、`split-sn-out.tsv`。49 宣言を動かす）：
- **逆向きの辺 0、分けた後のファイルの輪 0。**
- 分けない場合（ファイルの単位）は、逆向きの辺が 22 本（宣言の対で 44）ありました。
- 独立の検査（`layout-sn3.json`）。{PrimeSums, Marked} と {LevelM, LevelN, Twists} の間の違反は 8 本です。
  - PrimeSums→LevelN：$N$ の大きさ 3。
  - Marked→LevelM：$\pi_M$ 2。
  - Marked→LevelN：1。
  - Marked→Twists：2。
- PrimeSums→Zeros の 10 本は、Zeros を土台にすれば違反ではありません。
- 一般 N1 から Twists への 2 本（`lValueNormRatio`）は、正しい向きの辺です。

## 8. 丸めた数、使われていない宣言、名前、文字

**読み方：使われていない宣言は機械の集計（五つの主定理の閉包と、`star_inequality` の閉包の比較）。名前と文字は、主張と docstring を読んだ範囲。**

### 8.1 丸め

3.3 節のとおりです。D の欄の中の定数は、7.3.1 の「構造体の欄の中の定数」に当たります。

### 8.2 使われていない宣言と、主不等式の後の側

- 五つの主定理の閉包の外：Setting 3、NT 30。
  - ほんとうに使われていない定理は約 20 です。
    - `CriticalPair.lowerPoint_character`・`lowerPoint_negWeight`、`IsExceptional.q_eq_pow_orderOf`、`allowedLoss_nonneg`、`chainSize_sub_le`。
    - `chosenEquivOfBase`（＋apply）、`chosenPlace_mk`、`FrobeniusCycle.map_embedding`・`map_isEven`・`map_sqrtPrime`。
    - `IsSplitLevel.reduction_apply`、`PadicPlace.ιₚ_ofIso`、`coe_zetaInt`、`infinitePlaceEquivFinPlaceOfBase_apply_val`、`diagonalAtPlaces_eq`、`residueOverN_apply`、`tendsto_primeRemainder`。
  - `HasFields` の射影 5、`ctorIdx`、`compare_scale_exponents` の macro、Coe のインスタンス 2 は、見かけの未使用の可能性があります。
- **五つの主定理の閉包には入るが、`star_inequality` の閉包には入らないもの**：Setting 2、NT 161。
  - 内訳は DataExistence 125、Zeros 26、`PrimeSumRemainder` 10（`totalRemainder_eq` など）。
  - Zeros のうち 8（$\lambda$、$G_q$ など）は、主の量の定義として `star_inequality` の閉包に入ります。

### 8.3 使い道・由来で付けた名前

- フォルダ・ファイル：
  - `Fields/`（何でも入っている）、`Size/`、`Magnitudes`。
  - `AdmissibleData.lean`（構造体は `Data`。一方、`IsAdmissibleData` は NT にあり、意味が違う）。
  - `LiftWeightsLevelsAndTwists`、`ChosenPlaces`、`MarkedPlaces`。
- 宣言：
  - 体と冪：`towerExp`・`towerDeg`（塔）。`binaryPowerIndex_spec`（中身は「$m$ は 2 の冪で $s=22\log_2m$」）。`rankPowerIndex`。
  - 存在の組み立て：`reductionBinaryRank` など（古いフォルダ名 Reduction から）、`largeScaleRank`。
  - 定数と大きさ：`constantBound`、`vacuumBoundConst`、`jetSize`（中身は $\log j!+j\log(M/\Omega)$）、`errorUnit`。
  - 役割の名前：`IsChosen`（中身は $w\mid\pi_M$）、`levelPrime`、`IsMarked`、`IsExceptional`、`gain`・`loss`・`allowedLoss`、`chainSize`。
  - `FrobeniusCycle`（7.5 の例）。
- 欄の重複：
  - `weight` は `weight_eq` で決まるので、欄でなく定義にできます。
  - `towerExp` は $m$ で決まります。
  - `logX`・`logX₁`・`logB` は自然数の欄と同じ量です。
- 定義を `choose` で取っているもの（7.3）：`chiZero`・`chiM`（`exists_char_hasWeight`）、`cmCurve`・`cmPeriod`。

### 8.4 文字の重なり

| 文字 | 意味 |
|---|---|
| $N$ | レベルの素数、`IsAdmissibleData` の引数、$N_-$ |
| $M$ | $p_0p_1$、`logLevelMin` の引数 |
| $s$ | `towerExp`、零点の側の複素変数、$s_\infty$・$s_{\rm fin}$・$s_{\rm main}$ の名前 |
| $q$ | $q_0,q_1,q_2$、$R_q$ の法、`w.q`（素点のノルム） |
| $b$ | 尺度、`rankPowerIndex b r` の底 |
| $\alpha$ | `Parameters.α`（イデール）、$\alpha\bar\alpha=p_0p_1$ の整数 |
| $\beta$ | $\pi_N$ になる整数、Criterion の $\beta$ |
| $g$ | 素数の組（`Fin 2 → ℕ`）、生成元 $1+3l_0q_0$ |
| $W$ | 存在の証明の尺度、空間 $W_j$ |
| $T$ | b 素点の集合（存在の証明） |
| $x$ / $X$ | 尺度 $x$、型 `Data.X`（$X_j$ の添字） |
| $k$、$t$ | 階数、存在の証明の冪の指数 |
| $f$ | $\#\Phi$、関数 |

## 確かでない所

- 主張の台の束（2・6 節）は、定義の型と値をたどった機械の集計です。定理の中で本当に要る成分は、もっと少ないかもしれません。
- 比べの場所の分類（3.2 節）は、式の文字の粗い照合です。135 か所は式が読めていません。
- 「どの S が要るか」は決めていません。決めるには Lean の実験が要ります。
- 配置の案は、宣言の依存のデータの上だけで確かめました。次の点は確かめていません：import の実際の変更、名前空間、`private`・インスタンス・`variable` の移動、Lean のビルド。
  - 動かす 49 宣言の切り出し（行の範囲）は、名前と行番号から選びました。
- 次の二つは推測で、Lean では試していません。
  - `HasLogBound` の添字を尺度の束に替えられること。
  - 存在を束ごとに分けられること。
- 使われていない宣言のうち、simp・Coe・macro のものは、見かけの未使用の可能性があります。
- GoodTwists に D が残っているのは、印 snap-20261202-10 の時点の話です。候補 122 の段 3 の移動が後の印で済んでいるかは、見ていません。
- $t=5r$、$\Delta=2r^8$、$[b^{10},b^{11}]$ が意味のある数か、任意に選んだ数かは、証明を読んで確かめていません。
