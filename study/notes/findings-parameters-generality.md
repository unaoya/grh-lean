# P（Parameters）の使われ方：どの一般性で足りるか

## 結論（25 行以内）

1. **数（機械の集計）。** New の中で P を取る宣言は、自動生成を除くと、「P だけ」が 578、D を取るものが 2,611 ある。
   - 「約 470」との差は数え方による。Jet 44、ThetaLift 34、UpperBound 16 を足したことが主な理由。
2. **主張の段（いまの定義のまま、機械で分けた）。** 「P だけ」578 の内訳は次のとおり。
   - ① 一般の CM 体：50。① に $K$ を加えたもの（$K$ の上の CM 体）：64。
   - ② 曲線：13。③′ アーベル：23。③ 円分：417。④ 条件そのもの：11（Setting の中だけ）。
   - 証明の閉包まで見ると、④ に届くものが 234 ある。ただし、ほとんどは少数の「入口」の補題を通って入る。
3. **③ が多い理由。** 円分であることが、四つの定義の芯から全体に伝わっている。
   - (a) ヴェイユのデータの $\alpha$。円分多項式の微分 $P'(\zeta)$ で作っている。
   - (b) `vacuumScale`。上界が $e^{Cq_1^2}$。
   - (c) テータ積とフレーム。$\zeta^k/q_1$ と、$\zeta^i\tau(y)$ の軌道。
   - (d) 相手の素点 $\tau\mapsto -p^e\tau$ と `frobElem`。
   - 機械の実験：$\alpha$ と `vacuumScale` を抽象のデータとみなしても、③ は 417 から 330 にしか減らない。(c) と (d) が本物である。
4. **円分であることが本当に効く所。**
   - $\Phi\cong(\mathbb Z/q_1)^\times$。
   - 素数の分解が、$p$ の $q_1$ を法とする類と $\chi_K(p)$ で決まること（`frobElem`、`smul_eq_iff_exists_frobElem_pow`）。$E\subset\mathbb Q(\zeta_{q_1d})$ が要る。
   - 相手の素点（`partner`）。b 素点・a 素点の類と疎な集合（`placeClass`、`IsSparse`、`behrendPlaces`）。
   - $\zeta$ の冪のタイトフレーム（`IsThetaProduct`、`orbit`、`dualVector`）。
   - 差積の生成元 $P'(\zeta)$（`relDifferentGen`）と、それで作る $\alpha$。
5. **18480 の素因子の使い道。**
   - $16$：$d\equiv7\pmod 8$ と $5040\mid q_1$。$4\mid q_0$、$12\mid q_1$ も。
   - $3$：$q_1=q_0\cdot3^c2^s$ の円分多項式の展開（素点の数）と $5040$。
   - $5$：$5040$。$q_2$ が $\ell\ne p$ の大きな冪で割れること。「7 より小さい素数は $q_0$ を割る」。
   - $7$：$5040=7!$。
   - $11$：`thirteen_le_of_chiK_ne_one`（分解しない素数は $\ge13$）だけ。使う側が要るのは $p\ge3$、$p\ge5$ だけに見える（推測。確かめは未了）。
6. **$d\equiv q_0/2-1$ の三つの役目。**
   - (i) $q_1$ を割る素数はすべて $K$ で分解する（$p\mid(d+1)/4=N\beta$）。$\alpha$ の構成、$q_1\mid((d+1)/4)^j$、分解しない素数が $q_1$ を割らないこと、に使う。
   - (ii) $d\nmid q_1$。$\Phi_{q_1}$ が $K$ 上で既約になる。
   - (iii) $d^n\not\equiv-1\pmod{q_0}$。類 $-1$ の b 素点に、$d$ の冪の素点が入らない。
   - 加えて $d\equiv7\pmod8$（CM 曲線の側）と $d>64$。
7. **D の側。** D を取る 2,611 のうち、2,473 は、主張に出る P の定数が体 $E$ の型とインスタンスだけか、何も無い。$d$・$K$ が出るものが 37、ほかの P の定数が出るものが 101。
   - D の欄で P に依るもの：$\Phi_b$ の類 $\equiv-1\pmod{q_0}$、$q_1x_1\mid b$、$p_i,N\equiv1\pmod{q_2^2}$、`IsSparse`、`logLevelMin`、`constantBound`。
8. **P を外す案（推測を含む）。** 小さな束を三つ作る。
   - 虚二次体：$d$ と `PrimeSevenModEight d`。
   - $K$ の上の円分体：$q$、$d\nmid q$、「$q$ の素因子は $K$ で分解」、$5040\mid q$。
   - 塔の形：$q=q_0\cdot3^c2^s$。
   - こうすれば、P を作るのは OneSidedBound の当てはめだけにできる見込み。
   - 難所は二つ。`constantBound` のように P の定数を一つにまとめた数。$\alpha$・`vacuumScale` を P から直接定義していること（`vacuumRoot` が `WeilData.α` でなく `P.α` を使う）。
9. **主不等式の後。** $q_0=18480q$ と取り、$d$ は類 $q_0/2-1$ の**どの**素数でもよい形で使う（判定法が零点密度で $d$ を一つ選ぶ）。$d\to\infty$ は使わない。
   - 動くのは $x\to\infty$ だけ。途中の定理に要るのは、固定した P について「十分大きい $x$ で D がある」こと。

---

## 1. P の欄と、P から作るもの

読み方：Setting の定義（`FieldTower`、`FieldsAndPlaces`、`CMConstants`）は証明まで読んだ。条件の補題の使い手は、依存のデータと grep で全部挙げた。

### 1.1 欄と派生

| 名前 | 式 | 使う条件 |
|---|---|---|
| `q₀`、`d` | 法と素数 | — |
| `dvd_q₀` | $18480\mid q_0$ | — |
| `d_prime` | $d$ は素数 | — |
| `q₀_dvd_and_not_dvd` | $q_0\mid2(d+1)$、$q_0\nmid d+1$ | — |
| `instPrimeSevenModEight` | $d\equiv7\pmod8$ | `d_prime`、$16\mid q_0$、合同 |
| `K` | $\mathbb Q(\sqrt{-d})$（`QuadField P.d`） | なし |
| `l₀ s`、`towerDeg s` | $l_0=3^{\lfloor\log_3s\rfloor+4}>27s$。$\mathrm{towerDeg}=3l_0\cdot2^s$ | なし |
| `q₁ s` | $q_0\cdot\mathrm{towerDeg}\,s$ | なし |
| `q₂ s` | $(q_0d)^{s+6}$。$q_1d\mid q_2$（`q₁_mul_d_dvd_q₂`） | $6\mid q_0$ |
| `E s` | `CyclotomicField q₁ K` | — |
| `irreducible_cyclotomic` | $\Phi_{q_1}$ は $K$ 上既約 | `coprime_q₁_d`（$d\nmid q_1$）← `chiK_eq_one_of_dvd` ← 合同、$16\mid q_0$ |
| `toCycloField`、`IsAbelianGalois ℚ E` | $E\hookrightarrow\mathbb Q(\zeta_{q_1d})$ | なし（ガウス和） |
| `Φ`、`instCommGroupΦ`、`galOfPlace` | $\Phi\cong\mathrm{Gal}(E/K)$（可換群） | $E/K$ がアーベル、$K$ が虚 |
| `placeMulEquiv`、`placeOfInt`、`placeClass` | $\Phi\cong(\mathbb Z/q_1)^\times$。類の写像は $(\mathbb Z/m)^\times$ へ | 既約性 |
| `numInfPlaces_E`、`card_placeClass_eq_one_eq_towerDeg` | $f=\mathrm{towerDeg}\cdot\varphi(q_0)$。類 1 の素点は $\mathrm{towerDeg}$ 個 | $2,3\mid q_0$（`expand_towerDeg_cyclotomic`） |
| `zetaExponent_spec` | $E$ の 1 の冪根はすべて $\zeta$ の冪 | $d\nmid q_1$、$d>64$、$2\mid q_0$ |
| `bigOmega` | $\Omega=e^{\gamma-\mathrm{Re}L'/L(1,\chi_K)}2\pi/\mathrm{rd}_E$ | なし |
| `cmCurve`、`cmPeriod` | $\mathcal O_K$ の複素倍の CM 格子と周期（`choose`） | $d$ と `PrimeSevenModEight` だけ |
| `torsionValueBound`、`vacuumBoundConst` | 曲線のねじれ点の値の上界、$\lceil\cdot\rceil+2$ | $d$ だけ |
| `constantBound` | `vacuumBoundConst`$+(2d+6)+q_0+\lvert\gamma-\mathrm{Re}L'/L\rvert+\sum_{w}\lvert\log\lvert\Phi_{q_0}'(w)\rvert\rvert$ | $d$、$q_0$ |

### 1.2 P の条件から出る補題と、その使い手

確かめた。依存のデータで直接の使い手を全部挙げた。

| 補題 | 主張 | 使う条件 | 直接の使い手 |
|---|---|---|---|
| `two_dvd_q₀`、`three_dvd_q₀` | $2,3\mid q_0$ | 18480 | `expand_towerDeg_cyclotomic`、`placeMulEquiv_placeOfInt`、`zetaExponent_spec`、`two_pow_dvd_q₁` |
| `dvd_d_add_one_div_four_of_dvd_q₁` | $p\mid q_1\Rightarrow p\mid(d+1)/4$ | 合同、$2,3\mid q_0$ | `chiK_eq_one_of_dvd`、`betaKInE_mem_or_star_mem`（α）、`q₁_dvd_pow_ceilLogQ₁`、`isCoprime_of_pow_add_conj_pow_eq`（フレーム）、`cmSign_eq_of_mem_bPlaces` |
| `chiK_eq_one_of_dvd` | $p\mid q_1\Rightarrow\chi_K(p)=1$（$K$ で分解） | 同上 | `coprime_q₁_d`、`not_dvd_q₁_mul_d_of_inert`、`hasNormalForm_jetSeries_atRoot`、`norm_pow_sub_conj_partner_le`、`notMem_bPlaces_of_two_partners`、`not_dvd_q₁_mul_M` |
| `coprime_q₁_d` | $(q_1,d)=1$ | 同上 | `irreducible_cyclotomic`、`zetaExponent_spec`、`span_derivative_cyclotomic_dvd_differentIdeal`、`ne_d_of_placeClass_eq`、OneSidedBound |
| `d_pow_ne_neg_one` | $d^n\not\equiv-1\pmod{q_0}$ | 合同の**両方**（$d^2\equiv1$、$d\not\equiv-1$） | `placeClass_placeOfInt_eq_neg_one_iff`、`ne_d_of_placeClass_eq`、`IsMarked.notMem_bPlaces`、`cmSign_eq_of_mem_bPlaces` |
| `sixty_four_lt_d` | $d>64$ | $18480\le2(d+1)$ | `zetaExponent_spec`（$d-1>2$）、`norm_quadGen_le`、`Magnitudes`、`le_constantBound`、OneSidedBound（$d\ne2$） |
| `thirteen_le_of_chiK_ne_one` | $\chi_K(p)\ne1\Rightarrow p\ge13$ | 13 未満の素数（2,3,5,7,11）は $q_0$ を割る | Sharpness の 3 箇所、`markedFrobeniusCycle`（`five_le_P`）、`isOntoUpToColength…` |
| `q₁_mul_d_dvd_q₂` | $q_1d\mid q_2$ | $6\mid q_0$ | $p_i,N\equiv1\pmod{q_2^2}$ から $p_i,N\equiv1\pmod{q_1d}$ を出す所（7 宣言）、`hasLiftTameOrder` |

### 1.3 18480 の素因子

| 因子 | 使う所（確かめた） |
|---|---|
| $2^4$ | $d\equiv7\pmod8$（`instPrimeSevenModEight`）。$5040\mid q_1$（`towerRoot5040_spec`）。$4\mid q_0$（`zetaFactorPhase_spec`、`baseTwoExponent_spec`、DataScales:218、Existence:503）。$12\mid q_1$（`twelve_dvd_q₁`） |
| $3$ | `expand_towerDeg_cyclotomic`（$\Phi_{q_1}(X)=\Phi_{q_0}(X^{\mathrm{towerDeg}})$ には、$q_1/q_0$ の素因子が $q_0$ を割ることが要る）。$5040$ の $3^2$（もう一つの 3 は towerDeg から）。`hasLiftTameOrder.three_dvd` |
| $5$ | $5040$。`not_q₂_dvd_mul_pow_mul`（$\ell$ と違う素数 2 か 5 の $s$ 乗が $q_2$ を割る）。CrystallineDefectData:33（$\ell<7$ なら $\ell\mid q_0$。`dvd_primorial_iff`） |
| $7$ | $5040=7!$（Lib の `HasPrimitiveRoot5040`。`WeilData` が継承する。LowerBound・PoincareMap・Lattice で一般に仮定する）。`thirteen_le` |
| $11$ | `thirteen_le` だけ（grep で `11 ∣`・`eleven`・`2310` は見つからない） |

**$p\ge13$ を使う側（読んだ）。**
- `a_pow_four_le_pow_pow`：$3^m\le(p^e)^N$ の形で、$p\ge3$ で足りる。
- `padicValNat_factorial_add_add_le`：仮定は `3 ≤ p`。
- `leastValLE_six_of_isCouplingFamily`：`2 < p`。
- `five_le_P`：$p\ge5$。

→ **11 と、`thirteen_le` に使う 7 は、効いていない見込み。** 推測。GeneralCases:138 などの `lia` の中は読み切っていない。

### 1.4 $d\equiv q_0/2-1$、$s$、$q_1$、$q_2$ の役目

- **$d\equiv q_0/2-1$**：1 節の結論 6 のとおり。`PrimeSevenModEight d` は、この合同と $16\mid q_0$ から出るインスタンスである。曲線の側（`CMLattice d`、`cmCurve`）は、これと $d$ だけを使う。
- **$s$（towerExp）**：D では $m^{22}=2^s$。
  - $\mathrm{towerDeg}=3l_0 2^s$ は、類 1 の素点の数（$\#\Phi_a$）になる。
  - $l_0>27s$ は、疎の条件の指数の範囲（`IsSparse` の $j<l_0$）と、ベーレンド集合（$1+3l_0q_0$ の位数が $2^s$。`baseTwoExponent_spec`）に使う。
- **$q_1$**：$\zeta$ の位数。$\Phi\cong(\mathbb Z/q_1)^\times$。フレームの長さ。真空の上界 $e^{Cq_1^2}$（`IsVacuumScale.norm_gal_le`）。
- **$q_2=(q_0d)^{s+6}$**：$p_i,N\equiv1\pmod{q_2^2}$ にして、$E$ で完全分解させる（$q_1d\mid q_2$）。剰余指標 `chiMLocal` は位数 $q_2$ の冪。$p^s\mid q_2$（$p=2,5$）は `not_q₂_dvd_mul_pow_mul` で効く。

## 2. P を取る宣言の数

読み方：機械の集計。
- 宣言の型の直接の依存（`decls.deps.tsv` の type_deps）に `New.Parameters` があるものを数えた。`New.Data` もあれば「D」、なければ「P だけ」。
- `internal` と、自動生成（rec、casesOn、noConfusion、congr_simp、ctor、injEq、sizeOf など）は除いた。
- 道具は `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/pgen/p_decls.py` と `filt.awk`。
- 表は同じフォルダの `p-decls.tsv`（除く前）と `p-decls-f.tsv`。

| フォルダ | P だけ | D |
|---|---:|---:|
| Setting（FieldTower 32、FieldsAndPlaces 27、CMConstants 5、AdmissibleData 4、Magnitudes 1） | 69 | 176 |
| NumberTheory.Fields | 207 | 275 |
| NumberTheory.Size・LValues・Twist・PrimeSums | 0 | 127 |
| ThetaFunction | 206 | 9 |
| JetEstimates | 44 | 21 |
| ThetaLift | 34 | 308 |
| UpperBound | 16 | 158 |
| OneSidedBound | 2 | 2 |
| LowerBound・AutomorphicForm・YoungDiagram・BesselPoincare・MainInequality | 0 | 1,535 |
| 計 | **578** | **2,611** |

まとまり別（P だけ）：

| まとまり | P だけ |
|---|---:|
| S1 | 59 |
| S2 | 5 |
| S3 | 4 |
| S4 | 1 |
| N2 | 100 |
| N3 | 30 |
| N4 | 75 |
| N6 | 2 |

残りは ThetaFunction・Jet・ThetaLift・UB（まとまりの表に無い）。

## 3. 段の表

読み方：機械の集計。種の付け方と、主な定義（約 40）は読んだ。

**方法。** `New.Parameters` の定数に、旗を手で付けた（種）。たどりは種で止める。
- CM：$E$、$\Phi$、体・CM 型・`WeilData` のインスタンス。
- K：$d$、$K$、$K$ 代数。
- CRV：`cmCurve`、`cmPeriod`。
- AB：`instCommGroupΦ`、`galOfPlace`、アーベルのインスタンス。
- CYC：$q_0,q_1,q_2,\zeta$、`placeMulEquiv`・`placeOfInt`・`placeClass`、既約性、`towerDeg`。
- COND：条件の補題。

旗の和集合で段を決めた。
- 主張の段：型の依存から、定義の型と値だけをたどる。
- 証明の段：型と値を全部たどる。New の中だけ。

道具は `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/pgen/p_tiers.py`、表は `p-tiers.tsv`。

| フォルダ | ① | ①+K | ② | ③′ | ③ | ④ | 証明で ④ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Setting | 4 | 9 | 5 | 6 | 34 | 11 | 23 |
| NT.Fields | 10 | 13 | 0 | 12 | 172 | 0 | 77 |
| ThetaFunction | 15 | 36 | 8 | 2 | 145 | 0 | 74 |
| JetEstimates | 7 | 3 | 0 | 0 | 34 | 0 | 16 |
| ThetaLift | 6 | 4 | 0 | 3 | 21 | 0 | 20 |
| UpperBound | 8 | 1 | 0 | 0 | 7 | 0 | 4 |
| OneSidedBound | 0 | 0 | 0 | 0 | 2 | 0 | 2 |
| 計 | **50** | **64** | **13** | **23** | **417** | **11** | **234** |

**④ に届く入口。** 入口の補題も種にした版（`p_tiers_gates.py` → `p-tiers-gates.tsv`）で数えた。

| 入口 | 届く宣言の数 | 中身 |
|---|---:|---|
| `span_derivative_cyclotomic_dvd_differentIdeal` | 158 | $d\nmid q_1$ |
| `betaKInE_mem_or_star_mem` | 98 | $p\mid q_1\Rightarrow p$ は $K$ で分解 |
| `expand_towerDeg_cyclotomic` | 78 | $2,3\mid q_0$ |
| `two_pow_dvd_q₁` | 45 | — |
| `placeMulEquiv_placeOfInt` | 28 | — |
| `zetaFactorPhase_spec` | 27 | $4\mid q_1$ |
| `q₁_dvd_pow_ceilLogQ₁` | 17 | — |
| `isCoprime_of_pow_add_conj_pow_eq` | 14 | — |

→ 条件は「体の作り方」の、ごく少数の補題から入る。仮定として外に出すのは易しい（推測）。

**代表を読んだ判断**（主張と定義を読んだ）：

| 段 | 代表 | 理由 |
|---|---|---|
| ① | `V₁₂`、`indicatorDatumAt`、`diagonalWeight`、`Kernel.raises`、`prod_phi_eq_norm`（$K$ 付き） | 体とインスタンスだけ |
| ② | `cmCurve`、`latticeModule_cmCurve`、`torsionValueBound`、`areaScale`$=\sqrt{2\pi/\sqrt d}$、`cmPeriod_mem_cmCurve_lattice` | $d$ だけ |
| ③′ | `instCommGroupΦ`、`galOfPlace`、`starConjugateEmbedding`、`placePerm` | $\mathrm{Gal}(E/K)$ がアーベルで、$\Phi$ に移る |
| ③ | 4 節 | — |
| ④ | Setting の 11（1.2 の補題） | — |

## 4. 円分体であることが本当に効く所

読み方：主張と定義を読んだ。$\alpha$ と `vacuumScale` を「抽象のデータ」とみなした実験は機械（`EXTRA_CM_SEEDS="α,vacuumScale"`。表は `p-tiers-exp.tsv` と `cyc-entries.tsv`）。

| 宣言 | 主張・定義 | 何が要るか |
|---|---|---|
| `placeMulEquiv`、`placeOfInt`、`placeClass` | $\Phi\cong(\mathbb Z/q_1)^\times$ | $E=K(\zeta_{q_1})$ で、$\Phi_{q_1}$ が $K$ 上既約 |
| `frobElem`、`smul_eq_iff_exists_frobElem_pow`、`q_eq_pow_orderOf_frobElem` | $p\nmid q_1d$ のフロベニウスは $(\text{place}(\chi_K(p)p),\chi_K(p))$。分解群は、その冪で生成される | $E/\mathbb Q$ アーベル、$E\subset\mathbb Q(\zeta_{q_1d})$。③′ では書けない |
| `partner`、`partnerPerm`、`IsCouplingFamily` の `pr` | $\tau\mapsto\mathrm{place}(-p^e)\tau$ | 分解しない $p$ のフロベニウスが共役と $-p$ の積であること（上の行） |
| `IsSharpnessLevel` | $\pi\bar\pi=M$、$\chi_K(p)\ne1\Rightarrow p\nmid q_1M$ | $q_1$ が要る |
| `Data.aPlaces`、`bPlaces` の条件、`IsSparse`、`behrendPlaces_spec`、`sparsePlaces_spec` | 類 $\pm1\pmod{q_0}$。$\tau/\sigma\equiv\pm\ell^i$ の禁止 | $(\mathbb Z/q_1)^\times$ の群と、塔の形 $q_1=q_0\cdot3^c2^s$ |
| `relDifferentGen`、`differentIdeal_eq_span_relDifferentGen`、`α`、`instWeilDataE` | $\mathfrak D_{E/K}=(P'(\zeta))$。$\alpha$ は $\beta=(1+\sqrt{-d})/2$ を割る素点で $1/P'(\zeta)$ | $\mathcal O_E=\mathcal O_K[\zeta]$（$d\nmid q_1$）と、$q_1$ の素因子が $K$ で分解すること |
| `zetaCorrectionUnit`（分裂指標 $\upsilon$） | $E$ の 1 の冪根は $\delta/\bar\delta$（$N_{E/K}\delta=1$） | `zetaExponent_spec`（$\mu_E=\mu_{q_1}$。$d>64$） |
| `IsThetaProduct`、`zetaCoord`、`zetaLinearSeries` | フレーム $\{\zeta^k/q_1\}_{k<q_1}$ に沿ったテータの積 | $E/K$ の、$\zeta$ の冪のタイトフレーム |
| `orbit`、`dualVector`、`cyclotomicQuotient`、`frameCopies_spec`、`pairedOrbitLength_spec` | $\zeta^i\tau(y)$ の軌道、$\Phi_{q_1}(X)/(X-\zeta)$ | 同上 |
| `IsVacuumScale.norm_gal_le` | 共役が $\le e^{Cq_1^2}$ | 数 $q_1$ が上界に入る |
| `towerRoot5040` | $\zeta^{q_1/5040}$ | `HasPrimitiveRoot5040 E` を与えるだけ（使う側は ①） |

**ヴェイユのデータの $\alpha$ は、Lib の `WeilData` の欄である（①）。** それなのに、`vacuumRoot`・`periodFactor`・`jetScale` は `P.α` を直接使っている。そのため ① の主張に円分が漏れている。直す余地がある（推測）。

## 5. D の側

読み方：機械の集計。D の欄と、その定義は読んだ。

**主張に直接出る P の定数**（D を取る 2,611）：

| 中身 | 数 |
|---|---:|
| P の定数なし | 1,063 |
| 体だけ（$E$、`Field`・`CMType`・`WeilData`・`NumberField`・`HasPrimitiveRoot5040` のインスタンス） | 1,410 |
| 体と $d$・$K$ | 37 |
| その他 | 101 |

「その他」の内訳：`instCommGroupΦ` 26、$q_2$ 15、$q_0$ 12、`vacuumScale` 7、`partner` 7、`bigOmega` 7、$q_1$ 6、$\zeta$ 5、`constantBound` 4 など。

`D.E`、`D.q₁`、`D.aPlaces` のような Data の名前空間の定義を通したものは、この数に入らない。

**D の欄で P に依るもの：**
- $q_1x_1\mid b$。
- $\Phi_b$ は類 $-1\pmod{q_0}$。$\mathrm{towerDeg}\,s\le\#\Phi_b\log b$。
- `P.IsSparse`（$(\mathbb Z/q_1)^\times$）。
- $p_i,N\equiv1\pmod{q_2^2}$。
- $\log N\in[\,$`P.logLevelMin`$\,,\,\cdot+\sqrt{\log b}]$（$\mathrm{rd}_E$ を含む）。
- $\bar\pi_M\in\mathcal O_K$、$\pi_N\in\mathcal O_E$。
- $10^{12}\,$`P.constantBound`$\le\log\log b$。

**D の存在（`DataExistence`）が使う P の条件**（確かめた）：

| 使う所 | 条件 |
|---|---|
| `levelPrimeInLogWindow_spec`、DataScales:218、Existence:503 | $4\mid q_0$ |
| `baseTwoExponent_spec` | $2^2\mid q_0$ |
| `exists_prime_pair_norm`、`IsLargeScale.q₁_mul_d_le` | $q_1d\mid q_2$ |
| `LevelRange` | $d$ は素数 |
| `PrimeWindowNorms` の $\pi_N$ | $5040\mid q_1$ |
| ベーレンド集合 | $\mathrm{ord}(1+3l_0q_0)=2^s$ |

## 6. P を外した時の姿（案。推測）

(a) **自然な束**。7.2 の「大きな構造体を作らない」に合わせて、小さく分ける。

| 束 | 中身 | 使う所 |
|---|---|---|
| 虚二次体 | `(d) [Fact d.Prime] [PrimeSevenModEight d]` | `CMLattice d`、`cmCurve`、`chiK`。②（ThetaFunction の曲線の側は、もうこの形） |
| CM 体のデータ | `{E} [Field E] [NumberField E] [CMType E] [WeilData E]` | ①。$\alpha$・$\upsilon$・$\jmath$ は `WeilData` から取る（`vacuumRoot` を書き換える） |
| $K$ の上の円分体 | `(q) [NeZero q] [Algebra K E] [IsCyclotomicExtension {q} K E]`。仮定は $d\nmid q$、「$p\mid q\Rightarrow\chi_K(p)=1$」、$5040\mid q$ | ③。$\Phi\cong(\mathbb Z/q)^\times$、`frobElem`、`partner`、差積 $P'(\zeta)$、$\alpha$ の構成、フレーム |
| 塔の形 | $q=q_0\cdot3^c2^s$、$2,3\mid q_0$ | 類 1 の素点の数、ベーレンド集合、`IsSparse` |
| 類 $-1$ の性質 | $d^n\not\equiv-1\pmod{q_0}$ | b 素点の 4 補題 |

- $d>64$ は「$\mu_E=\mu_q$」のためだけ。仮定に名前を付けて出せる。

(b) **P を作るのは最後だけにできるか。** できる見込み。
- 理由：条件の入口は 1.2 の 10 個ほどしかない（3 節の表）。
- 束「$K$ の上の円分体」のインスタンスを P から作るのは、Setting と OneSidedBound だけになる。

(c) **できない、または重い所。**
- `constantBound`：P の四つの定数の和で、D の条件 S1 に入っている。束ごとの定数に分けて、主不等式で一度だけ和にする必要がある。
- `vacuumScale`：`choose` で取っている。値が要るかを 7.3 の三つの問いで調べる要がある。
- 曲線の側と円分の側が、テータ積（`IsThetaProduct`）で出会う：`CMLattice P.d`、フレーム $\zeta^k/q_1$、$\alpha$。ここは束を三つ取ることになる。
- `frobElem`・`partner` は $E/\mathbb Q$ がアーベルであることに依る。③′（$K$ の上でだけアーベル）には下ろせない。

## 7. 主不等式の後

読み方：`OneSidedBound.lean`、`Criterion.lean` の主張と証明を読んだ。`endgame-grh.tex` は該当の節を grep で読んだ。

| 段 | P・$q_0$・$d$ の動き | 途中に要るもの |
|---|---|---|
| `Data.primeRemainder_le` | P と D を固定 | 主不等式（`star_inequality`）と $\#\Phi_a=\mathrm{towerDeg}$、$\#\Phi_a\le\#\Phi_b\log b$ |
| `eventually_exists_data_scales` | P を固定し、$x\to\infty$ | $D.x=x$、$\log b\le2x^\varepsilon$、$\sqrt x\le m$、$x^{\varepsilon/12}\le\log x_1$ の四つ |
| `eventually_abs_primeRemainder_exp_le` | P を固定 | $d\ne2$（`sixty_four_lt_d`）、$(q_0,d)=1$（`coprime_q₁_d`）。素数定理だけ |
| `eventually_primeRemainder_le_rpow` | $q_0$、$d$ を受け取り、P を組み立てる（唯一の構成） | $18480\mid q_0$、$d$ は素数、$d\equiv q_0/2-1$ |
| `grh` | $q_0=18480q$、$d_0=9240q-1$ | 判定法の仮定：$8\mid q_0$、$d_0\equiv7\pmod8$、$(d_0,q_0)=1$ |
| `LFunction_ne_zero_of_primeRemainder_le` | 類 $d_0\bmod q_0$ の**すべて**の素数 $d$ で片側評価を仮定し、零点密度で一つ選ぶ | 片側評価が、類の中のどの $d$ でも成り立つこと |

→ $d\to\infty$ も $q_0$ の取り替えも、途中の定理には要らない。要るのは「固定した任意の P で、$x\to\infty$」である。
→ $18480$ が要るのは片側評価（データの構成）の側だけ。判定法が要るのは $8\mid q_0$ だけである。

## 確かでない所

- **11 と 7（`thirteen_le`）が不要という見立て。** 使う側で読んだのは `a_pow_four_le_pow_pow`、`padicValNat_factorial_add_add_le`、`leastValLE_six…`、`five_le_P` である。GeneralCases:138・190 と MarkOperator:150 の後の `lia`・`isLargeDegree_of_le_card` の中で $\ge13$ が要るかは確かめていない。
- **段の分け方は機械である。** 種の旗は手で付けた（$E$ と体のインスタンスを ① として止めた）。
  - 主張の台は定義の値までたどるので、「いまの定義では ③」と「本質的に ③」は区別できない。
  - 4 節の判断は、代表を読んだもので、全部ではない。
- **数え方の違い。** 「P だけ」578 と、依頼の約 470 は、数え方が違う。自動生成の除き方も、型名の照合で行った。
- **`vacuumRoot` を `WeilData.α` に替えられるか。** ① に落ちるという見立ては、定義が一致する（`instWeilDataE.α := P.α`）ことからの推測である。Lean では試していない。
- **6 節の束の案。** Lean で組んでいない。`IsCyclotomicExtension {q} K E` で、$\Phi$ の群の構造（いまは `CyclotomicField` と `lift` で作る）が同じように書けるかは未確認。
- **D の存在が条件をどこで使うか。** grep と依存のデータで拾った範囲で書いた。`by cbv` や `norm_num` の中の、名前の出ない使い方は落ちうる。
- **作ったもの。** すべて `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/pgen/` にある。
  - 道具：`p_decls.py`、`filt.awk`、`p_tiers.py`（環境変数 `EXTRA_CM_SEEDS`・`OUT_NAME` で実験ができる）、`p_tiers_gates.py`、`cyc_entries.py`。
  - 表：`p-decls.tsv`、`p-decls-f.tsv`、`p-tiers.tsv`、`p-tiers-gates.tsv`、`p-tiers-exp.tsv`、`cyc-entries.tsv`（最後の実行は実験の版）。
  - 汎用にしてから `study/tools` に移すかは未判断。
- grep が一つ、背景に残った（ファイルを渡し忘れたもの。読むだけで害はない）。

## 追記：5040 は何のためか（2026-12-02。メインのチャットが、Lib の該当の所を読んだ）

読み方：類 `HasPrimitiveRoot5040` の定義と注釈、`Lib/General/NumberTheory/CMRootsOfUnity.lean` の全部、類を直接開く所（`exists_primitive_root` の使い手 20 か所）の、開いた直後の数行を読んだ。間接の使い方（開いた先の補題の中）は追っていない。

- 仮定は「CM 体 $E$ が、1 の原始 $5040 = 7!$ 乗根を含む」。$5040 = 2^4\cdot3^2\cdot5\cdot7$。
- **実際に取り出して使っているのは、位数 4、7、3 の根だけ**（`divisorRoot ζ n` $= \zeta^{5040/n}$ の $n$ は、4、7、3 の三つしか現れない）。
  - **位数 4**：$i$（$i^2 = -1$、$\bar i = -i$）。`fourthRoot_spec`。使い手が最も多い（エルミート形式の分類＝ランドヘルの定理、ヴィットの定理、ヴェイユ表現のコサイクル、隣の格子、PEL のデータ、二次の降下）。
  - **位数 7**：$\omega = -(\eta + \eta^2 + \eta^4)$（$\eta$ は原始 7 乗根。ガウス周期。$\omega + \bar\omega = 1$、$\omega\bar\omega = 2$、つまり $\omega = (1 \pm \sqrt{-7})/2$）。`quadraticPeriod_spec`。$2$ が分解するので、$2$ の上の素点は共役で固定されない。
  - **$i$ と $\omega$ を合わせて**：$y = i\omega$ は $y - \bar y = i$（単数）。`skewUnitGenerator_spec`。これから、$E$ は最大実部分体 $E^+$ の上で、すべての有限素点で不分岐（差積が自明。`differentIdeal_eq_top_of_add_star_eq_one`）。注釈は、こういう体を「安定に不分岐」と呼んでいる。共役で固定される素点のノルムは $r^2$、$r \equiv 3 \pmod 4$（`FrobeniusOrbits`）。
  - **位数 3**：一か所だけ（`FinPlace.four_le_q`、`Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean`）。$1 + X + X^2$ は $\mathbb{F}_2$ に根が無く、$1 + X^2$ は $\mathbb{F}_3$ に根が無いので、どの有限素点の剰余体も元が 4 個以上。
  - ほかに、次数が 3 以上であること（無限素点が二つ以上。`CMExtensions`。$\varphi(5040)$ から）。
- **$5$、$3^2$、$2^4$ は、根としては使われていない**（読んだ範囲で）。要るのは $4\cdot3\cdot7 = 84$ 乗根で足りる見込み。$5040 = 7!$ は、きりのよい数として選んだもの、と読める（推測）。
- P の側では、$5040 \mid q_1$ のために、$18480$ の因子 $2^4$、$3$（もう一つの 3 は塔の次数から）、$5$、$7$ を使っている。上が正しければ、$5$ は、この目的には要らない（ほかの使い道は、上の 1.3 節）。
