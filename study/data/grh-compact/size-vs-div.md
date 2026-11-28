## grh-compact：上界での大きさの側（①）と整除性の側（③）

大きさの側：`weylNormSq_Bmu_le`（Columns.LocalStatement:198）。整除性の側：`exists_indexDvd_Bmu_divisible`（Columns.LocalStatement:280）。それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。

|  | 宣言の数 |
|---|---:|
| 大きさの側 | 124 |
| 整除性の側 | 288 |
| 共有する道具 | 31 |
| 大きさの側だけ | 93 |
| 整除性の側だけ | 257 |

### 共有する道具

モジュール：`Seesaw.IndexTypes`（10）、`Curve.LiveSum`（6）、`Columns.ColumnDefs`（6）、`Seesaw.NamesAtSplitLevel`（3）、`Columns.ChainValuation`（2）、`Exchange.CrudeModularData`（1）、`Trace.GoodIdempotent`（1）、`Columns.SizeEstimates`（1）、`Seesaw.AdmissibleComb`（1）

定義：`BlockIndex`、`BlockIndex.equivSum`、`Bμ`、`Column`、`RowIndex`、`Y`、`borderU`、`branchExp`、`branching`、`columnsY`、`forcedPart`、`gain`、`keptColumns`、`lastIndexEquiv`、`localAsk`、`nonsplitPrimes`、`restrictToY`、`shape`

定理（8 行以上）：`IsJointlyInvariant.sum_chain_mem_nsmul`、`exists_chain_eq_sum`

### 片方だけ

大きさの側だけのモジュール：`Seesaw.IndexTypes`（52）、`Columns.ColumnDefs`（7）、`Columns.SizeEstimates`（7）、`Seesaw.NamesAtSplitLevel`（6）、`Exchange.CrudeModularData`（6）、`Columns.ChainValuation`（4）、`Exchange.LValueRatio`（2）、`Curve.LiveSum`（2）

整除性の側だけのモジュール：`Seesaw.NamesAtSplitLevel`（54）、`TwistedHecke.TwistingData`（43）、`Columns.JetExponentBound`（17）、`Seesaw.LiftCharacters`（15）、`Columns.ChainValuation`（14）、`TwistedHecke.RootLemma`（12）、`TwistedHecke.Counting`（10）、`TwistedHecke.FrobeniusFactors`（10）、`Columns.LocalStatement`（9）、`TwistedHecke.InterlacingCone`（8）、`Seesaw.AdmissibleComb`（8）、`Exchange.CrudeModularData`（8）

### 合流点と、根がどちらの側を使うか

合流点（両方の側に依存する New の宣言のうち極小のもの）：`short_forms`（Endgame.ShortAndEnough:134）

| 根 | 宣言 | 大きさの側を使う | 整除性の側を使う |
|---|---:|---:|---:|
| A（a と b） | `short_forms` | ○ | ○ |
| B | `enough_forms` | — | — |
| 上界の不等式 | `exists_family_covolumeSq_le` | ○ | ○ |

```mermaid
flowchart TD
  s0["上界の不等式<br/>exists_family_covolumeSq_le"]
  s1["A（a と b）<br/>short_forms"]
  s2["B_μ の大きさ<br/>weylNormSq_Bmu_le"]
  s3["B_μ の整除性<br/>exists_indexDvd_Bmu_divisible"]
  s4["鎖を和に展開<br/>exists_chain_eq_sum"]
  s5["①<br/>norm_jet_le_of_isAdmissibleComb"]
  s6["③′ 持ち上げ一本<br/>IsGoodDatum.mem_raises"]
  s7["ヤング図形<br/>κ"]
  s0 --> s1
  s0 --> s7
  s1 --> s2
  s1 --> s3
  s1 --> s7
  s2 --> s4
  s2 --> s5
  s2 --> s7
  s3 --> s4
  s3 --> s6
  s3 --> s7
  s4 --> s7
  s6 --> s7
```

図：主な宣言だけを残し、間を飛ばした依存（X → Y は、X からほかの節点を通らずに Y に届くこと）。

