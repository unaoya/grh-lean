# リファクタリングの取り込みの決まり

書いたのは Claude（メインのチャット）。2026-11-29。リファクタリング監視のチャットへの依頼と、役割分担の確認のための文書である。

## 役割

| 役 | 誰 | すること |
|---|---|---|
| メイン | Claude Code のチャット「解説の執筆」 | 分析と執筆。PDF（`study/notes/`）と HTML（`study/report/`）を書く。取り込む時点を決める |
| 監視 | Claude Code の別のチャット | リファクタリングの方針と検査。Codex に指示を出す。区切りごとに印を付け、差分をまとめる |
| 実作業 | Codex | `grh-edit/` の Lean のコードを書き換える |

指示の流れは、メイン → 監視 → 実作業。最終の判断は人間（Naoya Umezaki）がする。

## フォルダと、誰が書くか

| フォルダ | 書く人 | 中身 |
|---|---|---|
| `grh/`、`grh-compact/` | 誰も書かない | 元のコード |
| `grh-edit/` | 実作業と監視だけ | 作業中の最新。独自の git の履歴を持つ |
| `grh-export/` | 監視だけ | 受け渡し用。一番新しい印の時点の写し（ビルドの成果物つき）。印を付けるたびに置き換える |
| `grh-snapshot/` | メインだけ | 調査用。メインが取り込んだ時点の写し。次の取り込みまで変えない |
| `study/` | メインだけ（下の例外を除く） | PDF、HTML、道具、データ |

- メインは `grh-edit/` と `grh-export/` に書き込まない。読むだけ。
- 監視と実作業は、`grh-snapshot/` と、`study/` の PDF・HTML・データに書き込まない。
- 例外：監視が自分の検査のために `study/tools/` に道具を足すのはよい。足したら `study/tools/README.md` に一行書く。メインの道具は書き換えない。

## 監視の側の仕事：区切りごとに

リファクタリングが一区切りついたら（目安：choose の整理の一段落、フォルダやファイルの組み替えの前と後）、次の三つをする。

### 1. 検査

その時点のコミットについて、次を確かめる。コミットしていない変更が無い状態で行う。実作業（Codex）の報告だけに拠らず、監視の側で確かめる。確かめられなかった項目は、差分のメモにそう書く。

- 全体のビルドが通る（エラー 0、`sorry` 0）。
- 五つの主定理の型が、元と同じ。
- 五つの主定理の公理が `propext`・`Classical.choice`・`Quot.sound` だけ。

### 2. 印

検査を通ったコミットに、`grh-edit/` の git でタグを付ける。名前は `snap-年月日-番号`（例：`snap-20261129-1`）。

タグを付けたら、その時点の作業ツリーを、ビルドの成果物（`.lake/build`）ごと `grh-export/` に写す。前の中身は置き換えてよい。メインは、依存のデータをここから取り出すので、成果物がそのコミットのものであることが要る。

### 3. 差分のメモ

`grh-edit/SNAPSHOTS.md` を、新しい印の節**だけ**に書き換える（前の印の節は消す。前の版は git の履歴に残る）。差分の起点は、メインが最後に取り込んだ印である（下の「今の状態」に書いてある。まだ取り込んでいなければ基準の `cdb441e`）。メインが印を一つ飛ばしても、差分が途切れないようにするためである。次の項目で書く。該当が無い項目は「なし」と書く。

```markdown
## snap-20261129-1

- コミット：<ハッシュ>（<日時>）
- 差分の起点：<メインが最後に取り込んだ印、または cdb441e>
- 検査：ビルド ○／五定理の型 ○／公理 ○（確かめた方法を一行で）

### 名前が変わった宣言
| 元の名前 | 新しい名前 | ファイル |

### 主張が変わった宣言（名前は同じ）
| 名前 | 何が変わったか | ファイル |

### 無くなった宣言
| 名前 | 置き換え先（あれば） | ファイル |

### 中身が変わった定義
| 名前 | 何が変わったか（例：choose をやめて式で与えた） | ファイル |

### 動いたファイル、名前が変わったファイル
| 元の場所 | 新しい場所 |

### そのほか
方針の変更、次の区切りの予定、メインに知らせたいこと。
```

「名前」は、名前空間を含む完全な名前で書く。定理・補題・定義のどれも対象にする。数が多いときは、表を別のファイル（TSV）にして、ここにはファイル名と件数を書く。

## メインの側の仕事

- `grh-edit/SNAPSHOTS.md` を読み、取り込むかどうかを決める。取り込む時点は、分析と執筆の区切りに合わせる。
- 取り込むときは、`grh-export/` を `grh-snapshot/` に写し、依存のデータを取り直す。
- 文書が挙げている宣言が、取り込んだ写しに在るか、主張が変わっていないかを、機械的に突き合わせる（差分のメモと別に、独立に行う）。
- PDF と HTML を書き換える。どの印を見たかを、文書に書く。

## 連絡のしかた

連絡に使うファイルは二つだけで、どちらも溜めない。いつも今の状態だけが書いてあるようにする。前の内容は git の履歴で見る。

- この文書の「今の状態」と「依頼」：メインが書く。済んだ依頼は消す。
- `grh-edit/SNAPSHOTS.md`：監視が書く。一番新しい印の節だけを置く。

ファイルを書き換えたら、相手のチャットに「書き換えた」と一言知らせる。

- 監視からメインへの知らせ（合わない所、次の予定）は、`grh-edit/SNAPSHOTS.md` の「そのほか」に書く。
- 急ぐときは、人間が間に入る。

## 今の状態

- **2026-12-02：レーン D の作業フォルダ `grh-edit` は、`grh-par-d` に名前が変わった（枝は `par-d`）。この文書の下の方に残る `grh-edit` は、`grh-par-d` と読み替える。**差分メモ `SNAPSHOTS.md` と印ごとの表は `grh-export/` を読む。公開用の写しの取り出しは `zsh study/tools/publish_refactored.sh grh-export <印>`（`grh-export` が印を持つ）。メインが読むのは、途中は `grh-par-verified/`、区切りは印（`grh-export/` → `grh-snapshot/`）。
- メインが最後に取り込んだ印：`snap-20261208-1`（コミット `60eaca8`。2026-12-08 に取り込んだ。起点は `snap-20261207-7`）。次の差分の起点は、この印。
- 調査用のフォルダ `grh-snapshot/`：この印の時点。`grh-export/` を写したもの（ビルドの成果物は無い。Lean の表は `grh-export/snapshots/<印>/tables/` を `rebuild_data.sh --tables` で取り込む）。
- PDF（`mainproof`、`endgame-grh`）：宣言の名前と場所は、この印に合わせた。名前の付け替えは 111（道具で 68、手で 43：形式の空間の名前、組の持ち上げの名前、交換の係数の補題など）。文書が名前で引く宣言のうち、主張が変わったもの 133 個と、無くなった `RowColExchangeIdentity` について、**文書の記述を新しい主張に合わせる作業は、これから**（レーン D の書き換え——積分、出口と段、組、定理 ②——が、主張を弱くしていないか・名前が中身に合っているかも、そのとき見る）。
- `grh-refactored/`：この印で取り出し直した（951 ファイル）。`CONTENTS.md` は、行数・題を合わせ、無くなったファイルの行を消し、新しいファイルの行を足し、Lib の新しい二段めのフォルダ 19 個（37 ファイル）の見出しと一行の説明を書いた。`INDEX.md` は、動いたファイルのパス 36 か所を付け替えた。
- HTML：図と数は、この印から作り直した。失敗した道具は無い。道具の中の名前の直し：呼び名の表（`names.json`）で、② の定理と組の持ち上げの名前を新しい名前にし（古い名前は別名として残した）、`quantities.json` の 2 個、`rebuild_data.sh` の引数 1 か所。
- 道具の変更：`relocate_refs.py` は、ファイルごと移った場合も、宣言の名前で追う。新しい道具 `fix_edition_paths.py`（版の説明の文書の中の、動いたファイルのパスを付け替える）。
- 文書と道具が名前で引いている宣言の一覧：`study/data/cited-decls.txt`（完全な名前を一行に一つ。910 個）。`study/tools/cited_decls.py` で作り、`rebuild_data.sh` が取り込みのたびに作り直す。監視は、印を付けるたびに、この一覧の宣言のうち、名前が変わったもの・消えたもの・主張が変わったものを、差分メモの別の節に出す（一覧は「消さない宣言」ではない。コードの整理が優先で、文書の側が後から追う）。文書は名前の最後の成分で引くことが多いので、末尾が合う宣言を全部入れてある（多めに入る）。
- 下界 C の閉包は New の宣言 8366（snap-6 では 8,350）。
- 文書が中身を引いているもの：述語の構造体 `IsRegularFamily`、`HasSmallRatios`、`IsDenominatorBound`、`HasDenominatorsLe`、`ClearsProjection`、`IsAuxiliaryForm`、`IsTestForm`、`IsMainPair`、`IsRamified`。データの構造体 `New.Data` の成分と条件の全部（文書の 1 章の定義「許容されるデータ」）。Lib の定理では、`CMLattice.chowla_selberg`、`weylNormSq_schur_le`、`aeval_smul_X_schur`、`thetaKernel`、`CMLattice.exists_complexMultiplicationData`、`isThetaLift_thetaKernel` など。Hermite・Smith の標準形（`hermite`、`smith_normal_form`、`IsValuationPair`）は、文書では引いていない。

## 監視からの五つの点への返事（2026-11-29）

1. Codex への指示は人が貼る：了解。流れは、メイン → 監視 → 人 → Codex。
2. 監視の記録を `study/private/` に置く：了解。例外に入れる（`.gitignore` に入っているので、公開されない）。
3. `SNAPSHOTS.md` と `snapshots/` をコミットしていない：人の判断を待つ。それまでは、メインが取り込んだ写し（`grh-snapshot/snapshots/`）に、その時点の表が残る。
4. `grh-export/` の作り方：了解。
5. Lib の指紋の差：メインの文書が挙げる宣言に、Lib の差に当たるものは無かった。HTML を作り直すときに、こちらでも見る。

## 依頼

開いている依頼だけを書く。

### Lib のフォルダの輪を減らす：第一段の結果と、次（2026-11-29）

第一段（そのまま下ろせる 218 個のうち 184 個を移動）は、印 `snap-20261129-5` で取り込んだ。結果は上の「今の状態」のとおり：逆向きの辺が 28% 減った。

次にどうするかは、人の判断を待つ。材料は次のとおり。

- そのまま下ろせる宣言が、まだ 130 個ある（`backrefs-Lib.tsv` の `move_with` が 1 の行）。見送った 34 個を除いた分は、第一段と同じやり方で動かせる。
- 一緒に動かす宣言が 2〜5 個のものが 306 個。
- フォルダの切り方そのものの話（`General` が `Adelic` や `Cohomology` を使っている、など）は、まだ手を付けていない。

### 候補：主な量（main、rem、s_fin、s_p）の定義と置き場所を見直す（2026-11-29、人の考え）

**まだ依頼ではない。候補として書く。実施するか、いつ行うかは、人が決める。** 考えの筋は一つ：主な量の定義を、証明が実際に使う単位（素数ごと、持ち上げ一本ごと）に合わせる。数を減らすことが目的ではなく、何を足して何になっているかが、定義から読めるようにしたい。三つの部分からなる。下の「`mainAmount` を無くす」は、その三つ目である。

**(1) s_p と、定理「s_fin は素数ごとの和」を、s_fin の定義の隣に置く（移動だけ）。**

- 今の場所：s_fin（`Data.primeSum`）は `Reduction/Data/AdmissibleData.lean`。素数ごとの量 s_p（`Data.localPrimeSum`）、S_p（`Data.localPrimeSumTotal`）は `UpperBound/Size/ShortColumns.lean`。等式 `primeSum_eq_sum_localPrimeSum`（s_fin(y, τ) = Σ_p 2·s_p(y, τ)·log p）は `UpperBound/Size/Estimates.lean`。
- s_p の定義が使うのは、重さ `weight`、相手の素点 `placeOfInt`、Lib の `piPrimeValuation`・`positivePartnerExponents` だけで、上界の対象（鎖、ヤング図形、保型形式）は使っていない。等式も、内容は初等的（フォン・マンゴルト関数の和を素数べきごとにまとめ直すだけ）。
- だから、s_p、S_p の定義と、この等式は、s_fin の定義のすぐ後（データのフォルダ）に置ける。名前も主張も変えない。Lib のフォルダについての依頼（使う側より上のフォルダにある宣言を下ろす）と同じ種類の話が、New の中にもある、という例である。

**(2) s_fin の定義そのものを見直す。**

- p 進の付値についての主張（上界の整除性、jet の評価 ④、試験形式の定理）は、どれも素数ごとの量（s_p、S_p、`gain`）で述べてあり、s_fin は現れない。s_fin を直接使う宣言は 13 個だけで、役割は、(a) dir と rem の定義、(b) 素数ごとの量を素数について足したものとつなぐ定理三つ（上の等式、`two_mul_sum_gain_mul_log`、`sum_localPrimeSumTotal_mul_log_le`）、(c) 素数の和の理論につなぐ所（大きさの初等的な評価 `primeSum_le`・`primeSum_mem_Icc`、rem を算術級数の素数の和の誤差で書く `sum_aPlaces_primeSum`・`totalRemainder_eq`）。
- 検討の向きは二通り。(i) s_fin を残すが、定義を素数ごとの和 Σ_p 2·s_p·log p にする。フォン・マンゴルト関数の形は定理として、(c) の所に置く。こうすると (b) の後の二つは定義からほぼ自明になる。(ii) s_fin という名前を無くし、dir と rem を素数ごとの量から直接定義する。
- どちらでも、フォン・マンゴルト関数の形が要るのは (c) だけになる。(c) のうち大きさの評価は、main ≥ 0 を通して主不等式の証明の中でも使うので、「主不等式の後だけ」にはならない。
- 主不等式の主張 `m * rem ≤ f * a * log^5 b` の文面は変わらない（rem の定義の中身が変わる）。五つの主定理の型は変わらないはずだが、検査で確かめる。

**(3) `mainAmount` を無くして、`m * k * directionAmount` に統一する。**


今進めている Lib の存在定理の書き換えとは別の話で、New の中だけの小さな書き換えである。

**考え**：`mainAmount`（main）は `m * k * directionAmount`（dir）と定義されているだけで、量としては dir 一つで足りる。主張を dir で統一して書きたい。

**今の使い分け**（印 `snap-20261129-5` で調べた）：

- `directionAmount`：定義は `Reduction/Data/AdmissibleData.lean`。主張に現れるのは、下界の「持ち上げ一本以下」の定理五つ（`heightLe_inv_ratio`、`heightLe_inv_heckeValueProd_div`、`heightLe_liftDeterminant_ratio`、`exists_hasSmallRatios_heightLe_liftDeterminant_div`、`heightLe_chainDeterminant_one_div` の仮定）と、初等的な評価 `directionAmount_mem_Icc`。
- `mainAmount`：定義は `Reduction/PrimeSums.lean`。直接使う宣言は 10 個。主張に現れるのは 9 個：
  - 下界の鎖全体：`heightLe_chainDeterminant_one_div`（結論）、`integral_forms_long`（定理 C）
  - 上界：`chainSize_sub_le`、`weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le`、`mainAmount_sub_add_two_mul_sum_gain`、`span_short_integralRamified_eq_top`（A(a)）
  - 初等的な評価：`le_mainAmount`、`mainAmount_nonneg`
  - 証明の中だけ：`star_inequality`
- dir が main に替わるのは、`heightLe_chainDeterminant_one_div` 一か所（仮定が dir、結論が main）。上界の主張には dir は一度も現れない。

**書き換えの中身**：

1. 上の 9 個の主張で、`D.mainAmount` を `D.m * D.k * D.directionAmount` に置き換える。証明も合わせる。
2. `mainAmount_nonneg` は、dir についての主張（`0 ≤ D.directionAmount`。`directionAmount_mem_Icc` から出る）に替えるか、`0 ≤ D.m * D.k * D.directionAmount` にする。`le_mainAmount` も同じ。
3. 定義 `mainAmount` を消す。
4. docstring と、ファイルの冒頭の説明（`MainInequality.lean` の「What cancels, and where」など）で、main を使って打ち消しを説明している所を書き直す。

**確かめておくこと**：

- 五つの主定理の型には `mainAmount` は現れない（`star_inequality` の主張は `m * rem ≤ f * a * log^5 b`）。型は変わらないはず。検査で確かめる。
- 上界の四つの定理は、指数が `main - m * rem + …` の形。置き換えると `m * k * dir - m * rem + …` になる。`m * (k * dir - rem)` とくくるかどうかは任せる（くくると、主項と誤差項が同じ係数 m を持つことが見える）。

**メインの側への影響**：文書（`mainproof`）は、定義「主項 main と誤差項 rem」で main と dir の両方を書き、下界の章では dir、上界と主不等式の章では main を使っている。書き換えが入ったら、取り込みのときに文書を dir に合わせる。HTML の道具の注記（`study/tools/quantities.json`）も直す。

### 依頼：交換の恒等式（`New/Determinant/Exchange`）を、読める形に書き直す（2026-11-30、人が決めた）

**初めての、主張そのものを書き換える依頼である。**書き換えの単位は、型（名無しの ∃ など）ではなく主題で選ぶ、と人が決めた。最初の主題に交換の恒等式を選んだのは、(1) 目標が一つの恒等式としてはっきりしている、(2) 外との接点が狭い（New のほかのフォルダから使われる宣言は 14 個、ほかのフォルダの宣言を使うのは 8 個。`study/tools/folder_pair_refs.py` と依存のデータで数えた）、(3) 定数の問題がまとまって出ている、からである。

**読むもの。**文書 `study/notes/mainproof.pdf` の章「交換の恒等式」（主張、二つの出口、証明の流れ、定数の流れ）。候補の一覧 `study/notes/refactor-survey/index.tsv` のうち、場所が `Determinant/Exchange` の 61 行（報告は `2-determinant-exchange.md`）。

**目的。**作っているものと、主張どうしの関係が、Lean の主張を読めば分かること。宣言の数を減らすことは目的ではない。

**守ること。**五つの主定理の型と公理は変えない。主張は弱めない（強くなるのはよい）。名前は変えてよい（文書は後から追う）。フォルダの外で直す必要があるのは、二つの出口を使う側（`Determinant/Chain/ChainNorms.lean`、`Determinant/AuxiliaryForms/Turns.lean`、`OneLift/ComparisonOperator/ThreeExchanges.lean` と、その周り）だけのはずである。それより外へ広がるなら、そこで止めて知らせる。

**三つの部分に分ける。順に行い、部分ごとに検査を通す。**

**(1) 設定の書き方を一つに決める（機械的）。**
- 三つの空間（共通の空間、大きい側、小さい側）の名前が、ファイルごとに 6 通りある。一つに決める（文書は W、V、V′ と書いた。別の案でもよい）。
- 「階数の差の半分」が e・t・d・z・添字の式の 5 通りで書かれている。一つの文字にする。
- 「負の符号の数と、重さ」の条件（主定理では 2q + 2 ≤ |n| ≤ 2μ + 2q）が 3 通りの式で書かれている。一つの述語か、一つの書き方にする。
- 重さの式 ⌊n/2⌋ − μ（3 通り。−(−μ + ⌊N/2⌋) という形もある）、絶対値 1 の数（4 通り）、反対の符号の空間（`flipSpace` と `neg`）も、それぞれ一つにする。
- 整数の添字の `lValueProdInt` と自然数の添字の `lValueProd` の行き来を、できるだけ一か所にまとめる。

**(2) 定数を、一つの対象として運ぶ。**メインがソースで確かめたことを先に書く。
- 途中の段の主張（`RowColExchangeIdentity`、`exchange_of_matches`）は、定数の大きさを `C * ‖c‖ ^ 2 = L_* * ℓ` の形で述べ、C の符号も、0 でないことも言わない。
- 生まれる所（`LargeTriple.lean` の頂上の恒等式）では、定数の値は式で分かっている。
- C > 0 と c ≠ 0 は、段 4（`exists_equalRankThetaRatio_eq_const`：等しい階数の比は、指標によらない 0 でない定数）から出る。比は定義から 0 以上なので、0 でなければ正である。新しい数学は要らないはずである。
- `exchange_identity` の「C ≤ 0 なら 1 に取り替える」という場合分けが要るのは、穏やかな指標が一つも無いときだけである。

お願いすること：
- 定数が、段から段へどう変わるかを、主張に書く（いまは「新しい定数があって」と言い直している。二乗する、別の数で割る、などの変わり方は証明の中にしかない）。同じ定数を 10 か所以上で別々に ∃ している所を、一つの定義（か、定義の列）にまとめる。
- 大きさの書き方（8 通りある）を、一つの形にする。文書の主定理の形は「|c|² = K・L_*(e)、K は指標によらない正の数、c ≠ 0」。
- 結論の節 `C * lValueProd … ≠ 0` は、`c ≠ 0` を言い換えたものである。`c ≠ 0` と書く（二つの出口の定理に写されている分も）。
- 「C ≤ 0 なら 1 に取り替える」の場合分けを、無くせるなら無くす。無くせない（穏やかな指標が無い場合のため）なら、そのことが主張か docstring から分かるようにする。**値を取り出すための細工（対数で指数を復元する、最小の添字を取る、0 なら 1 に置き換える、など）を新しく作らない。**作らないと書けないときは、そこで止めて知らせる。
- 出口の定数 κ（`OneSquare.lean`）と c′（`ExplicitMatching.lean`）は、**0 でもよいままにする**。これは、主定理が「…があって」で与える無限素点のベクトルを、具体的な多項式のベクトルに取り替えるときの比で、0 でないことは使う側（持ち上げの単射性）が決める。ここで 0 でないことを示そうとしない。ただし、κ と c′ が何の比であるかが、主張か定義から読めるようにする。

**(3) 段ごとの主張（先に案を出す。書き換えは、案を人が見てから）。**
- 述語 `RowColExchangeIdentity`、`IsPeriodIdentity`、`IsWittBump`、`IsSquare`（欄 13、引数 21）は、証明の途中の式や、選ぶもの・結論・ほかから決まる量を、一緒に持っている。
- 文書の章の「証明の流れ」の表（段 1〜6：塔の上で示す、双曲平面を取り除いて下ろす、標準のデータから対応する関数の全部へ、等しい階数の場合の値、まとめ、二つの出口）に沿って、**各段のゴールを、一つの定理として述べるならどう書くか**の案を、Lean の主張の形で書いてほしい。置き場所は `grh-par-<レーン>/` の中のメモでよい。
- 表の段の切り方は、メインがファイルの注釈から並べたもので、証明は読んでいない。違っていれば、正しい切り方を教えてほしい。

**(3) の案（`grh-edit/PAR_EXCHANGE_D_STAGES.md`）への返事（2026-11-30、人が決めた）。**案の方針（係数を述語の引数に出す、段から段への変わり方を式で書く、κ と c′ の比較の式を結論に入れる）で進めてよい。ただし、次の三点を直す。書き換えに入るのは、(1)(2) が全体の検査を通ってからにする。
- **段 2 は、二つの定理に分ける。**案の `exchange_descend_one_plane` は、存在の入れ子が四重で、一つの結論に「平面の因子 γ の性質」と「係数の下ろし方」が入っている。(i) 平面の因子：γ ≠ 0 で、`‖γ‖ ^ 2 * lValueProdInt 𝔠 e = planeSize * lValueProdInt 𝔠 (e + 1)`（planeSize > 0 は指標によらない）。(ii) 係数の下ろし方：上の段で係数 c↑ の交換が成り立てば、下の段で係数 c↑ * κ / γ の交換が成り立つ。この二つにする。消滅を下ろす枝は、案のとおり別の定理でよい。
- **大きさは、等式のまま書く。**述語 `HasExchangeSize c K L` は作らず、`‖c‖ ^ 2 = K * L` と書く。(2) ですでに入れた分も、等式に戻す。
- **構造体と定義は、できるだけ増やさない。**構造体 `ExchangeNormalization` は作らず、主張の中に正の実数（頂上の分母、等しい階数の比）をそのまま出す。(2) ですでに入れた分も、無しで書けるなら外す。案の中の仮の略記（`StandardExchangeAt`、`PlaneConstantTermAt`、`UpperPeriod`、`PolynomialPairing`、`CircleMeanComparison`、`ClassSum`、`SmallPeriod`）のうち、定義にしてよいのは、三つ以上の主張で使うものだけ（`StandardExchangeAt` は段 1〜3 で使うので、定義にしてよい）。ほかは、式を主張にそのまま書く。どうしても定義が要る所は、理由を記録に書く。
- 述語 `IsSquare`、`IsWittBump`、`IsPeriodIdentity` の整理は、今回は見送る（案のとおり、そのまま使う）。
- 案の末尾の「文書の表と、実装の依存順の違い」は受け取った。文書の側を直す。

**(4)(5) の追加（2026-11-30、人が決めた）。(3) の書き換えが終わって検査を通ってから行う。**同じフォルダ（`New/Determinant/Exchange`）の、名前・記号と、説明文・細かい式の指摘である。候補の一覧の 61 行のうち、(1)〜(3) で扱わなかった分にあたる。

**やり方についての人の指示：機械的な置き換えにしない。**名前や説明文を直すときは、その定義と、それを使う補題の証明を読んで、**数学として何であるか**が分かる名前・説明にする。「証明の中でどう使うか」ではなく「何であるか」を書く。読んでも意味がはっきりしない所は、推測で名前を付けず、問いとして記録に書く。主張の中身は変えない（変える必要が出たら、止めて知らせる）。

**(4) 名前と記号。**
- **言葉を一つの意味で使う。**matched、partner、same-section pair、datum が、何種類もの意味で使われている（`AreMatched`、`sameSectionPairs`、`stdColDatum`、`modDatum` など）。それぞれの言葉が指すものを一つに決め、別の意味で使っている宣言の名前を直す。決めた意味は、フォルダの最初のファイル（`Setup.lean`）の冒頭に、言葉の表として書く。
- **文字を一つの意味で使う。**X・A・σ・γ・κ・ν・j・C・M が、場所によって別の対象を指す。(1) で決めた W・V・V′・gap に続けて、このフォルダで使う文字の表を作り（同じく `Setup.lean` の冒頭）、主張と docstring の文字をそれに合わせる。docstring が、重さの μ と同じ文字を指標に使っている所も直す。
- **`thetaLarge`／`thetaSmall`。**「大小」は階数の大小ではなく、指標と、データを読む場所の違いである、という指摘がある。定義を読んで、二つが何であるかを確かめ、中身を表す名前にする。
- **中身を表さない名前、紛らわしい名前。**`thetaLarge_eq_apply_one_of_even_rank`、`lineRotationMatrix_forms` など。`exists_stdClassSum_eq_mul_integral_modKernel` と `exists_mul_stdClassSum_eq_integral_modKernel` は、`mul` の位置だけが違う。主張を読んで、何を言う定理かが分かる名前にする。
- **`_spec` に当たる定義が無いもの**（`frameBumpSection_spec`、`unitaryFrameBlocks_spec`）。何の性質かが分かる名前にする。
- **名前の無い式。**|·|^(n/2) が `√(ideleAbs …) ^ card n` と書かれている、など。くり返し出るものは、一つの書き方に揃える（新しい定義は、三つ以上の主張で使うときだけ）。
- **名前空間。**ファイルごとにばらばらで、名前空間の外の宣言（`_root_`）もある。このフォルダの宣言の名前空間を揃える。
- **出口 2 の定理の階数の関係。**添字の型 6 個・同値 4 個・等式 2 個に散らばっていて、読む人が解く必要がある。階数の関係を、主張の一か所（か docstring の一か所）で読めるようにする。

**(5) 説明文と、細かい式。**
- **定義の docstring が、元の存在定理の文のままになっている所**（`IntegralFrame.orderedBasisMatrix`、`standardMatchedPolynomial`、`lineRotationMatrix` など。(2)(3) で新しく作った定義も含む）。定義を読んで、**その定義が何であるか**を書く。「Rewritten from …」の一行は残してよい。
- **docstring どうしの食い違い。**`IntegralFrame` の枠のブロックの並び、`SplitTameChar` の重さの正値性の説明。ソースを読んで、正しい方に揃える。
- **直書きの数。**錐の指数 z + 1、殻の 2⁻¹ と 2、トーラスの指数。それぞれ、意味のある数か（そうなら、何であるかを docstring に書くか、名前を付ける）、任意に選んだ数か（そうなら、そう書く）を、証明を読んで確かめる。
- **分かっている値が、記号のまま主張に出る所。**[U(0)] の体積は 1。
- **自然数の切り捨ての引き算。**`matchedPoly` の指数。条件を仮定に出すか、整数で書くか、いまのままにして理由を docstring に書くかを、使われ方を読んで決める。
- **数の型の行き来。**重さ μ が整数と自然数を行き来する所、フォックのベクトルのモーメント（`ENNReal` で、≠ ⊤ と `toReal` がくり返される）。一つの表し方に寄せられる所は寄せる。寄せられない所は、理由を記録に書く。

**(3) の結果を読んで、足す二点（2026-11-30、人が決めた。(4)(5) と一緒に行う）。**メインが、検査済みの版の主張（`exchange_identity`、`exists_planeExchange_size`、`StandardExchangeAt.of_planeConstantTerm_eq`、二つの出口の定理）を読んだ。弱くなった所は見つからなかった。直してほしいのは、次の二つ。
- **名無しの正の数を二つ出している所を、一つにする。**`exchange_identity` と、二つの出口の定理（`equivariant_and_exists_sum_eq_of_areMatched` とその周り、`exists_stdClassSum_eq_mul_integral_modKernel` とその周り）は、「正の数 `denominator` と `period` があって、`‖c‖ ^ 2 = (period / denominator) * L`」と述べる。この二つの数が何であるかは、ここでは言っていないので、「正の数 K があって、`‖c‖ ^ 2 = K * L`」と同じである。これらの定理では、正の数を一つにする。`exchange_theorem` は、`period` が等しい階数の比に等しいことを述べているので、二つのままでよい（`denominator` についても、何であるかが言えるなら書く）。
- **平面の因子の定数 `planeSize` が、二つの補題で別々に「…があって」になっている。**`exists_planeExchange_size` と `removePlaneVector_spec` の `planeSize` は同じ定数だが、同じだとは書いていない。`removePlaneVector_spec` が、`exists_planeExchange_size` の与える `planeSize` を引数（か仮定）として受け取る形にするなど、同じ定数であることが主張から読めるようにする。新しい定義は作らない。

**(4)(5) で知らせてほしいこと。**名前を変えた宣言の表（古い名前 → 新しい名前、理由を一言）。`Setup.lean` の冒頭に書いた言葉と文字の表。読んでも意味が決められなかった所の一覧。

**(1)〜(5) の後に残るもの**（今回は扱わない）：述語 `IsSquare`・`IsPeriodIdentity`・`IsWittBump` の作り、真偽値や「または」で場合を選んでいる所、`_spec` の束（21 本）、choose で作った剰余類の和、重複した補題（鏡像の組、特殊化の組、テータ核の項の公式）。重複した補題は、(3) の後で数え直す。述語の作りは、使う側の主題（下の鎖と三角形）と一緒に考える。

**この依頼に入れないもの。**述語 `HasAbsUpToNormPower` と、対数で指数を復元する `normDivExponent`（どちらも `New/Determinant/Chain/Moduli.lean`。使うのは `Chain/NormOfChain.lean` と `Twist/LongForms.lean`）は、出口を使う側にある。これは別の主題（下の鎖と三角形）として後で扱うので、今回は直さない。出口の定理の形を変えた結果、そこを合わせる必要が出たら、呼び出しを付け替えるだけにする。印 `snap-20261130-1` より後にこのフォルダに入った新しい宣言は 8 個で（監視の一覧 `grh-edit/PAR_EXCHANGE_D_NEWDEFS.md`）、定数についての定義は増えていない。

**知らせてほしいこと。**(1)(2) で名前や主張が変わった宣言（差分のメモでよい）。(2) で、上の「確かめたこと」と違っていた点。(3) の案。途中で、数学として新しい証明が要ると分かった所。

### 依頼：一般の事実 3 個を、交換の恒等式のフォルダから、対象の定義の隣へ移す（2026-11-30、人が決めた）

交換の恒等式のフォルダ（`New/Determinant/Exchange`）の宣言のうち、フォルダの外から使われるものを、印 `snap-20261130-3` で数え直すと 31 個だった。そのうち次の 3 個は、交換の恒等式の中身ではなく、ユニタリ群と保型形式についての一般の事実で、たまたまこのフォルダで最初に要ったものである。対象の定義の隣（Lib）へ移す。決まりは `code-quality.md`（7.6「一般の事実は、最初に要った所ではなく、対象の定義の隣に置く」）。

- `New.Exchange.neg_mem_neg_Gamma_iff`（`RemovingPlanes.lean`）：符号の反転 `G.neg` は、空間 `W` の有理点を、反対の符号の空間 `W.neg` の有理点に移す。
- `New.Exchange.isForm_neg_iff_and_integral_neg`（`RemovingPlanes.lean`）：符号 `s`、`-s` の二つの空間で、有理点が `G.neg` で対応するなら、保型形式（型 `typeKernel l s`）と、商の上の積分が、引き戻しで対応する。
- `New.Exchange.integral_one_quotMeasure_of_isEmpty`（`TheoremForPartners.lean`）：階数 0 のエルミート空間では、`[U]` の体積は 1。

使う側：前の二つは `New/Determinant/Chain/TriangleLifts.lean`（二か所）と、このフォルダの中。三つ目は `New/OneLift/ComparisonOperator/ExplicitMatching.lean` と、このフォルダの中。

お願いすること：
- 移す先は、`Space.neg` の定義（`Lib/Adelic/Unitary/ComponentsAndBlockSums.lean`）と、商の測度 `quotMeasure` の定義の近く。正確な場所は、依存を見て決めてほしい（`typeKernel`、`IsForm` がどこにあるかによる）。Lib の二段めのフォルダの読み合いを増やさない場所にする。
- 主張は変えない。名前空間は、移す先に合わせて変えてよい（`New.Exchange.` を外す、など）。名前を変えたら、古い名前と新しい名前を記録に書く。
- 二つ目の補題は、二つの主張（保型形式の対応と、積分の一致）を「かつ」でまとめている。分ける方が自然なら、二つの補題に分けてよい（分けたら記録に書く）。
- 証明の中に `change` や、言い直しの `show` があれば、移すついでに直す（`code-quality.md` の第 3 節）。
- いま、レーン C が Lib の置き場所を動かしている。ぶつからないように、誰が、いつ行うかは、監視が決めてほしい。

これで、このフォルダの外から使われる宣言は 28 個になる：`SquareLaw.lean` の 22 個（有限環の上の行列についての「四角形の法則」の道具）、定理の出口 2 個（`exchange_identity`、`one_square_identity_of_isEdgeFamily`）、行列式から作る対応する組 3 個、範囲の条件 `ExchangeRange` 1 個。`SquareLaw.lean` を、交換の側・使う側・独立したまとまり、のどれに置くかは、まだ決めていない（次に考える）。

### 依頼：交換の係数 c が生まれる補題で、c を名前の付いた定義にして、主張に式で書く（2026-12-01、人が決めた）

対象は、交換の恒等式の出発点の補題 `New.Exchange.exists_centreCoeff_eq_mul_of_isPeriodIdentity`（`New/Determinant/Exchange/LargeTriple.lean`）と、それを使う `exists_standardExchangeAt_of_periodIdentity`。文書では定理「段 1 の中：係数 c が生まれる所」（`thm:ex-s1c`）。印 `snap-20261130-3` と、いまの `grh-edit` で読んだ（同じ形だった）。

**いまの形。**主張は「正の実数 `periodScale` があって、すべての指標 `𝔠` と複素数 `I₀` について、周期の恒等式が成り立つなら、複素数 `c` があって、`‖c‖ = periodScale * ‖I₀‖`、かつ、フーリエ係数が `c` 倍で一致する」。証明は、`c` と `periodScale` を、式でそのまま差し出している：

- `ρ'`：重み `ρ` を、有限素点で切ったもの（証明の中の `let`）。
- `R := unfoldingInStagesFactor volume volume volume G.sum ρ'`（名前の付いた定義。Lib）。
- `d₀ := (scaleIdele E • V'.x).det`（証明の中の `let`）。
- `κ₀ := vacuumFactor (…(V'.sum W₁)) / vacuumFactor (… V') * √(ideleAbs d₀) ^ card n`（証明の中の `let`）。
- `ε := (adaptedFrame 𝔠.readsAt D).rowDatumScalar 𝔠.semilocalChar σ'`（名前の付いた定義）。
- `periodScale = ‖R * κ₀‖`、`c = R * (κ₀ * ε * 𝔠.character.baseChange.val d₀ * I₀)`。

`d₀` と `κ₀` の同じ `let` は、同じファイルの 860 行あたりの補題の主張にも、もう一度書いてある。

**お願いすること。**

1. **証明の中の `let` を、名前の付いた定義にする。**`ρ'`（切った重み）、`d₀`、`κ₀`、そして係数 `c` そのもの（`𝔠` と `I₀` と `ρ` の関数として）と、その大きさの定数 `‖R * κ₀‖`。名前は任せる。二か所に同じ `let` があるものは、一つの定義を両方から使う。
2. **主張を、存在ではなく、式で書く。**「`c` があって」「`periodScale` があって」をやめ、結論を「フーリエ係数が、（定義した係数）倍で一致する」という等式にする。`‖c‖ = periodScale * ‖I₀‖` と `0 < periodScale` は、定義についての別の補題にする（いまの主張の、大きさの節は無くなる）。次の補題 `exists_standardExchangeAt_of_periodIdentity` も、同じ係数を名指しした形（`StandardExchangeAt … (定義した係数)`）にする。その先の `rowColExchangeIdentity_of_periods`、`exists_rowColExchangeIdentity_sum`（述語 `RowColExchangeIdentity` の中の「`c` があって」）は、今回は変えなくてよい。式で書いた主張から出せばよい。
3. **`unfoldingInStagesFactor` の「積分が 0 なら 1」を、どう書くか決める。**定義は `let r := ∫ ρ ∂cosetMeasure …; if r = 0 then 1 else r`。読んだ範囲では、これは、補題 `integral_stages_eq_mul` の結論「`R ≠ 0`、かつ `∫ F = R * c`」を、`ρ` の可積分性を仮定せずに述べるための置き方である：`c ≠ 0` なら、内側の積分の可積分性から `ρ` が可積分で `∫ ρ ≠ 0` と分かり、`c = 0` なら `R` は何でもよいので `1` にしてある。主張に `R` を式で出すと、この場合分けが、交換の係数の定義の中に見える形で入る。次のどちらかにしてほしい。
   - (i) 使う場面（`exists_rowColExchangeIdentity_sum` が作る `ρ` は、隆起関数から作った重み）で、`ρ'` が商の上で可積分であることを示せるなら、可積分性を仮定に加えて、`R` を、場合分けの無い `∫ ρ'` にする。
   - (ii) 示せない、または、仮定を増やすと使う側が重くなるなら、いまの定義のままにして、「`1` は、`ρ` が可積分でないときの値で、そのときは等式の両辺が `0` になる」ことを、定義の注釈と、交換の係数の定義の注釈に書く。

   どちらにしたか、(i) が無理だったなら理由を、知らせてほしい。メインは、(i) ができるならその方が読みやすいと考えている。

**変えないこと。**主張の中身（どの関数の、どの点での、どのフーリエ係数が一致するか）、仮定（`ρ ≥ 0`、`1` の近くで `0` でない、切り口の条件）、周期の恒等式の述語 `IsPeriodIdentity`。`I₀` は引数のままでよい。

**知らせてほしいこと。**新しい定義の名前と場所、変わった主張（差分のメモでよい）、3 の結果。文書は、名前が決まったら、こちらで合わせる（コード優先、文書は追随）。

**誰が行うか。**交換の恒等式のフォルダはレーン D の範囲、`unfoldingInStagesFactor` は Lib（`Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean`）にある。割り当てと時期は、監視が決めてほしい。

### 依頼：組（`CriticalPair`）と、組の持ち上げに関するものを、まとめて整える（2026-12-01、人が決めた）

対象は、下界で $L$ 値を番号付ける「組」と、その持ち上げ（文書の 1.9 節。定義 `def:pair`〜`def:pairdata`、小節 `sec:pairliftwhere`）。印 `snap-20261201-1` で調べた。文書の側では、呼び名と記号を二つに揃えた：組の持ち上げ φ_ϑ（`LValueData.trivialLift`）と、正規化された組の持ち上げ φ̂_ϑ（`CriticalPair.trivialLift`）。

**いまの配置。**
- 持ち上げの側（`LValueData.`。65 個）は、`New/OneLift/HeckeValues` の三つのファイル（`CharacterLift`、`CharacterLiftNorm`、`CentralAction`）にまとまっている。
- 組の側（`CriticalPair.`。111 個）は、10 個のファイルに散っている：定義は `New/Foundation/Fields/ChosenPlaces.lean`（選んだ素点のファイルの末尾）、行の長さ・空の行・階数の条件は `OneLift/HeckeValues/CharacterLiftNorm`、分岐した組・主な組・`ratio` は `Determinant/Twist/FitTwists`、指標の商の組は `Determinant/Chain/Moduli`、`lowerPoint` は `OneLift/TwistRatios/TwistedRatio`。

**二つの層は、分けたままにする**（人とメインで確かめた）。`LValueData` は、一般の CM 体 `E` の上の、データ `D` を使わない層で、ガロア共役で閉じている（共役な指標と、並べ替えた行の長さのデータを、組からではなく直接作る：`CharacterLift.lean` の `map_trivialLift`、`AlgebraicPartSize.lean` の 260 行あたり）。`CriticalPair` は、`D` に付く有限個の番号で、範囲の条件（`z ≤ t`、`c ≤ 4b`）と、`P`・`D` から決まる正規化の定数を持つ。この分け方には意味があるので、一つにまとめない。

**お願いすること。**

1. **組の定義と、基本の言葉を、一つのファイルに集める。**`CriticalPair`（構造体）、`finite_criticalPair`、行の長さ（`rowLengthSum`）、`HasEmptyRow`、`HasLiftRank`、`IsRamified`、`IsMainPair`、`quotientPair`、`lowerPoint`。置き場所とファイル名は任せる（`New/Foundation` の下が自然と考える）。読み込みの都合で動かせないもの（`IsMainPair` が使う `liftWeight`・`RankOneIndex`、`quotientPair` が使う指標など）は、動かせる所まででよい。動かせなかったものと理由を、記録に書く。`ratio`（$L$ 値だけで定義してある）を一緒に置くかどうかも、任せる。
2. **二つの `trivialLift` に、別の名前を付ける。**`LValueData.trivialLift`（組の持ち上げ）と `CriticalPair.trivialLift`（正規化された組の持ち上げ）が、同じ短い名前である。名前は任せる（正規化された方に、それと分かる語を入れてほしい）。関連する補題の名前（`inner_trivialLift_self_eq_L`、`trivialLift_apply`、`heightLe_norm_trivialLift_sq` など）も、合わせて直す。
3. **名前の無い物に、名前を付ける。**「定数関数 1 のテータ持ち上げ」（いまは式 `X.descentPair.thetaLift X.fitsParams_descentPair X.constForm`）を定義にし、`trivialLift_eq_smul_thetaLift` をそれで述べる。
4. **`HasEmptyRow` の束ね方。**いまは「行の長さがすべて 0」と、階数の条件 `HasLiftRank`（添字の数が `2z`、`z ≥ 2`）を、一つにしてある。組の性質（行が空）と、行き先の階数の条件を分けられるなら、分ける。使う側の仮定が増えて読みにくくなるなら、いまのままにして、注釈に書く。どちらにしたかを知らせてほしい。
5. **`@[simp]` を、基準に合わせる**（`code-quality.md` の 3.1）。`CriticalPair.algPart`（$L$ 値の代数的な部分）は、定義そのものに `@[simp]` が付いていて、`simp` がいつも中身に開く。これは「理論の対象」なので、定義の `@[simp]` を外し、要る性質の補題を置く。`rowLengthSum`（`@[simp] abbrev`）は、「包みと読み替え」にあたるかを見て、決める。
6. **`LValueData.liftKernel` と、持ち上げの関係。**`liftKernel` から作る一般の持ち上げ（`Kernel.lift`）と、`trivialLift` を結ぶ定理が見当たらない。結ぶ定理を足せるなら足す。足さないなら、`liftKernel` が何のためにあるか（同変性の法則を使うため）を、注釈に書く。
7. **核の二通りの書き方**（尺度 1 とブロックのデータの `kernelForm`、微分の尺度と点のデータの `pointKernel`）の関係を、ファイルの冒頭の説明に書く。コードは変えなくてよい。
8. **`TwistedValueHeights.lean`（1,181 行）**は、試験形式、シーソーの分解、空の行を持つ組の平均、高さの評価が同居している。役目ごとに分ける案があれば、出してほしい（案だけでよい）。

**追加（2026-12-01、人が決めた）。**

9. **組の定義を、本質の部分と、範囲の制限に分ける。**文書（定義 `def:pair`）は、「組」（指標 ν と整数 z ≥ 1 の対で、ν の重さを −c、穏やかな部分を ψ と書くとき、c(τ) ≥ z、選んだ素点の外で ψ_w ＝ 1）と、「D の組」（さらに z ≤ 5r、c(τ) ≤ 4b）に分けた。上限の二つは、組を有限個にするための枠で、使う所は、`finite_criticalPair`（`negWeight_le` を使うのは、ここだけ）と、鎖の所で積の個数を抑える所（`Determinant/Chain/Moduli.lean` の `p.z_mem.2`）、`z` についての対数の上界（`AlgebraicPartIntegrality.lean` の `HasLogUpper` の instance）。Lean の `CriticalPair` は、上限を込みにした一つの構造体である。上限の無い定義と、「D の範囲に入る」という条件に分けられるかを見てほしい。分けると、組の持ち上げ、行の長さ、$L$ 値の代数的な部分などの定義は、上限の無い方に付く。使う側の仮定が増えて読みにくくなるなら、いまのままにして、どの欄がどこで使われるかを、構造体の注釈に書く。どちらにしたかと、理由を知らせてほしい。
10. **行の長さと、微分の階数。**文書（定理 `thm:pairrowjet`）は、「組の持ち上げの値は、行の長さを階数とする jet」と述べている。Lean には、微分の階数の合計が行の長さの和であること（斉次性。`aeval_smul_X_schur`）と、シューア行列の大きさを素点ごとの量のべきで抑える不等式（`weylNormSq_schur_le`）はあるが、「素点 τ の変数についての次数が、ちょうど ℓ_τ」という形の主張は、見当たらなかった。行が一本の場合（ワイル加群が対称冪）について、この主張を補題として足せるかを見てほしい。すでにあるなら、名前を知らせてほしい。足すのが重いなら、足さずに、理由を知らせてほしい。

**変えないこと。**主張の中身。二つの層（`LValueData` と `CriticalPair`）の分け方。$L$ 値の代数的な部分を、正規化された組の持ち上げのノルムとして定義していること。

**知らせてほしいこと。**名前を変えた宣言の表（古い名前 → 新しい名前）、動いた宣言の置き場所、1 で動かせなかったもの、4・5・6 の結果、8 の案。文書は、名前が決まったら、こちらで合わせる。

**時期について。**人は、いま下界（この概念を含む）を読んでいる。名前と置き場所が大きく動くので、始める時期は、人が決める。割り当て（`New/OneLift` と `New/Determinant`、`New/Foundation` にまたがる）は、監視が決めてほしい。

### 依頼：交換の恒等式の、出口と段の主張を、主定理と同じ形で述べる（2026-12-01、人が決めた）

対象は、`New/Determinant/Exchange` の、二つの出口と、段の定理。文書の 5 章では、主定理・出口・段の主張を、同じ形「大きい側 ＝ c ×（小さい側）、|c|² ＝ …」に揃えて書いた（定理 `thm:exchange`、`thm:ex-square`、`thm:ex-explicit`、`thm:ex-s1`〜`thm:ex-s5`）。Lean の主張は、まだ形がそろっていない。係数 c の依頼（頂上の係数を定義にする）の続きにあたる。

**お願いすること。**

1. **出口 1 を、主定理と同じ形にする。**主定理（`exchange_identity`）は「大きい側 ＝ c ×（小さい側）」の形。出口 1（`equivariant_and_exists_sum_eq_of_areMatched`、`one_square_identity_of_isEdgeFamily`）は、等式を c で割った形で、述語 `SquareLaw` の定数が `κ / c` になっている。主張を「κ ×（大きい側を通る道）＝ c ×（小さい側を通る道）」の形、つまり、定数 `κ` と `c` を別々に持つ形にできるかを見てほしい。`SquareLaw` を使う側（`Determinant/Chain/ChainNorms`、`AuxiliaryForms/Turns` など）が、比 `κ / c` の形の方が使いやすいなら、いまのままにして、主定理との対応を注釈に書く。
2. **出口 2 を、主定理と同じ形にする。**出口 2（`exists_twistedClassSum_comparison`、`exists_classSum_eq_thetaIntegral_up_to_scale`。いまは `New/OneLift/ComparisonOperator/ExplicitMatching.lean`）は、指標 α₀ を核の外に因子として出した形で、定数の名前が `c'` である（比較の作用素のひねりの因子とも紛れる）。主定理と同じ形（指標を核の中に入れた形、または、外に出すなら主定理も同じ流儀）にできるか。定数の名前も、出口 1 の `κ` と揃えられるか。
3. **段の定理を、係数を名指しした形で述べる。**段 1 から段 3（`exists_rowColExchangeIdentity_sum`、`removePlaneVector_spec`、`exchange_of_matches` など）は、述語 `RowColExchangeIdentity`（分母 `denominator` と関数 `ℓ` を引数に取り、中に「`c` があって、`denominator * ‖c‖ ^ 2 = L_* * ℓ`」を持つ）で述べてある。頂上の係数が定義（`periodExchangeCoefficient`）になり、平面を除くときの変わり方（`c * vacuum / γ`）と、向きを戻すときの位相（`adjointIntegralPhase`）も式なので、「`StandardExchangeAt …（名指しした係数）`」と「その大きさの等式」の二つに分けて述べられるかを見てほしい。述語 `RowColExchangeIdentity` を無くせるなら無くす。段 4（頂上の周期が 0 でないベクトルの存在。背理法）は、式にならないので、そのままでよい。

**変えないこと。**主張の中身。仮定。段の切り方。

**知らせてほしいこと。**変わった主張（差分のメモでよい）、名前を変えた宣言、1〜3 のそれぞれで、できなかった所と理由。文書は、こちらで合わせる。

**誰が、いつ行うか。**交換のフォルダはレーン D の範囲。いま D は「積分が 0 なら 1」を外す作業をしているので、その後でよい。割り当てと時期は、監視が決めてほしい。

### 依頼：保型形式の空間の、名前と書き方を揃える（2026-12-01、人が決めた）

対象は、保型形式の空間を表す宣言の全体。文書では、記号を 𝒜(S, λ)^{K,χ}（空間、重さ、レベル、レベルの指標）に決めた（7 章の `sec:formspaces`、定義 `def:formspace`）。Lean の側を、印 `snap-20261201-1` で、コードを通して調べた（Lib の定義は本体、D に付く空間は定義を読んだ）。分け方と順番（組の依頼との前後を含む）は、監視が決めてほしい。

**分かったこと。**
- 空間の作り方は二つ：任意の（点つきの）空間の上の解析的な書き方 `Space.Form V e`（`Lib/Adelic/AutomorphicForms/Basic.lean`）と、標準の定値空間だけの代数的な書き方 `AlgForm n κ e`（`SmoothAlgebraicForms.lean`）。標準の定値空間の上では、`Space.toAlgForm` で同型。
- レベルと指標は、どこでも `levelSpace π K χ`（`Lib/Adelic/Hecke/Basic.lean`）で付けている。ここは揃っている。
- 重さ・レベル・指標を束ねた型は `LevelPlaces.LevelForm`（`PAdicGauge.lean`）の一つだけで、標準の定値空間に限る。
- 「空間 S の上の、重さ λ、レベル K、指標 χ の形式の空間」の書き方が、七通りある：型として定義（`Space.Form`、`LevelForm`）、関数の空間の部分加群（`AlgForm`、`FormX`）、`levelSpace` をその場で書いたもの（`SourceForm`、`principalForms` と、名前を付けずに書いた多くの所）、冪等元の像（`goodForms`、`targetForms`）、束ねたデータから読む略記（`FormV`、`FormY`、`TriangleForm`、`GridForm`）、類の上の値の表（`FormTuples`）、ただの関数。

**決めたこと（人）。**
- 解析的な書き方と、代数的な書き方は、**二つとも残す**（定値の側は、有限和で書けることが証明の要なので）。
- 名前は、**全部を単数に揃える**。型の名前は、その元を一つ指す言葉にする（Mathlib の `ModularForm`、`CuspForm` と同じ流儀。`y : D.TargetForm` は「y は目標の保型形式である」と読める）。直す対象は、`principalForms`、`goodForms`、`targetForms`、`gridLevelForms`、`integralForms`、`ramifiedSourceForms`、`integralSourceForms`、`upIntegralForms`、`Space.forms`、`rapidFunctions` のうち形式の空間にあたるもの、など。部分空間を、型としてではなく部分空間そのものとして使う所（張る空間の等式、次元の式）で、単数にすると読みにくくなる所があれば、直す前に知らせてほしい。

**お願いすること。**

1. **名前を、単数に揃える**（上のとおり）。名前を変えた宣言の表を出してほしい。
2. **同じ空間の二通りの式を、一つに寄せるか、結ぶ補題に名前を付ける。**目安は、そのために要っている `erw` や、定義を開く `simp`・`rw` が要らなくなること。
   - (a) Y₀ の上の主レベルの形式：`D.principalForms (D.spaceY 0)`（重さ `paramW`、レベル `levelOf D.chosenPlace ⊥`）と、`levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)) D.chosenLevel`（`GridFirstColumns.lean` の 203 行あたり、`FirstPath.lean` の 336・403 行あたり）。メインが確かめた：`gridSpace` の定義の場合分けに `| 0, false, 0, j => D.spaceY j` があり、開けば同じだが、結ぶ補題は見つからなかった。述語 `IsFlatRestriction`（`FirstPath.lean`）は、一つの主張の中で、行き先を一つ目の書き方で、量化する形式を二つ目の書き方で書いている。`ChainNorms.lean` の 867 行あたりには「`erw`：鎖の空間 `gridSpace 0 false 0 D.m` は、開かないと `spaceY D.m` にならない」という注釈がある。
   - (b) Y_m の上の形式の三通り：`D.FormY D.m`、`AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)`、`LevelForm (D.levelPlaces ϑ) (lastResidueLevel ϑ) (lastLevelChar ϑ) D.columnsY (D.lastEntry D.m)`。
   - (c) `AlgForm n κ e` と `(stdSpace E n).forms (κ, e)`（中身が同じ定義が二つ。重さを束ねるかどうかの違い）。
   - (d) レベルの二通りの書き方：`levelOf D.chosenPlace ⊥` と `D.chosenLevel`。自明な指標の二通りの書き方：`MonoidHom.comp 1 (levelOf.reduction …)` と、既定の `1`。
3. **名前の無い空間に、名前を付ける。**上の鎖のレベル付きの空間（`levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j)` を、`ShortColumns.lean` などで、その場で書いている。`SourceForm` はその j = 0 の場合）。降下のデータの W の側の形式の空間（`FormV` に対応する名前が無く、`O.W.Form (typeKernel l O.signs)` と書いている）。
4. **置き場所。**`LevelPlaces` と `LevelForm` が、p 進の尺度のファイル `PAdicGauge.lean` にある。`LevelForm.inner_eq_petersson`（Lib の事実）が `New/Determinant/Norms/LiftPairings.lean` にある。動かせるなら動かす。
5. **案だけ出してほしいもの。**「重さ・レベル・指標つきの形式の空間」を言う型を一つに決めて（解析的な側にも `LevelForm` にあたるものを置く、など）、D に付く空間を全部それで述べる、という直し。影響が広いので、1〜4 の結果を見てから、人が決める。右からの平行移動の定義が四つ（`formRep`、`algFormRep`、`formTranslation`、`smoothFormRep`）、重さの書き方が三つ（`(κ, e)`、`Weight E`、`l`）あることも、この案の中で見てほしい。

**変えないこと。**主張の中身。解析的な書き方と代数的な書き方の二本立て。レベルと指標を `levelSpace` で付けること。

**知らせてほしいこと。**名前を変えた宣言の表、寄せた式と残した式（残した理由）、足した補題、外れた `erw` の数、5 の案。文書は、こちらで合わせる（文書の記号は 𝒜(S, λ)^{K,χ} で、Lean の名前とは独立に決めてある）。

### 依頼：定理 ②（組の持ち上げのノルムの共役の大きさ）を、「あって」の無い形にする（2026-12-01、人が決めた）

人の言葉：「存在は消せるなら消したいから c_σ は作りたい」「複素数の式を書いて、その直後に絶対値の式を別の定理として書いて、それを後で使う形に」。文書の側は、すでにこの形で書いた（mainproof.tex の `thm:e2goal`、`def:conjdata`、`thm:e2conj`、`thm:e2inner`、`thm:e2part2`）。名前は、組の依頼の後の新しい名前（`pairLift`、`normalizedPairLift`、`exists_norm_map_inner_jetScaledPairLift_eq_mul`）に読み替える。下の宣言名の案は案で、決めるのはレーン。

対象：`New/OneLift/HeckeValues/AlgebraicPartSize.lean`、`CharacterLift.lean`、`New/UpperBound/Kernels/JetConjugatesAndBounds.lean`、`New/Derivatives/Vacuum/IntegralVacuum.lean`、`Lib/Weil/DualPair/GaloisLaw.lean`。

1. **共役なデータを定義にする**（`LValueData.conj σ` など）。Y ＝（同じ素点、行の長さ ℓ∘e_σ⁻¹、指標 `conjChar`、穏やかな部分 σ∘ψ）。いまは `map_trivialLift` の主張の中の `let` と、部品 2 の証明の中の `let` の二か所に、同じ形で書いてある。`map_trivialLift` の仮定（μ、ψ、e を別々に受け取って、Y を `let` で組む形）も、「`X.conj σ` について」と述べられるなら、そうする。σ′ ＝ `starConjugateEmbedding σ` についての共役なデータが `X.conj σ` と同じになること（証明の中の `hν'`、`h_perm`）は、補題にする。
2. **微分の尺度を掛けた持ち上げ A ＝ jetScale ^ J • pairLift を定義にする**。部品 1・部品 2・`map_trivialLift` の三か所に同じ式がある。`norm_trivialLift_sq_eq_mul_inner`（部品 1）は、無くすか、定義の書き直しの形にする。
3. **ガロア共役の定数 (t, l, u) を、σ の関数として定義にする**。いまの「あって」の鎖は、下から：
   - `exists_isJetConjugate_translates` の証明の中の `choose 𝔠 γ β … using exists_complexMultiplicationData`。ここが、本当に選んでいる所（CM のデータ）。これを、証明の外の定義にする（σ ごとの CM のデータ、または、そこから決まる Ω σ、β σ）。
   - その上は、すでに定義がある：`conjugateJetScale`（t）、`jetConjugationToFinitePart`（L）。これらを使って、`exists_isJetConjugation` を、「t σ、b σ、L V σ は `IsJetConjugation` を満たす」という、存在でない定理にする。
   - `exists_eq_unitary_mul_unit`：b ＝ (ユニタリ)·(整な単数)。`unitaryFactor`、`integralUnitFactor` は定義だが、x（x̄x ＝ b̄b となる単数）を `exists_unit_star_mul_self_eq` から選んでいる。ここが、もう一つの選んでいる所。
   - `schrodingerVacuumCoeff`（l）は定義。
   これで、`map_trivialLift` は、「∃ t l u」ではなく、名前の付いた t、l、u についての等式になる。‖t‖ ＝ (√Ω)⁻¹ と l ≠ 0 は、別の補題に。`exists_isJetConjugation` のもう一人の使い手（`JetConjugatesAndBounds.lean` の 665 行あたり）も、同じ定義を使う。
4. **内積の共役を、複素数の等式の定理にする**（文書の `thm:e2inner`）。いまは、部品 2 の証明の中の `h_inner`：σ⟪A, A⟫ ＝ star(t′^J * (l′ * χ(u′))) * (t^J * (l * χ(u))) * ⟪pairLift (X.conj σ), pairLift (X.conj σ)⟫。
5. **絶対値の形を、その直後の別の定理にする**（文書の `thm:e2part2`）。a_σ ＝ ‖l′‖ * ‖l‖ を定義にして、‖σ⟪A, A⟫‖ ＝ (√Ω)⁻¹ ^ (2J) * a_σ * ‖⟪…⟫‖。証明は、4 に simp と ring（いまの最後の二行）。定理 ② は、こちらを使う。
6. **定理 ② を、c_σ と r を式で述べる形にする**。c_σ ＝ log‖σ(‖vacuumScale ^ card n‖²)‖ + log a_σ + `trivialLiftLogConstant`（定義にする）、r ＝ `trivialLiftLogError (X.conj σ) z`。名前の `exists_` も外れる。使う側（`heightLe_norm_…`）は、c_σ の値を使わない（二つの組で打ち消す）ので、変更は受け取り方だけのはず。

**2026-12-01 の追記（人が決めた）：3 と、6 のうち c_σ の部分は、保留（今後の課題）。**定数 a_σ・c_σ は「あって」のまま。choose で包んだ定義は作らない。進めるのは 1・2・4・5 と、6 のうち r の部分。理由は refactor-ideas.md の同じ日の記録。

確かめたこと：上の鎖は、grh-snapshot（snap-20261201-1）の本文を読んで書いた。3 が一番重い（CM のデータの選び方を定義にする所）。3 が難しければ、1・2・4・5 と、6 のうち r の部分だけを先にしてよい（その場合、a_σ と c_σ は「あって」で残る）。

### 依頼：注釈に残った作業の記録（「Rewritten from …」「HANDOFF:」）を掃除する（2026-12-01、人が決めた）

数学の中身に関係しない整理。対象は New と Lib の全体。数えた版は snap-20261201-1。

**いまの状態。**定義や補題の注釈（docstring）に、書き換えの作業の記録が残っている。
- 「Rewritten from／using／to `…`」：2,421 か所。名指しされている宣言は 1,142 種類で、最初の 150 個を調べたら、134 個は、もう存在しない宣言だった（書き換えで消えた古い名前）。
- 「HANDOFF: use `…`」：76 か所。「この形ではなく、こちらの定義を使え」という引き継ぎのメモ。

これらは作業の履歴で、対象の説明ではない。読む人には、存在しない名前への参照が千以上あることになる。履歴は git と NOTES に残っている。

**頼むこと。**二段に分ける。
1. **「Rewritten …」の文を、注釈から削る。**主張も証明も変えない。削った後に注釈が空になる（その文しか無かった）定義は、何を表すかの説明を一文書く（品質の文書の、注釈の決まりに従う）。ファイル冒頭の案内（モジュールの注釈）に同じ種類の文があれば、それも削る。
2. **「HANDOFF:」が付いている宣言（76 個）を、一つずつ見る。**メモは「この宣言（多くは、存在で述べた古い形）ではなく、定義と `_spec` を使え」と言っている。その宣言が、まだどこかから使われているかを道具で調べ、
   - 使われていなければ、宣言ごと消す（例：`Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`。式の形 `sharpnessVacuumScale_spec` に点を入れただけの二行で、どこからも使われていない。refactor-ideas.md の候補 19）。五定理の主張そのものは消さない。
   - 使われていれば、使う側を新しい形に付け替えられるかを見て、付け替えられれば付け替えて消す。付け替えられなければ、宣言は残し、HANDOFF のメモは、理由が分かる普通の注釈に書き直す。
   記録に、76 個それぞれの扱い（消した／付け替えて消した／残した、と理由）の表を書く。

**確かめること。**全体のビルドと、五定理の公理。1 は注釈だけなので、主張の比較（snapshot_diff）で「主張が変わった宣言」が 0 であること。2 で消した宣言は、文書（study/notes の TeX）が引いているものがあれば、メインに知らせる（文書の側で、新しい名前に直す）。

**ほかの作業との関係。**多くのファイルに触るので、ほかのレーンの作業の合間に、まとめて一度にやるのがよい。順番の調整は任せる。

### 依頼：保型形式の空間を、共通の型（引数を渡す形）で書く。いまやる分（2026-12-01、人が決めた）

四つの調査（`reports/PAR_FORMSPACES_C_PLAN.md`、`PAR_FORMINVENTORY_B_REPORT.md`、`PAR_FORMTYPE_A_REPORT.md`、`PAR_FORMRISKS_C_REPORT.md`、`PAR_FORMRELATIONS_B_REPORT.md`、`PAR_FORMTRIAL_D_REPORT.md`）を読んで、人が決めた。方針は「できるだけ、引数を渡すことで共通に扱う」。「いま軽く作れること」と「将来、数学的に適切に作ること」を分ける。

**決まったこと**

- 内積は、ペーターソン内積を標準にする。
- 部分空間を切り出す作用素 P は、冪等元に限る。
- 略記 `Space.LevelForm` は、置く。

**いまやること**

1. 基本を `levelSpace π K χ` にし、その上に「冪等元 P の像」を取る入口を一つ置く（C の案の設計 (c)）。GoodForm、TargetForm は、e₀ を渡した略記にする。
2. 分岐するソースの形式（いまは、冪等でない ∏(1−T_w) の像）を、冪等元 ∏(1−q_w) の像で書く。足りない冪等性は足す。**手間が軽いという見込みが外れたら、始める前に知らせる。**
3. 高さ・グラム行列式に関わる所は、内積の違いを、係数（[K₀:K]·dim W など）を明示した補題で書く。
4. 解析的な側の略記と、`Space.LevelForm` を置く。
5. 調査で挙がった比較の補題（8 本）を置く。
6. 無限素点の型のうち、「核を作る入口を一つにする」（核そのもの／HC パラメータ (l, s)／定値の重さ (κ, e) のどれからでも核を渡せる）だけを、見積もる。人の判断の基準：**一つ一つが単純作業で量が多いだけなら、やる。数学的に複雑なら、やらない。**見積もりを知らせてから進める。

**いまはやらないこと**

- 重さの型の正規化（κ : Φ→ℕ→ℕ の、式に現れない高さの値を除く）。同じ κ を階数の違う空間で共有する仕組み（`IsLiftWeight`）と絡む。
- 混合符号の離散系列のパラメータ（符号の並び）を、一つの型にまとめること。
- 類の上の和の内積を持つ型（`LevelPlaces.LevelForm`、`DescentPair.FormV` など）を、共通の型の略記に移すこと。いまは型を残し、3 の補題で関係を書く。
- K の一般の型（有限次元表現）についての等型成分を入口にすること（いまの「J_M 不変 + e₀」と同じ空間で、得るものが少ない）。

**2026-12-01 の追記：6（核を作る入口）は、残りも含めてやる（人が決めた）。**レーン A の見積もり（`reports/PAR_FORMKERNEL_A_REPORT.md`）を受けて、人の判断：「残りも別に簡単ならやりましょう」。

- 第 1 段（入口 3 宣言）、第 2 段（形式の空間に名前を付ける略記 7 件）、**残り（核を明示して書いている 83 件）も、やる**。
- 条件は、見積もりのとおり「表記の置き換えか、一行の修正で通る」こと。そうでない所（数学的な中身に触れる、同型が要る、係数が変わる）に当たったら、そこは直さずに残し、件数と理由を知らせる。
- 代数の模型を使う 128 件（`formTranslation`、`algFormRep` など）は、対象外のまま。
- ほかの分（入口と略記、分岐するソースの形式、比較の補題）と同じファイルを触るので、順番と分け方は監視が決める。

### 依頼：代数的保型形式の二つの模型を一つにする（空間も、作用も）（2026-12-01、人が決めた）

**いまの形**（`Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean`）

- 一般：`Space.AlgebraicForm V κ`（定値の空間 V、重さ κ : `Weight` は列の本数と det のべきの組）と、作用 `Space.formTranslation V κ`（定義。`simps` 付き）。
- 標準空間：`AlgForm n κ e` と、作用 `algFormRep κ e`（どちらも略記。`SmoothForm`、`smoothFormRep` を直接引く）。
- 二つを結ぶのは `algForm_eq_algebraicForm : AlgForm n κ.1 κ.2 = (stdSpace E n).AlgebraicForm κ := rfl` だけ。作用のほうは、結ぶ主張が無い。片方がもう片方の特別な場合であることが、コードから見えない。

**頼むこと**（人の言葉：「やりましょう。作用の方もちゃんとやりましょう」）

1. 一般の `V.AlgebraicForm κ` と `V.formTranslation κ` を本体にする。
2. `AlgForm n κ e` は、V に標準空間、重さに (κ, e) を渡した略記にする。
3. **作用も同じにする。**`algFormRep κ e` を、`(stdSpace E n).formTranslation (κ, e)` の略記にする（または、二つの作用が同じ一つの定義を引く形にする）。自動で付く補題（`simps`）の違いで通らなくなる証明は、直す。
4. 短い名前 `AlgForm`、`algFormRep` は残してよい（New の証明は標準空間の上で進む）。利用側の署名は、通るかぎり変えない。

**範囲**：定義は Lib にあるので、Lib も New も対象。使われている回数（文字列で数えた目安）：`AlgForm` Lib 116・New 167、`algFormRep` Lib 26・New 179、`AlgebraicForm` Lib 138・New 53、`formTranslation` Lib 145・New 29。

**止まる所**：主張の数学的な中身が変わる所（係数、内積、レベル）があれば、直さずに知らせる。量が見込みより大きく膨らむ場合も、途中で知らせる。核の入口の分（解析の模型）とは別の話で、解析の模型と代数の模型を一つにすることは、頼んでいない。

### 依頼：共役な型の形式（`GridForm`、`GridLevelForm`、`ConjFormY`）を、「パラメータ −l の形式」として一つにまとめる（2026-12-01、人が決めた）

監視からの問い（核の入口の第 2 段で、三つが恒等の略記 `FormKernel.ofKernel` で包まれただけになった件）への、人の答え：「同じなんだったら、もう一つにまとめちゃってください」。

**数学の中身**（定義を読んだ：`New/Determinant/Chain/PathData.lean`、`New/UpperBound/Seesaw/SeesawIdentity.lean`、`Lib/Weil/Seesaw.lean`、`Lib/Weil/Lift.lean`）

- どの空間にも型が二つある：HC パラメータ l の型と、その複素共役（パラメータ −l）。`kernelPair l s d = typeKernel (negIf d l) s`、`negIf true l = −l`（`match`。rfl）。ギャップの下で `star (typeKernel l s) = typeKernel (−l) s`（`isConjKernelPair_kernelPair`、`conj_dsKernel_neg`）。
- 三つは、どれも「共役な型（パラメータ −l）の形式の空間」。`GridForm z a b` は核の true の側＝ −gridParam。`GridLevelForm` はそのレベルつき。`ConjFormY j` は `star (typeKernel (paramY j) (signsY j))` の形式。
- グリッド Y の第一列は Y_j（`gridFormRep_false_zero`）なので、**`ConjFormY j` と `GridForm false 0 j` は、同じ概念を二通りに（star と −l で）書いたもの**。

**2026-12-01 夕方の追記：この依頼は、いったん取り下げる（人が決めた）。**定義の上ではまとまった（rfl）が、下流の証明が、型の照合のたびにグリッドの場合分けの定義を開くことになって、時間切れで落ち続けた。試しは別の枝に残し、定義は元（不透明な `gridKernel`、`star` で書いた `ConjFormY`）に戻す。グリッドの定義そのもの（何のためのもので、Lean の形が適切か）を、メインで調査してから決め直す。`FormKernel.ofKernel` で包むだけの置き換えをやめること（下の 1）だけは、そのまま。

**頼むこと**

1. `FormKernel.ofKernel` で包むだけの置き換えは、やめる。
2. `GridForm`、`GridLevelForm` は、`FormKernel.ofHC (−gridParam …) (gridSigns …)`（または `negIf true` を通した同じもの）で書く。定義を開けば同じなので、機械的のはず。
3. `ConjFormY j` も、パラメータ −paramY j の形式として書き、`GridForm false 0 j` と**同じ一つの定義**にする（どちらかを他方の略記にするか、共通の「共役な型の形式」の定義を置いて両方をその略記にする。置き場所は、上界と下界の両方から見える所）。`transposedLiftY` の核の引数を合わせ、star で述べてある補題（辺の入れ替え）には、ギャップの下での書き換えを挟む。
4. 3 は証明の手直しが要る（`ConjFormY` は 1 ファイル 12 行）。**先に量を見積もり、単純な手直しで済まない所があれば、そこで止まって知らせる。**主張の中身（ギャップの仮定の範囲、j の範囲）が変わる所も、知らせる。
5. これが決まったので、核の入口の第 3 段（残り 83 件）は、進めてよい。そこでも、恒等の略記で包むだけになる所は、包まずに残す。

### 依頼：New のフォルダを組み替える（第一段。New の中だけ）（2026-12-01、人が決めた）

**材料**（どれも study/notes/）：宣言の単位の表 `layout-split.tsv`（5,663 宣言。列：今のファイル、宣言名、種類、行き先のまとまり、行き先のファイル名の案、理由）、説明 `layout-split.md`、まとまりの順と規則 `layout-plan.json`、決定の経緯 `refactor-ideas.md` の末尾、Spanning の中身の調査 `spanning-survey.md`。検査の道具：`PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py <版> study/notes/layout-plan.json --split study/notes/layout-split.tsv --drop-shared-proofs [--decls]`（順の違反、独立の違反、ファイルの間の輪を出す）。表は印 snap-20261201-3 で作ってある。**印 snap-20261201-4 に当て直した（2026-12-01）：段 M の材料は、モジュールの単位の表 `layout-modules.tsv`、道具に渡す形の `layout-moves.tsv`、読み込み口の一覧 `layout-hubs.txt`、import の表 `layout-imports.tsv`。説明は `layout-split.md` の先頭。宣言の単位の表は消した。**ファイル名はすべて仮で、レーンが直してよい。

**できあがりの形**

- New の直下に 3 ファイル：`MainInequality.lean`（下の三つの定理のまとまりを import して `star_inequality`）、主不等式から `grh` までの 1 ファイル（今の `Reduction/OneSidedBound.lean` と `Reduction/Zeros/Criterion.lean`）、`Main.lean`（今のまま）。
- 定理のまとまり三つ。**互いに依存しない。**UpperBound（ゴール：定理 A(a) `span_short_integralRamified_eq_top`、A(b) `indexLe_normalizedPoincare`）／Spanning（ゴール：定理 B＝少ない平行移動で張ること）／GoodTwists → LowerBound（ゴール：`exists_isRegularFamily`、定理 C `integral_forms_long`）。
- 基礎のまとまり（下から）：Setting、NumberTheory、Lattice、YoungDiagram、AutomorphicForm、ThetaFunction、ThetaLift、JetEstimates、Exchange、PoincareMap（仮の名）。PoincareMap は、ポアンカレ写像の構成（ベッセル関数、充填のデータ）、ほぼ等長であること、dim 𝒯 > 0。約 3,200 宣言で、今の Spanning と Appendix の大部分。
- Lib には触らない（第二段）。

**先にやる、主張の書き換え二つ**（配置だけでは解けない。数学の中身は同じ）

1. `enough_forms`（dim 𝒯 > 0 と、t の存在を並べた定理）を二つに分ける。dim 𝒯 > 0（`finrank_targetForm_ne_zero`、`targetDim_pos`）は PoincareMap の出口、t の存在（`exists_le_finrank_iSup_range_normalizedPoincare`）は Spanning の出口。`star_inequality` は、二つを別々に引く。
2. 定理 B の主張から、正規化の定数を外す：t の存在を、`normalizedPoincare`（シーソーの定数 `seesawConst` と整除性の定数 `invGainFactor` を含む）でなく、定数を掛ける前の写像（`goodPoincare` を `RamifiedSourceForm` に制限したもの）の像で述べる。定数倍で像が変わらないこと（`range_normalizedPoincare`）は、`star_inequality` の側で使う。これで、Spanning が UpperBound のシーソー恒等式に依存しなくなる。

**進め方**

- 段に分け、段ごとに全体をビルドして検査する。順の案：(0) 上の書き換え二つ。(1) 基礎のまとまりを下から（Setting … Exchange）。(2) PoincareMap と Spanning。(3) UpperBound、GoodTwists、LowerBound と、直下の 3 ファイル。分け方と、どのレーンが何をするかは、監視が決める。ファイルの移動は衝突しやすいので、同時に動かす範囲が重ならないようにする。
- 各段の後に、道具で、順の違反・独立の違反・輪を数える。最後に、三つとも 0（書き換え 1・2 が入っていれば、`assume_removed` の 2 本も実際に消えているはず）。
- 宣言の名前、主張、証明は変えない（書き換え 1・2 と、移動のために要る `open`・`variable`・`private` の調整を除く）。名前空間は、いまのまま（まとまりに合わせるのは、後の候補）。
- 表の行き先が、中身に合わない、または Lean の都合で置けない所は、レーンの判断で直してよい。直した所は、理由を付けて知らせる（メインが表に反映する）。
- **止まる所**：主張を変えないと置けない所が、上の二つのほかに出たら、止まって知らせる。ファイルを割ると証明が大きく壊れる所（時間切れなど）は、割らずに残して知らせる。
- グリッド（`gridSpace`、`GridForm` など）の定義は、今の形のまま移す。定義の見直しは、別に検討している（メインで調査中）。

### 依頼：上の列の反復持ち上げの大きさを、一つの補題に（候補 89。2026-12-01、人と検討中。段 M の後でよい）

**目的**：定理 A(a) の新しい文書（`study/notes/theoremA.tex`）は、サブゴールを「上の列 X_0 → … → X_m の反復持ち上げの大きさ」（制限 X_m → Y_m を入れない形）に置いた。いまの Lean では、この主張は `New.Data.weylNormSq_restrictedChain_le`（`New/UpperBound/Divisibility/CompositeLiftSize.lean`）の証明の途中の `have h_chain` としてだけある。これを、独立の補題にしたい。

**理由**：(1) 文書のサブゴールが、宣言一つに対応する。(2) 整除性の側には、対応する独立の補題がもうある（`gaugeLe_chainCombination`、`IsWeakChainDatum.gaugeLe_chain`。`ChainValuationBounds.lean`）。大きさの側だけ、制限と一緒の証明の中に埋まっている。(3) `weylNormSq_restrictedChain_le` の証明（約 60 行）が、「反復持ち上げ」と「制限と主な量への書き直し」の二つに分かれて読める。

**案**（ビルドしていない下書き。名前と式の形は、レーンが直してよい）

```lean
/-- **Size of the chain on `X_m`.** Let `Ψ` be a weak chain datum for the trivial twist and `σ` an
automorphism of `ℂ`. If the values of `σ φ` have squared norm at most `exp B`, then the values of
the `σ`-conjugate of the `Ψ`-combination of the chains of `m` lifts of `φ`, a form on `X_m`, have
squared norm at most `exp (B + ∑ j < m, rowSizeSum j + 2 (m x ^ 30 + x ^ 60 + m x ^ 50))`. -/
lemma weylNormSq_chainCombination_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (g : Gf D.E (D.X D.m)) :
    weylNormSq (σ ∘
        (chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ).val g) ≤
      exp (B + ∑ j ∈ range D.m, D.rowSizeSum j +
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50))

/-- The same with the main term `D.chainSize`: at most `exp (B + chainSize + f a log³ b)`. -/
lemma weylNormSq_chainCombination_le_chainSize … :
    weylNormSq (σ ∘ (chainCombination … D.m φ).val g) ≤ exp (B + D.chainSize + D.errorUnit)
```

- 一つ目の証明は、今の `h_term`、`h_coeff`、`h_count`、`h_chain` をそのまま移す。違いは、点を `Pi.mulSingle D.m (D.borderU y)` でなく `Pi.mulSingle D.m g` に取ることだけ（`h_chain` は、点が diag(y, 1) であることを使っていない、と読んだ。ビルドでは確かめていない）。今の `h_chain` は平方根と積の形（`size … ≤ exp (x ^ 30) ^ m * (exp (x ^ 60) * R)`）なので、上の指数の形に直す所で、今の calc の三行目（`simp [R, ← exp_nat_mul, …]`）にあたる書き換えが要る。平方根の形のまま補題にしてもよい（その方が移すのは楽）が、主張としては指数の形が読みやすい。
- 二つ目は、一つ目と `sum_rowSizeSum_le`、`2 (m x ^ 30 + x ^ 60 + m x ^ 50) ≤ errorUnit / 2`（`le_of_hasLogBound`。今の `h_rest` の一部）から。文書の定理（`sub:thm:goal`）は、この形で述べてある。要らなければ、一つ目だけでよい。
- `weylNormSq_restrictedChain_le` は、一つ目を `D.borderU y` で使い、`weylNormSq_restrictToY_le`、`sum_branchExponent`、`sum_rowSizeSum_le`、`chainSize_sub_le` と合わせる形になる。主張は変えない。
- 置き場所：`CompositeLiftSize.lean` の中、`weylNormSq_restrictedChain_le` の前。組み替えの後なら UpperBound のまま。

**ファイル**（2026-12-01 に人が決めた：X の列だけの話をサブゴールにし、それをゴールにするファイルを一つ作る）

- 新しいファイル（仮の名 `UpperBound/Size/ChainSize.lean`）。ゴールは上の補題。入れるもの（どれも A(a) だけが使い、使う側は下に書いた宣言だけ。依存のデータで確かめた）：
  - いまの `Size/SizeEstimatesBounds` から：`rowMainLength`、`rowSlack`、`diagramWeight_le_rowMainLength_add_rowSlack`
  - いまの `Size/ArchimedeanBounds` から：`rowMainLength_add_rowSlack_le`、`rowSizeSum`、`chainSize`、`sqrt_weylNormSq_jetMap_le`、`jetSize_zero`、`sum_range_jetSize_add_eq`、`sum_rowSizeSum_le`
  - 新しい補題二つ（上の下書き）
- `chainCombination_eq_sum`（値は類についての有限和）は、定義 `chainCombination` の隣へ下ろす（計画の `ThetaLift/ColumnLiftData`）。大きさの側（このファイル）と整除性の側（`gaugeLe_chainCombination`）の両方が使い、UpperBound の宣言は何も使っていない。メインの勧めで、人は反対していない。難しければ、置き場所は監視が決めてよい。
- このファイルが import するのは、基礎のまとまり（Setting、NumberTheory、YoungDiagram、AutomorphicForm、ThetaFunction、ThetaLift、JetEstimates）だけになるはず。Seesaw、Divisibility、ElementaryDivisors は import しない。
- ほかは動かさない：`CompositeLiftSize`（`weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le`）は、前半が補題に抜けて短くなり、新しいファイルを import する。`chainSize_sub_le` などレベル N の書き直しは `ArchimedeanBounds` に残る（`chainSize` を使うので、新しいファイルを import する）。
- A(b) の側の構成は、後で考える（いまは触らない）。UpperBound の全宣言を「A(a) と A(b) のどちらが使うか」で分けた表は `study/notes/layout-upperbound.tsv`（目安。概念の近さを優先してよい）。

**確かめたこと**：`weylNormSq_restrictedChain_le` と `weylNormSq_compositeLift_le` の証明の本文、`chainCombination_eq_sum` の主張を、印 snap-20261201-4 で読んだ。**確かめていないこと**：下書きがビルドを通るか。`D.X D.m` の点の型と `borderU` の値の型（`InitIndex m ⊕ Unit` の上の U）が、補題の引数でそのまま合うか。

### 依頼：UpperBound の中の Seesaw・Size・Divisibility を、互いに読まない形に（候補 90。2026-12-02、人が決めた）

**目的**：いまの UpperBound は、Seesaw が Divisibility と Size を import し、Divisibility が Size を import している。原因は、少数の宣言の置き場所である。共通の宣言を基礎のまとまりへ下ろし、置き場所の違うものを移して、三つのフォルダが互いに読まない形にする。候補 89（サブゴールのファイル。上の依頼）と一緒に進めてよい。宣言の名前・主張・証明は変えない（移動と import の付け替えだけ）。

**調べたこと**（印 snap-20261201-5。import の行と宣言の依存。詳しくは `refactor-ideas.md` の候補 90）

- Seesaw → Divisibility：import 4 行。使う宣言は 3 つ（`restrictTranslation`、`restrictTranslation_spec`、`doubleLiftChain_eq_zero_of_ramified`）。`SeesawIdentity` ← `MarkedPrimes`、`JetExponent` は、宣言を何も使っていない。
- Seesaw → Size：import 1 行（`GoodDatum` ← `ShortColumns`）。直接使う宣言は無い。
- Divisibility → Size：import 5 行、使う宣言 24。

**すること**

1. **共通の量を NumberTheory へ**（素数の和の定義 `localPrimeSum` の隣。いまの `NumberTheory/Size`）。11 宣言：`smallNonsplitPrimes`、`gain`、`gain_eq_zero`、`localPrimeSum_eq_zero`、`IsPlusMinusOneModLifts`、`loss`、`allowedLoss`、`allowedLoss_nonneg`、`liftQuotient`、`liftQuotient_spec`、`sum_allowedLoss_mul_log_le`。どれも、Setting と NumberTheory の宣言だけで書ける（依存のデータで確かめた）。
2. **`sum_height_mul_columnCount_le` を YoungDiagram へ**（列の箱の数の補題）。
3. **「分岐した形式では、持ち上げが消える」の 11 宣言を下ろす。**
   - AutomorphicForm（`RamifiedSourceForms` の隣）へ 6 つ：`orbitPartialSums`、`orbitPrimitive`、`orbitPrimitive_spec`、`scalingPrimitive`、`scalingPrimitive_iff`、`scalingPrimitive_spec`。
   - ThetaLift へ 5 つ：`charUnramifiedAt_rankTwist_of_N_mem`、`liftKernel_omega_scaling`、`tensorChainLift_sub_scaling_eq_zero`、`tensorChainLift_eq_zero_of_ramified`、`doubleLiftChain_eq_zero_of_ramified`。新しいファイル一つにまとめるのがよい（いまの `Divisibility/CharactersAtLevel` の 6 宣言のうちの 5 つ）。
4. **平行移動の 3 宣言を ThetaLift へ**（定義 `Translations`、`translateDatum` のある `ColumnLiftData` の隣）：`restrictTranslation`、`restrictTranslation_spec`、`mem_integralAfter_of_mem_admissibleTranslations`。候補 89 の `chainCombination_eq_sum` も同じ所へ行く。
5. **A(b) だけが使う定義 8 つを、`Size/ShortColumns` から Divisibility へ**：`IsCollision`、`IsExceptional`、`IsSmallNonsplit`、`ceilLogLifts`、`collisionExponent`、`collisionSum`、`o₀`、`transferExponent`。
6. **`Divisibility/CompositeLiftSize` を Size へ**（大きさの定理のファイル）。
7. **使っていない import を消す**：`SeesawIdentity` ← `MarkedPrimes`・`JetExponent`、`GoodDatum` ← `ShortColumns`、ほかに 1〜6 の後で要らなくなるもの。

8. **`TheoremA` を、A(a) と A(b) の二つのファイルに分ける**（2026-12-02、人が決めた。ゴールを一つずつにする）。A(a) のファイルは `span_short_integralRamified_eq_top` だけ、A(b) のファイルは `normalizedPoincare_mem_integralVectors`、`indexLe_of_mem_image_normalizedPoincare`、`indexLe_normalizedPoincare`。二つの定理は、互いを使っていない（依存のデータで確かめた）。import も、それぞれが使う分だけに分ける。
9. **`NormalizedPoincare` の、使っていない import を消す**。import 20 行のうち 13 行は、その先の宣言を直接使っていない（`PoincareMap/SecondMoment/BadTypes`・`Moments`、`PoincareMap/Abstract/HilbertSchmidt`、`PoincareMap/RemainingTerms/…` の二つ、`ThetaLift/GoodLifts/…` の二つ、`Lib/Adelic/TraceFormula/…` の二つ、`Lib/Shimura/Uniformisation/HolomorphicFamilies` など）。実際に使うのは、`PoincareMap` では `poincare`・`besselForm`・`besselPoint`（`PoincareSeries/SeriesPeriod`）、`poincareAt`（`BesselPeriod`）、`goodPoincare`（`NearIsometry/…`）だけ。一覧は `study/data/grh-snapshot/import-use-unused.tsv`（道具 `study/tools/import_use.py`）。

10. **Size の中を、二つのファイルにする**（2026-12-02、人が決めた。1〜7 の後の Size に残るのは、A(a) だけが使う 25 宣言）。
    - **「値が短い形式が張る」の 5 宣言を、AutomorphicForm へ下ろす**（`ShortForms` の隣）：`IsShort.sub_translate`、`span_setOf_mem_eq_top_of_eq_range`、`isShort_ramifyingOp`、`span_isShort_eq_top`、`span_isShort_ramifiedSourceForm_eq_top`。持ち上げにも素数の和にもよらず、AutomorphicForm までの宣言だけで書ける（依存のデータで確かめた）。これで `Size/ShortColumns` は空になるので、消す。
    - **`PrimeSumChainBounds`（レベル N の書き直し。6 宣言）と `CompositeLiftSize`（2 宣言）を、一つのファイルにする**。ゴールは `weylNormSq_compositeLift_le`。名前は `Size/CompositeLiftSize` でよい。
    - `Size/PrimeLossBounds` は、1 で全部 NumberTheory へ下りるので、消える。
    - できあがりの Size：`ChainSize`（ゴール：上の列の反復持ち上げの大きさ）と `CompositeLiftSize`（ゴール：合成持ち上げの大きさ）の二つ。
11. **定数 c_B のまわりの 11 宣言を、`Divisibility/RamifiedSources` から NumberTheory へ下ろす**（1 の `gain`・`allowedLoss` と同じ所）：`divisibilityError`、`divisibilityError_nonneg`、`divisibilityError_eq_zero`、`sum_divisibilityError_mul_log_le`、`gainExponent`、`invGainFactor`、`prime_of_mem_smallNonsplitPrimes_union`、`invGainFactor_pos`、`sum_log_smallNonsplitPrimes_union_le`、`log_invGainFactor_le`、`norm_invGainFactor`。A(a)（`log_invGainFactor_le`）と `NormalizedPoincare`（s𝔭 の定義）が使う。1 の宣言を下ろした後は、この 11 宣言どうしと、NumberTheory までの宣言だけで書ける（`log_invGainFactor_le` の閉包で確かめた。ほかは、主張と使う宣言を見ただけ）。`RamifiedSources` に残るのは `localRamifiedSourceModule`、`localRamifiedSourceModule_spec`、`integralRamified`、`finrank_sourceForm_le_two_mul`。これで、`NormalizedPoincare` と A(a) のファイルは、Divisibility を読まなくなるはず（`integralRamified` は A(a) の主張に出るので、その置き場所は、難しければ監視が決めてよい）。

**できあがり**：UpperBound の中で、Seesaw・Size・Divisibility が互いに import しない（ElementaryDivisors は、いまも Lattice だけを読む）。`Size/ShortColumns` に残るのは、A(a) だけが使う「値が短い形式が張る」の宣言（`span_isShort_ramifiedSourceForm_eq_top` など 5 つ）。直下の `NormalizedPoincare` と `TheoremA` は、いまのまま全部を読む。

**確かめたこと**：1〜4 の 26 宣言はどれも、UpperBound のほかの宣言を使っておらず、行き先の層か、それより下の宣言だけで書ける（宣言の依存の推移的な閉包で確かめた）。**確かめていないこと**：ビルド。import を消せるかは、宣言の依存から見ただけ（記法・属性・simp の集合だけを使う import は見えない）。行き先のファイル名は決めていない（レーンが決めてよい）。A(b) の側（Divisibility と ElementaryDivisors の中）の構成は、後で考えるので、5 のほかは触らなくてよい。

### 依頼：Seesaw の一般論を、UpperBound から基礎のまとまりへ（候補 91。2026-12-02、人が決めた。候補 90 の後）

**目的**：`UpperBound/Seesaw` の 14 ファイルのうち 9 ファイルは、この証明のデータ `D` に依らない一般論である。これを基礎のまとまりへ下ろし、Seesaw を、シーソー恒等式に固有の部分だけにする。移動と import の付け替えだけで、宣言の名前・主張・証明は変えない。

**調べたこと**（印 snap-20261202-1。宣言の単位で、推移的に：各宣言の閉包を取り、その中の New の宣言の層の最大を「下ろせる一番下の層」とした。宣言ごとの表は `study/notes/layout-seesaw.tsv`）

- 9 ファイルの 330 宣言のうち、`D` に（間接にも）依るのは `EdgePairEvaluation` の 12 だけ。残り 318 の下ろせる一番下の層：Lib だけ 215、Setting 1、NumberTheory 62、Lattice 28、YoungDiagram 3、AutomorphicForm 2、ThetaLift 19。
- 残りの 5 ファイル（`LevelIdeles`、`UnfoldingStages`、`WeightedLevelClasses`、`GoodDatum`、`SeesawIdentity`）は、134 宣言のうち 113 が `D` に依る。

**すること**

1. **次数付きの格子の 4 ファイルを Lattice へ**（`Lattice/GradedLattices` の隣）：`StandardLines`（32 宣言）、`Sandwich`（11）、`Frequency`（12）、`GluedLevel`（5）。どの宣言も、Lattice までの宣言だけで書ける。
2. **`IntegralAsCosetSum`（20 宣言）を AutomorphicForm へ**。中身を読んだ：(a) 群の部分群と剰余類の有限集合についての「被覆の重複度」、(b) 有限アデールのユニタリ群のレベルについて、重複度が q のべきを割る有限集合（cut）の構成と、商の上の積分を重み付きの有限和に書くこと、(c) 次数付きの空間のベッセル部分群の有理点による商の上の積分を、cut の上の重み付きの和に書くこと（`Grading.cutIntegral_spec`）。import は `Lib.Weil.Periods.BesselIntegral` だけで、20 宣言とも Lib だけで書ける。格子の話ではなく、アデール群の商の上の積分をレベルの剰余類の和にする話なので、Lattice でなく AutomorphicForm（レベルと類の数え上げの隣）に置く。
3. **辺の対と隣の格子の 4 ファイルを ThetaLift へ**（下位フォルダを一つ作る。名前はレーンが決めてよい）：`NeighbourLattice`（94）、`NeighbourVacuum`（20）、`AdmissibleEvaluation`（36）、`EdgePairEvaluation` のうち `D` に依らない 88 宣言。どれも ThetaLift までの宣言だけで書ける。
4. **`EdgePairEvaluation` を分ける**。`D` に依る 12 宣言は Seesaw に残す：`lastGrading`、`lastPairPoint`、`pairAmbientNumber`、`middlePairData`、`xCoordinateNumber`、`lastPairData`、`residueMatrixCount`、`doubleLiftEvalY`、`yCoordinateNumber`、`middlePairPoint`、`evaluatedDatum`、`translatedPointDatumY`（Y の塔に当てる部分）。

**できあがり**：`UpperBound/Seesaw` は、`LevelIdeles`、`UnfoldingStages`、`WeightedLevelClasses`、`GoodDatum`、`SeesawIdentity` と、`EdgePairEvaluation` の残り（12 宣言）で、約 3,500 行（いまは約 9,200 行）。外から使われる宣言は、今までどおり `seesaw_identity` だけ。

**確かめたこと**：上の層の分類（宣言の依存の閉包で）。`IntegralAsCosetSum` は、冒頭の注釈と宣言の一覧を読んだ。**確かめていないこと**：ビルド。1〜3 の行き先のファイル名。3 で、ThetaLift の中のどのファイルより後に置けるか（import の順）。Lib だけで書ける 215 宣言を Lib に入れるかは、第二段で考える（いまは New の中で動かす）。

### 依頼：単因子を UpperBound から出す、Divisibility を話ごとに分ける（候補 92・93。2026-12-02、人が決めた。候補 91 の後）

移動と import の付け替えだけで、宣言の名前・主張・証明は変えない。調べたのは印 snap-20261202-1（宣言の単位で、推移的に。宣言ごとの表は `study/notes/layout-ab.tsv`）。

**92　ElementaryDivisors を、基礎のまとまりの一つとして独立させる**

- `UpperBound/ElementaryDivisors`（10 ファイル、554 宣言）は、データ `D` に依る宣言が 0。550 宣言は Lib だけで書け、4 宣言が Lattice（colength）を使う。フォルダの外から使うのは `Divisibility/HeckeEdges` と `MarkOperator` だけ。
- **新しいまとまり `New/ElementaryDivisors` を作り、フォルダごと移す。**層の順は、Lattice のすぐ上（`layout-plan.json` の `order` に、取り込みの時にメインが足す）。
- **`Divisibility/HeckeEdges` の、`D` に依らない 41 宣言も一緒に移す**（名前空間 `Columns`、`Columns.HeckeEdges` のうち、表で「依る」の印が無いもの。ヘッケ作用素の剰余類を辺で番号付ける一般の部分で、うち 24 宣言が単因子の定理を使う）。新しいまとまりの中の一つのファイルにする。`D` に依る 14 宣言は Divisibility に残す。41 宣言が、新しいまとまりの層（Lattice まで）で書けるかは、表の「下ろせる一番下の層」の列で確かめること：表では Lib だけ 41 だが、YoungDiagram・AutomorphicForm の層の宣言が 14 あり、それは `D` に依る側である。

**93　Divisibility の中を、話ごとの下位フォルダに分ける**（Divisibility は UpperBound に残す）

- `Divisibility/`（直下）：通常の素数（`JetExponent`、`ChainValuation`、`CollisionParameters`）と、まとめ（`LocalDivisibility`、`RamifiedSources`）。
- `Divisibility/ExceptionalPrimes/`：例外的な素数（`MarkedPrimes`、`HeckeEdges` の残り、`MarkOperator`、`ValuationAtNonSplitPrimes`）。
- `Divisibility/LevelPrime/`：レベルの素数 N（`CharactersAtLevel` の残り、`SetupAtLevel`、`ColengthAtLevel`、`ValuationAtLevel`）。
- **例外と N が互いに読まないように、4 宣言を移す**：`inducedPlace`、`inducedPlace_mul`、`p_mem_inducedPlace`（いま `MarkedPrimes`。埋め込みが誘導する素点の定義で、例外的な素数に固有ではない。N の側 3 ファイルと `ChainValuation` が使う）を、直下の通常の側か NumberTheory へ。`spaceChar_rankTwist`（いま `CharactersAtLevel`。`ValuationAtNonSplitPrimes` が使う）を、直下の通常の側か ThetaLift へ。行き先は、レーンが決めてよい。
- できあがりの依存：例外 → 直下、N → 直下、まとめ → 全部。例外と N の間は 0。いま、話の間の宣言の依存は、例外 → 通常 11、N → 通常 2、N → 例外 3、通常 → 例外 2、例外 → N 1 で、後ろの三つが上の 4 宣言である。
- **素点と素数だけの話は、NumberTheory へ下ろす**（2026-12-02、人が決めた。先の「A(b) にしか使われない概念なので下ろさない」という案は取り消す）。
  - `MarkedPrimes` の 61 宣言のうち、Setting か NumberTheory までで書ける 56 宣言（表 `layout-ab.tsv` の「下ろせる一番下の層」が Setting・NumberTheory・Lib だけ のもの）：`inducedPlace` と補題、`HasExceptionalOrbits` と補題、`IsMarked`・`IsFullMark`・`fullMark`・`fullMark_spec`、`heckeScalingExponent`、`placesInducing`、`orderedInducedPrimes`、`ceilLogLifts` の評価、など。NumberTheory の中の一つのファイル（例外的な素数と、印を付けた素点の集合）にする。上の「4 宣言を移す」のうち `inducedPlace` の 3 つは、これに含まれる。
  - `Divisibility/CollisionParameters` の 8 つの定義（`IsCollision`、`IsExceptional`、`IsSmallNonsplit`、`ceilLogLifts`、`collisionExponent`、`collisionSum`、`o₀`、`transferExponent`）も、どれも Setting までで書けるので、同じく NumberTheory へ（`IsMarked` が `IsExceptional`・`IsSmallNonsplit` を使うので、一緒に下ろす必要がある。候補 90 の 5 番で Divisibility へ動かしたものを、さらに下ろすことになる。90-11 の残りの `IsSmallNonsplit` は、これと同じ）。
  - `ExceptionalPrimes/MarkedPrimes` に残るのは、保型形式や持ち上げが出てくる 4 宣言：`IsMarked.maxCompactAt_le_levelX`、`IsMarked.scaledHeckeOperator`（正規化したヘッケ作用素）、`IsFullMark.collisionSum_placesInducing_eq_zero`、`IsMarked.card_mul_transferExponent_add_sum_lowColumns_le`（`IntegralSourceForm` は、候補 90 でもう AutomorphicForm へ移っている）。4 宣言だけなら、隣のファイル（`MarkOperator` か `ValuationAtNonSplitPrimes`）に入れてよい。
  - 同じ考えで、`JetExponent`、`ChainValuation`、`LevelPrime` の中にも、Setting・NumberTheory までで書ける宣言がある（表では `JetExponent` 5、`MarkOperator` 13、`ValuationAtNonSplitPrimes` 18、`SetupAtLevel` 4 など）。これらは、**素点と素数だけの主張であるものに限って**下ろす（層が低いだけで、主張に持ち上げの量が出てくるものは動かさない）。どれを下ろしたかを、記録に書く。
- 使っていない import（`ChainValuation`・`CharactersAtLevel`・`SetupAtLevel` ← `MarkedPrimes`・`JetExponent` など。一覧は `study/data/grh-snapshot/import-use-unused.tsv`）は、この機会に消す。

**確かめていないこと**：ビルド。候補 90・91 の後の姿（ファイル名は、E が付けたものに読み替える）。

### 依頼：宣言の名前は、主張の数学で付ける（全体。2026-12-02、人が決めた）

`code-quality.md` の 7.5 節に項目を足した（「宣言の名前は、その宣言の主張に書いてある数学で付ける」）。New と Lib の全体に当てはまる。

- **調査のレーン（A〜D）**：項目 7.5a（名前と説明は、数学として何であるか）で、「由来や使い道で付けた名前で、主張にその内容が現れていないもの」を、はっきり拾う。例：`FrobeniusCycle`（主張は、ℤ/N で番号付けた環準同型の列が p を法として P 乗でつながる、という可換環の構造。フロベニウスは定義に出てこない）、同じ理論の `letter`、`depth`、`defect`、`deepForms`、`halfway lattice`。所見には、主張から読める内容と、名前の案（あれば）を書く。
- **書き換えのレーン（E ほか）**：フォルダやファイルを動かす時にも、動かす宣言の名前が主張と合っているかを見て、合っていないものを記録に書く。その場で直すか、後でまとめて直すかは、監視が決める。候補 92（単因子を外へ出す）では、まとまりの名前 `ElementaryDivisors` はそのままでよいが、中の `FrobeniusCycle` などの名前は、付け直しの候補として一覧にしてほしい。
- 名前を変える時は、今までどおり、文書が引く宣言（`cited-decls.txt`）の対応を表にして知らせる。

### 判断：候補 90 の 11 番の残り（`norm_invGainFactor`。2026-12-02、メイン）

`norm_invGainFactor` が NumberTheory へ下ろせなかったのは、証明が `chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes`（`Divisibility/LocalDivisibility`）を使い、それが `mem_smallNonsplitPrimes_iff_isSmallNonsplit` と、5 番で Divisibility へ動かした `IsSmallNonsplit` を使うためである（依存のデータで確かめた）。**これは、5 番の分類の誤り**である：`IsSmallNonsplit`（p < x₁ かつ χ_K(p) ≠ 1）は、集合 `smallNonsplitPrimes` を定める述語で、A(b) に固有の概念ではない。

- `IsSmallNonsplit`、`mem_smallNonsplitPrimes_iff_isSmallNonsplit`、`chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes` の三つを、NumberTheory の `smallNonsplitPrimes` の隣（`NumberTheory/Size/PrimeLossBounds`）へ下ろす。三つとも、Setting と NumberTheory の宣言だけで書けるはず（`IsSmallNonsplit` の定義は `D.x₁` と `chiK` だけ。後の二つは、証明を見て確かめること）。
- そのうえで、`norm_invGainFactor` を、c_B のほかの宣言と同じ所へ下ろす。証明は書き換えない。
- 難しければ（上の二つの補題が、Divisibility のほかの宣言を使っているなど）、`norm_invGainFactor` は Divisibility に残してよい。使うのは A(b) だけなので、層の上では困らない。

### 依頼：出口のファイルの、余分な import を削る（2026-12-02、人が決めた。急がない。候補 93 の後でよい）

**目的**：`New/MainInequality.lean`（`star_inequality` だけのファイル）は、import が 48 行あるが、その先の宣言を直接使っているのは 12 行だけである。組み替えで読み込み口を消した時に、中身の import が全部開かれ、層に反しないものは削られずに残った。証明の出口で最初に読まれるファイルなので、import を「三つの定理と、その主張に出てくる対象」だけにして、頭を見れば構成が分かるようにする。

**対象と数**（印 snap-20261202-2。`study/data/grh-snapshot/import-use-unused.tsv`。列 5 が 0 の行＝通り道としても要らない候補）

| ファイル | import | 直接使っておらず、通り道でもない |
|---|---:|---:|
| `New/MainInequality`（主不等式） | 48 | 36 |
| `New/Spanning/EnoughForms`（定理 B の出口） | 表を見ること | 58 |
| `New/LowerBound/Twist/LongForms`（定理 C の出口）、`New/GoodTwists/Statement`・`FitTwistsExist`（良いひねりの出口）、`New/PoincareMap/NearIsometry/ReductionNearIsometry`（dim 𝒯 > 0 の出口） | 表を見ること | 表を見ること |

`New/UpperBound` の直下の 3 ファイルと `New/OneSidedBound`・`New/Criterion` は、もう余分が無い（候補 90 で E が削った）。余分は、ほぼ全部 New にある（通り道でもないもの：New 約 1,900、Lib 約 170。まとまりごとでは UpperBound 380、LowerBound 349、ThetaLift 265、AutomorphicForm 220、PoincareMap 198、Spanning 106）。

`MainInequality` が直接使うのは、次の 12 モジュールの宣言：`UpperBound/TheoremASpanning`（A(a)）、`UpperBound/TheoremAIndex`（A(b)）、`UpperBound/NormalizedPoincare`（s𝔭、像の言い換え）、`Spanning/EnoughForms`（定理 B）、`LowerBound/Twist/LongForms`（定理 C）、`PoincareMap/NearIsometry/ReductionNearIsometry`（`targetDim_pos`）、`PoincareMap/NearIsometry/SecondMomentNearIsometry`（`goodPoincare`）、`Lattice/TwistedLattice`、`ThetaLift/TargetLattice`、`ThetaLift/Chain/RowChainLift`、`ThetaLift/RowChain`、`NumberTheory/Size/PrimeSumRemainder`。

**すること**

- 上のファイルで、表に出た「直接使っていない」import を消し、ビルドが通るものだけを消したままにする。通らないものは戻し、なぜ要るか（記法、属性、instance、`open` する名前空間など）を記録に書く。
- 消した結果、足りなくなった import があれば、使う宣言のあるモジュールを直接 import する（上のまとまりを読む形にしない）。
- 宣言の名前・主張・証明は変えない。

**注意**：「使っていない」は、宣言の型と値に現れる参照から数えたもの。記法・属性・simp の集合・型クラスの解決のためだけに要る import は見えないので、表は候補である。全体では 2,130 行（うち通り道でもないもの 2,071）あるが、**今回は上の出口のファイルだけ**。全体は、品質の調査（項目 7.6c）の結果と合わせて、後でまとめて扱う。

### 依頼：レベル N と主な量の間の計算を、NumberTheory へ（候補 95。2026-12-02、人が決めた。急がない）

**目的**：`UpperBound/Size/CompositeLiftSize.lean` の前半にある 6 つの補題と、`UpperBound/Size/ChainSize.lean` の定義 `chainSize` は、数の間の関係だけの主張である（データの条件、スターリングの公式、素数の和の並べ替え）。保型形式も持ち上げも出てこない。配置の基準（主張に何が出てくるかで置き場所を決める）に合わせて、NumberTheory へ下ろす。移動と import の付け替えだけ。

- 動かす宣言：`jetSize_sub_mainPrimeSum_le`、`mul_jetSize_sub_mainPrimeSum_sub_le`、`card_aPlaces_mul_excess_le`、`two_mul_sum_gain_mul_log`、`mainAmount_sub_add_two_mul_sum_gain`、`chainSize_sub_le`、定義 `chainSize`。
- 行き先：`NumberTheory/Size`（`mainAmount`、`totalRemainder`、`gain` の隣。新しいファイルでも、`PrimeSumRemainder` の続きでもよい）。
- できあがり：`CompositeLiftSize` は、制限の大きさ `weylNormSq_restrictToY_le`、制限した形 `weylNormSq_restrictedChain_le`、合成持ち上げ `weylNormSq_compositeLift_le` の三つになる。`ChainSize` は `chainSize` を NumberTheory から読む。
- 確かめたこと（印 snap-20261202-3。宣言の依存の閉包）：7 つとも、New の中で使うのは Setting と NumberTheory の宣言だけ（`chainSize_sub_le`：Setting 149、NumberTheory 58、ほかは、この 7 つの中）。ビルドはしていない。
- 候補 90 の 10 番で「`PrimeSumChainBounds` と `CompositeLiftSize` を一つのファイルに」と頼んだのを、中身を読んで改める形になる。

### 依頼：ヤング図形の大きさと、その勘定を、YoungDiagram へ（候補 96。2026-12-02、人が決めた。候補 95 と一緒でよい）

**目的**：`UpperBound/Size/ChainSize.lean` の中の、行の大きさの和（`rowSizeSum`）と、その勘定（`sum_rowSizeSum_le`）は、ヤング図形の列の本数と、数の足し算だけで書ける。テータ持ち上げも保型形式も出てこない。利用者：「R の定義自体は、ヤング図形と数の足し算で書ける。それなら、ヤング図形の方に置く」。移動と import の付け替えだけ。

- 動かす宣言（`ChainSize.lean` から）：`rowMainLength`、`rowSlack`、`diagramWeight_le_rowMainLength_add_rowSlack`、`rowMainLength_add_rowSlack_le`、`rowSizeSum`、`jetSize_zero`、`sum_range_jetSize_add_eq`、`sum_rowSizeSum_le`。
- 一緒に動かす：`cast_diagramWeight_columnCount`（いま `ThetaLift/ColumnLiftData.lean`。「階数 n_{j+1} で読んだ図形の行の長さは `liftDiagram`」という、ヤング図形だけの補題。使うのは `ChainSize` だけで、YoungDiagram までの宣言で書ける）。これを下ろさないと、上の二つ（`diagramWeight_le_…`、`sum_rowSizeSum_le`）が ThetaLift の層に残る。
- 行き先：`YoungDiagram`（`Weights` の隣。新しいファイル一つがよい）。`sum_rowSizeSum_le` は `chainSize` を使うので、候補 95（`chainSize` を NumberTheory へ）の後か、同時に。
- できあがり：`ChainSize.lean` に残るのは、`sqrt_weylNormSq_jetMap_le`（行列一つの大きさ）、`weylNormSq_chainCombination_le`（サブゴール）、`weylNormSq_chainCombination_le_chainSize`（行の勘定を入れた形）の三つ。
- 確かめたこと（印 snap-20261202-3。宣言の依存の閉包）：`cast_diagramWeight_columnCount` を一緒に下ろせば、9 つとも、YoungDiagram までの宣言（と、候補 95 で下りる `chainSize`）だけで書ける。ビルドはしていない。
- **名前について（記録だけ。今回は付け替えない）**：`rowSizeSum j` は、「持ち上げ j の重さのヤング図形の、jet の大きさ」＝ Σ_τ Σ_行 `jetSize`(行の長さ) で、文書では「図形の大きさ S_j」と呼ぶことにした。`rowSizeSum`、`chainSize`、`rowMainLength`、`rowSlack` は、主張の数学（図形の大きさ、主な行の大きさの和、行の主な長さ、余り）と名前が合っているかを、名前の見直しの時に見てほしい。図形 λ についての一般の定義 s_∞(λ) = Σ_i s_∞(ℓ_i) を置き、`rowSizeSum` をそれで書く、という形もありうる。

### 依頼：定理 A(a) の中の、ノルムの含意を、一つの補題に（候補 97。2026-12-02、人が決めた）

**目的**：定理 A(a)（`span_short_integralRamified_eq_top`、`UpperBound/TheoremASpanning.lean`）の証明は、二つのことをしている：(1) 値が小さい形式が張ること（`span_isShort_ramifiedSourceForm_eq_top`）と、整であることの受け渡し、(2) 「φ の値が小さければ、Θ₁(s𝔭 φ) の ‖·‖_σ が小さい」というノルムの含意。(2) は、整であることを一度も使わない。これを独立の補題にして、定理 A(a) の証明を「張る」と「この含意」の二つを合わせるだけにする。利用者：「これは大事。依存関係にも関わってくる」。

**案**（ビルドしていない下書き。名前はレーンが決めてよい）

```lean
/-- If the values of all conjugates of a ramified source form `φ` have squared norm at most
`exp (f a log³ b)`, then `‖Θ₁ (s 𝔭 φ)‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for every `s` in
`D.chosenGL` and every automorphism `σ` of `ℂ`. Integrality of `φ` is not used. -/
lemma normSqAt_normalizedPoincare_le (s : D.chosenGL) (σ : ℂ ≃+* ℂ) {φ : D.RamifiedSourceForm}
    (h_size : ∀ g : Gf D.E (D.X 0),
      weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp D.errorUnit) :
    (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)
```

- 証明は、今の定理の証明の後半（`obtain ⟨Ψ, hΨ, h_seesaw⟩` から最後まで）を、そのまま移す。`h_size σ` を使っている所は、仮定 `h_size` になる。
- 定理 A(a) は、`eq_top_mono (span_mono ?_) D.span_isShort_ramifiedSourceForm_eq_top` の後、整の部分（今の二行）と、`fun s σ ↦ D.normSqAt_normalizedPoincare_le s σ (h_size σ)` になる。主張は変えない。
- **置き場所**：補題は、定理 A(a) とは別のファイルにする。補題が読むのは、`NormalizedPoincare`（シーソーと s𝔭）、`Size/CompositeLiftSize`、`ThetaLift/GoodProjectionLifts`、`NumberTheory/Size/PrimeLossBounds`（c_B）、`NumberTheory/Size/PrimeSumRemainder` で、**`AutomorphicForm/RamifiedShortSpanning`（値が小さい形式が張る）と `AutomorphicForm/RamifiedSourceForms/Integrality`（整）は読まない**。定理 A(a) のファイルは、補題のファイルと、その二つを読む。こうすると、依存の上でも、「ノルムの評価」と「張る・整」が分かれる。
- **できれば**（判断はレーンと監視に任せる）：上限ノルムを定義として置く。`IsShort`、サブゴール（`weylNormSq_chainCombination_le`）、制限した形、合成持ち上げ、この補題の仮定は、どれも「∀ g, weylNormSq (σ ∘ φ.val g) ≤ …」の形で書いてある。文書（`theoremA.tex`）では、これを上限ノルム ‖φ‖_{∞,σ} = sup_g ‖σ(φ(g))‖ として定義し、定理を「ノルムからノルムへ」の評価として書いた。Lean に同じ定義を置くと主張は揃うが、点ごとの形の方が証明で使いやすい面もある。証明が重くなるなら、置かなくてよい。置く場合は、点ごとの形との同値の補題を付ける。

**確かめたこと**：`TheoremASpanning.lean` の証明の本文（印 snap-20261202-3）。整を使うのは、`refine ⟨fun ι ↦ ?_, …⟩` の最初の枝の二行だけで、後半は `h_size σ` しか使っていない。**確かめていないこと**：下書きがビルドを通るか（`set β … with β_def` や `grw` が、補題の形でもそのまま通るか）。

### 依頼：主張の言い換えを Lean に置き、文書の主張と揃える（候補 98。2026-12-02。一度取り下げ、小さくして出し直した）

**経過**：同じ日に、依頼 → 取り下げ（「上限ノルムを使わない形でよい」）→ 出し直し。利用者の最後の決定：「初等的な言い換えの補題を Lean に置く。文書の主張と Lean の主張が、揃っている形にしたい」。

**出し直した中身**（前の版との違い：**上限ノルムの定義を置くかどうかは、レーンが決めてよい**。置かないなら、`⨆ g, ENNReal.ofReal (weylNormSq (σ ∘ F g))` をそのまま書く。いまの定理と証明は変えない。下の「置くもの」の 2 と 3 が要る。1 は任意）。**下書きは、下にそのまま残してある。**

**目的**：定理 A(a) の文書（`study/notes/theoremA.tex`）は、大きさの評価を「上限ノルムからノルムへの上界」の形で書いた：‖Θφ‖_{∞,σ}² ≤ e^C·‖φ‖_{∞,σ}²。Lean の主張は「実数 B について、すべての点で e^B 以下なら、すべての点で e^{B+C} 以下」の形である。二つは、上限の定義から同値だが、利用者：「ちゃんと Lean で書いたものと対応しているようにしたい」。**言い換えだけを Lean に置く。いまの定理と証明は変えない。**

**置くもの**（下書き。名前と細部は、レーンが決めてよい。ビルドしていない）

1. **上限ノルムの定義**（[0, ∞] 値。有界性を仮定しない）。たとえば、値がワイル加群の座標ベクトルの関数 `F : G → (I → ℂ)` と `σ : ℂ ≃+* ℂ` について
   ```lean
   /-- The supremum over all points `g` of the squared Gram norm of `σ (F g)`, in `ℝ≥0∞`. -/
   noncomputable def supNormSq (σ : ℂ ≃+* ℂ) (F : G → WeylIndex n κ → ℂ) : ℝ≥0∞ :=
     ⨆ g, ENNReal.ofReal (weylNormSq (σ ∘ F g))
   ```
   と、点ごとの形への言い換え `supNormSq σ F ≤ ENNReal.ofReal c ↔ ∀ g, weylNormSq (σ ∘ F g) ≤ c`（`0 ≤ c`）。
2. **一般の言い換えの補題**（保型形式と無関係。実数値の関数二つについて）：
   ```lean
   lemma forall_exp_le_iff_iSup_le {α β : Type*} (u : α → ℝ) (v : β → ℝ) (C : ℝ) :
       (∀ B : ℝ, (∀ a, u a ≤ Real.exp B) → ∀ b, v b ≤ Real.exp (B + C)) ↔
         ⨆ b, ENNReal.ofReal (v b) ≤ ENNReal.ofReal (Real.exp C) * ⨆ a, ENNReal.ofReal (u a)
   ```
   証明の筋：右から左は、上限 ≤ e^B を入れるだけ。左から右は、右辺の上限が ∞ なら自明、0 なら B をいくらでも小さく取って左辺も 0、有限で正なら B をその対数に取る。
3. **出口の定理の、上限ノルムの形の系**（2 を当てるだけ。もとの定理の名前に、決まった接尾辞を付ける）：
   - `weylNormSq_chainCombination_le`（サブゴール）、`weylNormSq_chainCombination_le_chainSize`
   - `weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le`
   - `weylNormSq_restrictToY_le`（点ごとの比の形なので、上限を取るだけ）
   - `normSqAt_goodProjTranslate_le`（左辺は `normSqAt`、右辺が上限ノルム）
   - 候補 97 の補題（定理 A(a) のノルムの含意）
   それぞれ、文書の定理（`sub:thm:goalA`、`sub:thm:goal`、`sub:thm:goal2`、`sub:thm:glued`、`sub:thm:restrict`、`lem:goodproj`、組み立ての含意）にあたる。

**置き場所**：1 と 2 は、`weylNormSq` の隣（Lib）か、New の AutomorphicForm。Lib に触らない方針に合わせるなら New。3 は、それぞれの定理のすぐ後。

**しないこと**：いまの定理の主張と証明を、上限ノルムの形に書き直すこと。`IsShort` の定義を変えること。上限が有限であることや、類の代表だけで足りることを示すこと（文書は使っていない）。

**確かめたこと**：2 の同値は、紙の上で確かめた（三つの場合分け）。Lean では確かめていない。`ENNReal.ofReal` と `⨆` で書いた形が扱いやすいかは、レーンが判断してよい（`ℝ≥0∞` でなく `EReal` や `WithTop ℝ` の方が楽なら、それで）。

### 依頼：`#Ḡ e₀ s` の補題を、同じノルムどうしの不等式に（候補 99。2026-12-02、人が決めた。調べて、できそうなら書き換えまで）

**いまの形**（`normSqAt_goodProjTranslate_le`、`ThetaLift/GoodProjectionLifts.lean`）：仮定が点ごとの評価、結論が二乗和のノルム。
```lean
(hB : ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain TameChar.one z).val g) ≤ exp B) :
  (D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val).normSqAt σ ≤ exp (D.x ^ 99 + B)
```
証明は、(1) Ḡ の作用を右移動に直す（`lowerChain_goodProjTranslate_apply`）、(2) 冪等元の係数の評価、(3) 各点での三角不等式、(4) 類の数を掛けて二乗和のノルムへ、の四段。**「点ごとの評価から二乗和のノルムへの切り替え」と「有限群の作用の評価」が、一つの補題に混ざっている。**

**目標の形**：同じノルムどうしの、直接の不等式。
```lean
lemma normSqAt_goodProjTranslate_le' (s : D.chosenGL) (σ : ℂ ≃+* ℂ) (z : ↥(D.PrincipalForm (D.spaceY 0))) :
    (D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val).normSqAt σ ≤
      (Nat.card D.chosenGL : ℝ) ^ 4 * (D.lowerChainAtLevel TameChar.one z).normSqAt σ
```
数学の筋：Θ₁(#Ḡ e₀ s z)(h) = Σ_t #Ḡ e₀(t) Θ₁(z)(h·λ(ts))（今の (1)）。**二乗和のノルム `normSqAt` は、λ(ts) = `firstBlockLift` による右移動で変わらない**（λ(ts) は整な点で、Θ₁(z) のレベル＝選んだ素点で 1 に合同な元の群を正規化する。だから h ↦ h·λ は類の集合の置換を引き起こし、類の和は変わらない）。すると、三角不等式を二乗和のノルムのまま使えて、(#Ḡ)² 倍（二乗で (#Ḡ)⁴ 倍）。上限も類の数も出てこない。

**調べること**（先に）
1. 「`normSqAt`（あるいは `classSum`）が、レベルを正規化する元による右移動で不変」という補題が、Lib か New にあるか。無ければ、どのくらいで書けるか。要るのは：(a) `firstBlockLift ϑ s` が `lastResidueLevel` の定めるレベルを正規化すること、(b) `g ↦ weylNormSq (σ ∘ φ g)` が有理点の左作用で不変なこと（`normSqAt` が代表の取り方によらないことの中で、もう使われているはず）、(c) 右移動した形式が、同じ `LevelForm`（同じレベルと指標）に入ること。指標 `lastLevelChar` が自明でない場合（ひねり）にどうなるかも見る。ここで使うのは `TameChar.one` だけ。
2. `normSqAt` の三角不等式（`√normSqAt` が半ノルムであること）が、いまの API にあるか。

**できそうなら、書き換える**
- 上の直接の形の補題を置く。
- 点ごとの評価から二乗和のノルムへの切り替えを、別の補題にする：`(∀ g, weylNormSq (σ ∘ φ g) ≤ c) → φ.normSqAt σ ≤ #classes * c`（今の `classSum_le_card_mul_sq` の周り）。
- 候補 97 で取り出した補題（`normSqAt_normalizedPoincare_le`）の証明を、「切り替え（類の数 exp(x^30)）」→「`#Ḡ e₀ s`（(#Ḡ)^4）」の二段にする。主張は変えない。誤差の合計は今と同じ（x^30 + 4 log #Ḡ ≤ x^99）。
- 今の `normSqAt_goodProjTranslate_le` は、使う所が無くなれば消す。

**難しければ**、調べた結果（何が足りないか）を記録に書いて、止める。

**確かめたこと**：今の補題の証明の本文と、`firstBlockLift`・`lowerChainAtLevel`・`lastResidueLevel` の定義（印 snap-20261202-3）。**確かめていないこと**：右移動での不変性そのもの（紙の上の見立て）。Lib を名前で探したが、それらしい補題は見つからなかった（探し方が足りないかもしれない）。

### 依頼：定理 A(a)・A(b) の中身を、c_B を掛ける前の写像の主張として述べる（候補 100。2026-12-02、人が決めた）

**分かったこと**（snap-20261202-3 で、定義する側と使う側を読んだ）
- `normalizedPoincare s = (invGainFactor : ℂ) • projectedPoincare s`（`UpperBound/NormalizedPoincare.lean:44`）。c_B = `invGainFactor` は、写像の定義だけなら何でもよい数。
- c_B について使われる性質は三つだけ：(1) 正の有理数（`invGainFactor_pos`。`range_normalizedPoincare`、`normSqAt_normalizedPoincare` はこれだけ）、(2) `log_invGainFactor_le`（定理 A(a) の最後の一行、`TheoremASpanning.lean:71-72`）、(3) `norm_invGainFactor`（定理 A(b) の `normalizedPoincare_mem_integralVectors` の `h_norm`、`TheoremAIndex.lean:47`）。
- 定理 A(a) の証明は、途中の `h_target` で、掛ける前の写像の上界 `(Θ 1 (projectedPoincare s φ)).normSqAt σ ≤ exp (x^99 + (errorUnit + β))`（β = mainAmount − m·totalRemainder + 2Σ gain l·log l + errorUnit）をまず示している。これが中身。
- 定理 A(b) の局所の補題も、中身は「l^(−gainExponent l) • (掛ける前のもの) が ι で整」。c_B は、その l 進の絶対値だけが使われる。
- 使う側（`MainInequality.lean`）は、族 y i = s𝔭 φ について `CovolumeLe`（A(a) から）と `IndexLe`（A(b) から）を作り、定理 C `integral_forms_long` に渡す。`IndexLe` は、整な行列で整なベクトルに運ぶ形（e l ≥ 0）なので、族そのものは c_B を掛けた後でないと述べられない。**だから、c_B を主不等式の中まで遅らせることはしない**（それには `IndexLe` と定理 C を符号つきに直す必要がある。今回の範囲の外）。

**目標の形**
1. 定理 A(a) の中身を、掛ける前の写像の定理として名前を付ける（`TheoremASpanning.lean`）：
```lean
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top :   -- 名前は主張に合わせて決めてよい
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder
          + 2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + (D.x ^ 99 + 2 * D.errorUnit))} = ⊤
```
　このファイルは `invGainFactor`・`normalizedPoincare` を読まない形にする。候補 97 の補題（ノルムの含意）は、結論をこの形（c_B の前）で止める。
2. 定理 A(b) の局所の補題を、掛ける前の形に：同じ仮定 `hφ` の下で `((ι.1 : ℂ) ^ (-D.gainExponent ι.1)) • D.projectedPoincare s φ ∈ D.targetLattice.integralVectors ι`。c_B は出てこない。
3. c_B と `normalizedPoincare` は一か所（`NormalizedPoincare.lean` か、その隣の新しいファイル）にまとめ、そこで今の出口の二つを系として出す：`span_short_integralRamified_eq_top`（1 と `normSqAt_normalizedPoincare`、`log_invGainFactor_le`、`le_of_hasLogBound` から）、`indexLe_normalizedPoincare`（2 と `norm_invGainFactor` から。`indexLe_of_mem_image_normalizedPoincare` の組み立てはここへ）。**主不等式から見える主張は変えない。**
4. 注釈に、c_B の役割を書く：各素数 l で l^(g_l) で割り切れる分を、一つの正の有理数にまとめたもの（正の有理数は、すべての素数での絶対値で決まる）。掛けると、整のまま、大きさが c_B² 倍になる。

**効き目**：大きさと割り切れ方の「交換」が、一つのファイルに見える。定理 A(a) のファイルが c_B の定義を読まない。**受け入れ**：`star_inequality` の主張と公理は不変。1 と 2 が名前の付いた宣言になっている。`TheoremASpanning` と局所の補題のファイルに `invGainFactor` が出てこない。できない所があれば、理由を付けて戻す。

### 依頼：シーソーのフォルダの整理（候補 101。2026-12-02、人が決めた。三段で進める）

対象は `New/UpperBound/Seesaw`（6 ファイル、3,544 行、出口は `seesaw_identity` 一つ）。行番号は snap-20261202-3。**Lib には上げない**（人の指示。固定データ D に依らない一般論でも、New の中に置く）。`ThetaLift/EdgePairs` の置き場所は、今回は変えない。ファイル間の依存は、一直線でなくてよい：多くの所から使われるものは基礎の概念としてまとめ、一か所からしか使われないものは使う所のそばに置く。置き場所は、主張に出てくる対象で決める。

**第一段：外へ出す**（主張がシーソーに固有でないもの）
- `LevelIdeles.lean` は解体する。`absNorm_piM` → `NumberTheory/Fields/ChosenPlaces/ChosenPlaceIdeal`。`v_chosenIdele`、`v_alpha_mul_star_eq_ideleA_norm_mul_M` → `NumberTheory/Fields/ChosenIdeles`。`v_gradingY_genericConst_eq_ideleA_mul_star`、`spansLattice_gradingY` → `AutomorphicForm/Spaces/LiftTowerGrading`（`gradingY` の隣）。
- `GoodDatum.lean`：c/c̄ の補題（`chosenRatio`〜`v_star_piM_mul_chosenRatio`、`flipScale_mul_divStar_ideleA`）→ `ChosenIdeles`（import の向きを確かめる）。`latticeScale_two_mul` → `AutomorphicForm/Spaces/GradedLiftSpaces`。`namespace New.Seesaw` の四つ（305〜402 行。`mulVec_mem_translations`、`mem_translations_of_mem_stdLattice`、`isAdmissibleCombination_weil_of_mem_localLevel`、`arrowTranslation_spec` と定義二つ。D に依らない）→ `ThetaLift/AdmissibleTranslateCombinations`。`piM_mul_normQ_mem_ideal` → `AutomorphicForm/Levels/TwistLevels`。`pointDatumY` の補題（444、478 行）→ `ThetaLift`（`RowLiftData` の側）。
- `UnfoldingStages.lean`：138〜382 行（二つのテータ持ち上げの合成＝二重テータ積分。D に依らない）と 384〜722 行（ベッセル群で定数項の積を二度降ろす公式。`DoubleLiftData` だけに依る）→ `ThetaLift/EdgePairs` の新しいファイル（二つに分けてよい）。1123〜1274 行は散らす：`liftWeilFin_pointDatumY`、`finHeisenbergOp_generator_smul_pointDatumY` → `RowLiftData` の側。`doubleLiftEvalY_inclXFin`、`liftWeilFin_translatedPointDatumY`、`map_evaluatedDatum_of_conj_mem`、`evaluatedDatum_out` → `EdgePairEvaluation`。`twistIdele`、`valued_twistIdele`、`notMem_Q_of_mem_piNPlaces` → 数論かレベルの側（import の向きで決める）。`map_stringMapFin_latticePlus_gradingY` → `spansLattice_gradingY` の隣。`inclXFin_mem_chosenLevel` → `AutomorphicForm/Levels/ChosenLevel`。
- `WeightedLevelClasses.lean`：`exists_conj_localCongruence_le`、`conjCongruenceExponent`、`conjPow_mem_stdLevel` → `AutomorphicForm/Levels`。`sum_quotient_chosenLevel_eq_sum_cutPoints`（中身は群論）、`inclXFin_gradingY_mem_besselFin` は、主張に合う New の中の所へ。
- `SeesawIdentity.lean`：転置の持ち上げの段（195〜290 行。`transposedLiftY`、`integral_mul_liftY`、`twistedPairWeil_datumY_of_mem_levelY`、`hasLevel_transposedLiftY`、`isRapid_conjFormY`）→ `ThetaLift/RowChain`。頂上での制限（62〜190 行。`restrictToFormY`、`topRestrictionCoefficient`、`integral_eq_mul_inner_restrictToFormY`）→ `ThetaLift`（`restrictToY` の近く）。
- `EdgePairEvaluation.lean` のうち、`lastGrading` → `LiftTowerGrading`、`translatedPointDatumY` → `RowLiftData` の側。残り（i 番の組のデータ、評価の点、`doubleLiftEvalY`、`evaluatedDatum`）は、シーソーの基礎として残す。
- import：`GoodDatum`（81 行）と `UnfoldingStages`（69 行）は、`RowChain` の 48 行と `EdgePairs/Evaluation` の 21 行の並びをそのまま含んでいる。実際に要る分だけにする。同じ並びが `ColumnLiftData`、`RowLiftData`、`NeighbourLattice` にも見える、との報告。

**第二段：畳む**（確度が高いと見たもの。ビルドでは試していない）
- `unfoldStage_eq_zero_of_liftInPairs_eq_zero`（1033 行、private）は、`exists_unfoldStage_eq_algFormCoeff_of_sourceFn` の結論から直接出る。消すと `integral_theta_tripleWeil_eq_zero_of_lift_comp_eq_zero`（349 行）も不要になり、`integral_theta_tripleWeil_closed_property`（184 行）を `…_eq_lift_comp`（309 行）に畳める。三回繰り返している塊（196〜212、321〜337、361〜376 行）が一回になる。
- `stackedDifference`（446 行）と、`stackedPositiveCoords_spec` の中の同じ式（484〜489 行）の重複。
- `stageCutoffs_exist`（430 行）の帰納法は不要（各段を独立に選べる。使うのは k = 2ϱ+1 の一回。β_0 は使われていない）。
- 一度しか使われない薄い定義・補題：`lowerChainPoincareScale`、`lowerChain_eq_of_lowerChainUpTo_eq`、`seesawDatumNormalization`、`integrable_unfoldStage_mul`、`isStageCut_cutPoints`。
- `chosenRatio` は `divStar D.chosenIdele`（Lib に既にある）。定義をやめる。
- `gluedVacuumScale_spec` の中の `let κ` は `edgeVacuumScale` と同じ式。`arrowTranslation_spec` の証明の中の `let` も定義の重複。`let C := …; ∀ …` の形の主張（603、654 行）は、定義を直接書く。
- `conjCongruenceExponent` の `Nat.find`（最小であることは使われていない）。
- `seesaw_identity_atCutScale` は、ポアンカレ写像を使わない代数的な補題。名前を主張に合わせるか、`seesaw_identity` に畳む。
- `twistedPairWeil_datumY_of_mem_levelY` と `liftWeilFin_pointDatumY` の重複（確度は中）。

**第三段：残ったものを、議論の段で切り直す**
残るのは、(i) 鎖 Y への当てはめ（基礎。みなが使う）、(ii) unfolding の関数と、二段ごとに持ち上げの合成になること、台の補題、(iii) 重み付きの類の和、(iv) 評価したデータが真空の平行移動の許される一次結合であること、(v) 組み立て。ファイル名は中身で付ける（`GoodDatum` は中身を表していない）。

**後に回すもの**（今回は入れない）：unfolding の反復・重み付きの類の和の一般化、名前の付け直し（cut／stage／…Scale、EdgePair／DoubleLift／Pair の混在）、`hM : D.m = M` の運搬、EdgePairs の置き場所。

**受け入れ**：`seesaw_identity` の主張と公理は不変。Lib に変更なし。段ごとに印を打ってよい。できない所は、理由を付けて戻す。

### 依頼：`IsChainDatum` と、上界の側の主張を、ひねりでなく一般の指標（`TameChar`）で述べる（候補 102。2026-12-02、人が決めた。「外せるなら外したい」）

**分かったこと**（snap-20261202-3 の依存のデータと grep）：`Twist` が `TameChar` に足している条件 `tamePart_ne_one` を、型か値で（推移的にも）使っている宣言は、`GoodTwists`、`LowerBound`、`OneSidedBound`、`MainInequality`、`Main` にしか無い。`UpperBound`、`ThetaLift`、`AutomorphicForm` の宣言は、一つも使っていない（依存のデータは private な宣言を落としているが、grep でも、これらのフォルダに `tamePart_ne_one` は出てこない）。一方、`Twist` を型に含む宣言は `UpperBound` に 49、`ThetaLift` に 21、`AutomorphicForm` に 2 ある。`IsChainDatum`（`ThetaLift/ColumnLiftData`）が `variable (ϑ : D.Twist)` の中で定義されていて、欄は `ϑ.normQ`、`ϑ.Q`、`IsInvariant ϑ`（`TameChar` の版）しか使っていないのが、もとである。

**目標**：`IsChainDatum` を `TameChar` で定義し、`UpperBound`・`ThetaLift`・`AutomorphicForm` の中の `ϑ : D.Twist` を `ϑ : D.TameChar` にする（`seesaw_identity` は「すべての `TameChar` について」になる）。`MFoldTwist` から渡す所（`TheoremAIndex` など）は、`toTameChar` で渡す。`LowerBound`・`GoodTwists` は触らない。**受け入れ**：主定理の主張と公理は不変。本当に条件を使っている所が見つかったら、その宣言だけ `Twist` のまま残し、どこで使うかを報告する。候補 101 と同じファイルに触るので、順序は任せる。

### 依頼：割り切れ方のフォルダの整理（候補 103。2026-12-02、人が決めた。候補 101・102 の後に）

対象は `New/UpperBound/Divisibility`（`ChainValuation`、`JetExponent`、`LocalDivisibility`、`RamifiedSources`、`ExceptionalPrimes/` の 4、`LevelPrime/` の 4。約 4,400 行）。行番号は snap-20261202-3。出口は `localSourceModule_spec`（と、それを分岐した形式に限った `localRamifiedSourceModule_spec`）で、主張と公理は変えない。**順序**：シーソーの整理（候補 101）と、ひねりの条件を外すこと（候補 102）が同じファイル（`ColumnLiftData`、`ChainValuation`、`LocalDivisibility`、`LiftLawsModuloN` など）に触るので、それが済んでから。**Lib には上げない。** 置き場所は、主張に出てくる対象で決める。多くの所から使われるものは、基礎の概念としてまとめる。調査の全部は `study/notes/refactor-ideas.md` の「候補 103」にある。シーソーと同じ三段で。

**第一段：外へ出す**
- 基礎：gauge の一般の補題 4 つ（`LocalDivisibility` 83〜126 行。D に依らない）→ AutomorphicForm の新しいファイル。鎖の gauge（`ChainValuation` の `gaugeLe_chainCombination`、`gaugeLe_chain`、`translateDatum_mem_standardData`、`GaugeLe.restrictToY…`）→ ThetaLift（大きさの版 `weylNormSq_chainCombination_le` と並ぶ所に置けるとよい）。`finrank_sourceForm_le_two_mul` → `RamificationProjection`。
- 数え上げ：`JetExponent` の、ヤング図形の列と箱の補題（`lowColumns_le`、`lowBoxes_le`、`mul_weight_le_lowBoxes`、`boxes_eq_aPlaces_add_low`、`boxes_sub_boxes_eraseHeightOne`、`*_eraseHeightOne`、`one_add_logb_boxes_le`）→ YoungDiagram。衝突の補題（`IsCollision.ne_and_odd_and_dvd`、`mul_collisionSum_le_loss`、`gaugeLe_pow_collisionExponent_smul` の中の m·collisionSum ≤ collisionExponent）→ `PrimeLossBounds`。`divisibilityBound`・`le_divisibilityBound` とその補題は、JetEstimates/Divisibility か NumberTheory/Size（主張は、jet の割り切れ方の予想の値と `gain` の比較。保型形式も持ち上げも出てこない。どちらにするかは、import の向きで決めてよい）。
- 例外の素数：`MarkedPrimes` の `collisionSum_placesInducing_eq_zero`、`card_mul_transferExponent_add_sum_lowColumns_le` → NumberTheory。`HeckeEdges`（Divisibility の方）の、重さの座標・整性・`sourceFormOfValues`・橋渡しの定理 → AutomorphicForm。`markedFrobeniusCycle(_spec)` → `MarkedPlaces`。`isLargeDegree_of_le_card`、`three_mul_divisorConstant_le` は、数で述べ直して NumberTheory/Size。`ValuationAtNonSplitPrimes`（1,119 行）は三つに切る：66〜386 行（隣の点での一つの持ち上げ）→ JetEstimates、390〜858 行（ヘッケ作用素を持ち上げの鎖に通す）→ ThetaLift、862 行〜（合流）は残す。前の二つは互いに依存しない。`mem_raises_neg_divisibilityBound`（77 行）は例外の枝のものではない（使うのは、例外でない素数の側）。`ElementaryDivisors/HeckeEdges.lean` は、中身がユニタリ群のヘッケ作用素の一般論で、単因子の話ではない → AutomorphicForm。`LocalDivisibility` の例外の段（256〜345 行）→ `ExceptionalPrimes`。
- p = N：格子の取り替え・レベル・Up・整な形式の加群の比較（`SetupAtLevel`、`ColengthAtLevel` の段 5）→ AutomorphicForm。指標の値（`norm_detCharAt_diagN_le`、`liftCharAtN`、`gluedFactor`、`upCommutationFactor`）→ NumberTheory。`liftAtN`・`liftLaw_liftAtN`・二重持ち上げの分解・鎖の等式・ω との可換性 → ThetaLift。直接のデータの `raises` → JetEstimates/Kernels。`sumDegreeOf_eq`（重さの箱の数の平均が取り方によらない）→ YoungDiagram。`LiftLawsModuloN` は二つに分ける：糊付けのデータ（`psiN`、`liftFn`、`lastColDatum`、`charDatum`、`gluedDatum`。共通の基礎）と、Up・持ち上げの法則（この枝だけ）。`LevelPrime` に残すのは出口の二つ（`upIntegralExponent_spec`、`gaugeLe_compositeLift_at_N`）。`CharactersAtLevel.lean`（import の中継だけ）は削る。
- import：`ColengthAtLevel`（16 行のうち 11）、`RamifiedSources`（10 行のうち 7）は余分との見立て。

**第二段：畳む**（確度が高いと報告されたもの。ビルドでは試していない）
- `lowColumns`・`lowBoxes`（`JetExponent` 48、53 行）は `lowColumnCount`・`lowBoxCount` と同じ式。`longRow` も `heightOneColumns (eraseHeightOne …)` に吸収できる。`divisibilityError` = `allowedLoss`（候補 94）。
- `localRamifiedSourceModule` とその spec は、`TheoremAIndex` の側で一段の `comap` にすれば消せる見込み。
- `HasExceptionalOrbits`（`MarkedPlaces` 278〜315 行）：使う三つの欄は `IsExceptional` から直接出る。`IsMarked.isSmallNonsplit` の第二成分は不要。`inducingAPlace`（「最小の添字、空なら 1」）は、存在の主張で足りる。
- 定義の本体を証明の中で書き直している所：`liftTransferCoeff_spec` の `let b`・`let c`（592〜594 行）、`scaledLiftTransferCoeff_spec` の `factor`・`a`（691〜692 行）、`datumTransfer_spec` の `s`（1015 行）、`Y = (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod` が 9 回（定義に）。
- 引数 `hl_split` は `hΛ.isSplit hl` から出る。`heckeTransferCoeff_spec` の (a) は別の補題そのもの。`markedFrobeniusCycle_spec` は 4 欄とも rfl。
- p = N：`liftAtN` は `schrodingerOpAtN` から定義できる。`directDatum_ne_zero_iff` は `directDatum_apply` の言い換え。`atPlaces_conj_mem_mirabolic`・`mem_levelX_of_mem_mirabolic`・`conjEmbedGL_mem_levelX` は一つの等式（levelX j ⊓ supportedOn(Σ_N) = mirabolic の像）にまとまる。一度しか使われない 2〜4 行の補題。383〜389 行の docstring の置き違い。
- `le_divisibilityBound` の結論を `loss` で述べると、二つの使う所の同じ `have` が消える。「∀ j < m, r_j ≤ R/m なら Σ r_j ≤ R」が二度。
- 古い説明：`ColengthAtLevel` 冒頭の「単項式の場合」（そういう宣言は無い）、`SetupAtLevel` 冒頭の「split level を示す」、`RamifiedSources` 冒頭の「the rational factor」と節の題、`ChainValuation` 256〜266 行の空の節、古い参照先（Divisibility の `HeckeEdges` 47 行、`ValuationAtNonSplitPrimes` 52 行）。

**第三段：数値の丸めを出口へ**
p = N の枝で、2n_m² ≤ b（`ValuationAtLevel` 192 行）と (ϱ+2)a ≤ mbk（`ColengthAtLevel` 270 行）を、核の補題の中でなく出口で使う。核は自然な数（一段の損失 N^{2f n_{j+1} n_j}、余長の指数 l·(m/2+1)）で述べる。一般論と、今回の設定への当てはめの境目を、主張の形に出すため。

**後に回すもの**：名前（mark、edge、letter、collision、partner、transfer、…Factor、…Point、`mirabolic`、`FrobeniusCycle`）。作用素の側を Λ を使わずに述べること。係数の四段（`liftTransferCoeff` → `heckeTransferCoeff`）を減らすこと。

**受け入れ**：`localSourceModule_spec`・`indexLe_normalizedPoincare` の主張と公理は不変。Lib に変更なし。段ごとに印を打ってよい。できない所は、理由を付けて戻す。

### 依頼：素数の文字を `p` に揃える（候補 106。2026-12-02、人が決めた）

New の中で、素数を表す束縛変数が、ファイルによって `p` と `l` に分かれている。snap-20261202-3 で、「素数であることの仮定つきの引数」の形（`(p : ℕ) [Fact p.Prime]` の類）を持つファイルを粗く数えると、`p` が 37、`l` が 12。`l` の側は、`Lattice/TwistedLattice`（`IndexLe`、`Carries`、`integralVectors` の `ι ∣ l`）、`UpperBound/TheoremAIndex`、`UpperBound/Divisibility/RamifiedSources`、`NumberTheory/Size/PrimeLossBounds` の一部（`invGainFactor`、`norm_invGainFactor`、`log_invGainFactor_le` の和の変数）、`ThetaLift/GoodProjectionLifts`、`ThetaLift/TargetLattice` など。
**すること**：素数を表す変数を、宣言の引数・束縛変数・注釈の中の式とも、`p` に揃える（`hl` → `hp`、`ι ∣ l` → `ι ∣ p`、`δ_l` → `δ_p`、`e l` → `e p` など）。同じ宣言の中で `p` が別の意味で使われている所は、その別のものの名前を変える（何をどう変えたかを報告に書く）。`E` の素点を表す `l`（例外の素数の枝の `l ∈ Λ`、`inducedPlace` の値）は素数ではないので、対象の外（こちらは、後の名前の付け直しで扱う）。Lib は、今回は触らない（Lib の中の文字の揃え方は別に決める）。
**順序**：機械的だが多くのファイルに触るので、候補 103 の後、印を付ける前に。**受け入れ**：主定理の主張（束縛変数の名前を除いて）と公理は不変。宣言の名前は変えない。

### 依頼：jet の評価のフォルダの整理（候補 107。2026-12-02、人が決めた。候補 103 の後に）

対象は `New/JetEstimates`（17 ファイル、約 8,500 行）。行番号は snap-20261202-3。調査の全部（数学の中身、宣言ごとの置き場所、行番号）は `study/notes/refactor-ideas.md` の「候補 107」。**順序**：候補 103（割り切れ方）が、このフォルダへ宣言を移し、`ThetaLiftGauge`・`MinorJetDivisibility` の使い手も動かすので、その後。**Lib には上げない。** 置き場所は、主張に出てくる対象で決める（「jet の評価を使って示す話」は、jet の評価ではない）。

**第一段：jet の評価でないものを、外へ出す**
- ヤング図形へ：`heightOneColumns`・`lowColumnCount`・`lowBoxCount`・`eraseHeightOne`・`eraseHeightOne_empty`・`boxes_eq_sum`（`MinorJetDivisibility` 405〜476 行）、`minorProd_eq_sum`。
- 数論へ：`norm_prod_factorial_le`（ルジャンドル）、`absNorm_span_natCast_eq_pow_numInfPlaces`・`Modulus.card_residueRing_le`、付値環の上の行の消去（`NullFrames` 44〜160 行）、`Sharpness/NearPairs.lean`（素点の相手、階乗の付値。jet もテータも出てこない。`ne_d_of_placeClass_eq` は Fields、`summable_posPart_sub_weight` は `LocalPrimeSums`）。
- テータ関数へ：標準のデータの安定性（`IntegralJetsAndStandardData` 226〜340 行：`norm_finMultiplier_eq_one` ほか。`ThetaLiftGauge` の `pairWeil_mem_standardData`）、データを平行移動の和に書く補題（`ThetaLiftGauge` 440〜570 行）、`jetRing` とその補題（`IntegralJetsAndStandardData` 82〜200 行）、`hasNormalForm_jetSeries_atRoot`・`isIntegralAbove_of_finiteImage_mem`、`GaloisJetBounds` の 66〜536 行（jet の共役を実現する半線形写像、真空とその共役の値の一様な評価）、`Sharpness` の `OneCurve`・`LeastValuation`・`Couplings`（形式群と、テータ積の係数の付値。→ `ThetaFunction/FormalGroup`）。
- 持ち上げへ：`Kernel.raises`・`smul_mem_raises`・`omega_mem_raises_iff`（定義と基本）、`Kernels/DefiniteKernelSize.lean`（核の移動の法則、ブロック和、正規化の定数 `modKernelScale`・`IsModKernelScale`）、`HeckeValues/` の 2 ファイルと `AlgebraicPartIntegrality.lean`（→ `ThetaLift/HeckeValues`）。`Kernels/Substitutions.lean`（定義一つ）は `Exchange/DeterminantProducts/TwoSidedSubstitution` の隣。`diagonalWeight` は AutomorphicForm。
- 残す：斉次の jet の評価、連鎖律（`MinorJetDivisibility` の B3・B4）、主定理、シューアの成分への橋、標準のデータの jet の評価（`Vacuum/Divisibility` の評価の部分）、jet からゲージへの橋（`mem_raises_of_standardData` ほか）、jet の大きさ（`GaloisJetBounds` 540 行〜）。`predictedDivisibility`・`deductionTerm`・`IsExemptPair`・`deductionAt` 系は、定義だけの独立したファイルに（`UpperBound/Divisibility/JetExponent` が、これだけを読めばよくなる）。`Sharpness` の `Cases`・`BoundAttained` は、残すか下界の側か、import の向きで決めてよい。
- import：`PairLiftGaloisEquivariance` の 7〜19 行（同じファイルが import している `GaloisJetBounds` の並びの写し）、`NearPairs` の 49 行、`ThetaLiftGauge` の 17 行のうち 10、`GaloisJetBounds` の 14 行の一部。`NullFrames` の `Lib.Cohomology.Etale.Basic` は、補題一つのため。`GaloisJetBounds` を import していて宣言を使っていないファイルが 5 つ（`Seesaw/GoodDatum`、`Size/CompositeLiftSize`、`Spanning/EnoughForms`、`PoincareSeries/FillingAdmissible`、`ComparisonOperator/ProductsSpan`）。

**第二段：畳む**（確度が高いと報告されたもの。ビルドでは試していない）
- `New.weylGauge_add_le_max`（`ThetaLiftGauge` 82 行）は、Lib の `New.Rows.weylGauge_add_le_max` と同じ。
- 同じ三つの数え上げが 5 か所：`deductionTerm` の中（166〜168 行）、`coveringCongruenceChoice` とその spec の let、`heightOneColumns` ほか、`JetExponent` の `lowColumns`・`lowBoxes`。一度だけ定義する。
- `norm_jet_minorProd_le_of_charges` の、仮定を緩めた分（684〜692 行の w'、`fillingCharge_congr`）は、使う側が使っていない。`_of_isChargeExponent` と一つに。
- 一度しか使われない一本の鎖：`mem_raises_predictedDivisibility` → `omega_mem_raises_of_jet_minorProd_le` → `norm_jet_minorProd_jetSeries_le` → `norm_jet_minorProd_le_of_hasNormalForm`。
- `exists_congruenceDirectionInputs`（∃ root indices の後で choose）。`hasNormalForm_jetSeries_atRoot` を存在の形にすれば `jetCouplingScale` が消える。
- 大きさの側：`IsJetConjugation.exists_map_schrodingerOp`（293〜310 行）は未使用で、同じ中身が `norm_map_intVacuum_le` と `PairLiftGaloisEquivariance` に手書き。使われない仮定 `hA`（642、764 行）。定数 C_P(q₁|n'×n|+1)² が 13 か所。`jetSizeBound` は使い手が皆 unfold している（形を一つに決め、`jetSizeBound_eq` を畳む）。証明の中だけで使う定義（`renamedFiniteJet`、`conjugatedJet`、`jetConjugationToFinitePart`、`archSquaredLength`）。
- `Kernel.raises` の素数 p を、明示の引数に（使う側がいつも `(p := …)` と書いている）。

**第三段：大きさの側を、割り切れ方の側と同じ形に**（候補 104 の具体形）
```lean
def New.Kernel.conjGrowth (k : Kernel n n' κ e ea K S) (σ : ℂ ≃+* ℂ) (c : ℝ) : Set S :=
  {Φ | ∀ g h ξ, √(weylNormSq (σ ∘ k.jetMap (k.ω (g, h) Φ) ξ)) ≤ c * √(weylNormSq (σ ∘ ξ))}
```
（名前は、主張に合わせて決めてよい。）和（c + c'）とスカラー倍の補題、「真空の平行移動一つは、jetSizeBound(1, …) で入る」を置く。`UpperBound/Size/ChainSize` の `sqrt_weylNormSq_jetMap_le` を `translateDatum t j ∈ (liftKernel 1 j).conjGrowth σ (exp (x^50 + rowSizeSum j / 2))` の形にし、サブゴール `weylNormSq_chainCombination_le` を、「各段のデータがこの集合に入るなら、反復持ち上げは、ノルムを（係数の絶対値の和）× ∏c_j 倍以下にする」という一般の補題の系にする（`ChainValuation` の `gaugeLe_chainCombination` と並ぶ形）。`IsVacuumCombination` が要らなくなるなら、消す。できない所は、理由を付けて戻す。

**後に回すもの**：名前（`NullFrames`、`deductionTerm`、charge、partner、raises、standardData、`predictedDivisibility`、`lowColumnCount`、名前空間 `New.Rows`）。主定理を、一般の素点の集合と相手の関数で述べること。

**受け入れ**：主定理の主張と公理は不変。Lib に変更なし（Lib の補題を使うのはよい）。段ごとに印を打ってよい。

### 依頼：単因子の定理のフォルダの整理（候補 108。2026-12-02、人が決めた。ほかと並行でよい）

対象は `New/ElementaryDivisors`（11 ファイル、約 9,400 行）。行番号は snap-20261202-3。調査の全部（主定理の述べ直し、証明の組み立て、宣言ごとの一覧、切れ目の行番号）は `study/notes/refactor-ideas.md` の「候補 108」。New の中で、このフォルダが使うのは `Lattice/Colength` だけ、使うのは `UpperBound/Divisibility/ExceptionalPrimes` の 2 ファイルだけなので、**ほかの依頼と並行で進めてよい**。ただし `HeckeEdges.lean` の移動は、候補 103 にも入れてある（重なる所は、先に手を付けた方に合わせる）。**Lib には上げない。**

**第一段：一般論を、主題のファイルに切り出す**（フォルダの中か、New の中の主張に合う所）
- 付値環の上の行列：`Edges` 101〜173、527〜532 行、`ElementaryDivisorTheorem` 68〜271 行（直和因子を法とする Smith 形、中山、追加の生成元）。`colengthDvd_mul_mul_of_smul_top_le` は `Lattice/Colength` へ。
- フィルター：`RootLemma` 88〜195 行（`IsRealFiltration`、`adicFiltration`、`gaussFiltration`、代入の補題）と、`FrobeniusFactors` 311〜371、484〜504 行の一般の補題。4 ファイルが使う基礎なので、独立のファイルに。
- 多項式と線形代数の一般の補題：`stepanov_count`、`det_X_pow_ne_zero`、`finrank_le_card_of_forall_exists_ne_zero`、`mul_sum_exponentOf`、`totalDegree_polyAction_le`。
- 群：`rootSL`・`rootSL_le_levi`、`index_borel_le`・`index_mul_relIndex_le`（T を、剰余体の元の数に替える）。
- `PieriCone.lean` はそのまま。`DefectCount` 918〜977 行（層の体積、単項式の数）を迎える。
- `InvariantAverage.lean`（全部が一般論）を切る：多項係数の付値と随伴な重さ（63〜184 行。`Edges` も使う）、局所環の上の稠密性（309〜371 行）、共役と不変性（185〜307 行）とレビのシューア代数（373〜743 行）、トレースと出口（745 行〜）。
- 一次形式のテンソル積（`AveragingMap` 76〜239 行）。
- `HeckeEdges.lean`：前半（23〜551 行。格子、ヘッケ作用素を剰余類の和に書く）→ AutomorphicForm。後半（`smul_transpose_map_eq_letterMatrix`、`kroneckerPi_symPowMatrix_eq_letterRep`）→ 使う側（`ExceptionalPrimes` の橋渡し）のそば。import は、`ElementaryDivisorTheorem` 丸ごとでなく、要る定義のファイルだけに。
- 1,000 行を超える 4 ファイル（`ElementaryDivisorTheorem`、`DefectCount`、`RootLemma`、`InvariantAverage`）を、報告の切れ目で切る（依存は、どれも一方向）。
- `FrobeniusCycle` だけの事実（`card_isEven_add_self`、`two_le_card_letters`、`sqrtPrime_mem_maximalIdeal`、`charP_residueField`、`multinomialExponent` とその評価）は、定義のファイルへ。

**第二段：消す・畳む**（確度が高いと報告されたもの。ビルドでは試していない）
- `ops : Option EdgeFactorizationOps` の一式：`EdgeFactorizationOps`・`ofValuationSubring`・`split`、6 つの補題の引数と `match ops`、`depthScalingAdjustment(_spec)`、使う側（`ExceptionalPrimes/HeckeEdges` 366 行）の引数。結論はどれも存在の主張で、ops は主張に現れない。
- 未使用：`elementary_divisors_length`（中身は、余長の一般の補題）、構造体の欄 `IsEdgeCondition.pow_smul_mem`、`exists_basis_det_dvd` の結論の ⊇ の向き（`mulVec_mulVec_eq_self_of_mem_originFunctions` も）。
- 「最小のものを取る」細工：`packingKey`・`packingKey_injective`・`firstPackingTerm`（`DefectCount` 302〜344 行）、`blockExponentKey`・`firstExceptionalExponent`（`AveragingMap` 196〜228 行）。空でない集合の任意の元で足りる（code-quality 7.3）。
- 存在の主張をばらした定義を、主張に戻す：`edgeRightIndex` ほか 5 つ、`smithSupplementGenerators`、`edgePairingColengthExponent`、`minimumDefectMonomialHeight`、`deepFormMaxWeight`、`sourceMonomials`、`defectSlabDegrees`、`defectShiftInteger`。docstring が昔の存在定理の文のままの所（`edgeRightIndex` 692〜707 行、`defectSlabDegrees` 837〜855 行、`defectShiftInteger`）を直す。
- 定義の本体を証明の中で書き直して `change` で合わせている所：`defectConeShift_spec`、`defectSlabDegrees_spec`、`nonzeroColumnPolynomial_spec`、`permStepDetFactor_spec`、`edgeConditionData_spec`。
- 同じ式の繰り返し：深い変数の指数と費用（`DeepForms` 109、119、615、640、711、764、846、851、878 行）、高さの式（`DefectCount` の仮定 `h_height` と `defectOrderWeight`）、利得 `20⁻¹` の直書き（任意の ε を引数に）、T の説明文（`DefectCount` の 5 つ以上の docstring）、随伴の等式（`Edges` 367 行と `ElementaryDivisorTheorem` 832 行）。
- 仮定を、使っているだけに：`AveragingMap` の `IsEdgePairing`（反変であることだけ）、`exists_basis_det_dvd`（0 < r と 2r ≤ k）、`pow_dvd_mul_sub_smul_one`（対の合同だけ）。`divisorConstant` は、T でなく N・P・k・n・r の関数に（`divisorConstant_map` が消える）。
- 古い説明：もう無いモジュール名 `New.UpperBound.ElementaryDivisors.…`（`TwistingData` 50、`Edges` 53、`PieriCone` 26・35、`DeepForms` 42、`InvariantAverage` 47 行）。主定理のファイルと `FrobeniusFactors` に、文献の節を置く（ほかのファイルが挙げているもの：Green 1980、Benson–Doty 2009、Donkin 1986、Bombieri 1973、Forrester–Zhang 2021、Okounkov 1996 など。主定理そのものに当たる文献が分からなければ、そう書く）。

**第三段：出口を細くする**
- 主定理を、作用素 `edgeHeckeOperator` そのものについて述べる（`f`・`Y`・`J` を外し、全射で絡む写像に沿って余長を運ぶ所は、`Lattice/Colength` の一般の補題に）。今の形は、その系として残してよい。
- 上界を c_div + 2N c₀ + θm の形で述べ、3c_div は系に（出どころが読めるように。使う側 `MarkOperator` の `three_mul_divisorConstant_le` に響くので、主張の変更は報告に書く）。
- 使う側が埋める定義（`FrobeniusCycle` の欄、`EdgeCoordinates` の欄）は変えないでよいが、使う側が知らなくてよい小さい補題（`block_pos`、`two_mul_block_le` など）は、外に見せない形にできるなら、そうする。

**後に回すもの**：名前（letter、depth、defect、edge、deep、slab、`FrobeniusCycle`、`IsAverage`、`stepanov_count` ほか。普通の数学の言葉の案は、候補 108 の記録にある）。c_div を、証明が実際に与える値 N n (P^{-2r}/2 + r/(kP)) に強めること。

**受け入れ**：`elementary_divisors` を使う側（`isOntoUpToColength_scaledHeckeOperator`）の主張と、主定理の公理は不変。Lib に変更なし。段ごとに印を打ってよい。できない所は、理由を付けて戻す。

### 依頼（調査）：指数を素数ごとの量として定義し、定理 A(b) を素数ごとの形で述べられるか。和を取る場所をどこにするか（候補 109。2026-12-02、人が決めた。まず調べて、報告する）

**いまの形**（snap-20261202-3）
- `TwistedLattice.IndexLe y δ`（`New/Lattice/TwistedLattice.lean:163`）：∃ e : ℕ → ℝ, (∀ l, 0 ≤ e l) ∧ (∀ 素数の有限集合 U, Σ_{l∈U} e l · log l ≤ δ) ∧ ∀ ι, ∃ u, ι.Carries u y (integralVectors ι) (e ι.prime)。一つの述語の中に、(a) 素点 ι ごとの量（整な側へ運ぶ行列の、行列式の付値）、(b) 素数ごとの上界 e の選び方（存在）、(c) 素数についての和、の三つが入っている。
- 定理 A(b) `indexLe_normalizedPoincare`（`UpperBound/TheoremAIndex.lean`）は、まとめた形だけが宣言で、証明の中では素数ごと（ι ごと）に進む：`indexLe_of_mem_image_normalizedPoincare` の `h_source`（ColengthDvd M ((integralVectors ι).comap A) (p ^ j)、j ≤ err_p · dim）が、素数ごとの主張そのもの。e は `fun l ↦ finrank ℂ D.SourceForm * D.divisibilityError l` と、式で選んでいる。和を取るのは `sum_divisibilityError_mul_log_le` の一か所。
- 使う側：`star_inequality`（`MainInequality.lean`）が、A(a) から `CovolumeLe y c`（∀ σ の形）、A(b) から `IndexLe y δ` を作り、定理 C `integral_forms_long`（`LowerBound/Twist/LongForms.lean:237`）に渡す。`TwistedLattice.covolume_add_index_nonneg` が、全部の素点を合わせる所に見える。
- 定理 A(a) は、σ ∈ Aut ℂ ごとの主張。つまり、A(a) は無限素点ごと、A(b) は有限素点ごとで、素点についてまとめるのは、使う側である。**人の方針：局所の議論と大域の議論を分け、主張は素点ごとの形で述べ、まとめる場所をはっきりさせる。**

**調べてほしいこと**（書き換えは、報告の後で決める。試作はしてよい）
1. **素点ごとの量を定義できるか。** ι での指数を、[0, ∞] 値（か、ℝ 値）の量として定義する（例：整な側へ運ぶ 𝒪_ι 成分の行列の、行列式の付値の下限）。`IndexLe` との関係（`IndexLe y δ` ⇒ 量の和 ≤ δ、量の和 < δ ⇒ `IndexLe y δ`。𝒪_ι は離散付値環でないので、下限が実現されるとは限らない）。量の形にすると、`Carries`、`IndexLe.sumElim`、`indexLe_of_colengthDvd`、`indexLe_card_mul` がどうなるか。
2. **定理 A(b) を、素数ごとの定理にできるか。** 「すべての ι で、族 y の ι での指数は、#t · dim · err_p 以下」（あるいは、余長の形 `h_source` を名前の付いた宣言に）。今の出口は、その系にする。
3. **和を取る場所の選択肢を、比べる。** (i) 今のとおり、A(b) の中。(ii) 主不等式の証明の中（A(b) は素数ごと。`star_inequality` が、数の補題 `sum_divisibilityError_mul_log_le` で和を取って、定理 C に渡す。定理 C は変えない）。(iii) 定理 C の中（定理 C が、素点ごとの上界を受け取る。A(a) の σ ごとの上界と、A(b) の ι ごとの上界が、同じ形の入力になる）。それぞれ、変える宣言と、証明への影響を。
4. **定理 C は、量の形から受け取れるか。** `integral_forms_long` と `covolume_add_index_nonneg` は、行列 u を具体的に使っているか。量の形からは、付値が「上界 + ε 以下」の行列しか取れないが、結論は閉じた不等式なので、ε → 0 で通るか。`e l ≥ 0` は、どこで使っているか。
5. **符号つきの指数にすれば、c_B と正規化した写像が要らなくなるか。** 指数を、体の上の可逆な行列で定義して負の値も許す（y が p^g で割り切れれば、指数は −n·g）と、「掛ける前の写像 `projectedPoincare` の像は、p での指数が −n·(gain_p − err_p) の程度以下」と述べられる。A(a) の側の 2Σ gain_p · log p と、定理 C の中で、足し算で打ち消す（有理数 c_B の積公式を、手で使っているのをやめる）。候補 100・105 と同じ向きの話。できるか、どこが難しいか。

**報告に書くこと**：1〜5 のそれぞれについて、できる／できない／手間。勧める形（定義と、主な宣言の主張を Lean で）。主定理の主張と公理が変わらないこと。順序は、候補 103 の後でよい（`TheoremAIndex`・`RamifiedSources` に触るので）。調査だけなら、いつでも。

### 依頼：指数を素点ごとの述語にし、定理 A(b) と定理 C の受け渡しを、素数ごとの形にする（候補 109 の改訂。2026-12-02、人が決めた。上の「依頼（調査）」のうち、確かな部分を書き換えに格上げ）

**分かったこと**（`TwistedLattice.covolume_add_index_nonneg` と `heightLe_pow_mul_det_gram` の本文を読んだ）：定理 C の側は、`IndexLe` を `obtain ⟨e, -, he_sum, h_carries⟩ := hδ` と開いて、素数ごとの数 `e` と、ι ごとの行列 `h_carries ι`・`h_carries ι.conj` を、そのまま使う。`e l ≥ 0` の欄は、ここでは捨てている（`-`）。つまり `IndexLe y δ` は、素数ごとの上界の組を定理 C へ運ぶ入れ物で、まとめた数 δ は、`he_sum` を通してだけ使われる。大域の議論（高さにまとめ、積公式で合わせる）は、定理 C の中の一か所。

**書き換え（A：やってほしい）**
1. **素点ごとの述語を、名前の付いた定義にする**（`New/Lattice/TwistedLattice.lean`）。例：
```lean
/-- 族 `y` の、`ι` での指数が `a` 以下：`𝒪_ι` 成分の行列で、行列式の付値が `a` 以下のものが、`y` を `ι` で整なベクトルに運ぶ。 -/
def IndexAtLe (ι : PrimePadicIso) (y : S → V) (a : ℝ) : Prop :=
  ∃ u : Matrix S S ι.integers, ι.Carries u y (L.integralVectors ι) a
```
（名前は、主張に合わせて決めてよい。）`IndexLe y δ` は、これを使って定義し直す（中身は同じ）。`IndexLe.sumElim`・`IndexLe.of_comp_equiv`・`indexLe_of_colengthDvd`・`indexLe_card_mul` の、素点ごとの版（`IndexAtLe.sumElim` など）を置き、今の補題は、その系にする。
2. **定理 A(b) を、素数ごとの定理にする**（`UpperBound/TheoremAIndex.lean`）。
```lean
theorem indexAtLe_normalizedPoincare (ι : PrimePadicIso) (t : Finset D.chosenGL) {n : ℕ}
    {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexAtLe ι y (#t * (finrank ℂ D.SourceForm * D.divisibilityError ι.prime))
```
（候補 100 で形が変わっていれば、それに合わせる。余長の形 `h_source` を、名前の付いた補題にしてもよい。）数の計算 `sum_divisibilityError_mul_log_le` と `finrank_sourceForm_le_two_mul` は、この定理の証明からは外れる。
3. **定理 C の側の入力を、素数ごとの形にする。** `covolume_add_index_nonneg`・`heightLe_pow_mul_det_gram`・`integral_forms_long` が、`(e : ℕ → ℝ) (he : ∀ ι, L.IndexAtLe ι y (e ι.prime)) (he_sum : ∀ U, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)` を受け取る形にする（今の `IndexLe` を受け取る形は、系として残してよい）。`e l ≥ 0` が本当に要らないなら、仮定から外す。
4. **主不等式** `star_inequality` は、2 の素数ごとの上界と、数の補題（Σ err_l · log l ≤ errorUnit、dim の比較）を、別々に用意して、3 に渡す。**素数についての和を取るのが、どこかが、主不等式の証明の中で見える**ようにする。
5. 素数の文字は p に（候補 106）。

**調査（B：報告してほしい。書き換えは、その後で決める）**
- 指数を、述語でなく**量**（[0, ∞] 値の下限）として定義する意味があるか。`IndexAtLe ι y a` ⇔ 量 ≤ a、にならない場合（下限が実現されない）の扱い。A の述語の形で足りるなら、そう報告する。
- **符号つきの指数**（体の上の可逆な行列で定義し、負の値も許す）にすれば、`projectedPoincare` の像について「ι での指数は −n·(gain_p − err_p) の程度以下」と述べられ、c_B と `normalizedPoincare` が要らなくなるか。A(a) の側の 2Σ gain_p · log p と、定理 C の中で打ち消す形。定理 C の証明（`norm_pow_mul_det_gram_le`、`HeightLe`）が、負の指数を受け取れるか。候補 100・105 の先。

**順序**：候補 103 の後（`TheoremAIndex`・`RamifiedSources` に触る）。A の 1 と 3 は、`Lattice` と `LowerBound` の側なので、先に進めてよい。**受け入れ**：`star_inequality` の主張と公理は不変。A(b) の素数ごとの定理が、名前の付いた宣言になっている。

### 依頼：指数を素点ごとに、和は主不等式で、符号つきの指数で c_B を外す（候補 109 の最終形。2026-12-02、人が決めた。レーン D の報告 `INDEX109_D_REPORT.md` の三段を、三つとも実施）

上の「候補 109 の改訂」を、D の報告に合わせて、次の三段に置き換える。**主定理（`Main.lean`、`Statements.lean` の五つ）の主張と公理は不変。Lib に変更なし。** 段ごとに印を打ってよい。できない所は、理由を付けて戻す。

**第一段：素点ごとの述語と、ι ごとの A(b)**（報告の 1・2 節）
- `IndexAtLe L ι y a := ∃ u : Matrix S S ι.integers, ι.Carries u y (L.integralVectors ι) a` を定義にし、`IndexLe` を、これを使って書き直す。`IndexAtLe.sumElim`、`indexAtLe_of_colengthDvd`、移動の集合ごとに分ける版を置き、今の補題は、その系に。数値の下限（`localIndex` など）は、**置かない**（報告の B1：述語で足りる）。
- `integralRamifiedAt ι`、`colengthDvd_comap_normalizedPoincare`、`indexAtLe_normalizedPoincare`（ι ごとの A(b)。上界は `#t * D.localSourceExponent ι.prime`）を置く。今の `indexLe_normalizedPoincare` は、系として残す。
- **あわせて、候補 110**：局所の補題 `zpow_smul_projectedPoincare_mem_integralVectors` を、「ι の素数と素な導手の、すべての `TameChar` ϑ について、p^(−g_p) • Θ_ϑ(projectedPoincare s φ) は ι で整」という形でも述べる（証明は、`ϑ : MFoldTwist` を取ってすぐ `ϑ.toTameChar` に直しており、m 重であることを使っていない）。`integralVectors` に入ることは、その系。定理 A(b) の中身から、ひねりを外す。`targetLattice` の定義は変えない。

**第二段：素数についての和を、主不等式の証明に移す**（報告の 3 節の案 (ii)）
- `indexLe_of_indexAtLe`（素数ごとの上界 e と、その和の評価から `IndexLe`）を置く。
- `star_inequality` が、ι ごとの A(b) と、数の補題（`sum_allowedLoss_mul_log_le`、`finrank_sourceForm_le_two_mul`、移動の数の評価）から `IndexLe` を組み立てて、定理 C に渡す。**定理 C（`integral_forms_long`、`covolume_add_index_nonneg`）の主張は変えない。** 素数についての和を取るのが、`star_inequality` の中の一か所として読めるようにする。

**第三段：符号つきの指数で、c_B と `normalizedPoincare` を、主不等式の証明から外す**（報告の 5 節と、改訂 B2。試作 `exp-simplify` の `705601c` を土台に）
- `SignedIndexAtLe L ι y a`（成分が ℂ の行列で、行列式の ι での絶対値が p^(−a) 以上、族を `integralVectors ι` に運ぶ。a は負でもよい）を定義する。
- 試作で通った二つを入れる：必須の有限集合 S を含む積公式（`neg_le_of_norm_map_le_mul_of_local_norm_le` の類。今の `HeightLe.nonneg_of_one` は、S = ∅ の系として残す）、符号つきの局所の指数を受け取る `covolume_add_index_nonneg` の別形。
- 符号つきの A(b)：`signedIndexAtLe_projectedPoincare`（`projectedPoincare s` の像の族について、ι での指数は `#t * D.localSourceExponent p − n * D.gainExponent p` 以下。n は族の本数）。
- 定理 C の別形（符号つきの指数と、S ⊆ U での和の評価を受け取る）を置き、`star_inequality` を、**`projectedPoincare` の像の族**について、`span_setOf_normSqAt_projectedPoincare_le_eq_top`（A(a) の、c_B を掛ける前の形）と、符号つきの A(b) から証明する形に付け替える。A(a) の側の 2n·Σ gain_p·log p と、有限素点の側の −2n·Σ g_p·log p が、定理 C の積公式の中で打ち消す。残る 2n·Σ(gain_p − g_p)·log p ≤ 2n·(errorUnit + b) は、今 `log_invGainFactor_le` が払っているのと同じ量。
- `invGainFactor`・`normalizedPoincare`・`span_short_integralRamified_eq_top`・`indexLe_normalizedPoincare` は、主不等式が使わなくなったら、残すか消すかを報告に書く（`Statements.lean` が引いていれば、残す）。
- **あわせて、候補 105**：`goodProjTranslate` の中の #Ḡ（`(Nat.card D.chosenGL : ℂ) •`）も、同じ仕組みで外せるかを、この段で調べる。符号つきの指数なら、「e₀ s は、ι での指数を高々 n·v_p(#Ḡ) 増やす」と述べられ、大きさの側は `normSqAt_lowerChainAtLevel_goodProjTranslate_le` の (#Ḡ)⁴ が (#Ḡ)² になるはず。定理 B の側（`goodPoincare` の像）は、0 でない定数倍なので、主張は変わらない見込み。難しければ、理由を付けて、c_B だけ先に。

**文書との関係**：定理 A の文書は、A(b) を素数ごとの形で書き、c_B を「あらかじめ打ち消すための有理数。本来は、定理 C の積公式で合わせる」と解釈に書いてある。第一段で「Lean では証明の中の一段」という断り書きが外れ、第三段で、c_B の定義と解釈を書き直す。

**順序**：候補 107・108 と並行でよい（触るのは `Lattice/TwistedLattice`、`Lattice/Heights`、`UpperBound` の直下、`LowerBound/Twist/LongForms`、`MainInequality`）。第三段は、第二段の後。

### 依頼：定理 A(a) の道筋から、意味の無い定数を外す。丸めは出口でだけ（候補 111。2026-12-02、人が決めた）

**ねらい**：定理 A(a) とその部品の主張には、証明の中で役割を持たない定数が入っている：しきい値 `exp D.errorUnit`、誤差を丸めた `x ^ 30`・`x ^ 50`・`x ^ 60`・`x ^ 99`・`errorUnit / 2`・`25 * logB` など。どれも、「自然な量を、切りのよい数に丸めたもの」である。**途中の補題は、しきい値を引数にし、定数は自然な量のまま（か、「〜以上」という仮定の形で）述べる。丸めるのは、出口の定理の中だけにする。**（候補 103 の第三段で、p = N の枝にしたのと同じ考え。人：「定数は外したい。条件に定数が入るのは構わない（何とか以上、のように）」。）

**しきい値を引数に**（確かな所。snap-20261202-4 で読んだ）
1. `Data.span_isShort_eq_top`・`span_isShort_ramifiedSourceForm_eq_top`（`AutomorphicForm/RamifiedShortSpanning.lean`）：しきい値を引数 B にする。仮定は、一般の補題 `New.span_isShort_eq_top` の `(shortBasisConst …) ^ (6 * M) ≤ B` に、分岐の分の 4^f を掛けた形（`4 ^ f * C ^ (6 * M) ≤ B`）。`exp D.errorUnit` の場合は、系として残す（`le_of_hasLogBound` を使うのは、その系だけ）。
2. `normSqAt_projectedPoincare_le`（`UpperBound/ProjectedPoincareNorm.lean`）：仮定を `∀ g, weylNormSq (σ ∘ φ g) ≤ exp B`（B は引数）にし、結論の右辺に B をそのまま足す。下の `weylNormSq_compositeLift_le` は、もう B を引数に取っている。上限の形の系 `…_of_iSup_le` も、同じに。
3. `span_setOf_normSqAt_projectedPoincare_le_eq_top`（A(a)、c_B を掛ける前の形）：しきい値 B を引数にした形（1 の仮定つき）を置き、今の形（B = errorUnit）は、その系に。

**途中の定数を、自然な量に**（調べて、できる所から。主張が変わるので、変えた宣言を報告に）
4. サブゴール `weylNormSq_chainCombination_le`（`UpperBound/Size/ChainSize.lean`）の `2 * (m * x ^ 30 + x ^ 60 + m * x ^ 50)`：中身は、(類の数の積)²・(係数の絶対値の和)²・(行列一つの定数の積)²。候補 107 の第三段（`Kernel.conjGrowth` と、一般の「各段が c_j 倍以下なら…」の補題）を入れると、この三つが、そのままの形で出るはず。サブゴールは、その一般の補題に、`card_stdClasses_le_exp`（類の数）と、係数の仮定を入れた系にする。丸めた形は、`UpperBound/Size` の出口（`weylNormSq_compositeLift_le` の手前）で作る。
5. 行列一つの評価 `sqrt_weylNormSq_jetMap_le` の `x ^ 50`：`jetSizeBound` の三つの項（真空の値の上界、変数の数 × log(2a + 4)、行の長さの和 / (a + 1)）を、そのまま右辺に書いた形を主にし、`x ^ 50` に丸めた形は系に。
6. `sum_rowSizeSum_le` の `errorUnit / 2`：右辺の誤差を `m * f * (25 * logB * (b + offWeight + n_m * halfGap ^ 2))`（証明の中の `m * slack`）のまま述べた形を主にし、`errorUnit / 2` に丸めるのは、使う側（`weylNormSq_restrictedChain_le`）で。`25 * logB`（余りの箱一つの値段）も、`log (2 * a + 1) + log (M / Ω)` のまま述べられるなら、そうする。
7. 上限ノルムから二乗和のノルムへ（`normSqAt_projectedPoincare_le` の中の `exp (x ^ 30)` と、`x ^ 30 + 4 log #Ḡ ≤ x ^ 99`）：2 の補題の右辺を、`Nat.card (StdClasses …) * (Nat.card D.chosenGL) ^ 4` を掛けた形で述べ、`x ^ 99` に丸めるのは 3 の系で。
8. 係数の組の条件の中の定数：`IsWeakChainDatum` の `exp (x ^ 60)`、`IsChainDatum` の `M ^ (3 f m n_m²)`。構造体の中に、丸めた上界が入っている。**これは調査だけ**：上界を構造体の引数にする（`IsWeakChainDatum ϑ B Ψ` の類）と、どこに響くか（シーソー恒等式の主張、`expandedChainDatum_spec`、割り切れ方の側）。報告を見て、人が決める。

**出口**（2026-12-02 に人が足した）：**定理 A(a) の主張 `span_short_integralRamified_eq_top` そのものも、変えてよい。** `fa(log b)⁴` に丸めた形でなく、しきい値を引数にし、誤差を自然な量のまま（か、少数の名前の付いた量の和）で述べた形を、定理 A(a) とする案を検討する。丸めるのは、使う側（`star_inequality`）で、定数を使う時にする。定理 A(a)・A(b)・定理 C は、`Main.lean`・`Statements.lean` には出てこない（snap-20261202-4 で確かめた）ので、五つの主定理の主張には響かない。変える場合は、前の形と新しい形を、報告に並べて書く。丸めの不等式（`le_of_hasLogBound` を使う所）が、主不等式の証明の近くの、少数の場所に集まるのが目標。

**順序と重なり**：4・5 は候補 107 の第三段と一緒に。2・3・7 は候補 109 の第三段（`ProjectedPoincareNorm`、`NormalizedPoincare`、`MainInequality` に触る）と同じファイルなので、順序は任せる。1 は独立。**受け入れ**：主定理の主張と公理は不変。Lib に変更なし。途中の補題の主張が変わるのは構わない（何をどう変えたかを、報告に表で）。

### 決定：レーン D の T1（定理 C の誤差）は、丸めを外した形で実施する（候補 112。2026-12-02、人が決めた。順序に注意）

`SIMPLIFY_D_REPORT.md` の T1 について、人の決定：**丸めを外した形にする。**
- 定理 C `integral_forms_long` の主な主張を、丸める前の形 `D.targetDim * (D.mainAmount - (E + 2 * b)) ≤ c + 2 * δ`（E = f a (log b)⁴）にする。できれば、三つの費用（段ごとの誤差の合計 d·E、列を分解するときの残り d·b、族を基底に補う費用）を、別々の項として読める形に（補う費用は、足りない本数 d − n に比例する形のまま残せるなら、そうする）。
- 丸めるのは、使う側（`star_inequality`）で。候補 111 の、定理 A(a) の丸めと、同じ場所に集める。
- 2E に丸め直した形は、置かない（丸め方を変えただけなので）。今の 3E の形は、ほかに使う所が無ければ、残さなくてよい。
- **順序**：定理 C のファイル（`LowerBound/Twist/LongForms.lean`）は、候補 109 の第三段で E が触る（定理 C の別形を足す）。**T1 は、109 が済んでから。** 109 の第三段で足す別形（符号つきの指数を受け取る形）も、丸めを外した右辺で述べる。
- 主定理（`Main.lean`・`Statements.lean` の五つ）の主張と公理は不変。

### 候補 115：c_B を掛けた正規化版の一式を消す（2026-12-02。人の方針「基本は消すでいい」。監視の相談への、文書の側の返事）

印 snap-20261202-5 で、主不等式は `projectedPoincare` の像の族と、符号つきの指数（`signedIndexAtLe_projectedPoincare`、`integral_forms_long_of_signedIndexAtLe`）だけを使う。c_B を掛けた版は、互いに引き合うだけになった。

- **消すもの**：`invGainFactor` とその補題（`invGainFactor_pos`、`log_invGainFactor_le`、`norm_invGainFactor`）、`normalizedPoincare` とその補題（`normSqAt_normalizedPoincare`、`range_normalizedPoincare`）、正規化版の定理 A(a)（`span_short_integralRamified_eq_top`、`…_of_errorUnit`）、正規化版の A(b)（`indexLe_normalizedPoincare`、`indexAtLe_normalizedPoincare`、`indexAtLe_normalizedPoincare_le_allowedLoss`、`indexAtLe_of_mem_image_normalizedPoincare`、`indexLe_of_mem_image_normalizedPoincare`、`colengthDvd_comap_normalizedPoincare`、`normalizedPoincare_mem_integralVectors`）。
- **定理 A として残すもの**：A(a) は `span_setOf_normSqAt_projectedPoincare_le_eq_top`（しきい値 B の形）と `normSqAt_projectedPoincare_le`。A(b) は `signedIndexAtLe_projectedPoincare` と、その局所の補題 `zpow_smul_projectedPoincare_mem_integralVectors`（p ごと・ι ごと。候補 110 の形）、`integralRamifiedAt`、`localSourceExponent_le_allowedLoss_mul_finrank`。`IndexAtLe` の形の中間の補題は、文書は引かない。
- **残して、置き場所を直すもの**：`gainExponent` と、主不等式が使う和の評価（`sum_gain_mul_log_sub_sum_gainExponent_mul_log_le` の類）。`NormalizedPoincare.lean` というファイル名は、中身と合わなくなるので、主張に合う名前のファイルへ。
- **丸めた形**（`…_of_errorUnit`）：主不等式が使っていなければ、消す（候補 111 の方針：丸めは使う所で）。
- **注釈**：code-quality.md 7.5 のとおり、残す宣言の docstring に、前の形（c_B = ∏ p^{-g_p} を掛けて整にしていたこと、`normalizedPoincare` という名前）を一言残す。案内の文書（GUIDE・INDEX）の「定理 A」の行も、新しい名前に。
- **文書の側**：theoremA.tex は、定理 A を `projectedPoincare` についての主張（c_B を掛ける前、符号つきの指数）で述べる形に移す。c_B は、「解釈」に言葉と式で残す（Lean の宣言としては引かない）。だから、互換用に残してもらう必要は無い。
- 検査：五定理の型と Statements は不変のはず。`Main.lean`・`Statements.lean` が四つを引いていないことは、監視が確かめた。

### 候補 116：制限と合成持ち上げの誤差を、部品ごとの量のままに（2026-12-02。人の方針「外せるなら外す。どこから出た誤差か分かるように。まとめるのは最後」。候補 111 の続き）

定理 A(a) の右辺の `errorUnit`（fa(log b)³）は、上の列の持ち上げから制限までの誤差を、全部まとめて丸めた数。源のしきい値 B、類の定数 `projectedPoincareClassFactor`、余りの箱 `rowSizeSlack` は、もう丸める前の形なので、残りも同じ方針にする。

- **対象**：`weylNormSq_restrictToY_le`（x^70）、`weylNormSq_restrictedChain_le`・`weylNormSq_compositeLift_le`（`errorUnit`）、それを使う `normSqAt_projectedPoincare_le`・`span_setOf_normSqAt_projectedPoincare_le_eq_top`（`errorUnit + B`）。
- **形**：誤差を、出どころごとの、名前の付いた量にする（`rowSizeSlack` と同じやり方：定義を式で書き、「errorUnit の何分の一以下」は別の補題）。出どころは四つ：(1) 余りの箱 `rowSizeSlack`、(2) 上の列の数え上げ（類の数の積、係数の和、行列一つの定数。いまは 2(m x^30 + x^60 + m x^50)。できれば `sqrt_weylNormSq_chainCombination_le`・`jetMapConjugateExponent` の量のまま）、(3) 制限（x^70 の中身と、½ f m Δ log N）、(4) 数の計算（`chainSize_sub_le` の 32 f a log b）。主張の右辺は、main − m·rem + 2Σgain_p log p + B +（四つの量の和）+ log(類の定数)。
- **丸める所**：主不等式の中の一か所（`h_round` の所）だけ。丸めた形の系（`…_of_errorUnit`）は、主不等式が使わなければ置かない。
- **割り切れ方の側**も、同じ目で見る：`allowedLoss`（2·loss_p、N では 2mfb）は、例外の素数の余長、衝突、p = N の比較、の合計を丸めたものに見える。こちらは、まず何の合計かを報告してもらう（主張は変えない）。
- 主張が長くなる所は、量に名前を付けて短くする。五つの主定理と Statements は変えない。
- 2026-12-02 の追記（人の方針。code-quality.md の 7.3.1 に書いた）：不等式の評価は、全体に、丸めない方向にする。外からの定数を入れず、「仮定の数から結論の数を出す」形にできる所は、そうする。この候補の対象の外でも、書き換えで触る評価は、同じ方針で。

### 候補 117：上界の評価を「一般の定理（仮定を明示）＋ D から仮定を確かめる補題」に分ける（2026-12-02。人が決めた。D への依存の調査 `study/notes/findings-data-dependence.md` から。候補 116 と同じ所に触るので、一緒に）

code-quality.md の 7.3.1（仮定の数から、結論の数を出す）の適用。手本は、もうその形になっている `FrobeniusCycle.elementary_divisors`＋`isLargeDegree_of_le_card`、`New.span_isShort_eq_top`＋`Data.span_isShort_eq_top`、`sqrt_weylNormSq_chainCombination_le`＋`weylNormSq_chainCombination_le`。

1. **類の数の評価**（`card_stdClasses_le_exp_mul_log`、`card_stdClasses_le_exp`。`AutomorphicForm/ClassNumberBounds`）。証明がすでに三段：一般の上界 c^(4fr²)·G^(2fr²) → x^29 に丸める（61・63 行）→ G = MN と x^30。一般の上界を、名前の付いた定理にする（要るのは、体、階数の上界、レベルだけ）。丸めた形は、その系。
2. **弱い係数の条件の中の定数**（`IsWeakChainDatum` の、係数の和 ≤ exp(x^60)）。もとの上界は M^(3 f m n_m²) で、`IsChainDatum.isWeakChainDatum`（`ChainDatumExpansion` 452 行）で丸めている。`IsAdmissibleCoeffs` は上界を引数に取るので、`IsWeakChainDatum` も上界を引数にする（または、丸めない値にする）。サブゴール `weylNormSq_chainCombination_le` は、その引数のまま。
3. **制限**（`weylNormSq_restrictToY_le`）。π π̄ = N となる π と、分岐の行列の倍率を仮定に取る、一般の補題にする。`IsBranchingMap` の定義の中の exp(x^70)（`tallColumnBoxBound_spec` の丸め）は、倍率を引数に出す。D の値を入れるのは、使う側。
4. 1〜3 の後、`weylNormSq_restrictedChain_le`（120 行の丸め）は、候補 116 の形になる。
- 触らないもの：割り切れ方の出口（`localSourceModule_spec`）は、素数の場合分けそのものが D の特殊な成分で決まるので、一般化の対象にしない。`chainCombination_eq_sum`（レベルの自由さを使う）は、本物の条件なので、そのまま。
- 調査の数は依存のデータの上の見積もりで、Lean では試していない。書けない所があれば、そこで止めて知らせる。

### 候補 118：階数の小さな関係を、尺度の条件から切り離す（2026-12-02。人が決めた。同じ調査から。基礎のレーン C の持ち場）

`card (D.X j) = D.n j` のような、階数だけの事実が、尺度の五つの不等式の全部に依存している。理由：証明が `k_pos`（0 < k）などを `grind` の属性で暗に使い、それらを `nat_le_of_hasLogBound`（尺度の不等式の束を渡す）で出しているため。`0 < k` は r ≥ m で足り、`m = 2ϱ + 2` は m ≥ 2 で足りるのに、`ten_thousand_le_m` を通している。

- 対象は、調査が挙げた 13 個の関係（`k_pos`、`k_even`、`m_eq_two_mul_varrho_add_two`、`r_add_one`、`hundred_mul_m_le_k`、`k_add_t_add_one_le_halfGap` など。一覧は `study/data/grh-snapshot/data-dependence.md` の「門」の節）。
- やること：それぞれ、要る最小の仮定から出す（階数の間の関係だけで出るものは、尺度の条件を通さない）。本物の不等式（`100 m ≤ k` など、尺度から出るもの）は、そのまま、ただし「どの不等式から出るか」が分かる形で。
- ねらい：ヤング図形の勘定など、階数の関係だけで足りる定理が、尺度の条件に依存して見えるのをやめる（見積もりで、71 定理。うち YoungDiagram 54）。
- `Data` の定義（欄）は変えない。外から使われる宣言の主張は変えない。五つの主定理と Statements は不変。
- 関連：レーン C の保留の案（`Data.weight` を定義にする）は、別の判断（`Data` の定義が変わる）なので、ここには入れない。

### 候補 119：下界（LowerBound）の整理：使わない版を消す、主題ごとに分け直す、基礎の側へ移す、丸めを外す（2026-12-02。人が決めた。調査は `study/notes/findings-lowerbound-structure.md`。レーン D）

上界でやった整理（候補 90〜116）を、定理 C の側に行う。四つの段。順に、一段ずつ検査を通す。

**段 1：使わない版を消す。**
- 主不等式が使うのは、符号つきの形 `integral_forms_long_of_signedIndexAtLe` だけ。もとの形 `integral_forms_long` と、それだけが通る `TwistedLattice.IndexLe`・`covolume_add_index_nonneg`・`heightLe_pow_mul_det_gram`・`norm_pow_mul_det_gram_le`・`eliminationMatrix` の類を消す（上界の正規化版＝候補 115 が `IndexLe` を使っているので、115 の後）。
- 二つの積公式の補題（`TwistedLattice.lean` の 639–670 と 674–729。同じ証明を二度書いている）を、一つにする。
- 「定理 C」は、符号つきの形を指すことにする。ファイルの冒頭の注釈、案内（GUIDE・INDEX）も合わせる。消した形は、docstring に一言残す（code-quality.md 7.5）。

**段 2：不等式を丸めない形に（code-quality.md 7.3.1）。**
- 丸めている所（調査の 6.2 節の表）：`heightLe_liftDeterminant_ratio`（丸める前は d(3A + r·budget + 10 m x₁ + k(6·budget − dir))）、`heightLe_inv_ratio`（6·budget）、`heightLe_chainDeterminant_one_div`（d b ← d·C(m,2)·t·x₁）、`h_scalar`（b ← 2 m² t x₁）、`mul_completion_cost_le`（d b）、構造体 `IsAuxiliaryForm` の欄の exp(2 x₁² b²)（← exp(x^99 + x^202 b²)）。
- 定理 C を、出どころごとの名前の付いた量で述べる（積公式の補題 `covolume_add_index_nonneg_of_signedIndexAtLe` は、もう仮定の数から結論の数を出す形）。丸めるのは `star_inequality` の中で一度だけ。`IsAuxiliaryForm` の定数は、引数に出す。
- `HasAbsUpToNormPower` と `normDivExponent`：存在に隠れた指数 k を、後で対数から復元している（7.3 の「細工」に当たる）。k を述語の引数に出して、そのまま運ぶ。

**段 3：主題ごとに分け直す。** 調査は、依存から 10 のまとまりを出した（K1 組み立て、K2 鎖の行列式、K3 交換の正方形、K4 格子の道、K5 ひねりの関数、K6 補助の保型形式、K7 持ち上げ一本の費用、K8 比較作用素、K9 偽の持ち上げ、K10 ヘッケ値の比。表は `study/tools/lowerbound-clusters.json`、道具は `study/tools/cluster_deps.py`）。
- `Chain/` を三つ（K2、K4、K5）に分ける。
- `LongForms` の中間の 4 定理を、それぞれの主題へ（`exists_span_isAuxiliaryForm_eq_top` → K6、`exists_hasSmallRatios_heightLe_liftDeterminant_div` → K7、`exists_chainDeterminant_one_div_eq`・`heightLe_chainDeterminant_one_div` → K2）。
- `ComparisonOperator/PeriodsOfFalseLifts` → 偽の持ち上げのフォルダへ。
- `LowerBound/Exchange` は、外の `New/Exchange` と名前が重なる。主題（交換の正方形）で名前を付け直す。
- 一ファイルのフォルダ（ComparisonHeights、Multiplicities、TwistRatios、Twist/TargetLatticeVolume）を、主題のフォルダへ。
- `HeckeRatioHeightBounds`（1,215 行）を、局所の部分と、高さを組む部分に分ける。
- **できあがりの形（人の指示。上界と同じに）**：(1) ゴールのファイルが明確：定理 C と、その直接の入力を組み立てるファイルが、フォルダの一番上に在り、そこを読めば下界が何を示すかが分かる（上界の `TheoremASpanning.lean`・`TheoremAIndex.lean` に当たる）。(2) 中身は、主題ごとのサブディレクトリに分ける。サブディレクトリの間の依存は一方向で、互いに読み合わない。(3) 別の所に移すべきものは、移す（段 4）。良いひねり（GoodTwists）と交換（Exchange）も、同じ形にする（調査を出した。結果が出たら、別の候補として書く）。
- **進め方**：調査は、K3・K4・K6・K8・K9 を冒頭の注釈までしか読んでいない。まず、レーン D に、まとまりの切り方とファイルの配置の案（表）を出してもらい、文書の側と人が見てから、動かす。

**段 4：主題が下界でないものを、より基礎のまとまりへ移す。**（Lib へは移さない。）
- `lowerChainAtLevel_injective`（下の列の持ち上げの単射性）→ ThetaLift。
- 高さの一般の補題（`HasSmallRatios.heightLe_inv_rpow_mul_prod`、`IsRegularFamily.heightLe_of_eq_zpow_mul` の、`Data` によらない部分）→ `Lattice/Heights`。
- `Rows.block_mem_stdLevel`・`Rows.map_stdLevel_block` → `stdLevel` の隣。
- `TwistRatios` → GoodTwists か `Lattice/Heights`（主張で決める）。
- `HasAbsUpToNormPower` は、ひねりの型によらない → 一般の形で、基礎の側へ。
- ほかにも、主張が下界に固有でないものは、段 3 の案の中で挙げてもらう（上界で、シーソーの一般論を ThetaLift・Lattice へ出したのと同じ）。移し先がほかの定理からも使われる所なので、移す前に、移し先の持ち主のレーンと監視に知らせる。

**名前と文字**（段 3 のついでに。code-quality.md 7.5）：同じものの二つの名前（`TwistedLattice.volume` と `chainDeterminant`、`lRatioProd` と `CriticalPair.ratio` の積）、文字 `p` が組を指す所（素数は `p`）、使い道から付けた名前（`integral_forms_long`、`IsAuxiliaryForm`、`turnRatio`、`HasSmallRatios` など）。GoodTwists の素数の文字 `ℓ`・`κ` は、レーン A に。

**追記（2026-12-02。人が決めた。定理 C の文書 `study/notes/theoremC.tex` を書いていて出たもの）**
- **同じ形のものを、一つの定義に揃える。** 定理 C の入力に出てくるスカラーは、どれも「ヘッケの L 値の比 |L^{MQ}(z, (νϑ)⁻¹)| / |L^M(z, ν⁻¹)| の、z = 1, …, t についての積」で、指標 ν とひねりの冪だけが違う：`quotientRatio i j ϑ`（ν = χ_j/χ_i、ひねり ϑ^(j−i)）、`turnRatio i j ϑ`（ν = χ_{i+1}χ_{j+1}、ひねり ϑ^(j+1)）、`HasSmallRatios` の中の `CriticalPair.ratio`（組 (ν, z) とひねり ϑ^j、符号 s）。定義が二つ（`lRatioProd`＝積、`CriticalPair.ratio`＝一つの z、符号つき）に分かれていて、同じものであることが主張から読めない。一つの定義（一つの z での比）と、その積、に揃え、`quotientRatio`・`turnRatio`・`HasSmallRatios`・`IsRamifiedRatio` を、それで述べる。
- **持ち上げ一本の費用の出口を、二つに分ける。** `exists_hasSmallRatios_heightLe_liftDeterminant_div` は、「条件を満たす族 θ がある」（良いひねりの出口 `exists_isRegularFamily`）と、「その条件を満たすどの族についても、Z_j(1)/Z_j の高さは…以下」（`heightLe_liftDeterminant_ratio`）を、一つの存在定理にまとめている。まとめた定理をやめ、定理 C の組み立ての中で、二つを順に使う：出口は、(a) 良いひねり：`exists_isRegularFamily`、(b) 持ち上げ一本の費用：`heightLe_liftDeterminant_ratio`（仮定は `IsRegularFamily θ`）。鎖の行列式の出口 `heightLe_chainDeterminant_one_div` は、もう「族と、各 j の高さを仮定に取る」形なので、そのまま。

条件：五つの主定理と Statements は不変。`star_inequality` の主張も不変。外から使われる宣言の主張を変える時は、署名を先に報告。

### 候補 119 への返事：レーン D の二つの案（2026-12-02。人が見て決めた）

- **`RATIO_D.md`（119-6。L 値の比の共通の定義）：承認。** 案のとおり進める。順序も案のとおり（数論に共通の定義 `AutChar.lValueNormRatio`・`lValueNormRatioProd` と `CriticalPair.ratio`＝レーン C → `HasSmallRatios.height_le`＝レーン A → `lRatioProd`・`quotientRatio`・`turnRatio`・`IsRamifiedRatio`＝レーン D）。移行のための別名は、使い手が無くなったら消す。
- **`LOWERBOUND_LAYOUT_D.md`（119-3・4。配置）：骨組みを承認。** 一番上の四つ（`TheoremC`、`AuxiliaryFormSpanning`、`LiftDeterminantHeight`、`ChainDeterminantHeight`）、10 のサブフォルダ、依存の向き。下界の中だけで閉じる移動（`ChainDeterminants`、`GridPaths`、`AuxiliaryForms` の分割、`ComparisonGeometry`・`CarrierForms`・`ComparisonOperators`、`FalseLifts`、`HeckeValues`、一番上の四つ）は、進めてよい。
- **交換・良いひねりに関わる所は、候補 120・121 と合わせて動かす**（それまで待つ）：
  - `SquareExchanges`（いまの `LowerBound/Exchange`）：一般の部分は `New/Exchange/Squares` へ（D の案と、交換の調査が一致）。下界に残るのは、列・階数・指標を具体化する部分だけ。
  - `CarrierClassSumIntegral`：D の案は `ComparisonGeometry`、交換の調査は「D も他の下界のファイルも使わないので `New/Exchange` へ」。宣言の単位で分ける：標準の空間の類の和の一般の部分（`CarrierFormExchanges` の `stdClassSumNegPhase` の類も）は `New/Exchange` へ、下界の組（`exchangePair j`、`heckeValueProd`、`firstFactor`）を使う組み立ては下界に残す。
  - `TwistRatios`：共通の定義（119-6）が入った後に、残るものを見て、フォルダとして要るかを決める。一般の部分は `Lattice/Heights`・`NumberTheory/LValues/TwistRatio` へ、族の性質の系は `GoodTwists` へ（D の案のとおり）。
- 名前（`ComparisonGeometry`、`CarrierForms` など）は、主題の言葉として適切かを、文書を書く時にもう一度見る。いまは案のままでよい。
- `New/MainInequality.lean` の import は、`TheoremC` に合わせる（古いモジュール名の入口は残さない）。

### 候補 120：交換（New/Exchange）の整理（2026-12-02。人が方針を決めた：ゴールのファイルを明確に、主題ごとのサブディレクトリ、別の所に移すべきものは移す。調査は `study/notes/findings-exchange-structure.md`。レーン D）

交換は、D（`Data`）にも、ほかの New のまとまりにも依存しない（使うのは Lib だけ）。丸めも無い。整理は、配置と、定数の性質と、名前。

**段 1：ゴールのファイルと、サブディレクトリ。**（調査の 4 節の表。まとまりの表は `study/tools/exchange-clusters.json`）
- 一番上：`ExchangeIdentity.lean`（`exchange_identity`。いまの `TheoremForPartners` の末尾の節）、`DefiniteClassSums.lean`（定値の空間の類の和の形の出口：`exists_classSum_eq_thetaIntegral_up_to_scale`、`exists_mul_stdClassSum_modKernelStdSpace_eq_one`）、`Squares.lean`（下界から受け取る、正方形の交換の出口）。`Setup.lean`（全段で使う述語 `StandardExchangeAt`・`normalizedEqualRankPeriod` もここへ）。
- サブディレクトリ（名前は案。主題の言葉で付け直してよい）：`MatchedFunctions/`（有限素点の、対の関数）、`TopOfTower/`（塔の頂上）、`PlaneDescent/`（平面を除く降下）、`EqualRankPeriod/`（等階数の周期の値）、`DefiniteSpace/`（定値の場合）、`Squares/`（正方形）。依存は一方向。
- `TheoremForPartners`（1,204 行）を三つに分ける（段 3〜6 の組み立て、等階数の周期の値、出口）。`exchange_theorem` と `exchange_identity` は、一つにする（余分に返す量は、誰も使っていない）。
- `FirstExchange` を定値の場所へ移して、(直下) ⇄ `ExplicitMatching` の読み合いを解く。

**段 2：出すもの、入れるもの。**
- 出す：`DeterminantProducts/`（行列の成分の多項式）→ `New/YoungDiagram`（`ProductsOfMinors` の隣）。`firstColsCoord` の類は、下界しか使わない。`modKernelStdSpace_embFin_mul` → `New/ThetaLift`。`PeriodAtOne`（交換の恒等式を使わない。使い手は `GoodTwists/Selmer/ClassSums` だけ）→ `New/GoodTwists`（候補 121 の配置の中へ）。`spaceChar_mul_spaceChar_eq_iff` → `New/NumberTheory`。
- 入れる：下界の `Exchange/OneSquare`・`SquareLaw` の一般の部分、`CarrierClassSumIntegral` と `CarrierFormExchanges` の、D を使わない一般の部分（上の返事のとおり）。
- 一般の解析・線形代数の補題（`apply_eq_zero_of_forall_fixed_eq_zero`、`exists_contDiff_witt`、`HasPosMellinTransform`、`sum_mul_addChar_lift_eq_zero` など）は、自然な置き場は Lib だが、Lib へは移さない。いまは、使う所の隣に残す。
- 宣言の上で使われていない New の import（`TwoSidedSubstitution` の約 30 本ほか。`import-use-unused.tsv`）を外す。記法・instance だけで要るものは残す。

**段 3：定数（code-quality.md 7.3）。**
- `exists_mul_stdClassSum_modKernelStdSpace_eq_one`（`FirstExchange.lean:32`）は、`∃ C : ℝ` で、`C > 0` を主張に書いていない（結論の γ·Λ = 1 から従う）。そのため `GoodTwists/Selmer/ClassSums.lean:216–235` が、`C ≠ 0` を取り戻し、`detPeriodComparisonConstant` と名付け直している。`C > 0` を、生まれる所の主張に入れて、使う側の細工を消す。
- `exists_classSum_eq_thetaIntegral_up_to_scale` の `C`（`0` でもよい。`C = |κ|²/K`）は、何の比かを主張か定義から読めるようにし、`exchange_identity` と向きを揃える（`|c|² = K · L` か `|c|² = C / L` か）。

**段 4：名前と文字（7.5。docstring に前の名前を残す）。**
- 使い道・順番で付いたファイル名（`FirstExchange`、`PeriodAtOne`、`TheoremForPartners`、`LargeTriple`、`NegativeIndices`、`RealVectors`）、宣言名（`exchangeWeight`、`exchangeIndex`、`ExchangeRange`）、名前空間 `New.Rows`。
- 出口ごとに `χ` と `χ⁻¹`、`ν` と `α` の役が入れ替わる所を揃える。一つの文字の複数の意味（`p`、`Φ`、`σ`、`e`、`C`）。
- Lib の中の名前空間 `New.Exchange` の宣言（605）は、今回は触らない（Lib は対象の外）。知らせだけ。

条件：五つの主定理、Statements は不変。外（下界、良いひねり）から使われる宣言の主張を変える時は、署名を先に報告。候補 119 の、交換に関わる移動と同時に行う。

### 候補 121：良いひねり（New/GoodTwists）の整理（2026-12-02。同じ方針。調査は `study/notes/findings-goodtwists-structure.md`。レーン A）

57 ファイルのうち 38 ファイル（約 25,600 行）は、D を取らない一般の理論（セルマー群の降下とひねりの一般形、整 p 進ホッジ、リベの方法の代数、補助の素点のヘッケ環、偶の類とテイラー・ワイルズの素点）。D を取る 19 ファイルは、ほぼ「一般の定理の仮定を、D から確かめる」層。まとまりの表は `study/tools/goodtwists-clusters.json`（G0〜G10）。

**段 1：出口。**（調査の 4.1・4.4 節）
- 一番上：`Statement.lean`（出口の述語。定義だけ）、`RegularFamily.lean`（出口の定理 `exists_isRegularFamily`）、`TwistAtOnePrime.lean`（一つの ι での局所の定理。いまの `exists_mFoldTwist_hasDenominatorsLe`）、`LocalExponents.lean`（p ごとの数 `twistError`・`clearingBound`・`regularDenominatorBound` などの定義と、その素数についての和）。
- **出口の述語を、局所と大域に分け、丸める前の数で渡す**（7.2、7.3.1、局所と大域）：族の条件は ι ごとの欄だけにし、素数についての和（族にも j にもよらない、D だけの事実）は、別の補題にする。丸める前の上界（`(4f+3) r log N_GL + 2`、S3 の和）を名前の付いた量にし、`x₁`・`denominatorBudget` への丸めは、使う側（下界、最後は主不等式）で。レーン A がすでに進めている「`IsRegularFamily` の欄の分割」を、この形に合わせる。
- `ClearsProjection` に要らない `v_p(h₁)` を足して渡している所（`HasDenominatorsLe` の二つの欄に同じ β）は、欄ごとに要る数を渡す。
- `HasSmallRatios.height_le` は、乗数を使わない高さ（`HeightLe.of_le`。H = 1、α = 0）で作っている。**`HeightLe` の定義の形は、人が議論中なので、いまは変えない**（`theoremC.tex` の 2.1 節）。119-6 の共通の定義への書き換えだけ行う。

**段 2：D を取る中身を、三つのサブディレクトリに。**
- `LiftRepresentations/`（持ち上げのガロア表現と主成分。いまの `GaloisRepresentations` と、`LocalLoss` の D の部分）、`Twisting/`（ひねりの定理の適用。いまの `Selmer/` のうち ClassSums・LValueSystems・MainSummands・TwistingTheorem）、`Denominators/`（射影の分母。いまの `FirstOrder/` のうち RibetElement・TraceRelations・HeckeStrings・DenominatorBound・ClearingBound の残り）。`Twisting` と `Denominators` は、互いに読まない。
- `FitTwistsExist.lean` の五つの主題の補題を、それぞれの場所へ（調査の 4.2 節の表）。`LocalLoss/Basic` を、一般の部分と D の部分に分ける。`DenominatorBound.lean`（1,383 行）は、三つに分ける見込み。
- 読み合いの原因の、使われていない import 4 本（`AttachedRepresentations`・`Selmer/ClassSums` → `Statement`・`FirstOrder/ClearingBound`）を外す。

**段 3：一般の理論（38 ファイル）の置き場所。**
- **いまは、良いひねりの中に、一般の理論のサブディレクトリとして、主題ごとに分けて置く**（D を取るものと、同じフォルダに混ぜない）：セルマー群を短くするひねり（G1・G2）、整 p 進ホッジとカップ積（G6。いまの `Lifting/`）、リベの方法の代数（G7）、補助の素点のヘッケ環（G8）、偶の類と三角の素点（G9）。**新しい第一層のまとまりを作るかは、人の判断待ち**。分けておけば、後で、フォルダごと移せる。
- 小さいものは、いま移す：`denominatorBudget` → `New/Setting`（`errorUnit` の隣）、素数の和の一般の補題 3 つ（`sum_padicValNat_mul_log_le` ほか）→ `New/NumberTheory`。ThetaLift にある `Selmer.DenominatorLe`・`norm_inner_starProjection_le` は、使い手が良いひねりだけなので、置き場所を見直す（署名の報告を）。
- 下界から受け取る：`TwistedValueHeightBound` の系、`HasSmallRatios.heightLe_inv_rpow_mul_prod` の系（候補 119 の返事のとおり）。交換から受け取る：`PeriodAtOne`（候補 120）。

**段 4：丸め（7.3.1）と、使われていない宣言。**
- 調査の 7.1 節の表：`x₁`、`denominatorBudget`、`27 b log b`、`x^30`、三つの別の上界を一つにした `twistError`、`clearingBound` にまとめる前の `sel + 2t′·ram + r′λ_p + η_p`。出どころごとの量のままにする。`defectBound` の 10⁶、`denominatorError` の h²² は、意味のある数か、任意に選んだ数かを、docstring に書く。
- 使われていない宣言（調査の 5.4 節の 35 件。`sum_localDefectBound_mul_log_le` の e^180 の版など）を消す。属性・記法だけで使うものは残す。
- 存在の形の定理が増えている件（362 → 383。監視の知らせ）：「構成と仕様を足して、存在の主張を系として残す」形なら、主張が二重になる。使う側が要る形を一つだけ残す（7.3）。

**段 5：名前と文字（7.5）。**
- 素数の文字を `p` に（いまは `ℓ`。`Lifting/` だけ `p`）。`p` を組に使っている所、`κ`・`ι`・`γ` の重なり。
- 使い道から付けた名前：`IsRegularFamily`、`HasSmallRatios`、`HasDenominatorsLe`、`denominatorBudget`、`regularDenominatorBound`、`clearingBound`、`twistError`、`FitTwistsExist`、`IsMainSummand(Like)`、`oddClassBound`。主張の数学で付け直す。

条件：五つの主定理、Statements は不変。下界が使う出口（`exists_isRegularFamily`、`Statement` の述語）の形を変える時は、署名を先に報告し、レーン D と合わせる。

### 候補 122：良いひねりの中身から D を外す。D を使うのは最後の当てはめだけ（2026-12-02。人が決めた。候補 121 の段 2 に足す。レーン A）

人の考え：ガロア表現を作る所 (a)、ひねりの定理 (b)、リベの方法 (c) は、どれも「CM 体と、条件を満たす持ち上げ一つ」についての話で、D の全体は要らない。必要な仮定だけを入れた一般の定理にして、D は最後に当てはめる時だけ使う。

調べたこと（`study/tools/data_dependence.py`。出口の閉包のうち GoodTwists の中の宣言。主張と定義は読んだ。証明は読んでいない）：
- 対象はすでに D を取らない：持ち上げ一つは `DescentPair E r n`、付随は `Attached`、固有形式は `IsEigenform`。(a) の出口 `IsMainSummand O z T`・`IsRepOfType`、(c) の出口 `denominatorLe_clearingBound`・`exists_operator_ellVal_le_liftValuationBound` は、対 `O` 一つ（と部分空間 `Z`、ひねり `ϑ`）についての主張。(b) はもう一般の定理。
- (a) の閉包（100 宣言）が D から使うもの：階数の関係と偶奇（`r_add_one`、`r_odd`、`t_odd`、`k_even`、`r_add_six_le_t`、`k_add_t_add_one_le_halfGap`、`hundred_mul_m_le_k`）、レベル M の二つの素数と選んだ素点（素数、≡ 1 mod q₂²、`orderOf_chiMLocal`、`IsChosen.not_star`、選んだ素点で ϑ が自明）、重さの隙間（`hasGap_signsY_paramW`）。大きさの比較は 4 宣言の 6 か所。レベル N と b の素点は 0。
- (c) の閉包（1,266 宣言のうち D を取らないもの 1,000。定理は 753 対 198）が、(a) に加えて使うもの：数の間の不等式（`3t ≤ halfGap`、`2mΔ ≤ halfGap²`、`#Hom(E,ℂ) ≤ halfGap`、`cyclotomicConductor + rankDiff < halfGap`、`halfGap³ ≤ 2^{12·towerExp}`、遠い窓の端 + … < `levelPrime n` など。多くは `LocalLoss/CrystallineDefect`）、重さが b の素点とそれ以外で二つの値を取ること（`weight_eq_ite`、`sparse`、`placeClass_of_mem_bPlaces`。`cmSign_eq_of_mem_bPlaces`、`notMem_bPlaces_of_short_arc`）、`chosenGroupOrder`、レベルの素数 ≡ 1 mod q₁d。レベル N は `Fact N.Prime` を一度だけ。

依頼：
1. 仮定を、D を取らない構造体にまとめる（「持ち上げ一つと、その周りの数」。D の縮小版にしない。成分は数学の対象と、仮定の不等式）：CM 体 E と CM 型、数 r・t・m・k・Δ、j ごとの重さ w_j（と、その二つの値の形が要るなら、その条件）、レベルの二つの素数・選んだ素点・指標 χ（位数 q₂）、上の不等式と偶奇。不等式は、使う所で要る形のまま欄にする（7.3.1。外の定数を入れない）。(a) と (c) で要る仮定が違うなら、構造体を二段にする（(c) の分は (a) の分を拡張）。
2. `IsLiftSetting`、`IsMainSummand(Like)`、`IsMainSummandWeights`、`IsRepOfType`、`badPlaces`、`twistError`、`clearingBound`、`liftValuationBound` と、(a)・(c) の定理を、この構造体の上に書き直す。
3. **良いひねり（GoodTwists）の中は、全部 D なしにする（人が決めた）。** 出口は一般の定理。D を使うのは、「D（と j）からこの構造体を作る」定理と、その先の当てはめだけで、それらは下界（LowerBound）の、正則な族のサブフォルダへ移す（いまの `FitTwistsExist` の組み立て、`Selmer/` のうち D の主成分をセルマー・データにする所、D の数の素数の和）。レーン D と合わせる。
4. 先に報告してほしいこと（署名を変える前に）：構造体の欄の一覧、(a) と (c) の出口の新しい署名、当てはめの側に残る行数の見込み（薄い一枚で済むか）。当てはめが薄くならない所（D の空間の列 `D.spaceW`、`GoodForm`、`targetParameter` を主張に含むもの）は、どれかを挙げる。

条件：五つの主定理、Statements は不変。`HeightLe` の定義は変えない。候補 121 の段 2 の分け直しと同時に行ってよい。量が多い（(a) だけで D を取る宣言 184）ので、(a) → (c) の順に、段ごとに印を。

### 候補 123：ポアンカレ写像（New/PoincareMap）と張ること（New/Spanning）の配置。境目の引き直し、PoincareMap は全部 D なし（2026-12-02。人が決めた。調査は `study/notes/findings-poincaremap-structure.md`、`study/notes/findings-spanning-structure.md`。レーン B）

人が決めたこと：
- **境目**：二次モーメント定理の証明が二つのフォルダにまたがっているのをやめる。Spanning の主項・局所密度・二次モーメントの組み立て・正型の関数（`MainTerm`、`LocalDensities`、`SecondMoment/MomentBounds`、`Abstract/PositiveType`。約 9,000 行、D を取らない）を、PoincareMap が受け取る。Spanning は「少ない平行移動で張る」と定理 B だけ。
- **PoincareMap の中は、全部 D なしにする。** D の全体は受け取らない。どうしても要るものは、仮定（充填データ `Filling` の欄と条件）として入れ、結論にもそれが現れる形でよい。
- Spanning は D を取ってよい。最後（定理 B と、その直前の当てはめ）だけにできるなら、そうする。
- どのフォルダも、候補 119〜121 と同じ形：一番上にゴール（出口）のファイル、主題ごとのサブディレクトリ、依存は一方向、別の所に置くべきものは基礎の側へ（Lib へは移さない）、使われていない宣言は消す。

**段 1：境目と、PoincareMap の形。**（PoincareMap の調査の 5 節。依存のデータの上で、逆向きの辺 0・輪 0 を確かめてある。Lean では試していない）
- PoincareMap の一番上：写像（一般の `Fits.poincareMap` と、内積・積分の式）、ほぼ等長（`HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`）、二次モーメント（`HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`。Spanning から受け取る）。どれも `Filling` の上の一般の定理。
- サブディレクトリ（調査の案）：`Series/`、`AmplitudeBlocks/`、`MainTerm/`（Spanning から）、`RemainingTerms/`、`Terms/`、`Data/`、`LocalDensities/`、`RealPlace/`、`Abstract/`。依存は `Abstract` < `RealPlace` < `LocalDensities` < `Data` < `Terms` < {`RemainingTerms`、`MainTerm`} < `AmplitudeBlocks` < `Series`。`MainTerm` の中の分け方は、Spanning の調査の 6.1 節（BigCell、Localization、SiegelStep、GlobalSieve、FiniteSieve、Constants）。
- 主題が混ざったファイルを分ける（PoincareMap の調査 4(d) の 9 か所、Spanning の調査 6.4）。宣言の上で使われていない import を外す（`FramesStandardLevel` の 2 本で `LocalDensities ⇄ Terms` の読み合いが消える）。

**段 2：D を取る所（7 ファイル・107 宣言）を、PoincareMap の外へ。**
- いま D を取るもの：D から `Filling` を作り `Fits`・`IsAdmissible` を確かめる所（`FillingData`、`FillingAdmissible`、`FrameMass`）、D の写像（`besselPeriod`、`poincareAt`、`besselPoint`、`besselForm`、`poincare`、`poincare_eq_poincareMap_comp`、`scaledPoincare`、`goodPoincare`、`levelRepresentation`）、D 版の出口（`hasAmplitudeBlocks_scaledPoincare`、`bad_types_rare`、`isNearIsometry_e₀_comp_scaledPoincare`、`finrank_targetForm_ne_zero`、`targetDim_pos`、`sum_hilbertSchmidtNorm_scaledPoincare_sq_le`）、`SeriesPeriod` の D の 8 宣言。
- これらは、上界（写像の定義 6 宣言）、Spanning、下界（3 宣言）、主不等式（2 宣言）が使う。**置き場所は、レーンが案を出して、動かす前に報告**。こちらの案：D への当てはめだけの小さなフォルダを一つ（PoincareMap の上、上界と Spanning の下。名前は中身の数学で）。Spanning だけが使う D 版（二次モーメントの D 版、`isSpread_goodPoincare` の入力）は Spanning の当てはめのファイルへ。
- 問い（報告を）：上界の `ProjectedPoincare*` を、任意の (g, t) の写像で述べられるか（シーソー `seesaw_identity` はすでに任意の (g, t)）。述べられれば、上界は D のベッセル系の構成（1,150 宣言）に依存しなくなる。下界の「目標 ≠ 0」（`finrank_targetForm_ne_zero`）は、ほぼ等長の全体に依存している。次元公式（`AutomorphicForm/GoodFormMultiplicities`）から直接出せるか。

**段 3：基礎へ移すもの。**
- `RemainingTerms` の `Lattices`（数体上のジーゲルの補題、判別式）と `AdelicMatrices` → `New/Lattice`。`BadTypes`（有限 GL の悪い型の割合。D・`Filling` を通らない部分）→ `New/YoungDiagram`。Spanning の `MainTerm/Frequencies` ＋ `absNorm_denominator_le` → `New/NumberTheory`。`Data.finrank_principalForm_spaceW` → `New/AutomorphicForm`。
- `Periods`（離散系列の係数の周期、9 ファイル・5,271 行。Lib と `YoungDiagram` の `IsSteep` だけを使う葉。使い手は、PoincareMap の実素点のベッセル系の構成と、下界の `AuxiliaryForms/DeepLevelVanishing`）は、**新しい第一層のフォルダとして独立させる（人が決めた。2026-12-02）**。名前は `New/DiscreteSeries`（仮。中身の数学で）。一番上に出口のファイル（`IsLaplaceDatum.laplace_method`、`IsSteep.stationaryPeriodPoint`・`_spec`）。

**段 4：定理 B と、出口の丸め（code-quality.md 7.3.1）。**
- 定理 B `exists_le_finrank_iSup_map_goodPoincare` は、丸めた数（1 − 4/b²、5 log(1 + 2b²)）で渡している。「名前の付いた誤差（ε、余次元）から結論の数を出す」形にする：不足 16ε + #t·codim/d_T、個数 (5/2)(1 + log(1/(16ε)))·d_T。ε は、ほぼ等長の誤差と二次モーメントの誤差から決まる量のまま。
- **2 倍の往復をやめる**：定理 B の中には #t·dim V ≤ … があるのに、#t·dim V_ram に弱めて渡し、主不等式が `finrank_sourceForm_le_two_mul` で 2 倍して戻している。#t·dim V のまま渡す。主不等式（`star_inequality`）の証明は直してよい。主張は不変。
- 出口の ε：`isNearIsometry_piTensorElem_comp` の 5b⁻⁴（b⁻⁶ を b⁻⁴ に丸めて 4b⁻⁴ を足したもの）、`sum_secondMoment_le` の 1 + 6b⁻⁴（丸める前の (1+4u)/(1−u) は private の版にある）、`isSpread_goodPoincare` の (8b²)⁻¹、`hilbertSchmidtNorm_adjoint_comp_sq_le` の 2D_X。出どころの分かる量に。そのほかの丸めは、二つの調査の 8.1 節の表。
- `Filling`・`IsAdmissible`・`BesselSystem` の欄の、b の冪で丸めた大きさの仮定（約 30 欄）を、欄を引数にする形に直すのは**大きい**。いまはやらない。まず、どの欄がどの定理で使われるかの表と、規模の見込みを報告。

**段 5：使われていない宣言、名前と文字（7.5）。**
- 消す：Spanning の 6 宣言（`bestGoodTranslateSubset`・`_spec` ほか。調査の 8.1 の 4 位）、PoincareMap の調査 6(d)。
- 名前：`Filling`、`IsAdmissible`（Lib の `New.Period.IsAdmissible` と同じ名前）、`Fits`、`goodPoincare`、`bad_types_rare`（三つの事実の連言。分ける）、`EnoughForms`、`SpanningTheorem`、`EnergyEstimate`、`TopFloor`、`NamesLink`、`sieve`、`Climbing`、`Gains` など。D を取らないのに名前空間が `Data` のもの。文字 S・M・p・D・ε・t・T の重なり。主張の数学で付け直す（docstring に前の名前を残す）。
- 型の中の直書きの数（`Fin (𝔰.k - (6 * 𝔰.ϱ + 13))` など）に、意味の分かる名前を。

条件：五つの主定理、Statements は不変。上界・下界・主不等式が使う宣言の署名を変える時、D への当てはめの置き場所を決める時は、先に報告。段 1 → 2 → 3 → 4 の順に、段ごとに印を。候補 122（良いひねり）とは触る所が重ならない。

### 候補 124：jet の評価（New/JetEstimates）を、jet そのものの評価だけにする（2026-12-02。人が決めた。レーンは監視が割り当てる）

人の考え：上界で要るのは「テータ持ち上げを jet の話に書き換え、jet の評価を使って、持ち上げの作用素の評価を出す」議論。その議論は、持ち上げの側か、上界に置く。jet の評価のフォルダでやる話ではない（大きさも、p 進も）。jet でも持ち上げでもないものは、ここに置かない。

調べたこと（宣言の単位。道具 `study/tools/folder_exports.py`、`layout_check.py`。主張と docstring は読んだ。証明は読んでいない）：
- 外から使われる宣言は 22。行き先で三つに分かれる：上界の A(b)（7）、大きさ（3。上界の A(a) と下界）、下界・良いひねりだけ（12）。
- ファイルは、主張の主題で三つに分かれる。
  1. **jet そのもの**（`ThetaLift` を一切使わない）：① 大きさ `Kernels/GaloisJetBounds`（D なし）、③ 付値の下界 `Divisibility/{PredictedDivisibility, NullFrames, MinorJetDivisibility}`・`Vacuum/*`（D なし）、④ 鋭さ `Sharpness/{Cases, BoundAttained}`（D を取るが、使うのは `Setting` の数だけ）。
  2. **jet の評価を、持ち上げに当てはめたもの**（主張は、核・持ち上げについて）：`Kernels/ThetaLiftGauge`（ゲージへの橋 `Kernel.raises`。D なし）、`Kernels/DefiniteKernelSize`、`AlgebraicPartIntegrality`、`HeckeValues/AlgebraicPartJetBounds`、`Divisibility/StandardLiftValuation`、`Divisibility/NeighborLiftValuation`、`Kernels/LevelPrimeLiftValuation`。
  3. **jet でも持ち上げでもないもの**：`Divisibility/JetExponent`（`divisibilityBound`、`le_divisibilityBound` と数の補題。割り切れ方の予想の値を、利得 g_p・衝突の和・loss_p と比べる）。
- 以前の整理の ②（`exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`。`ThetaLift/HeckeValues/PairLiftConjugateNorm`）は、証明の閉包に JetEstimates の宣言が一つも無い。jet の評価ではなく、持ち上げのノルムの公式。いまの場所でよい。

**依頼（配置）。**
- `JetEstimates` に残す：上の 1（①・③・④）。一番上に、出口のファイルを三つ（① `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` と `jetSizeBound`・`schurGrowthExponent`、③ `norm_schurJet_jetSeries_le_of_charges`、④ `sharpnessVacuumScale_spec` とその定義）。サブディレクトリは主題で（大きさ、割り切れ方、鋭さ。`Kernels`・`Vacuum` という名前はやめる。`Vacuum/Divisibility` と `Divisibility/` の言葉の重なりを解く）。`ThetaLift`・`AutomorphicForm` を読まないので、フォルダの順は `ThetaFunction` のすぐ上、`ThetaLift` の下。
- `ThetaLift` へ：`ThetaLiftGauge`（核のゲージ。上界・下界の両方が使う）、`DefiniteKernelSize`（下界・良いひねり・交換）、`AlgebraicPartIntegrality`・`AlgebraicPartJetBounds`（`ThetaLift/HeckeValues`、② の隣。良いひねりも使うので、下界には置けない）。`ThetaLift` の中では、jet の評価を使う部分が、使わない部分の上に来る。
- 上界の `Divisibility` へ：`JetExponent`、`StandardLiftValuation`、`NeighborLiftValuation`、`LevelPrimeLiftValuation`（使い手は上界だけ。A(b) の場合分けと勘定）。
- 確かめ：この配置で、依存のデータの上では逆向きの辺 0（`PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-jet.json --drop-shared-proofs`。順は 基礎 < jet < 保型形式・持ち上げ < 持ち上げへの当てはめ < 交換・ポアンカレ写像・張ること・良いひねり・下界 < 上界）。Lean では試していない。

**依頼（中身。配置の後で）。**
- ④（`Sharpness`、57 宣言のうち 45 が D を取る）と、上界へ移す 4 ファイル、`DefiniteKernelSize`、`AlgebraicPart*` を、D を取らない形に（code-quality.md 7.2。要る数と不等式を仮定に）。まず、どの条件を使うかの表と、署名の案を報告。
- `le_divisibilityBound` は、「列の数と重さがこういう関係なら、予想の値はこれ以上」という数の不等式。仮定を明示した一般の形にできるかを報告。
- 丸め（7.3.1）：`norm_map_integralAlgebraicPart_le` の exp(x³⁴)、`sharpnessVacuumScale_spec` の exp(f m b / k) と次数の範囲 κ ≤ l ≤ κ + x⁴²、`divisibilityBound` の f n³(1 + log_p B)。出どころの分かる量に。

条件：五つの主定理、Statements は不変。上界・下界・良いひねり・交換が使う宣言の署名を変える時は、先に報告。候補 119（下界）・121・122（良いひねり）・120（交換）の移動と、import の向きを合わせる。

### 候補 123 への追加：定理 B の出口を、D を取らない一般の定理に。D への当てはめは、主不等式の側で（2026-12-02。人が決めた）

候補 123 の段 4（定理 B の丸めを外す）を、次の形まで進める。文書は `study/notes/theoremB.tex` の「データを取らない形」の節。
- **出口（D なし）**：有限群 Γ が内積のある有限次元の空間 T にユニタリに働く。pr₀ は全ての ρ(s) と可換な直交射影で、像 T₀ ≠ 0。B : S → T（S ≠ 0）、U ⊂ S は部分空間、0 < ε < 1/16。仮定 (i) pr₀ ∘ B は誤差 ε でほぼ等長（`IsNearIsometry`）、(ii) dim T₀ · Σ_s ‖B* ρ(s) B‖² ≤ #Γ · (1 + ε) · (dim S)²。結論：有限集合 t ⊂ Γ があって、#t · dim S ≤ (5/2)(1 + log(1/(16ε))) · dim T₀、かつ (1 − 16ε) · dim T₀ − #t · (dim S − dim U) ≤ dim Σ_{s∈t} pr₀ ρ(s) B(U)。`isSpread_of_second_moment`、`IsSpread.exists_few_le_finrank_iSup_range`、`finrank_biSup_range_le` を、この順につなぐだけ。
- **D への当てはめ**（Γ = `D.chosenGL`、T₀ = `D.TargetForm`、B = `D.scaledPoincare`、U = `D.RamifiedSourceForm`、ほぼ等長の誤差・二次モーメントの誤差・余次元 f/(N − 1) を入れること）は、**主不等式の組み立ての側**（`MainInequality.lean` か、そのすぐ下の当てはめのファイル）で行う。Spanning の中には、D を取る宣言を残さない（いま 10 個）。
- 入力の二つ（ほぼ等長、二次モーメント）は、PoincareMap の、`Filling` の上の一般の定理のまま渡す。誤差は、丸める前の量（いまの 5b⁻⁴、6b⁻⁴、(8b²)⁻¹ ではなく、出どころの分かる式）。
- 主不等式の側で、ε と余次元の損が、補助の形式で補える範囲（いまの 4/b²、n ≥ d/2）に収まることを、b の大きさの条件から示す。`star_inequality` の主張は不変、証明は直してよい。
- 同じ写像の二つの正規化（定理 A の `projectedPoincare` と、定理 B の `goodPoincare`。定数倍が違う）を、一つにできるかを報告。

### 候補 123 への追加 2：主不等式のフォルダ New/MainInequality を作る（2026-12-02。人が決めた）

定理 B が線形代数の一般の定理になるなら、「張ること」を独立のまとまりにしておく理由が無い。主不等式を導く所を、線形代数の補題、当てはめ、最後の不等式、の三つに分けて、一つのフォルダにする。
```
New/MainInequality/
  MainInequality.lean      出口：star_inequality（いまの New/MainInequality.lean）
  LinearAlgebra/           D を取らない線形代数：少ない平行移動で張る（いまの Spanning/Abstract/FewTranslates と、
                           定理 B の D なしの形）。ほかに、主不等式だけが使う線形代数の補題があれば、ここへ
  Application/             D への当てはめ：定理 B の当てはめ（いまの Spanning/EnoughForms・SecondMoment/SpanningTheorem の D の部分）。
                           今後、ほかのまとまりの当てはめも、ここへ上げていく
```
- `New/Spanning` は無くなる（主項・局所密度・二次モーメントの組み立ては、候補 123 のとおり PoincareMap へ。残りは上の二つへ）。
- 依存は LinearAlgebra < Application < MainInequality.lean。LinearAlgebra は、New のほかのフォルダを読まない（Lib と、`IsNearIsometry`・ヒルベルト・シュミットのノルムの定義だけ。その定義が PoincareMap の `Abstract` にあるので、定義の置き場所を報告）。
- `TwistedLattice.covolumeLe_of_normSqAt_le`（アダマールの評価。使い手は主不等式だけ）は、主張が格子についてのものなので、`New/Lattice` に残してよい。移すほうがよいと見るなら報告。
- ポアンカレ写像の D への当てはめ（107 宣言）は、上界が写像の定義を使う間は、ここへは上げられない。いまは候補 123 の段 2 のとおり（PoincareMap の上、上界の下の小さなフォルダ）。上界から D が外れたら、Application へ移す。
- `Criterion.lean`、`OneSidedBound.lean`、`Main.lean`（主不等式からリーマン予想まで）は、今回は触らない。

### 三つの案への返事（2026-12-02。人が見て決めた。印 snap-20261202-8 の POINCARE_LAYOUT_B.md、GOODTWISTS_GENERAL_A.md・GOODTWISTS_EXIT_A.md、JET_GENERAL_E.md）

**B（候補 123-2）。**
- 配置の案は承認：`New/BesselPoincare`（D への当てはめ。薄く。いずれ主不等式の側へ上げる前提）、ベッセル周期の定義と `poincareAt` は `AutomorphicForm`、`SeriesPeriod` の一般の部分は `PoincareMap/Series`、Spanning 固有のものは Spanning（のち主不等式のフォルダ）。`goodIdempotentAbove` を `YoungDiagram` へ置く件は、署名の報告を待つ。
- (i) 上界を、任意の (g, t) とスケールの `projectedPoincareAt` で述べる：進める。下流の署名は、付け替える前に報告。
- (ii) 目標の次元 > 0 を、ほぼ等長を通さずに出す道（有限群の作用が自由 → 単位元以外の跡が 0 → 悪い型の像の次元 = 係数 × 全体の次元）：**人は「いい話なので検討したい」。配置が終わったら、同じレーン B が、引き続き行う。** まず、鍵の跡の補題の主張を報告。

**A（候補 122、121-1）。**
- 方向は承認。出口（`IsRegularFamily` が素数ごとの三つの上界を引数に取り、素数についての和は別の補題）も承認。
- **35 欄を一つの構造体にまとめない（人：「一気にまとめたら、D でやるのと一緒」）。** まとめるなら、内容と、使う場所で分ける：たとえば、階数と偶奇／レベルの二つの素数・選んだ素点・指標の位数／重さと隙間。(c) の追加分も同じく、主題ごと（円分語の間隔、結晶的な損失の窓、安定化群の位数）。一つの定理が受け取るのは、その定理が要るまとまりだけ。
- 述語（`IsMainSummandWeights`、`IsRepOfType`、`IsLiftSetting` など）が、要る数と集合だけを引数に取る形は、そのままでよい。引数が十を超える述語（`IsMainSummandLike`、`IsMainSummand`）は、上の小さなまとまりを引数にして、短くする。
- 出口は、`sel` と `ram` を分けたままの形（`liftValuationBound`）で渡す。

**E（候補 124-2）。**
- 条件の表は採用する。
- **署名の案は採らない。** 実数の配列についての足し算の補題（`le_divisibilityBound_of_local_estimates`）や、`w * z ≤ p ^ C` の類の算術の補題は、証明の途中の算術を切り出したもので、数学の対象についての主張になっていない（仮定 `hlocal` に中身が全部入り、定理が何を言うかが主張から読めない）。
- 欲しい形：出口の定理ごとに、**数学の対象**（ヤング図形の列の数 κ、重さ、素数 p、相手の置換、場所の集合 S、枠と指数、核、臨界の組など）と、その間の**名前の付いた関係**（不等式・偶奇・素数の条件）を仮定に取り、**いまと同じ数学の結論**を出す。たとえば `le_divisibilityBound` は、D の代わりに (κ, 重さ w, a, m, x₁) と、要る不等式を取って、「予想の値 + γ_p·(除いた箱) − … ≥ 利得 − 衝突の和 − …」を言う。`sharpnessVacuumScale_spec`、`modKernelScale_spec`、`mem_raises_neg_divisibilityBound`、`ω_ofSplitPlaces_mem_raises`、`schrodingerOpAtN_directDatum_mem_raises`、`norm_map_integralAlgebraicPart_le` も同じ。
- その形の署名の案を、出し直してほしい。算術の小さな補題を証明の中で使うのは構わないが、出口にしない。

### 返事（2026-12-02。人が決めた。印 snap-20261202-9 の REPORT_B.md、JET_GENERAL_E.md の出し直し）

**B（123-4、追加 2）。**
- 一般の定理 B（`exists_few_translates_finrank_map_ge`）の署名は、このままでよい。
- **一般の線形代数は、全部 `New/LinearAlgebra/` にまとめる**：`HilbertSchmidt`、`FewTranslates`、`TheoremB`。`New/MainInequality/` は、D への当てはめと、主不等式だけにする（`LinearAlgebra` のサブフォルダは作らない）。理由：`FewTranslates` も `TheoremB` も、保型形式もデータも出てこない一般の定理で、置き場所からそれが分かるように。「LinearAlgebra」が二か所にある紛らわしさも無くなる。
- `TheoremB` というファイル名・呼び名は、いずれ見直す（中身は「少ない平行移動で張る」という線形代数の定理。人：「後でいい」）。
- 主不等式を、一般の定理 B で書き直し、D 版（`exists_le_finrank_iSup_map_goodPoincare`）を消す所まで進める。誤差は、丸める前の量（ほぼ等長 b⁻⁶ + 4b⁻⁴、二次モーメント (1+4u)/(1−u) − 1）で渡す。
- 欄の表（31 欄、直接の利用 134 宣言）は受け取った。欄の丸めを外す範囲は、別に相談する。

**E（124-2）。**
- 出し直した署名の形（図形 κ・重さ W・場所の集合・相手の置換・枠・核と、名前の付いた条件）で、進めてよい。
- 一点だけ直す：`le_divisibilityBound_for_diagrams` から、外の数 `loss` と `m` を外す。仮定 `hloss : diagramComparisonLoss … ≤ loss / m` をやめ、結論を `… − diagramComparisonLoss d p N κ pr S x₁ ε ≤ diagramDivisibilityAt …` と、定義した損の量のまま書く（code-quality.md 7.3.1）。`loss / m` と比べるのは、当てはめの側。

### 候補 125：`New/Lattice` を解いて、主題ごとの場所へ。高さとひねった格子は一つのフォルダに（2026-12-02。人が決めた。調査は `study/notes/findings-lattice-structure.md`。レーンは監視が割り当てる。送った）

人の考え：`Lattice` は、互いに使い合わない六つの主題の寄せ集め（主題の間の辺は 75 本、うち 74 本が「ひねった格子 → 高さ」）。三つの「格子」（ひねった格子、次数付きの格子、部分格子）は、共通の格子の概念の上に立っていない。対象も環も別（𝒪_ι の上の構造体 `TwistedLattice`、Ô の上の具体的な基底の行列、Ô の部分加群）。だからフォルダ `Lattice` はやめる。ひねった格子・高さ・指数・余体積・積公式（素数ごとの情報をまとめる話）は、この証明の大事な道具なので、ひとまとまりにする。

**依頼（配置）。**

| いまの場所（`New/Lattice/`） | 行き先 | 理由 |
|---|---|---|
| `Heights`、`Heights/ModulusPowers`、`TwistedLatticeIndex`、`TwistedLattice` | 新しい第一層のフォルダ（仮の名前 `New/Heights`。名前は案を出してほしい） | 主不等式・上界・下界・良いひねりが共通に使う。D なし |
| `Colength` | 同じフォルダ（人が決めた。`indexAtLe_of_colengthDvd` が使う。ほかの使い手は単因子、上界の割り切れ方、保型形式） | 余長は、指数を作る入口 |
| `ValuationMatrices`、`CoordinateRestriction` | `New/LinearAlgebra` | 使い手は単因子だけ。`Colength` の宣言は使っていない |
| `ParahoricCosets`、`RootSubgroups`、`FlagCount` | 単因子の設定のそば（候補 126 の General。`AutomorphicForm/HeckeEdges` の D なしの 43 宣言も同じ所へ。候補 127） | 使い手は単因子とヘッケの辺 |
| `GradedLattices`、`StandardLines`、`GluedLevel` | `AutomorphicForm` の、空間・レベルの定義の下（D なしの一般の部分として） | 使い手は `AutomorphicForm/Spaces`（17）、`ThetaLift/EdgePairs`（10）、`BesselPoincare`（4）、シーソー（2）。シーソーだけではない |
| `Sandwich` | 上界の `Seesaw` | 使い手はシーソーだけ（8） |
| `FiniteZeroTermLattice`、`Frequency` | `ThetaLift`（辺の対の評価のそば） | ヴェイユ表現の定数項。使い手は `ThetaLift/EdgePairs`（41）とシーソー（5） |
| `Sublattices/SiegelLemma`、`Sublattices/Discriminants` | `PoincareMap`（残りの項の数え上げのそば） | 使い手はポアンカレ写像だけ |
| `Sublattices/AdelicMatrices`、`IntegralMatrixScaling` | `NumberTheory`（アデールの行列の部品） | `finAdeleMatrix` はポアンカレ写像が 94 本使う共通の部品 |

**新しいフォルダの中**（調査の 6 節の案。依存のデータの上で逆向きの辺 0）：一番上に出口（積公式の補題 `covolume_add_index_nonneg_of_signedIndexAtLe`、`volume`、アダマールの評価）。下に、`PrimePadicIso`（`place`・`integers`・`conj`・`norm_place`・`inv_pow_le_norm_of_dvd`。いま `TwistedLatticeIndex.lean` にある）、高さ（`HeightLe` と計算）、積公式（`log_product_formula` ほか。いま `Heights` にあり、使うのは `TwistedLattice` だけ）、構造体、指数（`IndexAtLe`・`SignedIndexAtLe`）、余体積（`CovolumeLe`・`normSqAt`）。

**ほかから、ここへ集めるもの（まず一覧を報告）。** `NumberTheory`・`LowerBound`・`GoodTwists`・`UpperBound` の中の、主張が「素点ごとの族の高さ」「p 進のノルムの評価を素数について集める」「積公式」であって、D を取らない宣言。分かっている例：`LowerBound/TwistRatios/TwistedValueHeightBound`（`HeightLe.of_eq_zpow_mul_of_coprime` を一行で包むだけ）。grep では `NumberTheory` に `HeightLe`・`PrimePadicIso` を使うファイルは無かった（`Fields/PadicPlaces` は別の型 `PadicPlace`）。`PadicPlace` と `PrimePadicIso` の関係も報告に。

**変えないもの。** `HeightLe` の定義の形は変えない（人が検討中。材料は調査の 3〜5 節）。定義・主張は動かすだけ。使っていない import は消す（`Frequency` の約 35、`ValuationMatrices → Colength`）。名前空間 `Filling`・`Seesaw`・`FrobeniusCycle`（`dvd_of_forall_dvd_mul_inv_apply`）が中身と合わない所は、一覧を報告（付け替えは後）。

条件：五つの主定理、Statements は不変。候補 126・127 と、`New/LinearAlgebra`（候補 123 への追加）の移動と向きを合わせる。

### 候補 126：単因子の定理（New/ElementaryDivisors）の並べ直しと、一般の代数の切り出し（2026-12-02。人が決めた。調査は `study/notes/findings-elementarydivisors-structure.md`。候補 108 の続き）

人の考え：基本は一つのゴール（`elementary_divisors`）のための準備。並べ方を直す。設定（`FrobeniusCycle`）に触れない一般の代数は、外に出せるものは出す。

**依頼（配置）。** 調査の 6 節の案（43 宣言を動かすと、依存のデータの上で逆向きの辺 0、独立の違反 0、ファイルの輪 0。Lean では試していない）。
- 一番上に `ElementaryDivisorTheorem.lean`（ゴールの二つ：`elementary_divisors_edgeHeckeOperator`、`elementary_divisors`）。
- サブディレクトリ：`Setting`（ひねった作用・深さ・欠損、大きさの仮定、辺の座標、作用素の定義）、`Pairing`、`Pieri`（根の補題）、互いに独立な三つ `DeepForms`・`BoundedDefect`・`Averaging`、`Factorization`（組み立て）。
- 一般の代数 140 宣言（重さつきのフィルター、レビのシューア代数と不変な平均、ピエリの錐と層の体積、ブロック行列 9、ほか）：行き先の案を報告してから動かす。候補は、ブロック行列とフィルター → `New/LinearAlgebra` か `NumberTheory/Polynomials`、ピエリの錐 → `YoungDiagram` の近く。行き先が決まらないものは `ElementaryDivisors/General/` に。
- `Lattice` から来るもの（候補 125）：`ValuationMatrices`・`CoordinateRestriction` は `New/LinearAlgebra`、`ParahoricCosets`・`RootSubgroups`・`FlagCount` は General のそば。
- `FrobeniusCycle` だけについての事実（調査の 2 節の一覧）→ `NumberTheory/Fields/FrobeniusCycles.lean`。名前空間 `FrobeniusCycle` にあるのに T を使わない宣言（`entryRow`、`entryCol`、`shallowTranslation`、`X_mem_gaussFiltration`、`one_add_val_sub_one_sub`）は、名前空間を直す。

**依頼（中身。配置の後で）。**
- 出口を、丸めない形 c_div + 2N c₀ + θ m に（`elementary_divisors_edgeHeckeOperator`）。3 c_div は系。使い手 `MarkOperator.three_mul_divisorConstant_le` に響くので、署名は先に報告（候補 108 の第三段と同じ）。
- 四つの丸め（調査の 5 節：`sum_deepIndicator_div_le` の 1/2 と r ≤ r²、対の重さの k² log_p q への水増し、(1 + θ)、N c₀ ≤ c_div）と、`IsLargeDegree` のまとめた仮定：出どころの量のままにできるかを報告。
- `IsEdgeCondition.pow_dvd_mul_sub_smul_one` は、`hC` の全体でなく、使う一つの性質だけを取る。
- フォルダの名前：狭い意味の単因子の定理（スミスの標準形）は `ValuationMatrices` と Lib にある。このフォルダの主定理は「ヘッケ作用素の像の余長の評価」。主張の数学に合う名前の案を報告（付け替えは人が決めてから）。

条件：五つの主定理、Statements は不変。

### 候補 127：テータ持ち上げ（New/ThetaLift）と保型形式（New/AutomorphicForm）の整理。一般の理論と D への当てはめを分ける（2026-12-02。人が決めた。調査は `study/notes/findings-thetalift-automorphicform-structure.md`）

人の考え：一般の話と D を使う話を分ける。できるだけ D を使わない。保型形式の空間・レベル・形式の空間も、D からデータを取らないと定義できないわけではないはず。D を使わないでよい所は使わない（code-quality.md 7.2）。

**依頼（配置。段 1）。** 調査の 6 節の案（65 宣言を動かすと、依存のデータの上で逆向きの辺 0、ファイルの輪 0。Lean では試していない）。
- `ThetaLift`：一番上に出口のファイル五つ（補助の持ち上げ `SingleLift`、組の持ち上げ `PairLift`、下の列 `LowerChain`、上の列 `UpperChain`、辺の対 `EdgePairs`）。サブディレクトリは主題で八つ（`Chains`・`Kernels`・`DescentPair`・`EdgePairs`・`PairLifts`・`SingleLifts`・`LowerRow`・`UpperRow`）。いまの `Chain/`（四つの主題）、`Norms/`（三つ）、`HeckeValues/`、`SecondMoment/` は解く。
- 混ざったファイルを分ける：`Norms/AdjointThetaLift`（一般の `DescentPair.thetaLift` ほか 32 宣言 ／ D のラリス）、`ColumnLiftData`（一般の 14 宣言 ／ 上の列）、`RowLiftData`（W_j → V_j の対の 15 宣言 ／ Y の列）、`RowChain`、`RamificationProjection`。
- `AutomorphicForm`：一番上に出口のファイル四つ（空間、形式の空間、次元、ポアンカレ写像の定義）。サブディレクトリ五つ（D なしの一般、`Spaces`、`Levels`、`FormSpaces`、`SourceForms`）。
- 境目：`FormY`・`ConjFormY`・`isHCParam_paramY` → `AutomorphicForm` の空間の定義（`FormX` と並べる）。`diagonalWeight` → `ThetaLift` の核。`Chain/WeightedTriangleChains`（33 宣言。New を import しない）→ `New/LinearAlgebra`。`HeckeEdges`（D なし 43）→ 放物的な剰余類の隣（候補 125・126）。X_j・V_j の空間に名前を付けて、四種類の空間が一か所で読めるように。
- `Lattice` から来るもの（候補 125）：次数付きの基底とグラム行列 → `AutomorphicForm`、定数項 → `ThetaLift`。
- 残る違反 1 本（`thetaKernelY_omega_pointDatumY_eq_smul` が `descentPair.tame_eq_one` を使う）は、「`liftTamePart` は `levelPlaces` の外で自明」の補題を `liftTamePart` の隣に置いて解く。`liftChar`・`chainChar`・`liftTamePart`（いま `NumberTheory`）の置き場所は、使い手を数えて報告。

**依頼（中身。段 2。まず表と署名の案を報告）。**
- `AutomorphicForm` の定義の層（D を取る 209 宣言。空間 `spaceY`・`spaceW`、レベル、`PrincipalForm`・`GoodForm`・`TargetForm`・`SourceForm` ほか）：定義ごとに、D から実際に使っている成分（体、添字と符号、レベルの素数、選んだ素点、型）の表を作る。その成分だけを引数に取る定義にできるか、D からの当てはめを薄い層にできるかを報告。束ね方は、主題と使う場所ごとの小さな束（大きな一つの構造体にしない）。
- ラリスの公式の D 版（`adjoint_singleLift_comp_eq`）を、一般の `DescentPair` についての定理に（調査者の推測：仮定は `FitsParams`、2 #r < #n、`isSharp_blockDatum`）。組の持ち上げの側（`LValueData.inner_pairLift_self_eq_L` は一般、`CriticalPair.*` が D）と同じ形に。
- 上の列（T9・T10、D が 86%・57%）、下の列（T11、98%）、ヘッケ固有系（A7）、良い形式の重複度（A6）、分岐した源の形式（A5）：どこまで「一般の定理＋ D から仮定を確かめる」にできるかを報告。D を体 `D.E` のためだけに取る 42 宣言は、体を引数に。
- 丸め（調査の 7.1 節）：exp(x⁹⁹ + B)、exp(x⁶⁰)（構造体 `IsWeakChainDatum` の欄の定数）、M^{3fmn²}（`IsChainDatum` の欄）、exp(x³⁴)・exp(x³³)・exp(x³⁰)・exp(x²⁹(1 + log G))、b⁻⁸、2 倍の往復、exp x₁·A·B。出どころの量のままに。`gluedDoubleLiftChainFactor_spec` の N^{mfb} と、±4f が丸めかどうかを報告。
- 使われていない宣言（調査の 7.2 節、15 前後）を消す。

**後に回すもの**：名前（`AuxiliaryPair.lean`、`LValueData`、`DescentPair`、名前空間 `Seesaw`・`Selmer`・`Exchange`・`Rows`・`Columns`、略記の揺れ）、文字の重なり（調査の 7.3・7.4 節）。

条件：五つの主定理、Statements は不変。上界・下界・良いひねり・主不等式が使う宣言の署名を変える時は、先に報告。走っている候補 119〜124 の移動と向きを合わせる（移行の途中の `Spanning`、下界の古い `Chain` が残っている）。

### 候補 125 への追記：使っていない import（2026-12-02。送った）

`ThetaFunction` の `GaloisConjugation` が `New.Lattice.GradedLattices` と `New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles` を import するが、宣言は使っていない（宣言の辺が 0。記法・インスタンスで要る可能性は残る）。`GradedLattices` を `AutomorphicForm` へ移す前に消す。そうしないと ThetaFunction → AutomorphicForm の逆向きの import になる。

### 候補 128：テータ関数（New/ThetaFunction）の整理。曲線のテータ、空間のテータ、橋に分ける（2026-12-02。調査は `study/notes/findings-thetafunction-structure.md`。人が承認して、送った）

調べて分かったこと：テータ関数は二種類（曲線のテータ θ_C とその積 Θ_{μ,m}(z) = ∏_j θ_C(μ_j z)^{m_j}。空間のテータ f ↦ θ(ϱ(y)f) と整な真空 θ°）。二つの側の間に直接の辺は 0 本で、つなぐのは橋（`StandardDataProducts`・`StandardDataNormalForm`・`Scale`）だけ。p 進の議論は全部が曲線の側（D も P も取らない）、空間の側は無限素点の評価とガロアの作用（P だけ）。D を取るのは `ShortVectors` の 9 宣言だけ。

**依頼（配置）。** 調査の 6 節の案（106 宣言を動かすと、依存のデータの上で逆向きの辺 0、ファイルの輪 0、曲線の側と空間の側の独立の違反 0。Lean では試していない）。
- 一番上に出口のファイル四つ：jet の正規形（`hasNormalForm_jetSeries_atRoot`、`exists_jetSeries_map_eq_thetaProd_pow_mul`）、最小付値（`leastValLE_*` の三つ）、ガロア共役（`exists_isJetConjugation`、`IsJetConjugation.norm_map_intVacuum_le`）、整な真空（`norm_ringEquiv_intVacuum_le`、`exists_intVacuum_ne_zero` ほか）。
- サブディレクトリは主題で：一般の冪級数、周期の定数（`chowlaSelbergUnit`・`periodFactor`・`jetScale`）、タイトフレーム、曲線のテータ、テータの積、最小付値、空間のテータ、ガロア、橋。いまの `FormalGroup/`（形式群の理論ではない。それは Lib にある）と `Vacuum/` という名前はやめる。
- 混ざったファイルを分ける：`TightFrames`（周期の定数 18、フレームの算術 10、線に沿った jet 7、分解積 18）、`IntegralVacuum`（ガロアの jet 共役 9 は `GaloisConjugation` の側へ）、`ShortVectors`（P のフレーム 61 と D の 9）、`Scale`。
- D の 9 宣言（`levelFrame*`、`shortPairedOrbit_spec`、`le_b_of_eq_dualResolutionFactor`、`hasLogUpper_pow_ceilLogQ₁`、`one_le_norm_phi_relDifferentGen`）は、使い手（jet の鋭さの D の当てはめ）の側へ。一般の形（`frameCopies_spec`、`pairedOrbitLength_spec`）はもうある。これで `ThetaFunction` は全部 D なし。
- 上から降ろす：`JetEstimates` の `norm_jet_thetaProd_pow_mul_le_one`・`norm_jet_le_one_of_pderiv_mem`（`JetRing` の隣。逆に `JetRing` を `JetEstimates` へ上げる方がよいと見るなら報告）、`thetaProd_smul`・`isIntegralAbove_of_isIntegral_mul`、`ThetaLift` の `vacuumScale_pow_smul_vacuumDatum`（この 1 宣言だけ。同じファイルの残りは降ろせない）、`NumberTheory` の `vacuumRoot` と評価の二つ。
- 外へ出す：`AdelicRepresentatives`（7。使い手はポアンカレ写像）→ `NumberTheory`（候補 125 のアデールの行列の部品と同じ所）。一般の冪級数 71、K の数論 約 20、タイトフレームの P の部分 71 は、行き先の案を報告してから（当面はフォルダの中のサブディレクトリでよい）。

**依頼（中身。配置の後で）。**
- 丸め：`IsJetConjugation.norm_map_intVacuum_le` の exp(constantBound·(q₁n+1)²)（丸める前は e^{C q₁² n}·e^{(2d+6)(q₁n+1)²}）、`norm_omega_vac_le` の exp((2d+6)(q₁n+1)²)、`vacuumBoundConst` = ⌈M⌉ + 2。`vacuumBoundConst` は `Setting` の `constantBound` に入っているので、外し方を報告。`norm_phi_dualVector_le`・`ceilLogQ₁_le` と、D の側の 6fb が丸めかどうかを報告。
- 存在からの `choose`：`vacuumScale`（`vacuumBoundConst_spec` から）、`chowlaSelbergUnit`。値の式で定義できるかを報告（使われていない `isVacuumScale_weilFourierCoefficient` が候補）。
- `IsThetaProduct` は `IsResolutionProduct` の特別な場合か（二重の定義なら一つに）。
- 使われていない宣言 3（`padicInt_sum_four_squares`、`isVacuumScale_weilFourierCoefficient`、`isResolution_resolutionVectors_zeta_pow`）。

**後に回すもの**：名前（`ShortVectors`、`OneCurve`、`Resolution`、`standardData`、`katz_divisibility_bound`、`IsJetConjugation` と Lib の `IsJetConjugate`）、文字の重なり（θ が三つのものを指す、ほか。調査の 7.4 節）。

条件：五つの主定理、Statements は不変。`JetEstimates`（候補 124）と向きを合わせる。

### 候補 129：「目標の次元 > 0」の新しい証明を、線形代数・保型形式の一般論・D への当てはめに分ける（2026-12-02。監視の相談を受けて、人が決めた。送った。レーン C、候補 127 の段 1 の後）

対象は、印 snap-20261202-10 でレーン B が入れた `AutomorphicForm/ClassCounts/PrincipalLevelTrace.lean`（142 行）と `GoodLevelDimension.lean`（164 行）。どちらも D を取る。中身は性格の違う三つ（監視の調べ。主張と証明の骨組み）。
- ① **線形代数** → `New/LinearAlgebra`。可換な二つの冪等元 e₀、e₁ が、それぞれ次元の割合 ε₀、ε₁ 以下しか捨てない（dim range(1 − e_i) ≤ ε_i · dim）なら、ε₀ + ε₁ < 1 の時、積 e₀e₁ の像の次元は正（より強く、(1 − ε₀ − ε₁)·dim 以上）。いまは証明の途中に、名前の無い形で在る。数（b ≥ 1000、b⁻⁸/2）は入れない。
- ② **保型形式の一般論**（D なし）→ `AutomorphicForm` の一般の部分。類を全部動かす元は、形式の空間の上で跡が 0。次元公式から、主レベルの形式の空間の次元は正。土台は「類の安定化群が自明なら、形式の空間は類の上の関数と同型」（`freeLevelEquiv`）。**指数を量にする依頼（別に出す）が、目標の側の「整 ⟺ 整な代表での座標が整」の補題で同じ同型を使う。同じ場所に置けるようにする。**
- ③ **D への当てはめ**：レベルの二つの素数、悪い型の係数（`YoungDiagram/BadTypeCoefficients`）、b の大きさから ε₀ + ε₁ < 1 を確かめて、`finrank_targetForm_ne_zero`・`targetDim_pos` を出す。置き場所は、下界より下の薄いファイル（監視の案の（乙））。主張は変えない。
- **しないこと**：下界が「目標 ≠ 0」を仮定として受け取る形（（甲））は、いまは行わない。定理 C（下界）から D を外す時に、一緒に行う。

条件：五つの主定理、Statements、`finrank_targetForm_ne_zero`・`targetDim_pos` の主張は不変。候補 127 の配置と向きを合わせる。

### 候補 130：行の主な長さ（`rowMainLength`）の二つの項に名前を付け、横に並べた費用を補題にする（2026-12-02。人が決めた。送った。候補 47 の続き。レーンは監視が割り当てる）

印 snap-20261202-10 で、第 0 行の主な長さが `D.columnCount τ 1 + D.weight τ` になった（候補 47）。余りがどの行でも `halfGap ^ 2` にそろい、短い行が最初から k 本になったのはよい。ただ、主不等式で一番大事な数 a（長い行）が、定義の中で w(τ) と一つの数に足されて、役目が見えにくくなった、と人が指摘した。元には戻さず、次の二つを直す（場所は `New/YoungDiagram/RowSize.lean`）。
- **二つの項に名前を付ける**：第 0 行の主な長さの、長い行の部分（高さ 1 の列の本数 `D.columnCount τ 1`。τ ∈ Φ_a で a、ほかで 0）と、短い行の部分（`D.weight τ`。第 0 〜 k−1 行に共通）。`rowMainLength τ i = [i = 0]·（長い行の部分）+ [i < k]·（短い行の部分）` と読める定義に。名前は、主張の数学で（案を出してほしい）。
- **横に並べた費用を、名前の付いた補題にする**：`sum_rowSizeSum_le` の証明の中の一手 `h_firstRow`（`jetSize (columnCount τ 1 + weight τ) ≤ jetSize (columnCount τ 1) + jetSize (weight τ) + rowSizeBoxCost * (natB + offWeight)`）を、独立の補題に。docstring に、`natB + offWeight`（= b + ⌊a/x₁⌋）が何の費用か（第 0 行に、長い行と短い行一本を横に並べたことの費用。w(τ) ≤ b + ⌊a/x₁⌋ から）を書く。できれば、丸めない形（費用を `weight τ` で述べ、`weight τ ≤ natB + offWeight` は別に）で。
- `chainSize` の docstring にも、「長い行の部分 m·#Φ_a·s_∞(a) と、k 本の短い行の部分」と読めるように一言。

条件：`sum_rowSizeSum_le`、`rowSizeSlack` の主張は変えない（変える方がよいと見るなら、先に報告）。五つの主定理、Statements は不変。

### 候補 131：高さ・指数・余長を、存在を含む述語でなく、名指しした数と量で運ぶ（2026-12-02。人が決めた。送った。レーンは監視に任せる。高さ・ひねった格子・積公式を持つレーン D を勧める）

人の考え：「…以下」という述語（乗数や行列の存在を含む）で運んでいる数を、途中の段も含めて、本当の量で運びたい。出口の見かけだけを変えても仕方がない。調査は四つ（独立に二人ずつ）：`study/notes/findings-quantities-C-1.md`・`C-2.md`（定理 C の側）、`findings-quantities-AB-1.md`・`AB-2.md`（定理 A・B の側）。その前の調査 `findings-index-quantity-1.md`・`-2.md`。Lean の案（**コンパイルしていない。参考の材料**）は `study/drafts/quantities/{C1,C2,AB1,AB2}/` と `study/drafts/index-quantity/{1,2}/`。文書の論点は `study/notes/mainInequality.tex` の「高さと、積公式」の章。

**順番は、人が決めた：段 1 → 段 2。段 3 は、全部終わってから、やるかどうかを改めて検討する。**`HeightLe` の形は変えない、という保留は、この依頼で外す（変えるのでなく、無くす）。

**段 1：高さを無くす（定理 C の側）。**
- `HeightLe` を結論に持つ宣言（`Heights.lean` の外に 10〜11）を、三種類の主張に分ける。
  - **無限**：ひねらない名指しした数 $H$ について、$\forall\sigma$、$|\sigma H|\le e^{\alpha}$。ひねりも $\iota$ も出ない。
  - **局所**：一つの $\iota$ と、$\iota$ で良い一つのひねり $\vartheta$ について、$|\iota(\cdot)|_p\le p^{t_p}$。ひねりの族 $\theta$ は出ない。
  - **等式**：すべてのひねりで成り立つもの。
- 調査 C-2 の形を勧める：ひねりの関数 $F$（正規化した体積の逆数）を名指しする。$F(\vartheta)\,Z(\vartheta)=K$（$K$ は $\vartheta$ によらない）、$|\sigma F(1)|\le e^\alpha$、$|\iota F(\vartheta)|_p\le e^{\ell}$。$H\ne1$ の三か所（比較作用素の行列式、分母を払う数、試験形式の定数 $c_0$）は、どれも $H=F(1)$、$H y_\iota=F(\xi_\iota)$ の形（C-2 の 1 節）。比 $Z(1)/Z(\xi_\iota)$ は主張に出さない。
- 積公式の補題 `covolume_add_index_nonneg_of_signedIndexAtLe` は、一つの数 $W=F(1)\cdot\mathrm{Gram}(1)$ についての主張に（案は `C1/ProductFormulaLemma.lean`、`C2/ProductFormulaNamed.lean`）。`nonneg_of_norm_le_of_sum_mul_log_le` に直接渡す。代数性は今と同じ所（一つの素数で、$p$ の上のすべての $\iota$ について一様）から。**局所の仮定は「$p$ の上のすべての $\iota$ で、同じ上界」の形を保つ。**
- 素数についての和と、ひねりの族 $\theta$ は、定理 C（`integral_forms_long_of_signedIndexAtLe`）の証明の中で一度だけ。**定理 C の主張、主不等式、数は変えない。**
- 消える見込み：`HeightLe`、計算の補題 9、`neg_le_of_norm_map_le_mul_of_local_norm_le`、包み（`HasSmallRatios.height_le`、`heightLe_of_eq_zpow_mul`、private の `heightLe_det_liftCompression_div`）、$Z(1)$ で割った等式二つ。
- **先に報告すること**：(a) $F$ が、存在定理から取ったもの（短い行の基底、貼り合わせの格子、$c_0$）による所を、引数にするか定義にするか。(b) 宣言ごとの新しい主張の一覧。(c) 上限の量 $\sup_\sigma$、$\sup_{\iota\mid p}$ を定義として入れるかは、どちらでもよい（調査は二つとも「Lean の主張は $\forall$ のままが軽い」）。
- 量にしない：`ClearsProjection`・`DenominatorLe`、セルマーの長さの述語（調査の理由のとおり）。

**段 2：指数と余長を、小行列式の大きさで運ぶ（定理 A・B の側）。**順は、(ア) → 一般論と目標の座標 → (イ) → (オ) → (ウ)。
- **(ア) ひねりごとに運ぶ。**`integralVectors`（全部のひねりの共通部分 $\mathcal T_\iota$）をやめ、ひねり一つの格子 $\Theta_\vartheta^{-1}\Lambda_{\vartheta,\iota}$ で運ぶ。「全部のひねりに共通の行列」は、どこも使っていない。
- **量**：座標 $c$（線形。単射は仮定しない案が AB-2）で $\Lambda=c^{-1}(\mathcal O_\iota^J)$ と書ける格子について、族 $w$ の座標の行列の、小行列式の $\iota$ での大きさの最大 $N_c(w)$（と、すべての大きさの小行列式の最大 $\nu_c(w)$）。存在を含まない。最大はクラメルの公式で実現される。主張 B（有限生成でねじれなし ⇒ 自由）は要らない。
- **目標の側の座標**：「$\iota$ で整 ⟺ $p$ の上で整な類の代表での値の座標が整」。源の側の `range_sourceFormOfValues` の、指標つきの版。Lean に無い。**候補 129 の ②（類の上の関数との同型 `freeLevelEquiv`）と同じ所に置く。**
- **(イ) 小行列式で運ぶ。**規則：定数倍（等式）、ブロック $N(w\sqcup w')\le N(w)N(w')$、「送る」（$f(\Lambda_c\cap U)\subset\Lambda_{c'}$ なら $\nu_{c'}(fw)\le\nu_c(w)$）、グラム行列式 $|\iota\det\mathrm{Gram}|\le N_\iota N_{\bar\iota}$。**共役の素点 $\bar\iota$ でも、$\iota$ のために選んだひねり $\xi_\iota$ で測る。**レベルの素数 $p_N$ の段も同じ道具で（AB-2 の 3 節）。
- **(オ) 定理 A(b) の出口を三つに。**(i) 元についての主張（$S_p$ の元の持ち上げは、許されるどのひねりでも $p^{g_p}$ で割れる）、(ii) 源の余長（ひねりにも $\iota$ にもよらない一つの数）$\le$（許される損）×（次元）、(iii) 目標の指数 $N_{\iota,\vartheta}(y)\le p^{\#t\cdot\mathrm{colen}_p-n\,g_p}$。丸め（自然数 $l$、`localSourceColengthExponent` の床）は消える。
- **(ウ) 単因子の定理は、出口の主張まで。**切り詰めた余長 $\tau_m(A)=\sum_i\min(v(d_i),m)$（$[A\mid p^m\cdot1]$ の最大次の小行列式の付値の最小）で、`elementary_divisors_edgeHeckeOperator` と、その当てはめの出口を述べる。候補 126 の「丸めない出口 $c_{\mathrm{div}}+2Nc_0+\theta m$」と一緒に。
- 消える見込み：`IndexAtLe`、`SignedIndexAtLe`、`MapsIntoSubmoduleWithDetNormBound`、`integralVectors`、`indexAtLe_*`、`IsOntoUpToColength`（主張から）。
- 使われていない規則（`ColengthDvd.relLength_le`、`colengthExponent`、`colengthExponent_spec`、`IndexAtLe.mono`）は消す。
- **先に報告すること**：小行列式の一般論と座標の定義の署名、定理 A(b) の三つの主張、積公式の補題・定理 C・主不等式の仮定の新しい形。グラム行列式だけを出口にする道は不可（反例が AB-1 にある）。

**段 3（いまは行わない）：単因子の定理の証明の中（`colengthDvd_mul_mul_of_smul_top_le` と下の補題）から `ColengthDvd` を無くすか。**段 1・2 が済んでから、人と改めて検討する。それまで、`ColengthDvd` は証明の道具として残してよい。

定理 B の側（`IsNearIsometry`、`IsSpread`）は、存在を隠していないので、変えない。

条件：五つの主定理、Statements、`star_inequality`、定理 C の主張は不変。段ごとに印を打ってよい。候補 125（`Lattice` を解く。新しいフォルダの中身がこの依頼で変わる）、126、129 と向きを合わせる。

### 候補 132：上界（New/UpperBound）と下界（New/LowerBound）から D を外す。まず調査だけ（2026-12-02。人が決めた。送った。レーンと順番は監視に任せる）

人の方針（code-quality.md 7.2）：D が現れるのは、主不等式の最後の当てはめだけ。定理 A・C の中にも D が無いのが理想。良いひねり（候補 122）、ポアンカレ写像と定理 B（候補 123）は済んだ。残る本体が、上界と下界。

**いまは、書き換えない。調査と、署名の案の報告だけ。**書き換えは、報告を人が見てから、別に頼む。
- **表**：`UpperBound`・`LowerBound` の、外から使われる定理と、主な途中の定理について、D から実際に使っているもの（体、添字と符号、空間、レベルの素数と選んだ素点、型と重さ、ひねり、数とその間の不等式）を、宣言ごとに。道具は `study/tools/data_dependence.py`（候補 122 の時と同じ始め方）。主張が使うものと、証明だけが使うものを分ける。
- **束の案**：仮定を、主題と使う場所ごとの小さな束に分ける案（大きな一つの構造体にしない。定理は、要る束だけを受け取る）。一般の定理は、数学の対象と、名前の付いた関係についての主張にする（数の不等式の断片を並べた形にしない）。結論は変えない。
- **署名の案**：出口（定理 A(a) `span_setOf_normSqAt_projectedPoincare_le_eq_top`、定理 A(b) `signedIndexAtLe_projectedPoincare`、定理 C `integral_forms_long_of_signedIndexAtLe`、下界の三つの入力の出口）を、D を取らない形で述べた時の署名。D への当てはめを `New/MainInequality/Application` に置いた時の形。
- **何が妨げか**：持ち上げの列（$X_j$、$Y_j$）、形式の空間、レベルの定義が D を取っているために、上界・下界の定理が D を取らざるを得ない所の一覧。候補 127 の段 2（`AutomorphicForm`・`ThetaLift` の定義を、D でなく要る成分で）のどれが済めば、どこが外せるか。
- **順番の案も報告してほしい**：この書き換えを、候補 127 の段 2、候補 131（高さ・指数・余長を量で。定理 A(b)・定理 C・積公式の補題の主張が変わる）と、どの順で行うのが手戻りが少ないか。こちらの見立ては「131 の段 1・2 と、127 の段 2 の署名が決まってから、上界・下界の書き換え」。違う順がよければ、理由を付けて。
- 候補 129 の（甲）（下界が「目標 ≠ 0」を仮定として受け取る形）も、この書き換えと一緒に行う予定。表に入れる。

その後の予定（知らせ。まだ頼まない）：上界・下界から D が外れたら、手つかずの三つ（`Setting`、`NumberTheory`、`YoungDiagram`）を調べて、`Data` と数の条件を、どこに何を残すかを決める。

### 二つの案への返事（2026-12-02。印 snap-20261202-11 の LATTICE_LAYOUT_D.md、ELEMDIV_LAYOUT_E.md。行き先は人が前に決めたとおりなので、進めてよい、と返した。フォルダの名前だけ、人の返事待ち）

**D（候補 125-0）。**
- ファイルごとの行き先の表は承認（人が前に決めた行き先と同じ）。`Heights` の中の分け方（`TwistedLattice/{Basic, Index, Covolume}`、`PrimePadicIso`、`Basic`、`ModulusPowers`、`ProductFormula`、`Colength`）も、それでよい。ただし、候補 131 で `HeightLe`・`IndexAtLe`・`SignedIndexAtLe`・`integralVectors` は無くなる見込みなので、`Basic`（高さの計算）・`ModulusPowers`・`Index` を丁寧に整える手間は省いてよい。
- 集める宣言：`Selmer.sum_padicValNat_mul_log_le` → `Heights/ProductFormula` は承認（名前空間 `Selmer` は外す）。private の `sum_mul_log_le_of_weighted_add`、`sum_half_pow_mul_log_le` は、そのまま。`heightLe_*` の系は動かさない（131 の段 1 で無くなる）。
- 第一層の名前：**`New/ProductFormula` に確定（人が決めた。2026-12-02。送った）。**131 の段 1 の後は「高さ」の述語が無くなり、このフォルダの出口は積公式の補題そのものだから。フォルダの中の、有理数の積公式のファイルは、名前が重ならないように（例：一番上の `ProductFormula.lean` が出口＝共体積と指数の下界、有理数の積公式とノルムで局所の評価をまとめる補題は `RationalProductFormula.lean`）。
- `PrimePadicIso` と `PadicPlace` の二つの型：いまは統合しない。同じ合成を二通りに持っていることは、後の問いとして記録。
- 名前空間 `Filling`・`Seesaw`・`FrobeniusCycle` の付け替えは、後で。

**E（候補 126-2）。**
- 承認：`ParahoricCosets`・`RootSubgroups`・`FlagCount`・`HeckeEdges` を `New/ElementaryDivisors/General/` に。宣言名と署名は維持。D は三つを先に移してよい。`HeckeEdges` は候補 127 の受け渡しで。
- 一般の代数 140 宣言の残りの行き先は、124-2 の後の追記を待つ。

### 候補 132 への追加：`Setting` を、最後の当てはめ以外で読まない。大きさの比べの一覧（2026-12-02。人が決めた。送った）

人の目標：`New/Setting` を読むのは、`Setting` 自身と、最後に主不等式を出す所だけ。途中の不等式は、「この仮定のもとで、こうなる」という形か、定数を使わない形（誤差を式のまま運ぶ）。決まりは `code-quality.md` 7.2 に書き足した。古い文書 `study/notes/mainproof.tex` の「検討：不等式の議論と、パラメータの整理」の章（`\label{ch:estimates}`）の論点の続き。

障害は四つ（`study/notes/findings-setting-numbertheory-structure.md`、`findings-youngdiagram-structure.md`）：(1) 定義が D を取る（候補 127 の段 2）、(2) **大きさの比べの仕組み**、(3) 成分の結び付き（`TameChar` の「M·N と素」、`log_N_mem` の窓、派生の量 `errorUnit`・`jetSize`・`constantBound`）、(4) P（体の塔）。(2) は、まだ何も頼んでいない。

**候補 132 の調査（書き換えない）に、次を足す。**
- **比べの一覧**。`le_of_hasLogBound`・`lt_of_hasLogBound` の類を使う所（調査の集計で 374 か所、直接使う宣言 205。下界 54、数論 39、BesselPoincare 38、ヤング図形 15、保型形式 15、持ち上げ 14、上界 12 ほか）のそれぞれについて：(a) 両辺の式、(b) D の尺度の条件 S1〜S5（と `towerExp_le` など）のうち、**実際に要るもの**。いまは、五つを全部まとめて grind に渡しているので、依存からは分からない。条件を減らして試す実験が要る（Lean を動かす。レーンにしかできない）。全部が重ければ、まず上界と下界の出口の道筋の上の比べから。
- **比べの分類**。それぞれが、(ア) 誤差を丸めずに式のまま結論へ運べば要らなくなる比べか、(イ) 途中で本当に要る比べ（符号、正であること、ある項がほかの項を吸収すること、など。定理の仮定として残る）か。
- **仕組みの形**。`HasLogBound` が D を引数に取るのを、尺度の束（x、x₁、b と条件）だけを取る形にできるか。最後の当てはめでだけ使う形にした時、何が要るか。
- 束の案（候補 132 の本文）は、この観点を入れて：尺度の束を「ほとんどの定理が受け取る」形にしない。尺度と条件を受け取るのは、最後の当てはめだけ、を目標に。

こちらでも並行して、読むだけの下調べを二つ行っている：定理 A(a) の道筋で、比べが (ア)・(イ) のどちらかを証明を読んで分ける。P を取る宣言が、どの一般性（一般の CM 体／虚二次体と CM 曲線／虚二次体とその上の円分体／P の条件そのもの）で足りるかの表。結果は知らせる。

### 候補 133：P の条件と「5040 乗根」を、使い道の見える形に。余りの因子を確かめる（2026-12-02。人が決めた。送った。まず実験と報告。レーンは監視に任せる）

調べたこと（`study/notes/findings-parameters-generality.md` の 1.3 節と、末尾の追記。読むだけの調査で、実験はしていない）：
- **5040**（類 `HasPrimitiveRoot5040`、`Lib/General/NumberTheory/NumberFieldEmbeddings.lean:130`。`WeilData` が継承）。$5040 = 7! = 2^4\cdot3^2\cdot5\cdot7$。類を直接開く 20 か所で、取り出しているのは位数 4、7、3 の根だけ（`divisorRoot ζ n` の $n$ は 4、7、3）：
  - 位数 4：$i$（$i^2 = -1$、$\bar i = -i$）。`fourthRoot_spec`。
  - 位数 7：$\omega = -(\eta + \eta^2 + \eta^4)$（$\omega + \bar\omega = 1$、$\omega\bar\omega = 2$）。`quadraticPeriod_spec`。$2$ の上の素点が共役で固定されない。
  - $i$ と $\omega$：$y = i\omega$ は $y - \bar y$ が単数（`skewUnitGenerator_spec`）。$E/E^+$ が有限素点で不分岐（注釈の言う「安定に不分岐」）。共役で固定される素点のノルムは $r^2$、$r \equiv 3 \pmod 4$。
  - 位数 3：`FinPlace.four_le_q`（剰余体の元が 4 個以上）の一か所。
  - ほかに、次数 $\ge 3$（`CMExtensions`）。
  - 位数 5、9、16 の根を取り出す所は、見つからなかった。**$84 = 4\cdot3\cdot7$ 乗根で足りる見込み**（開いた先の補題の中は追っていないので、見込み）。
- **18480** $= 2^4\cdot3\cdot5\cdot7\cdot11$（`Parameters.dvd_q₀`）。因子 **11** は `thirteen_le_of_chiK_ne_one`（分解しない素数は 13 以上）だけが使い、その使い手が要るのは $p \ge 3$、$p \ge 5$ に見える（`a_pow_four_le_pow_pow`、`padicValNat_factorial_add_add_le` は `3 ≤ p`、`leastValLE_six_of_isCouplingFamily` は `2 < p`、`five_le_P`）。因子 **5** は、5040 のため（上が正しければ不要）と、`not_q₂_dvd_mul_pow_mul`（$\ell$ と違う素数 2 か 5 の冪が $q_2$ を割る）、`CrystallineDefectData`（7 より小さい素数は $q_0$ を割る）。

**依頼（まず実験と報告。主張・定義を変える前に、結果を知らせる）。**
1. **実験**：次が Lean で通るかを確かめる（作業用の枝で。本体には入れない）。
   - `HasPrimitiveRoot5040` の 5040 を 84 に替える。通らなければ、どこが、どの位数を使うか。
   - `Parameters.dvd_q₀` の 18480 から 11 を外す（1680）。`thirteen_le_of_chiK_ne_one` を、使い手が要る形（$p \ge 5$ など）に替えて。
   - 5 も外せるか（5040 → 84 と合わせて、$q_0$ の条件を $2^4\cdot3\cdot7 = 336$ の倍数に）。外せなければ、5 を本当に使う所。
2. **形の案**（報告）：一つの条件「原始 5040 乗根を含む」を、使い道の見える仮定に分けられるか。例：「$i$ がある（$i^2 = -1$、$\bar i = -i$）」「$\omega$ がある（$\omega + \bar\omega = 1$、$\omega\bar\omega = 2$）」「$E/E^+$ が有限素点で不分岐」「剰余体の元が 4 個以上」。定理ごとに、要るものだけを取る（`code-quality.md` 7.2 の、体の一般性の段）。まとめた類を残すなら、名前を主張の数学で（7.5。`HasPrimitiveRoot5040` は、作り方の名前）。
3. P の三つの条件を、役目ごとに名前の付いた性質にする案（調査の 6 節の束：「$q$ の素因子は $K$ で分解」「$d \nmid q$」「$d$ の冪が $q_0$ を法として $-1$ にならない」「$d \equiv 7 \pmod 8$」）。P を作るのは `OneSidedBound` の当てはめだけ、を目標に。

**注意。** `HasPrimitiveRoot5040` は Lib にあり、Lib の中で広く使われている（約 40 ファイル）。Lib に手を入れてよいか、どこまでかは、報告を見て人が決める。実験は Lib を触ってよいが、本体への変更は、返事の後で。五つの主定理と Statements は不変（`Main`・`Criterion`・`OneSidedBound` が $q_0 = 18480q$ と取っている所に響くなら、それも報告）。

### 五つの報告への返事（2026-12-02。人が見て決めた。印 snap-20261202-12 の QUANTITIES_C_D.md、QUANTITIES_AB_D.md、DATA_FREE_AC_A.md、THETAFUNCTION_LAYOUT_B.md、ELEMDIV_LAYOUT_E.md。送った）

**D（候補 131。署名の案）。二つとも承認。進めてよい。**
- 段 1（`QUANTITIES_C_D.md`）：正規化した逆体積 $F$ を式で定め、等式・無限・局所の三種類の主張に分ける。$F$ が依る材料（短い行の基底、貼り合わせの格子、比較作用素 $U$、真空の点 $y$、試験形式の係数 $c_0$、空の行の対、鎖の指数 $e$）は、新しく「選ぶ」定義を作らず、引数で受け取る。上限の量は定義せず、$\forall\sigma$・$\forall\iota$ のまま。定理 C の主張・主不等式・数は不変。`norm_padic_normalizedMainPairReciprocal_le` の仮定 `h_test`（試験形式の存在）は、報告のとおり、局所の補題を直接使って省けるなら省く。
- 段 2（`QUANTITIES_AB_D.md`）：小行列式の大きさ `maximalMinorNorm`・`allMinorNorm`、座標は線形写像（単射を仮定しない）、`colengthNorm`、定理 A(b) の三つの出口、切り詰めた余長 `truncatedColength`、定理 C の入口。担当の割り振り（D／C の目標の座標＝129 の ②／E の定理 A(b)・単因子の出口）は、監視に任せる。
- 段 1 の主張には、いまの丸めた定数（$x^{33} + 8f$、$3fmb\log^2 b$、$fmb/k + 3x^{34}$）と D が残る。今回の範囲ではない（候補 132 の書き換えで）。足さなくてよい。

**A（候補 132。調査）。順番の案と、束の方向は承認。二点を出し直し。**
- 承認：手戻りの少ない順（131 の段 1・2 と 127 の段 2 の型を並行して確定 → 一般の空間・レベル・持ち上げ → 書き換えは A(a)、A(b)、下界の三つの入力、C の順 → 当てはめを `New/MainInequality/Application` で確かめる）。束は小さく分け、大きな構造体を作らない。
- **出し直し 1：定理 A(a) の署名。**案は「短い形式が張る（`ShortIntegralWeylSpans`）」と「像のノルムは源のノルムの K 倍以下（`ControlsProjectedNormSq`）」を仮定して、結論を出す形。これは仮定を並べれば出る包み直しで、`code-quality.md` 7.2 の「D を外す時の形」(3)（仮定に中身が全部入っている補題を、出口にしない）に当たる。知りたいのは、**その仮定を示す本当の中身の定理**（シーソー恒等式、合成持ち上げの大きさの評価、制限、図形の大きさ、短い形式が張ること）を、D なしで、どんな対象と束を取って述べるか。A(b)・下界の三つの入力・C についても、同じ見方で：一般の定理の仮定が、その定理の中身の全部になっていないか。
- **出し直し 2：大きさの比べの一覧。**「候補 132 への追加」で頼んだもの（比べを使う所ごとの、両辺の式と、S1〜S5 のうち実際に要る条件。条件を減らして試す実験。比べの分類。`HasLogBound` を尺度の束だけで動く形にする案）が、印 12 の `DATA_FREE_AC_A.md` には入っていなかった。別の文書にあるなら、場所を。材料は `study/notes/findings-comparisons-theoremAa.md`（定理 A(a) の道筋は 27 か所。主な定理には無い。残る仮定は九個の関係）。全部が重ければ、上界の出口の道筋から。

**B（候補 128-3）。**
- 二次体の素点の算術 → `New/NumberTheory/Fields/QuadraticPrimeValuations`：承認。
- 円分体のタイトフレーム → `New/NumberTheory/Fields/CyclotomicFrames`（有限像とトレースを先に分け、周期を使う部分は ThetaFunction に残す）：承認。
- **一般の冪級数は、いまは Lib へ出さない。**`ThetaFunction/General` に置いたまま。Lib をどう扱うかは、候補 133 の報告が戻った時に、人がまとめて決める。`norm_adeleExtension_le_one_iff` を NumberTheory の有限アデールの近くへ、は承認。

**E（候補 126-2 と、フォルダの名前）。**
- 重さつきの多項式フィルター → `New/NumberTheory/Polynomials/`：承認。レビのシューア代数と不変な線形形式 → `New/LinearAlgebra/LeviSchur/`：承認。ブロック行列 → `New/LinearAlgebra/BlockMatrices.lean`：承認。
- 交錯する座標の錐と、層の体積 → **`New/LinearAlgebra/InterlacingGeometry/`**（YoungDiagram の下ではなく。`study/notes/findings-youngdiagram-structure.md` の評価：図形が出てこないので主題として弱い。YoungDiagram は、これから分け直す）。
- フォルダの名前は **`New/HeckeColength` に決める。ただし、付け替えは候補 131 の段 2（単因子の出口を、切り詰めた余長で述べ直す）の後。**それまでは `New/ElementaryDivisors` のまま。
- 混ざったファイルの追加の候補、`FrobeniusCycle` だけの事実は、報告のとおり、切れ目を確かめてから。

### 三つの報告への返事（2026-12-02。人が見て決めた。印 snap-20261202-13 の THETALIFT_GENERAL_C.md、DATA_FREE_AC_A.md（出し直し）と COMPARISONS_A.tsv、PARAMETERS_B.md。送った）

**C（候補 127 の段 2）。承認。進めてよい。**
- 定義は、D でなく、要るもの（体・添字・符号／選んだ素点の族・剰余群の部分群と指標／空間・重さ・レベル・指標）を引数に取る。すでにある一般の形（`stdSpace`、`signedSpace`、`levelOf`、`LevelPlaces`、`levelSpace`、`AlgForm`、`FormKernel.ofHC` ほか）を使い、同じ式を別名で作り直さない。大きな構造体を作らない。D からの当てはめは、最後の層に。
- ラリスの公式を、一つの降下の対についての定理に（`DescentPair.adjoint_thetaLiftAtPrincipalLevel_comp_eq` の案）。ひねりによらない実の因子と、有限の因子への分解は、使う側に。
- 上の列：`IsChainDatum`・`IsWeakChainDatum` は、係数の実際の上界を引数に取る（既定値の $\exp(x^{60})$、$M^{3fmn_m^2}$ を外す）。下の列、球ヘッケ環と固有系、良い形式の重複度、分岐した源の形式も、報告のとおり。
- 体だけを渡せる候補は、報告の順（中央作用、ワイル係数、体積因子、分裂素点）で。
- 丸めを出どころの式で運ぶ表（9 か所）も、進めてよい。$\pm4f$ と $N^{mfb}$ が丸めであること（報告の「出どころ」の節）は、文書に書く。
- 使われていない宣言の削除は、報告のとおり、外して利用側のビルドで確かめてから。
- 型の照合で案どおりにいかない所が出たら、報告。候補 131 の段 2 の「目標の側の座標」、候補 132 の設計と、型を合わせる。

**A（候補 132。出し直し）。設計は承認。書き換えは、まだ始めない。**
- 定理 A(a) の五つ（シーソー、核ごとの評価から合成へ、最後の段の制限と射影、行の長さから jet の指数へ、短い整な形式が張ること）、A(b)・下界の三つの入力・C の見直し、比べの一覧（425 適用。`COMPARISONS_A.tsv`）、`HasLogBound` を尺度の束だけで動かす案（`Scales`・`ScaleInequalities`）を、受け取った。
- **書き換えの本体は、候補 127 の段 2 と、候補 131 の後**（報告の「実施順」のとおり）。
- **先にできる二つ（行の長さの数え上げ＝YoungDiagram、比べの仕組みを D なしに＝Setting）も、いまは待つ。**人が決めた順：一番下の三つのフォルダ（Setting・NumberTheory・YoungDiagram）は、D を外す作業と、途中のフォルダの整理が終わってから。
- 一つ確かめたい点（急がない）：分類の「本当に要る」296 のうち、BesselPoincare の 129 適用のように、もともと D への当てはめの層にあるものは、途中の定理の仮定にはならないはず。「途中の定理に仮定として残るもの」の数を、当てはめの層の分と分けて。

**B（候補 133）。**
- 実験の結果を受け取った：5040 → 84 は失敗（`IsSplitPrimeToDisc.exists_place_above_ne` が、位数 63 と 80 の根を使う。分解する素点の上に素点が三つ以上要る）。18480 → 1680 は主不等式まで成功。5 は外せない（`CrystallineDefectData` が、導手を割らない素数は 7 以上、を使う）。
- **11 を外す：実施してよい。**`Parameters.dvd_q₀` を `1680 ∣ q₀` に。`thirteen_le_of_chiK_ne_one` は、使う側が要る形（`5 ≤ p` など）に。`OneSidedBound` は、いまの $q_0 = 18480q$ のまま、`1680 ∣ 18480` でつなぐ。五つの主定理と Statements は不変。
- **5 は残す。**素数 5 の場合の新しい証明は、いまは書かない。
- **5040 の仮定を、使い道の見える仮定に分ける件（133-2）と、P の条件を役目ごとの性質にする件（133-3）は、いまは実施しない。**Lib に関わるので、Lib の下調べ（こちらで走らせている）の結果と合わせて、人が決める。署名の案は受け取った（補助の素点の個数の条件を、根から分ける形は、よいと見ている）。

### 候補 134：`WeilData` と「5040 乗根」。ヴェイユ表現の構成が、実際にどの根を使うか（2026-12-03。人が決めた。送った。読むだけの調査。レーンは監視に任せる。候補 133 を持ったレーン B を勧める）

**きっかけ。** Lib の下調べ（`study/notes/findings-lib-automorphic-structure.md` 7 節、`findings-lib-galois-structure.md` 7 節、`findings-lib-general-structure.md` 7 節）で、5040 の仮定の広がりが分かった。

- `WeilData extends HasPrimitiveRoot5040 E, SplittingChar E`（`Lib/Weil/Construction/WeilData.lean:63`）。`WeilData` を取るファイルは Weil 48、SiegelWeil 20、Adelic 2。
- 5040 を直接書くファイルは Adelic 12、Weil 6、SiegelWeil 5、GaloisRep 13、Shimura 3、General と ClassField で 9。`IsStep`、`CMFieldWithRoot5040` の中にもある。
- 使い道は候補 133 の報告のとおり四つ：位数 4 の根、位数 7 の根、位数 3 の根、分解する素点の上の素点が三つ以上（位数 63 と 80）。

分からないのは、**ヴェイユ表現の構成そのもの（`adelicHeisenberg`、有限の乗数、コサイクル、真空）が根を使うのか、`WeilData` に束ねてあるので仮定が付いて回るだけなのか**。

**頼むこと（読むだけ。本体は変えない。実験の枝でビルドするのは構わない）。**

1. `WeilData` を取る宣言を、「根の仮定を実際に使う（証明の中で `HasPrimitiveRoot5040` の欄か、それを使う補題に届く）」と「取るだけ」に分けた表。使う側は、どの位数の根を、何のために使うか。
2. `WeilData` を、根の仮定を含まない束（$\jmath$、イデール $\alpha$、分解指標）と、根の仮定とに分けたとき、ヴェイユ表現の構成（`Weil/HeisenbergRepresentation`、`Weil/Construction`）が根なしで通るか。実験できるなら、一番下のファイルで試した結果。
3. 5040 を直接書く約 50 ファイルについても同じ表（位数ごと、使い道ごと）。候補 133 の報告（`PARAMETERS_B.md`）にあるものは、引くだけでよい。
4. 分けるときの署名の案と、書き換えの大きさの見積もり（触るファイルの数、順番）。まとめた類を残すなら、名前は主張の数学で（`code-quality.md` 7.5）。

**注意。** 書き換えは、報告を見て人が決める。五つの主定理と Statements は不変。

### 候補 135：Lib の、名前と使い手が合わない部品を動かす。段 1（どのレーンの作業とも離れている所だけ。置き場所の移動、中身は変えない）（2026-12-03。人が決めた。送った。レーンは監視に任せる）

**きっかけ。** Lib の下調べ 3 本（`study/notes/findings-lib-{automorphic,galois,general}-structure.md`）。Lib の 12 フォルダが一つの輪になっているのは、下の部品が上のフォルダに紛れているため。3 本が別々に、同じ移動を指した。人の方針：Lib と New は将来は区別しない。主題と、どこで使われるか（広く使われる／特定の主題だけ）で並べる。いきなり全部はやらない。

**頼むこと。置き場所の移動だけ（ファイルの移動、宣言の移動、import の付け替え）。主張も証明も名前も変えない。**名前空間もいまは変えない。

1. **ヒルベルト 90 を土台へ。** `Lib/GaloisRep/Hilbert90` を、`Adelic` より下へ（使うのは General だけ、のはず）。`IsTameAtLevel`（`LocalGL/Iwahori/ParahoricStructure.lean:65`）と `IsProfiniteRing`（`GaloisRep/BaseChange/Defs.lean:50`）を一緒に。`unitary_hilbert90_at_level` は `U.mapEnd` を使うので、ユニタリ群の側へ。
2. **有限体上の GL の指標を土台へ。** `Lib/LocalGL/Green`、`Shintani` を、`Adelic` より下へ（`Adelic/TraceFormula/CuspidalType`、New の YoungDiagram・AutomorphicForm・ThetaLift・BesselPoincare が使う）。
3. **行列の多項式環を線形代数へ。** `Adelic/Hecke/{WeightsAndPolynomials,MatrixWeightsAndSubstitutions}`（GLn が 549 辺で使う）。
4. **紛れている小さな部品を下ろす。**
   - `Modulus`（`Weil/DualPair/Defs`。ClassField が使う）と、`WeilData` の算術の部分を、数体とアデールの層へ。
   - `Weil/Unramified/HeckeGL`（$GL_n(\mathcal O_w)$ の局所ヘッケ）を LocalGL へ。
   - `Weil/HeisenbergRepresentation/HeisenbergModel` にある ℂ の一般の instance、`coe_fourierChar_eq_exp`、`Variety.frameCoords` を、それぞれの土台へ。
   - `Adelic/FiniteAdeles/AdditiveCharacter` にある $U(n)$ の位相の instance をユニタリ群の側へ。
   - `Space.Splitting`（`Weil/MixedModel/IsotropicSplitting` の前半。エルミート空間の Witt 分解）を Adelic のエルミート空間へ。
   - `Cohomology/Etale/PadicTestAlgebras` の `OC`、`tiltMap` を周期環へ。
   - `AdelicTorsion`、`classLattice`、`numberedRoots`、`classAut_eq_bot`（Shimura にあって、Adelic と New が使う約 20 宣言）を Adelic へ。
   - `ClassField/GaloisCohomology/ContinuousCocycles` にある局所体の語彙 16 宣言を、ガロア群と素点の側へ。
5. **類体論の本体から、上の主題のための部分を出す。**`ClassField/Avatar`（と Grunwald の後半の `IsStepOfLocalChar` の 14 宣言）を GaloisRep の存在の層の上へ。`ClassField/LocalDuality/CrystallineDuality` を PadicHodge のキシン加群の側へ。`ClassField/HeckeCharacter/{TameModulus,SplitTameCharacters,SplittingCharacters}`（名前空間 `Exchange`）を Weil の上へ。
6. **GLn を二つに。** 代数の部分（Basic、MinorBasis、SchurMatrix、WeylKernel、GramMatrix、TensorModel、LeadingRows）と、ユニタリ群の上の部分（Polarisation、SchurOrthogonality）。間に `DiscreteSeries/Haar`。

**材料。** 下調べの配置の案と、動かす宣言の一覧が `study/drafts/lib-layout/{galois,general,automorphic}/` にある（`layout3.json`＋`split2.tsv`、`plan5.json`＋`split5.tsv`、`plan_clusters3.json`＋`split_clusters4.tsv`、`plan3.json`＋`split3.tsv`）。`layout_check_lib.py` は `study/tools/layout_check.py` を Lib にも規則が当たるようにした写し。**どれも依存のデータの上で逆向きの辺を数えただけで、Lean では試していない。**3 本の案は別々に作ったので、同じ宣言の行き先が食い違う所がありうる。数学として自然な置き場所かは、一つずつは見ていない（特に、機械的に足した FlatBaseChange の 16 宣言と AdelicTorsion の 20 宣言）。食い違いと、不自然な所は、こちらの案に従わずに判断して、報告に書いてほしい。

**今回は触らない所。**

- 一つの主題だけが使う大きな塊（交換の約 520、ポアンカレ写像の約 970、テータ関数の約 900、`General/Geometry`）を主題へ寄せるのは、段 2。候補 127、128、131 の報告の後で、主題ごとに頼む。
- Lib と New の同じ主題を一つのフォルダに合わせるのは、段 3。フォルダの名前は、その時に人が決める。
- `New/Setting`、`New/NumberTheory`、`New/YoungDiagram` は、まだ触らない（置き場所だけの移動も）。
- 使われていない宣言の削除（この段の取り込みの後）と、Mathlib への寄せ（候補 136）は、別。

**報告。** 動かしたもの、案と変えた所と理由、Lib のフォルダの間の依存がどうなったか（輪が残るなら、残る辺）、ビルドの時間の変化。フォルダの名前を新しく作る所（土台の置き場所）は、仮の名前でよいので、作る前に案を報告してほしい。五つの主定理と Statements は不変。

**段 1 が取り込まれた後に頼む予定：使われていない宣言の削除。**候補の一覧は `study/notes/lib-unused-candidates.tsv`（237 宣言。下調べ 3 本の合計。自動生成の名前、simp・ext の補題、instance、構造体の欄は除いてある）。データに出ない使われ方（dsimp が使う rfl の補題、`@[simps]`、`to_additive`）を見落としている可能性があるので、消してビルドで確かめる形にする。注釈で主結果とされているのに使われていないもの（`PadicHodge/KummerCharts/Bicommutant` の $S[E/p]$ の閉包、`Kisin/RadiusLemma`、`HeckeCharacter/SplittingCharacters` の言い換えの理論）は、消す前に人が見る。

### 候補 136：Mathlib と二重になっている定義。まず調査だけ（2026-12-03。人が決めた。送った。本体は変えない。レーンは監視に任せる）

**きっかけ。** Lib の下調べ 3 本の 5 節。人の方針：Mathlib にあるものは Mathlib を使う。Mathlib の版を上げてもよい。

**調べる定義。**

| 自前 | Mathlib | 下調べの見立て |
|---|---|---|
| `instance : SMulCommClass ℂ ℝ ℂ := inferInstance`（`HeisenbergModel.lean:61`）ほか、`:= inferInstance` の写し | 推論で出る | 小さい。速さのための写しは残す |
| `valRingCp`（General）、`OC`（`Cohomology/Etale/PadicTestAlgebras.lean:68`） | `PadicComplexInt` | 注釈が「同じ元」と書く |
| `newtonPoly`、`Lift.Chart.weierstrassRemainder`、`LongExactSeq` と四・五の補題、`Selmer.gaussVal`、`eval_derivative_nodal`、`frobPow`、`IsSqZeroExt` | Newton の恒等式、`IsWeierstrassDivisionAt`、`ComposableArrows`、`Polynomial.gaussNorm`、`Lagrange.…`、`iterateFrobenius`、`TrivSqZeroExt` | 中くらい |
| `BdRPlus` | `BDeRhamPlus` | 同型かは Lean で未確認 |
| `decompGroup`、`inertiaGroup`、`IsFrob`、`IsProGalois` と無限ガロアの対応 | `ValuationSubring.decompositionSubgroup`・`inertiaSubgroup`、`AlgHom.IsArithFrobAt`、`InfiniteGalois` | 大きい。自前は抽象の群 Γ の上 |
| `Z1`・`Z2`・`H2`・`DiscreteModule`、連続のヒルベルト 90、シャピロ | `ContinuousCohomology`、`groupCohomology` | 大きい。Mathlib の低次の道具が薄い |
| `IsProfiniteRing`（hyperfilter で定義） | compact＋totally disconnected、`ProfiniteGrp` | 定義の形が独特 |
| `𝔸 E := (InfinitePlace E → ℂ) × 𝔸f E`、`ideleAbs` | `NumberField.AdeleRing`、`IdeleGroup` | 一番大きい |
| `U J`、`haarU`、`IsCutoff` と商の測度 | `Matrix.unitaryGroup`（$J = 1$ だけ）、`haar`、`IsFundamentalDomain` | Mathlib の側が足りない |
| CM の形式群（`Lib/CM/FormalGroup`） | `RingTheory/FormalGroup` | 未調査 |
| コーシー・ビネ、アダマールの不等式、$\det e^M = e^{\mathrm{tr} M}$、付値の対の上のスミス形 | grep では見当たらない | 版を上げると在るかもしれない |

**頼むこと（読むだけ。実験の枝は構わない）。**定義ごとに次を報告。

1. Mathlib のものと同じか（同値・同型を示せるか。示せるなら、その大きさの見積もり）。Mathlib の側に足りないもの。
2. 使い手の数（直接と、閉包）。置き換えるときに触るファイルの数。
3. Mathlib の版を上げると増えるもの（いまの版と最新の版の差）。版を上げること自体の手間の見積もり。
4. 置き換える順番の案。小さいものから。置き換えない方がよいもの（Mathlib の形では証明が重くなる、など）は、理由と一緒に。

**注意。** 書き換えは、報告を見て、人が一つずつ決める。下調べの見立ては、名前と定義の行を grep で照らしただけで、補題の主張の同値までは確かめていない。

### 候補 137：`New/Setting`・`New/NumberTheory`・`New/YoungDiagram` の中を主題ごとに分ける（置き場所だけ）。中身の書き換えは、設計の案だけ（2026-12-03。人が決めた。送った。レーンと順番は監視に任せる）

**これまでの「この三つは、まだ触らない」は、置き場所だけの移動については外す。**中身の書き換え（定義から D を外すなど）は、まだ実施しない。

**向かう先（人と相談中の方向。名前と細部は未定。朝に、Lib と New を通した対応表の案をこちらで作って見せる）。**

- D が途中の定理から外れると、`Setting` を読むのは最後の当てはめだけになる（`code-quality.md` 7.2）。その時 `Setting` は、依存の順で一番下でなく一番上（主不等式の当てはめの隣）に来る。中身は、D の定義、D から束を作る射影、D の存在。P（体の塔）は `Setting` から出して、体の算術へ。
- `NumberTheory` は、フォルダとしては無くす。一般の部分は数体と素点の土台と線形代数へ（Lib の General と合わせる）。体の算術は「虚二次体と、その上の円分体」の主題へ。レベルは保型形式のレベルへ。ひねりと指標はひねりの主題へ。素数の和・損失・印を付けた素点は、主不等式の量として一つの主題へ。零点・素数定理・D の存在は、主不等式の後の側へ（Lib の素数定理と合わせる）。
- `YoungDiagram` は、一般の部分を外へ（急なパラメータと中心の系は離散系列、有限体上の GL の型は有限体上の GL の指標、一般の図形の勘定と行列の成分の多項式はシューア加群の側）。D の部分（添字と符号、重さ、図形の大きさ、二つのグリッド）は、「持ち上げの塔の添字と重さ」の一つの主題として残し、四種類の空間（X、Y、W、V）の添字と重さをここへ集める。
- 束（体、階数、重さ、長い行、レベル、尺度、b 素点）は、一か所にまとめず、それぞれの主題に置く（一か所にまとめると、新しい `Setting` になる）。尺度と大きさの仕組みは、最後の当てはめの側。

**頼むこと 1（実施してよい。置き場所だけ。主張・証明・名前・名前空間は変えない）。**下調べの配置の案のとおり、三つのフォルダの中を主題ごとのサブフォルダに分ける。フォルダごと行き先へ動かすのは後なので、いまは三つのフォルダの中で分ければよい。

- `Setting` と `NumberTheory`：`study/notes/findings-setting-numbertheory-structure.md` の 7 節。案と、動かす 49 宣言の一覧は `study/drafts/bottom-layout/setting-numbertheory/`（`layout-sn2.json`、`split-sn-out.tsv`）。サブフォルダは General、Zeros、Field、Places、Levels/LevelM、Levels/LevelN、Twists、Sizes、PrimeSums、Marked、DataExistence。
- `YoungDiagram`：`study/notes/findings-youngdiagram-structure.md` の 6 節。案と、動かす 43 宣言の一覧は `study/drafts/bottom-layout/youngdiagram/`（`layout-yd.json`、`split-yd.tsv`）。サブフォルダは General、Parameters、FiniteGL、Indices、Weights、Sizes、Grids。
- 外へ出すもの：`IsSteep` と補題 → `New/DiscreteSeries`。`chosenGL`・`e₀` の系 6 → AutomorphicForm（`goodIdempotentAbove` の隣）。`CMConstants` → ThetaFunction。`vacuumRoot` → ThetaFunction。`liftChar` の類と `LevelPrimeCharacters` → ThetaLift。`targetParameter` の 3 宣言 → YoungDiagram。
- 上から降ろすもの（YoungDiagram の報告の 5.2 節の表）は、候補 127 の段 2、131 とぶつからないものだけ。ぶつかるものは飛ばして、報告に書く。
- Lib の下調べが「下ろすべき」と挙げた `IsSplitLevel`、`IsSplitSquarefree`、`spaceChar_mul_spaceChar_eq_iff` は、Levels/LevelN と Twists の中で、D も P も取らないファイルに分けておく（Lib と合わせるのは後）。

どの案も、依存のデータの上で逆向きの辺を数えただけで、Lean では試していない。案の印は snap-20261202-12 なので、その後の移動（候補 125〜128）で場所が変わったものは、いまの場所に読み替えてほしい。不自然な所は、案に従わずに判断して、報告に書く。

**頼むこと 2（設計の案だけ。本体は変えない。実験の枝は構わない）。**

1. **束の署名。**階数（$k, t, m$ と偶奇）、重さ（$\Phi$、$\kappa$、$\Delta/2$）、長い行（$\Phi_a$、$a$）、レベル（M の側と N の側。`TameChar` の `coprime` を二つに分けられるか）、体（P と $s$）、b 素点、尺度。候補 127 の段 2、131、132 の、その時点の形と合うように。束にせず、引数と仮定で取る方がよい所は、そう書く。
2. **`YoungDiagram` の定義を、D でなく束（または数と関数）で書く形。**報告の 4 節の表が出発点。大きさの不等式は、使う定理の仮定に置く。
3. **P を、体の束（虚二次体と、その上の円分体）にする形。**候補 133 の報告（`PARAMETERS_B.md`）と合わせる。
4. **D の存在を、束ごとの段に分ける形**（階数 → 尺度 → b 素点・レベル M → レベル N。`log_N_mem` の窓の扱い）。
5. **「ℂ ≅ ℚ̄_p」の定義が三つある件**（Lib の `PadicIso`・`PadicPlace`、`New/ProductFormula` の `PrimePadicIso`、`NumberTheory` の p 進の素点の移送）と、**付値環の上のエルミート形・スミス形が三か所にある件**（`Lib/General/LinearAlgebra`、`New/LinearAlgebra/ValuationMatrices`、`NumberTheory` の行基本変形）：一つにまとめる形の案。
6. 書き換えの順番と大きさの見積もり。候補 132 の書き換えと、どちらを先にするか。

**まだしないこと。**フォルダの名前の付け替え、`Setting` を上へ移すこと、`NumberTheory` をフォルダごと配ること、Lib と一つのフォルダに合わせること。これらは、書き換えと、朝の対応表の後で、人が決める。

**報告。**動かしたもの、案と変えた所と理由、飛ばしたもの。設計の案は、署名を Lean の形で。五つの主定理と Statements は不変。

**調整。**三つのフォルダは、ほぼ全部のファイルが import している。候補 135（Lib の移動）と合わせて、import の行のぶつかりが増える。どのレーンが、いつ行うか、候補 135 とどちらを先にするかは、監視が決めてよい。重ければ、頼むこと 2（設計の案）を先にして、移動を後に回してよい。

### 2026-12-03 の朝の決定（人が、一件ずつ決めた。送った）

夜の間の報告（LIB_LAYOUT_A.md、WEILDATA_B.md、MATHLIB_DUP_B.md、BOTTOM_DESIGN_E.md、COMPARISONS_A.tsv の追記、THETALIFT_LEFTOVER_C.md）と、こちらの対応表の案（`study/notes/findings-combined-layout.md`）を見て、人が決めたこと。

**A. 向かう先の並び（`code-quality.md` 7.6 に書いた。名前は仮）。**
- 層の順：土台 → 数論 → 群と表現 → 保型形式とテータの一般論 → ガロア表現の理論 → 鍵になる定理 `KeyTheorems` → この証明の状況 `LiftTower` → 主な証明 `MainProof`。D を使う層は、最後の二つ。
- `LiftTower` の中は、二つの主題：「塔の添字・レベル・指標」（YoungDiagram の D の部分、NumberTheory のレベルとひねり）と「塔の上の形式と持ち上げ」（AutomorphicForm と ThetaLift の D の層、BesselPoincare）。
- 「鍵になる定理」は、交換、ポアンカレ写像、ヘッケの余長、良いひねりの四つ。良いひねりの下の既知の理論（p 進ホッジ、ガロア表現）は「ガロア表現の理論」の層へ。この切り方は、こちらで、依存のデータで確かめている途中。
- **フォルダごとの移動（Lib と New を一つに合わせる）は、まだ頼まない。**候補 135 が済み、切り直しの確かめが出てから、順番を決める。

**B. 出どころの注釈（`code-quality.md` 5 節に書いた）。**ファイルの冒頭の `## Relation to the literature` の最初の行に `Source: known.`／`Source: variant of known.`／`Source: new.`／`Source: undetermined.`。揃える作業は、主題ごとにフォルダを合わせる時に行う（いま全部は、しない）。新しく書くファイル、分けてできたファイルは、いまから、この形で。

**C. 候補 138：`WeilData` を、根なしの束と、根の仮定に分ける。段 1〜3 を実施**（WEILDATA_B.md の 134-4 の表。レーン B を勧める）。
1. 根なしの束（報告の `WeilDatum`。$\jmath$、$\alpha$、自己双対、分解指標の七つの欄）と、有限の乗数。いまの `WeilData` は、束と 5040 乗根の仮定を合わせたものとして残す。
2. 有限コサイクル：入口の 3 宣言（`eq_one_of_gauss_sum_of_inert`、`mem_cocycleRadical`、`finAction`）が、要る三つの事実（ノルム $-1$ の整な単元、$i$ とその二式、自己共役な素点の剰余条件）を仮定として受け取る。
3. アデールの作用と、真空の射影。
- **段 4（下流の 78 ファイルの仮定を減らす）は、しない。**主題ごとの整理の時に。
- 束の名前は、主張の数学で（`code-quality.md` 7.5。`WeilDatum`／`WeilData` は一字違いで紛らわしい。案を報告に）。
- 候補 135-1d の「`WeilData` を下へ動かす」行は、この分け方に合わせる：根なしの束は類体論の分解指標を使うので、類体論より上。A と B の順番は、監視が調整。

**D. 候補 136 の実施：小さいものだけ。**
- `eval_derivative_nodal` → `Lagrange.eval_nodal_derivative_eval_node_eq`（使い手 2 ファイル）。
- `frobPow` → `iterateFrobenius`（環が自明でない使い手から。零環も取る入口は残してよい）。
- `valRingCp`・`OC` と `PadicComplexInt` の等しさの橋渡しの補題を置く（instance の全体の差し替えは、しない）。
- `:= inferInstance` の写し（21 か所）：一つずつ外して、ビルドの時間が悪くならないものだけ外す。
- `IsProfiniteRing` は、名前が中身と合っていない（コンパクトで完全不連結な位相環とは別の性質。MATHLIB_DUP_B.md の反例）。名前の案を報告に（付け替えは、返事の後）。
- **大きいもの（アデール環、ユニタリ群、分解群と無限ガロアの対応、連続コホモロジー）は、人は、いずれ直したい。**どこをどう直すかは、後で人と相談する。いまは、何もしない。Mathlib の版は、上げない。

**E. 候補 137 の次：添字と重さの段だけ、実施**（BOTTOM_DESIGN_E.md の 6 節の最初の段。レーン E を勧める）。
- `YoungDiagram` の D の部分（下調べで 172 宣言）の定義を、D でなく、階数（$k, t, m$）、重さ（$\kappa$、$\Delta/2$）、長い行で書く。大きさの条件は、使う定理の仮定に。各入口に、D からの当てはめ（標準との等式）を添える。
- 束を構造体にするか、別々の引数で取るかは、書いてみて、使う側の主張がどちらで読みやすいかを、例を付けて報告（人が、次の段の前に見る）。
- 候補 127 の段 2 と、定義の形を共有する。C と調整。
- 体とレベル、尺度と存在、二つの共通の土台は、まだ実施しない。

**F. 候補 132：定理 A(a) の、D なしの署名を、いまの版で型が通る所まで**（レーン A。135 の後でよい）。証明は、いまの定理から当てはめで出すだけでよい。本格的な書き換えは、E の添字と重さの段と、候補 127 の段 2 が済んでから。途中の定理に残る比べ 130 か所（COMPARISONS_A.tsv）は、受け取った。

**G. 候補 131 の段 3：調査だけ**（レーン D を勧める）。源の加群 $S_p$ の余長と、単因子の定理の中の `ColengthDvd` を、量（`colengthNorm` か `truncatedColength`）で述べる形にすると、証明のどこが軽くなり、どこが重くなるか。署名の案と、証明の骨組みの見比べ。実施は、報告を見て人が決める。

**H. Lib の仮のフォルダ名。**`Lib.General.FiniteGL`、`Lib.General.LinearAlgebra.SchurModule` は、そのまま。`Lib.Weil.ExchangeCharacters` は、作る前に、中身を言う名前に（中身は $U(1)$ の馴分岐の指標と分裂指標。使い手は交換だけでなく、ヴェイユ表現とテータ持ち上げも。例：`Lib.Weil.TameCharacters`。案があれば、それで）。

### 候補 139：Lib の、使われていない宣言を消す（2026-12-03。人が決めた。送った。候補 135 の段 1 が済んだ後。レーンは監視に任せる）

**一覧。**`study/notes/lib-unused-candidates.tsv`（237 宣言。Lib の下調べ三本の合計。自動生成の名前、simp・ext の補題、instance、構造体の欄は除いてある）。印 snap-20261202-13 の時点の名前とモジュールなので、その後に動いたものは、名前で引き直す。もう無いもの、使われるようになったものは、外す。

**やり方。**
1. 一覧の宣言を、まとまり（ファイルか、フォルダ）ごとに消して、全体のビルドと、五つの主定理の型・公理を確かめる。通らなかったものは残し、何が使っていたかを報告に書く（依存のデータに出ない使われ方：dsimp が使う rfl の補題、`@[simps]`、`to_additive`、instance の解決）。
2. 「定義＋`_spec`」の組は、組ごと消す。片方だけ使われている組は、残す。
3. **消さずに、一覧で報告するもの**（冒頭の注釈で主結果とされているのに、使われていないもの。途中で証明の筋が変わった跡かもしれないので、人が見る）：`PadicHodge/KummerCharts/Bicommutant` の $S[E/p]$ の閉包の 5 宣言、`PadicHodge/Kisin/RadiusLemma` の 2 宣言、`ClassField/HeckeCharacter/SplittingCharacters` の分裂指標の言い換えの 8 宣言。ほかにも、注釈が主結果と書いているものが見つかれば、同じ扱いに。
4. 消した後、冒頭の注釈の「主な結果」の一覧が、中身と合っているかを見る（消した宣言を挙げたままにしない）。

**New の側も対象にする（2026-12-03 の追加。人が決めた）。**基準は、**最後の定理（五つの主定理。リーマン予想の証明）に使うかどうか**。主不等式（`star_inequality`）の証明に入らない、というだけでは、使われていないとは言わない（判定法、D の存在、零点、素数定理は、主不等式の後で使う）。
- 一覧：`study/notes/new-unreached-from-main-snap-20261203-4.tsv`（225 宣言。定理 200、定義 25。モジュール、名前、種類）。五つの主定理（`Main`、`Statements` の宣言）から、依存をたどって届かない `New` の宣言。自動生成の名前と instance は除いてある。**simp の補題、構造体に付く補題は除いていない**（`_apply`、`_val`、`_eq` の形のものが多い）。依存のデータに出ない使われ方があるので、消してビルドで確かめる。
- フォルダごとの数：PoincareMap 32、NumberTheory 28、LowerBound 27、GoodTwists 26、LinearAlgebra 19、ThetaLift 18、AutomorphicForm 15、Exchange 14、YoungDiagram 13、JetEstimates 8、UpperBound 7、ProductFormula 6、HeckeColength 5、ほか 7。
- **書き換えの途中のレーンの担当分**（候補 127、131、138 などで足した一般の形で、まだ使い手が無いもの。例：`New/LinearAlgebra/MinorNorm` の補題）は、そのレーンが「これから使う」と判断したものを残し、報告に書く。使う見込みの無いものは消す。
- Lib の一覧（`lib-unused-candidates.tsv`、237）は、下調べが simp・構造体の欄を除いて作ったもの。同じ基準（五つの主定理から届かない）で数えると、いまの版で 369。差の分（simp の補題など）も、消してビルドが通るなら、消してよい。

**報告。**消した数、残した数と理由、3 の一覧。五つの主定理と Statements は不変。

### 三つの報告への返事（2026-12-03。人が決めた。BOTTOM_INDEX_E.md、COLENGTH_QUANTITY_D.md、候補 138 の束の名前。送った）

- **E（候補 137 の添字と重さ）。束は、別々の引数で。**構造体 `LiftRanks` は作らない。定義は、使う数だけを引数に取る（$Y_0$ の基底は $k, m$、$Y_j$ は $k, t, m, j$）。大きさの条件（$0 < k$、$2 \le m$、偶奇）は、使う定理の仮定に。重さ、グリッド、箱の費用も、同じ形で続けてよい。同じ数を続けて渡す所の束ねは、使う側（持ち上げの塔の層、当てはめ）で。
- **B（候補 138）。束の名前 `WeilArithmeticData` は、これでよい。**
- **D（候補 131 の段 3）。報告の「勧め」の 2 まで、実施。**
  1. 量で述べた出口を、いまの証明から出す（端のヘッケ作用素一つの分は、もう在る）。
  2. `truncatedColength_mul_le`（切り詰めた余長は、積について足し算以下）と、つなぐ量の等式 `augmented_minor_inv_eq_rpow_truncatedColength`（$[A \mid p^m I]$ の最大の小行列式のノルムの逆数 $= p^{\text{切り詰めた余長}}$）を証明し、例外の素数の所（印の積と冪、分岐した源へ）から、整数の指数を通して丸める段を外す。
  - **3 より先（レベルの素数の引き戻し、単因子の定理の一番下から `ColengthDvd` を外す）は、しない。**人が、配置の整理の後に、改めて検討する。
  - `ColengthDvd`・`IsOntoUpToColength` は、一般の付値環と任意の像のための形として、残す（報告のとおり、量の形と強さが違う）。
  - 報告に在った `localSourceModule_spec` の分割（ゲージの評価 `localSourceModule_gauge` と、座標つきの余長のノルムの上界 `exists_localSourceModule_colengthNorm`）は、1 の一部として行ってよい。

### この先の順番（2026-12-03。人が決めた。送った。知らせ。実施の依頼は、区切りの時に、別に出す）

1. **いまの作業を、区切りまで進める。**候補 135（Lib の小さな部品。残りの行まで）、139（使われていない宣言）、127 の段 2（最後まで。古い形の扱いも）、131 の段 3 の 2 まで、137 の添字と重さ、136 の小さいもの、132 の A(a) の署名。
2. **区切りの印を一つ付ける。**全部のレーンの作業が入った、検査済みの版。こちらは、そこで文書を整理する。
3. **フォルダを合わせる（Lib と New を、主題ごとに一つのフォルダへ）を、先に、まとめて行う。この間、ほかのレーンの書き換えは止める**（import のぶつかりを避けるため。読むだけの調査と、設計は、続けてよい）。
   - 最初は一つだけ：ヘッケの余長（`New/HeckeColength` → `KeyTheorems/HeckeColength`）。フォルダの置き方、名前空間の付け方（`New.` を主題の名前に）、出どころの注釈（`Source:`）の例を作る。**人が例を見てから、ほかの主題へ広げる。**
   - 広げる順は、D をほとんど使わない層から（`KeyTheorems`、`GaloisRepresentations`、`Representations`、`AutomorphicTheory`、`Foundations`、`NumberTheory`）。順番の案は、こちらで作って、人に見せる。
   - 層の並び、主題の名前、線の引き方は、`code-quality.md` 7.6 と `study/notes/findings-combined-layout-2.md`。
4. **その後に、D を外す書き換え**（残り三つのフォルダの次の段、上界と下界から D を外す、不等式を丸めない）。フォルダが主題ごとに分かれているので、主題ごとにレーンへ割り振る。
5. 最後に、`LiftTower` と `MainProof` を組む。`Setting` を一番上へ。

**区切りの目安**（こちらで、取り込みのたびに数える）：主張の指紋が変わった宣言が、二回続けて十数個以下。対応表の検査の、本当の逆向きの辺（いま 65）が 40 より下。合流で、import のぶつかりが出ていない。

**保留**（整理が進んでから、人がもう一度検討する。いまは、どのレーンも、手を付けない）：Mathlib と重なる定義の扱い（小さい置き換えの実施分を除く）、短い版 `grh-compact` との比べから出た簡略化の候補、余長を量にする段の 3 より先、5040 乗根の仮定を下流の全体で分けること、`WeilArithmeticData` の段 4。

### 候補 140：フォルダを合わせる作業の、最初の例。ヘッケの余長（2026-12-03。人が決めた。送った。区切りを待たずに、ほかのレーンと並行で始める。レーンは監視に任せる）

**人の都合で、前倒しする。**区切りの印を待たずに、例だけを、いま始める。候補 139（削除）と候補 127 の段 2 は、並行して続けてよい。ぶつかりが重くなったら、その時だけ、関係するレーンを止める。

**例にするもの：`New/HeckeColength`**（25 ファイル。全部 `New`、D を使わない。これを import するのは、外では 4 ファイル：`New/UpperBound` 1、`New/AutomorphicForm` 1、`New/LinearAlgebra` 2）。

**作るもの。**
1. **新しい第一層。**`KeyTheorems/HeckeColength/…` へ動かす（モジュール名 `KeyTheorems.HeckeColength.…`）。`lakefile.toml` の根の指定と、根のファイル。`Lib`・`New` は、まだ残す。`Lib` は `New` を読まない、の決まりは、そのまま。新しい層は、`Lib` と `New` の両方を読んでよい。`New` の中の使い手（上の 4 ファイル）は、新しい層を読む。
   - `New/LinearAlgebra` の 2 ファイルが `HeckeColength` を読んでいる（一般の線形代数が、鍵の定理を読む、逆向き）。どの宣言のためかを見て、置き場所を直す（動かす前に、報告を）。
2. **名前空間の付け替え。**`New.` を無くし、主題の名前空間にする。この例で、決まりの案を作る：
   - 一番外の名前空間を、主題の名前（`HeckeColength`）にするか。その下の名前空間（いま `FrobeniusCycle`、`Columns`、`HeckeEdges`、`IsLargeDegree`、`IsFixed`）を、どう扱うか。構造体や述語の名前に付く名前空間（ドットで補題を引くためのもの）は、残す。
   - **使い道・由来で付けた名前空間や名前**（`FrobeniusCycle` は、人が「雑音」と言った名前。`Columns` も）は、主張の数学で付け直す案を、表にして報告する（`code-quality.md` 7.5）。この例の中では、名前空間の接頭辞の付け替えまで。宣言の名前そのものの付け直しは、案だけ（人が見てから）。
   - この主題が使う、ほかの主題の宣言（まだ `New.` の下に在る）の引き方。`open New` を残すのか、完全な名前で引くのか。途中の間（新しい名前空間と `New.` が混ざる間）の書き方の決まりを、一つ決めて、報告に書く。
   - 一番外の名前空間に出すと、Mathlib の名前とぶつかるもの（短い一般的な名前）が無いかを、確かめる。
   - 道具を書く（字面の置き換えで済まない所：`open … in`、`export`、属性の中の名前、`protected`）。**付け替えの前後で、宣言の表（名前の対応＋型の指紋）を照らし合わせる。**
3. **出どころの注釈。**25 ファイルの冒頭の `## Relation to the literature` の最初の行に、`Source: known.`／`variant of known.`／`new.`／`undetermined.`（`code-quality.md` 5 節）。判断の根拠（どの文献の、どの定理か。新しい、と判断した理由）を、報告の表に。迷うものは `undetermined` にして、推測で書かない。
4. **名前の対応表。**旧い完全な名前 → 新しい完全な名前、旧いモジュール → 新しいモジュール。機械が読める形（tsv）で、印の表（`snapshots/<印>/`）に入れる。こちらの文書と道具を、これで直す。`snapshot_diff.py` に、対応表を差し引く口を足す。
5. **報告 `MERGE_PILOT.md`**（人が読む。例として見せる）：フォルダの形、名前空間の決まりの案（選んだ形と、選ばなかった形と、理由）、付け替えの前後の例（宣言を三つ四つ、前と後で並べる）、出どころの注釈の表、名前の付け直しの案、途中の間の書き方、かかった時間とビルドの時間、ぶつかりの回数、ほかの主題へ広げる時の手順と懸念。

**余長の例が通ったら、続けて、もう一つ（小さい。任意）：有限体上の GL の指標。**`Lib/General/FiniteGL`（Green、Shintani。Lib から約 250 宣言）と `New/YoungDiagram/FiniteGL`（16 宣言）を、`Representations/FiniteGL` へ。余長の例は全部が New なので、**Lib と New を一つのフォルダに合わせる例**と、**既知の結果の出どころの注釈の例**（文献：Green の指標、新谷の持ち上げ）が、これで見られる。余長の例で時間がかかるようなら、こちらは後でよい。

**止める所。**例（一つ、または二つ）ができたら、**人が見るまで、ほかの主題へ広げない。**検査は、いつもどおり（全体のビルド、五つの主定理の型と公理、Statements）。五つの主定理の名前と主張は、変えない（`Main.lean`、`Statements.lean` は、この例では触らない）。

**並行して、準備してよいもの**（監視の報告の 5 節から）：`fix_moved_imports.py`・`resolve_import_conflicts.py` が、新しい第一層の名前を引数で受けるようにする。古い成果物を消す手順。`Lib` の輪のうち、読み合いが 1〜2 本だけの組を切る（A。置き場所だけ。こちらの対応表の検査では、約 35 宣言を動かせば、本当の逆向きの辺 65 本がほぼ無くなる見込み：`study/notes/findings-combined-layout-2.md` の 2 節の表）。

### 進め方の直し（2026-12-03。人が決めた。送った）

「この先の順番」を、次のように直す。**整理（フォルダを合わせる）を優先する。**

- **候補 139（使われていない宣言の削除）は、区切りの条件から外す。**できるなら行う、という程度でよい。無理に進めない。済んでいない分は、主題ごとにフォルダを合わせる時に、その主題の分を一緒に見る。
- **止める範囲。**例を人が見た後、広げる時：絡みの少ない主題（鍵の定理の残り＝交換、ポアンカレ写像、良いひねり。離散系列など）は、ほかのレーンと並行で進めてよい。絡みの多い層（土台、数論、保型形式とテータの一般論、ガロア表現）は、ほかの書き換えを止めて、まとめて行う。どちらに当たるかは、例の報告のぶつかりの実績と、その主題を外から読むファイルの数で、監視が判断してよい。
- 候補 127 の段 2 は、切りのよい所で止める（どこで止めるかは、C の残りの一覧を見て、人と決める）。残りは、D を外す書き換えと一緒に。
- 例（候補 140）を人が見るまで、ほかの主題へ広げないのは、そのまま。

### 最初の例（候補 140）を見ての決定と、候補 141：二つ目の例（2026-12-03。人が決めた。送った）

人が、`MERGE_PILOT.md` の報告を見て、決めた。

1. **名前空間の決まり**は、報告の案のとおり。一番外の名前空間は、主題の名前（`HeckeColength`）。層の名前（`KeyTheorems`）は、モジュール名にだけ。その下の名前空間（構造体・述語の名前の付くもの）は、そのまま残す。外の主題の定義に付く補題は、その定義の主題を合わせる時に、付け替える。ある主題だけが使う設定は、その主題へ（案ア）。
2. **途中の間の書き方**も、案のとおり。主題のファイルに `open New`、主題を使う外のファイルに `open <主題>`。全部の主題が済んだら、`open New` は機械で消す。広げる時は、下の層から順に。
3. **出どころの注釈**は、この例の形でよい。証明の段は `new`、文献の記録の無い一般の事実は `undetermined`（推測で known と書かない）。`undetermined` の 4 ファイル（`General/`）を主題の外へ出すかは、行き先の主題を合わせる時に。
4. **候補 141：二つ目の例を行う。**有限体の上の `GL` の指標（`Lib/General/FiniteGL` と `New/YoungDiagram/FiniteGL` を `Representations/FiniteGL` へ）。Lib と New を一つに合わせる例、既知の結果の注釈の例。報告は、一つ目と同じ形で。見てほしい点：付け替える宣言の数、「Lib は New を読まない」の決まりと新しい層の関係、既知の結果の注釈に掛かる手間（文献は、Lean の注釈から。無ければ `undetermined`）。人が見るまで、三つ目へは広げない。
5. **候補 127 の段 2 は、いまの所で切る**（レーン C の見込みのとおり）。D を取る宣言の残り（保型形式 226、テータ持ち上げ 330）は、フォルダを合わせた後の、D を外す作業で。
6. 名前の付け直しの案（`FrobeniusCycle` の下の、構造体を使わない補題を出す。`Columns` を二つに分ける。直下の短い名前）は、まだ行わない。保型形式の主題を合わせる時に、一緒に見る。
7. 広げる前に足す道具（報告の 9 節）：注釈の折り返し、`snapshot_diff.py` に対応表を差し引く口、名前空間ごとの「どの主題に、いくつ」の表。これは、進めてよい。

### 候補 142：局所の損 $\lambda_p$ の、$b\,v_p(M)$ の丸めを外す（2026-12-03。人が決めた。送った。レーンと時期は監視に任せる。フォルダを合わせる作業を妨げない範囲で）

**何が丸めか。**素数ごとの局所の損は、いま $\lambda_p = 4f\cdot10^6\frac mk\bigl(b\,v_p(M) + \mathrm{crys}_p\bigr)$（`defectBound`、`LocalExponents.lean`）。このうち $b\,v_p(M)$ は、レベルの素数 $p = p_0, p_1$ での、馴分岐の型の損を受ける項。証明が本当に出す量は、$b$ によらない定数 $2\bigl(3r^2((r+t)r+1)^2+150(h^2+4t+2)\bigr)$（`hasCupExponent_of_isTameType` の指数の 2 倍）で、それを `two_mul_tame_exponent_le_defectBound` が、大きさの比べ（`D.le_of_hasLogBound`）で $10^6\frac mk b/t$ 以下と見積もっている。結晶的な側も、要るのは $3\cdot10^5$ で、$10^6$ は丸め（`crystalline_bound_le_defectBound` の注釈）。

**頼むこと。**
1. $\lambda_p$ を、出どころの量のままにする：レベルの素数の項は、馴分岐の型の定数 $\cdot\,v_p(M)$。結晶的な項は、証明が出す係数のまま。`defectBound` と、それを使う和（`lem:C-sums` の $\sum_p\pi_p$。`regularDenominatorLogSumBound` など）を、それに合わせる。
2. 丸めは、主不等式で予算 $\mathcal{B}$ と比べる所（`regularDenominatorLogSumBound_le_projectionDenominatorLogBudget`）で、一度だけ行う。
3. 馴分岐の型の定数に、名前を付ける（主張の数学で。$r$、$t$、$h$ の式として読める形）。
4. 報告に：直した後の $\sum_p\pi_p$ の式、定数がさらに小さくできる所が下の補題に在るか（見るだけ）。

**効き目。**和の主な項が $\log C_{\mathrm{crys}} \approx 2b\log b$（$p \le 2b$ の素数）だけになり、「費用は、重さより小さい素数から来る。レベルの素数は定数だけ」が、式から読める。五つの主定理の主張は、変わらない。

**根拠。**調査 `study/notes/findings-hardprimes-A.md`、`findings-hardprimes-B.md`（どちらも、Lean では試していない）。同じ調査の、ほかの案（局所の欠損の評価を一つの主張として立てる、など）は、人が保留にした。

### 二つ目の例（候補 141）を見ての決定（2026-12-03。人が決めた。送った）

1. 外の使い手の `open <主題>` は、**ファイルの頭に一行**（`@[expose] public section` の次。主題のファイルの `open New` と同じ場所）。一つ目の例の 6 ファイルも、機械で揃える。
2. 「Lib は New を読まない」の言い直し：**Lib のファイルは、New を間接にも読まない。新しい層を読んでよいのは、その先に New が無い時。**（Lib と New の区別が消えるまでの、途中の間の決まり。import の閉包で確かめる。）
3. 「Known; see …」とだけ在るファイルは、いまは、文献の名前までで `known` とする。定理の番号は、求めない（後で、主題ごとに）。
4. 三つ目より先の順番の案は、メインが作って、人に見せる。それまで、広げない。

### フォルダを合わせる順番（2026-12-03。人が決めた。送った。主題ごとの数は `study/notes/subject-coupling-snap-20261203-5.tsv`、道具は `study/tools/subject_coupling.py`）

残りは 26 主題。外の使い手のファイルは、下の二層で 350〜1,000、鍵の定理とガロア表現の層で 15〜100。

**波の前に。**(a) 対応表（モジュール → 主題）を、いまの合流の版で作り直す（前の表の後に増えたファイルが 71）。(b) 置き場所が主題と合っていない宣言を、層ごとに、先に動かす（ファイル単位で、下の主題が上の主題を使う線が、まだ在る。表の「順番に逆らう使う先」の列）。(c) 名前の重なりの表を見る。

**第 1 波（レーンと並行）：鍵の定理の残りと、積公式。**交換、ポアンカレ写像、良いひねり、積公式。外の使い手が 15〜28 ファイル。良いひねりは、候補 142 の後。その主題を書き換えているレーンが在る時は、区切りを待つ。

**第 2 波：下の層から、層ごとに。**Foundations → NumberTheory → Representations → AutomorphicTheory → GaloisRepresentations。下の二層は、その層を触っているレーンを止めて。ガロア表現の層は、候補 139 と重ならなければ、並行で。道具が許せば、**層ごとに、一度にまとめる**（使い手のファイルを触る回数と、ビルドの回数を減らす）。

**第 3 波：D を外した後。**LiftTower、MainProof。

**土台の主題の名前空間。**決まりのとおり、主題の名前を一番外に（`LinearAlgebra.IsOntoUpToColength` の形）。Mathlib の対象に付く補題（根に在る `Matrix.…` など）は、動かさない。**主題の名前 `PowerSeries` は、Mathlib の名前空間と同じなので、名前空間には使わない。**代わりの名前は、監視が案を出して、人が見る（例：`FormalSeries`）。ほかの主題の名前も、Mathlib の名前空間と重ならないかを、機械で確かめる。

**波ごとに、報告を一つ。**二つの例と同じ形で、違った所だけ。第 1 波が済んだら、人に見せてから、第 2 波へ。

### 名前空間の決まりの追加（2026-12-03。人が決めた。送った）

1. **主題の名前と同じ名前の名前空間は、畳む。**主題のモジュールに在る `New.Exchange.foo` は `Exchange.foo`（`Exchange.Exchange.foo` にしない）。同じ主題の `New.bar` は `Exchange.bar`。畳んで名前がぶつかる組は、道具が拾って、人に見せる。ほかの主題のモジュールに在る `New.Exchange.…` は、その主題を合わせる時まで、そのまま。良いひねりの `Selmer` は、主題の名前が `GoodTwists` なので、畳まない（`GoodTwists.Selmer.foo`）。
2. **Mathlib の名前空間と重なる主題の名前**（二つ）は、名前空間だけ別の名前に。フォルダ名は、そのまま。`PowerSeries` → `FormalSeries`。`LinearAlgebra` → `MatrixAlgebra`（監視の案の一つ目。使うのは第 2 波。その時に、中身を見て、もう一度確かめる）。

### 候補 143：$p = N$ での損 $\mathrm{err}_N = 2mfb$ の丸めを外す（2026-12-03。人が決めた。送った。候補 142 と同じ扱い：レーンと時期は監視に任せる。フォルダを合わせる作業を妨げない範囲で）

**何が丸めか。**定理 A(b) の、レベルの素数 $N$ での損は、いま `allowedLoss` の $p = N$ の値 $2\,m\,f\,b$（`New/NumberTheory/PrimeSums/PrimeLossBounds.lean`）。証明が出す量は、二つの和：
- スカラー $c$（`gluedDoubleLiftChainFactor`）の分：$\sum_{i \le \varrho}$ `gluedPairLiftWeightSum i`（重さの和。`norm_gluedDoubleLiftChainFactor_le_liftWeights`）。
- 直接の持ち上げの、フーリエ変換の分母の分：`directLiftExponentSum m f n` $= \sum_{j<m}2f\,n_{j+1}n_j$（`gaugeLe_compositeLift_at_N_mul`）。

`gluedDoubleLiftChainFactor_spec` が一つ目を $mfb$ に（$\kappa_j(\tau) \le 2b$ から）、`gaugeLe_compositeLift_at_N` が二つ目を $mfb$ に（$2n_{j+1}n_j \le b$ から）丸めて、足している。

**頼むこと。**
1. $N$ での損を、出どころの量のままにする：`allowedLoss` の $p = N$ の値を、上の二つの和に（名前を付ける。主張の数学で）。`gaugeLe_compositeLift_at_N` の結論、`gluedDoubleLiftChainFactor_spec` の一つ目の主張も、丸めない形に（丸めない補題は、もう在る）。
2. 丸めは、和 $\sum_p\mathrm{err}_p\log p \le u$ を使う所で、一度だけ。
3. $N$ で $\mathrm{gain}_N = 0$（$N$ は $K$ で分解する）を、補題として立てる。いまは、そのものの補題が見当たらない。在れば、名前を教えてほしい。
4. 報告に：直した後の $\mathrm{err}_N$ の式、和の評価がどう変わったか。

**効き目。**定数が 2〜4 倍ほど良くなるだけで、大きさの次数（$m\,f\,b$）は変わらない。損が何であるか（持ち上げの重さの和と、フーリエ変換の分母の和）が、式から読めるようになる。五つの主定理の主張は、変わらない。

**根拠。**メインが、定義と証明を読んだ（`LiftsAtLevelPrime.lean`、`ValuationAtLevel.lean`、`LevelPrimeLiftValuation.lean`）。Lean では試していない。解説は `mainInequality.tex` の解釈「$p_N$ を選んだことが、どこに現れるか」。

### フォルダを合わせる作業の分担（2026-12-03。人が決めた。送った）

- **第 1 波**は、いまのまま（監視が、移動から合流まで行う）。
- **第 2 波から**：移動、名前空間の付け替え、ビルド、エラーの直し、出どころの注釈は、**作業レーン**が行う。監視は、道具と手順を渡し、**照合**（付け替えの前後の、宣言の表の比べ。名前を除いて、違い 0）と、**合流**を行う。作業をした当人でなく、別の者が確かめる形にする。
- どのレーンに、どの層を渡すかは、監視が決める（その層に詳しいレーン、手の空いたレーン）。手順書（道具の使い方、`--no-follow` の決め方、途中の間の `open` の決まり）を、第 1 波の報告と一緒に、レーンが読める形にしておく。

### 候補 144：定理 A(b) の損 `loss p`・`allowedLoss p` を、素数の種類ごとの量に分ける（2026-12-03。人が決めた。送った。候補 142・143 と同じ扱い：レーンと時期は監視に任せる。フォルダを合わせる作業を妨げない範囲で。候補 143 と一緒に行うのがよい）

決まりは `code-quality.md` 7.3.2（素数ごとの評価は、素数の種類で分ける）。

**いまの形。**`loss p = f (log b)² (a/p) ε_p`（`ε_p = m` if `p ≡ ±1 mod m`）、`allowedLoss p = 2 loss p`（小さい非分裂の素数）、`2 m f b`（`p = N`）、`0`（ほか）。`(log b)²` は、種類の違う三つの損の定数を、一律に抑えた数：
- 衝突（例外でない素数）：`m * collisionSum p ∅ ≤ 2 f a ε_p / p`（`mul_collisionSum_le_loss`。`2 ≤ (log b)²` で丸め）。
- 図形の比べ（一段ごと）：`diagramComparisonLoss … ≤ 5 f u`、`u = a/(p m)`（`diagramComparisonLoss_le_loss_div`。五つの項を、それぞれ `u`・`f u` に丸め、さらに `5 ≤ (log b)²`）。
- 例外の素数の余長：`∑_{l ∈ Λ} (12 A_l/(m p) + j_p/(m² f)) ≤ (14 f a + p/m)/p`（`MarkedPlaces.lean` の終わり。`14 f a + p/m ≤ f (log b)² a` で丸め）。

**頼むこと。**
1. 素数の種類に、名前を付ける（述語か、有限集合）：分解するか `x₁` 以上（`N` 以外）／小さい非分裂で例外でない（`p ≡ ±1 mod m` か否か）／例外／`p = N`。`p = d` は、図形の比べの中の一項として、見えるようにする。
2. 種類ごとに、損を、出どころの量のままの定義にする：衝突の損（`m * collisionSum p ∅`）、図形の比べの損（五つの項の和。`u` に丸めない）、例外の素数の余長の指数、`N` での損（候補 143 の形）。`allowedLoss` は、それらの和（か、種類での場合分け）として定義し直す。
3. 種類ごとに、(a) その種類の素数での評価（局所）、(b) その種類の素数についての和、を別々の宣言にする。全部の素数についての和（`sum_allowedLoss_mul_log_le`）は、種類ごとの和を足す形にし、`errorUnit` への丸めは、そこで一度だけ。
4. いまの一律の形（`loss p` を使う補題）が、使う側で要るなら、種類ごとの形の系として残す。
5. 報告に：種類ごとの損の式、種類ごとの和の上界、どの種類が和の主な項か。

**効き目。**釣り合いには、関わらない（主な項は `N` の分で、小さい素数の側は余裕が大きい）。「どの素数で、何が、どれだけ損か」が、式から読めるようになる。下界の側（良いひねりの `r_p`、`sel_p`、`λ_p`、`η_p`）は、すでに、この形である。

**候補 143 への訂正。**「`N` で `gain_N = 0` の補題を立てる」と頼んだが、補題は、もう在る：`gain_eq_zero`（`p` が `K` で分解するか `p ≥ x₁` なら `gain p = 0`）。立て直さなくてよい。

**根拠。**メインが、定義と、証明の骨組みを読んだ（`PrimeLossBounds.lean`、`GainComparison.lean`、`MarkedPlaces.lean`）。解説は `mainInequality.tex` の解釈 `int:Ab-loss`。Lean では試していない。

### 第 2 波の段取りの組み直し：移動は一度に、付け替えは層ごとに（2026-12-03。人が決めた。送った）

**理由。**主題ごとに、移動 → ビルド → 付け替え → ビルド、を繰り返すと、ビルドの待ちが長い（二つ目の例で、7 回・約 36 分。移動は、下流が全部作り直しになる）。残り 26 主題を主題ごとに行うと、移動のビルドだけで数時間かかる。

**段取り。**第 1 波は、いまのまま終わらせる。第 2 波を、二段に分ける。

- **段 1：移動を、一度に。**行き先が決まっている主題（第 2 波の五つの層：Foundations、NumberTheory、Representations、AutomorphicTheory、GaloisRepresentations）の全ファイルを、一度に動かす（`move_modules.py`。import の付け替えも）。名前空間は、触らない。ビルドは一回。照合も一回（モジュール名の対応表を当てて、宣言の表が同じこと）。
  - その間だけ、**全レーンを止める**（ほぼ全部のファイルの import の行に触るため）。止める前に、各レーンに、切れ目でコミットさせる。
  - 先に済ませること：(a) 対応表の「要確認」の 16 モジュールを決める（メインが、第 1 波の報告までに詰める）。(b) 置き場所が主題と合っていない宣言は、先に動かすか、いまのファイルごと動かして、後で分ける（どちらにしたかを、報告に）。
  - D を使う二つの層（LiftTower、MainProof）は、動かさない（D を外した後）。
- **段 2：名前空間の付け替えを、層ごとに。**下の層から、層の主題（3〜4 個）をまとめて付け替える（`rename_namespace.py`）。ビルドは、層ごとに、直しの回数ぶん（失敗した所から下流だけ）。照合は、層ごとに一回。出どころの注釈も、層ごとに。
  - この段は、作業レーンが行う（前に決めた分担のとおり。監視は、照合と合流）。その層を触っているレーンだけ、止める。
- **印**は、段 1 の後に一つ（移動だけの版。こちらの道具と文書の場所を、ここで直す）、段 2 が全部済んだ後に一つ。

**まとめた時の注意。**(a) 下の層でビルドが落ちると、上の層のエラーが見えない。段 1 は、落ちる原因が import の付け替え漏れに限られるので、まとめてよい。段 2 は、層より大きくは、まとめない。(b) 途中で合流できないので、段 1 は、準備（対応表、置き場所の合わない宣言）を済ませてから、一気に行う。

### 候補 145：定理 C を、「持ち上げの体積の下界」（族を取らない）と、積公式の当てはめ（主不等式の組み立て）に分ける（2026-12-03。人が決めた。送った。時期：第 2 波の後、LiftTower・MainProof を合わせる前。レーンは監視に任せる）

**いまの形。**`integral_forms_long_of_targetIndexNorm_le`（`New/LowerBound/TheoremC.lean`）は、族 `y` と、その共体積 `c`、指数 `e p`（許されるすべてのひねりについて）、和 `δ` を仮定に取る。これは、定理 A(a)・A(b) の結論の写しである。証明の本体（約 120 行）は、`W = F 1 * Gram` に積公式を当てることで、`star_inequality` は、A・B の結論を代入するだけになっている。A と C が出会う所（積公式）が、定理 C の証明の中に隠れている。

**直した形。**

1. **定理 C（下界のまとまりの出口）：族 `y` を取らない。**持ち上げの体積の逆数 `F`（`normalizedChainVolumeReciprocal`）と、良いひねりの族 `θ` について、次の四つを、別々の宣言で述べる。
   - (i) `F ϑ * D.targetLattice.volume ϑ = F 1 * D.targetLattice.volume 1`（いまの `hF`。`normalizedChainVolumeReciprocal_mul_chainDeterminant` から）。`F 1 ≠ 0`。
   - (ii) 無限素点：`‖σ (F 1)‖ ≤ exp (chainReciprocalArchExponent D)`（いまの `hF_arch`）。
   - (iii) 素点：`‖ι.iso (F (θ ι))‖ ≤ exp (chainReciprocalLocalExponent D ι.prime)`、`ι.prime.Coprime (θ ι).normQ`（いまの `hF_loc`）。
   - (iv) 和：`chainReciprocalArchExponent D + ∑ p ∈ T, chainReciprocalLocalExponent D p ≤ D.targetDim * (m * liftDeterminantRatioLogError + chainDeterminantRatioScalarLogBound - mainAmount)`（いまの非公開の `chainReciprocalExponent_add_sum_le`）。
   - あわせて、補助の形式の主張（張ること、`γ ϑ • Θ ϑ z` の整性、大きさ、`γ` の逆数の、素点ごとの上界と、その和）を、同じく族 `y` を取らない形で。
2. **積公式の当てはめは、主不等式の組み立て（`New/MainInequality/`）へ。**族 `y`（A・B から）を補助の形式で基底に補い、`W` を作り、無限素点では A(a) と (ii)、素点 `ι` では A(b) と (iii)（`TwistedLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq`）、`nonneg_of_norm_le_of_sum_mul_log_le`、(iv)。いまの `TheoremC.lean` の証明の本体を、ここへ移す。

**決めること（レーンの案を、報告に）。**
- `F` を、どう外に出すか。`F` は、比較作用素 `U`、行の基底、貼り合わせの格子 `L`、真空 `y₀`、主な組の逆数 `G` の選び方に依り、いまは、証明の中で、存在定理から取り出している。(a) 選び方を定義にして、`F` を定義にする（`code-quality.md` 7.3 の、存在より定義）、(b) 「`F` が在って、(i)〜(iv)」の存在の形、のどちらか。(a) を勧める。
- 非公開の定義（`chainReciprocalArchExponent`、`liftReciprocalLocalExponent`、`chainReciprocalLocalExponent`、`auxiliaryScalarLocalExponent`）を公開にし、名前を、主張の数学で付け直す。素数ごとの数は、`code-quality.md` 7.3.2（素数の種類で分ける）に合わせて、ひねりの数（`ρ_p`、`π_p`、`d_p`）と、素数の和の項（`localPrimeSumTotal`）が見える形のままにする。
- 定理 C という呼び名を、どちらに残すか（文書では、(i)〜(iv) の側を定理 C と呼ぶ予定）。

**効き目。**定理 C が、条件つきの主張でなくなる（テータ持ち上げの塔についての定理として読める）。「許されるすべてのひねりについて」の仮定が、定理 C から消える（A(b) の結論の側にだけ残る）。A と C が出会う所が、組み立ての中に見える。五つの主定理の主張は、変わらない。

**根拠。**メインが、`TheoremC.lean` の主張と証明を読んだ。四つの性質は、ほぼ、別々の補題として、もう在る。Lean では試していない。解説は `mainInequality.tex` の \S「積公式：一つの数 W を、二通りに測る」。

### 候補 142 への直し（2026-12-03。人が決めた。送った）

レーン A の検査（REPORT_A.md「142-1」）で、依頼の式のままでは通らないことが分かった：局所の損の上界は、成分ごとに $x$ で割って使う（主成分 $x = 1$、階数 1 の指標の成分 $x = t$。どちらにも $T \le$ 上界$/x$ が要る。割った分は、指標が高々 $t$ 個であることから、`sum_index_mul_defectBound_le` の総和で回収する）。上界を $T\,v_p(M)$ にすると、指標の成分で足りない。依頼文の見落としである（調査の見込みを、メインが確かめずに依頼にした）。

決定：
1. **案ア：レベルの素数での入力を $t\cdot T\cdot v_p(M)$ にする**（一つの上界を $x$ で割る形は、保つ）。$T = 2\bigl(3r^2((r+t)r+1)^2 + 150(h^2 + 4t + 2)\bigr)$。$b$ は、式から消える。丸めは、予算と比べる所で一度だけ（もとの依頼のとおり）。
2. 案イ（主成分と指標の成分で、別々の上界を取る）は、いまは行わない。良いひねりの側を、素数の種類ごとに整理する時（`code-quality.md` 7.3.2）に、一緒に検討する。記録だけ。
3. **第 1 波の良いひねりのフォルダ合わせは、候補 142 を待たずに、先に行ってよい。**142 は、その後、新しいフォルダと名前空間の上で行う。

### 良いひねりの `Lifting` フォルダは、p 進ホッジの主題へ（2026-12-03。人が決めた。送った）

第 1 波の報告で、良いひねりに「外の定義に付く補題」が多い（580）と分かった。数えると、`GoodTwists/Lifting`（18 ファイル、約 9,400 行、宣言 481）に固まっていて、名前空間 `New.Lift` の宣言が、このフォルダに 475、`Lib/PadicHodge`（Kisin、KummerCharts）に 489、と二つの主題に半分ずつ分かれている。中身は、整な p 進ホッジ理論（クマーの図とキシン加群の上で、結晶的なコサイクルのカップ積の直交を評価する。局所の損 $\lambda_p$ の評価の本体）で、保型形式も、ひねりも、セルマー群も出てこない。依存：使う先は `Lib` だけ（PadicHodge、General、ClassField、Cohomology）。使われるのは、良いひねりの `LocalLoss`・`LiftRepresentations`・`Denominators` だけ。

決定：**`Lifting` は、`GaloisRepresentations/PadicHodge` へ移す**（下位フォルダ `Lifting` のまま）。第 2 波の段 1 の移動に入れる。対応表（`study/drafts/combined-layout-3/module_map.tsv`）の 18 行を直した。`LocalLoss` は、良いひねりに残す（リベの側の定義を使う宣言が在る。当てはめの側）。前の決定「`New/GoodTwists` は全部、鍵の定理へ」の、この一か所の変更。

### 名前空間の決まりの追加 2：外の構造体に付く補題の書き方、合わせる前の点検（2026-12-03。人が決めた。送った）

1. **ほかの主題の構造体・定義に付く補題は、その構造体の名前空間に置く**（最終形でも）。主題の名前空間には入れない。書く時は、ファイルの中で `namespace 持ち主.構造体 … end` の区画を開く。宣言ごとの `_root_.` と、ファイルの頭の空の `namespace … end` は、やめる（第 1 波で入れた分は、持ち主の主題を合わせる時に、この形に直す）。主題の名前空間に入るのは、主題に固有の定義と、その補題。
2. **合わせる前の点検**：一つの名前空間の宣言が、二つの主題に大きく分かれている時は、置き場所の方を疑う。第 2 波の前に、メインが、名前空間ごとの主題の表（`study/private/par/namespace-subjects/`）を見て、`Lifting` と同じ型（中身が別の主題）のものを拾い、人に尋ねる。

`code-quality.md` 7.6 節に足した。

### 段 2 の進め方の変更：名前空間の付け替えも、監視が、五つの層を一度に（2026-12-03。利用者が、監視のチャットで決めた、と監視から知らせ）

前の決定（段 2 は、作業レーンが層ごとに行い、監視は照合と合流）からの変更。利用者の意向は、「配置を変えるのを、できるだけ早く終わらせたい。ビルドの回数を減らしたい」。

- **段 2 も、監視が、五つの層をまとめて一度に行う**（主題ごと・層ごとに分けない。レーンには渡さない）。第 1 波では、主題一つに 5〜8 回のビルドが要った。一度に当てれば、付け替え前の表 1 回、照合 1 回で済み、途中の間の書き方（`open New`、`_root_` など）も、ほとんど要らなくなる。エラーの直しは、ファイル一つのビルドで確かめる。
- 道具は、複数の主題を一度に受けるように直す。外の構造体に付く補題は、`namespace 持ち主.構造体 … end` の区画で出す。
- 段 1（移動。765 モジュール＋ `Lifting` の 18）は、試しのビルドが通ったら、全レーンを短く止めて合流、印。ファイルの単位では、下の層が上の層を読む import が 208 本残る（ファイルごと動かして、分けるのは後）。

### 候補 146：D を外す書き換えの実施（上界・下界と、その下の定義）。候補 145 も、ここで実施する（2026-12-03。人が決めた。レーンの割り振りと順番は、監視に任せる）

**位置づけ。**「この先の順番」（2026-12-03）の 4。フォルダを合わせる作業の第 2 波が済んだ（印 `snap-20261203-8`）ので、ここから、D を外す書き換えに入る。済んだら、第 3 波（`LiftTower`・`MainProof` を組む。`Setting` を一番上へ）。

**目標の状態**（`code-quality.md` 7.2）。設定のデータ `D : Data P` が現れるのは、最後の当てはめ（主不等式の組み立てと、その直前の、D から対象を作る層）だけ。途中の定理は、D の全体を取らず、要る対象と、名前の付いた仮定だけを取る。一般の定理は、主題のフォルダと名前空間（第 2 波で決めたもの）に置く。D への当てはめは、`src/New` に残し、第 3 波で `LiftTower`・`MainProof` へ行く。

**いまの残り**（メインが、印 `snap-20261203-8` で、`Data P` を引数に取る宣言のあるファイルを数えた。宣言の数ではない。目安）：`New/LowerBound` 67、`New/ThetaLift` 33、`New/AutomorphicForm` 33、`New/UpperBound` 32、`New/NumberTheory` 32、`New/YoungDiagram` 21、`KeyTheorems/PoincareMap` 13、`New/Setting` 9、`New/BesselPoincare` 7、ほかに少し。

**行うこと。**

1. **候補 132 の設計の実施**（設計は、2026-12-02 に承認済み。`DATA_FREE_AC_A.md` の 2 節の署名の案と、3 節の順）。順は、報告のとおり：**A(a) → A(b) → 下界の三つの入力（補助の形式、持ち上げ一本、鎖の行列式）→ C**。その前提になる定義（空間の列、形式の空間、レベル、持ち上げの列。候補 127 の段 2 の残り）を、要る所から先に、D でなく要る成分を引数に取る形にする。
2. **候補 145 の実施**（定理 C を、族を取らない「持ち上げの体積の下界」と、主不等式の側の「積公式の当てはめ」に分ける。本文は、上の候補 145）。C の番で、一緒に行う。**大きな切り方（体積の下界は族を取らない。積公式は主不等式の側）は、決まり。**細かい仮定の束ね方（(i)〜(iv) と補助の形式の主張を、どう分けて述べるか、`F` をどう外に出すか）は、レーンの案でよい（候補 145 の「決めること」）。
3. **候補 129 の（甲）**（下界が「目標 ≠ 0」を仮定として受け取る形）を、C の番で入れる（候補 132 の時からの予定）。

**主不等式の側の形についての知らせ**（解説 `mainInequality.tex` の \S 2.2「抽象的な形：不等式が出る仕組み（案）」。人と、すり合わせの途中。**決まりではない。合わせてほしい、という依頼でもない。**向きを知らせるだけ）。主不等式の組み立ては、ひねり付きの格子（`TwistedLattice`）と、次の仮定だけから出る形に、まとめたい：(H1) `F ψ * volume ψ` がひねりによらない、(H2) `F 1` の無限素点での大きさ、(H3) 素点ごとの良いひねりでの `F` の大きさ、(H4) 短い族、(H5) その指数、(H6) 補うベクトル（大きさと、スカラーを掛けた後の整性）、(H7) `mainAmount ≥ 0`。候補 145 の (i)〜(iv) が (H1)〜(H3)、補助の形式の主張が (H6) に当たる。**積公式の当てはめを、D も、保型形式も出てこない、`TwistedLattice` についての一つの定理として述べられるなら、そう述べて、`NumberTheory/ProductFormula` に置く案を、報告に付けてほしい**（実施は、案を人が見てから）。

**守ること。**
- 五つの主定理、`Statements`、主不等式 `star_inequality` の主張は、変えない。
- 大きな構造体（「ほとんどの定理が受け取る束」）を作らない。定理は、要る対象と仮定だけを取る（7.2、7.4）。尺度の比べ（`HasLogBound`）を D なしにする件は、候補 132 の追加の設計（`Scales`・`ScaleInequalities`）のとおりでよいが、**一番下の三つ（`Setting`・`NumberTheory`・`YoungDiagram`）の中身の書き換えは、まだ始めない**（上界・下界が済んでから、人が決める）。途中の定理が、比べを仮定として受け取る形にする所は、進めてよい。
- 不等式を、丸めない。仮定の数から、結論の数を出す形（7.3.1）。素数ごとの数は、素数の種類で分ける（7.3.2）。存在より、定義（7.3）。
- 名前は、主張の数学で付ける（7.5）。新しく書く一般の宣言は、主題の名前空間に（7.6。第 2 波の決まり。構造体に付く補題は、持ち主の名前空間の区画に）。
- 同じ式を、別名で作り直さない。すでにある一般の形（`stdSpace`、`signedSpace`、`levelOf`、`LevelPlaces`、`AlgForm`、`DescentPair` ほか）を使う。

**報告。**
- **始める前に、レーンごとに、短い見取り図**：自分の主題で、D を取る宣言の数（主張が使う／証明だけが使う）、一般の定理になるもの・当てはめとして残るもの、の内訳と、作業の順。道具は `study/tools/data_dependence.py`。
- **区切りごとに**：D を取る宣言の数の、前後。出口の定理の、新しい署名。主張が変わった宣言の一覧（文書が引くものは、こちらで直す）。型の照合で、設計のとおりにいかなかった所。
- 印は、区切りの時だけ（A(a) が済んだ時、A(b) が済んだ時、下界の入力と C・145 が済んだ時、の三つを目安に。監視の判断で、まとめてよい）。

**根拠と、確かでない所。**設計（候補 132）は、レーン A の報告を、2026-12-02 に人が見て承認したもの。メインは、今回、報告の 3 節（順）だけ読み直した。ファイルの数は、`(D : Data P)` などの文字の検索で、宣言ごとの依存は、数えていない。\S 2.2 の抽象的な形は、Lean では試していない。

### `TWISTED_LATTICE_D.md` への返事：芯の定理として承認。その上に、知りたい量が見える形の定理を、もう一つ（2026-12-03。人が見て決めた。レーン D。候補 146・145 の一部）

メインが、検査済み 42c860a7 の `TWISTED_LATTICE_D.md` と `PLAN146_D.md` を読み、人が決めた。

**1. 案の定理は、「芯」として承認。実施してよい**（順は、見取り図のとおり、C を切り分ける段で）。
- 主張の形（`TwistedLattice`、単射、族 `y` と補うベクトル `z`、ひねりの族 `θ`、`F` の三つの性質、`y` の共体積、`z` の大きさと整性、`θ ι` での指数、三つの和、結論 `-B ≤ c + 2 * δ + n' * (h + G)`）は、そのままでよい。族 `θ` を引数に取り、指数を `θ ι` でだけ仮定する形も、芯としては、そのままでよい。
- **名前と置き場所を、主張の数学で付け直す。**案の名前 `neg_le_covolume_add_index_of_normalized_volume` と、ファイル名 `VolumeLowerBound.lean` は、中身（グラム行列式に `F 1` を掛けた数に、積公式を当てる）と合っていない。体積の下界そのものは、仮定 `hF_arch` の側にある。案を、報告に。
- **単位を揃える。**指数 `e p` は「p の何乗」（和は `∑ e p * log p`）、`a p`・`g p` は「e の何乗」（和は `∑ a p`、`∑ g p`）になっている。どちらかに揃える（素数ごとの数は、p の指数で持ち、和で `log p` を掛ける形を勧める。`code-quality.md` 7.3.2 の、素数ごとの数の見え方と合う）。下の補題（`norm_padic_mul_det_gram_one_le_of_volume_mul_eq`）の仮定の形も、合わせて直してよい。

**2. その上に、定理を、もう一つ置く：知りたい量が、主張に見える形。**同じ `TwistedLattice` の設定で、D も、保型形式も出てこない定理。解説 `mainInequality.tex` の \S 2.2「現実の形」。仮定と結論は、次のとおり（数学の形。Lean の署名は、レーンの案でよい。案を、報告に）。
- 数：`R`（知りたい量）、`M`、`G`、`Ĝ`（仮定に二回ずつ出て、消える数）、誤差 `ε`、`E`、`δ`、`β`、素数ごとの `a p`、`c p`、`e p`。
- (H1) `F ξ * L.volume ξ = F 1 * L.volume 1`、`F 1 ≠ 0`。
- (H2) すべての `σ` で `‖σ (F 1)‖ ≤ exp (-(d * M) + E)`（`d = finrank ℂ V`）。
- (H3) すべての `ι` に、`ι.prime` で許されるひねり `ξ` が在って、`‖ι.iso (F ξ)‖` が `a ι.prime` で抑えられる。
- (H4′) 一次独立な族 `y : Fin n → V` が在って、すべての `i`、`σ` で `L.normSqAt (y i) σ ≤ exp ℓ`、**`ℓ = M - R + 2 * G + ε`**。
- (H5′) その `y` について、すべての `ι` と、`ι.prime` で許される**すべての**ひねりで、指数が `e ι.prime` で抑えられる。**`∑ e p * log p ≤ -(n * Ĝ) + δ`**。
- (H6) 補うベクトル：大きさ `β` と、`γ` を掛けた後の整性、`γ` の逆数の、素数ごとの上界 `c p` を持つベクトルが、`V` を張る（どの `y` にも、その中から選んで補える形。いまの補助の形式の定理と同じ向き）。
- (H7) `0 ≤ M`。
- **結論**：`n * R ≤ n * ε + 2 * n * (G - Ĝ) + 2 * δ + E + ∑ a p * log p + (d - n) * (β + ∑ c p * log p)`。
- 証明は、アダマール（`CovolumeLe` を、長さから）、芯の定理、足し算と引き算だけのはず。(H3) と (H5′) は、互いを参照しない、独立な仮定にする（人の決定：指数は「すべての許されるひねり」のまま。証明の中で、(H3) のひねりに特殊化する）。
- **主不等式 `star_inequality` は、この定理の当てはめにする**：`R = m * totalRemainder`、`M = mainAmount`、`G`・`Ĝ` は利得の和と、整数に丸めた和、`n` は定理 B から。当てはめの側に残るのは、誤差を `f a (log b)^5` にまとめる、大きさの比べだけ、という形を目指す。そうならない所（当てはめの側に、仕組みが残る所）が在れば、報告に。

**3. 見取り図（`PLAN146_D.md`）は、そのままでよい。**定理 C の出口（族を取らない。`F`、体積との積が一定、無限素点と素点での評価、その和を、別々に。目標の次元が `0` でないことは仮定に）は、上の (H1)〜(H3) に、そのまま渡る形にする。

**確かでない所。**メインは、案の署名を読んで、2.2 の証明の段と対応させた（Lean では試していない）。2 の結論の式は、メインが、仮定から手で出したもの。(H5′) の和の式は、いまの組み立ての段 (2) の `∑ e p * log p ≤ d * I - n * Ĝ` に合わせた。

### 候補 146 への補い：途中の D 版の定理は、最後には無くす（2026-12-03。利用者が、監視のチャットで確かめた。監視が、全レーンに配った）

「一般の定理を足して、D 版の定理を、その当てはめに替える」のは、途中の形である。**途中の D 版の定理は、最後には、全部無くなる。**
- 自分の分の一般の定理が出そろった区切りで、使い手を、一般の定理を直に呼ぶ形に付け替え、途中の D 版の定理を消す（ほかのレーンの使い手が残るものは、表にして報告）。
- 新しい D 版の補題を増やさない。包みを磨かない。
- 消さないもの：D から対象を作る定義と、その基本の補題。`star_inequality`。五つの主定理。一番下の三つ（`Setting`・`NumberTheory`・`YoungDiagram`）の中身。
- 「D を取る宣言の数」は、定理と定義に分けて報告する。
- 候補 146 の本文の「D への当てはめは `src/New` に残し、第 3 波で `LiftTower`・`MainProof` へ」は、「残るのは、D から対象を作る定義の層と、最後の当てはめだけ」の意味である（監視の読みのとおり）。
- 文書が引く D 版の定理の名前は、消える。文書は、こちらで、取り込みの時に直す（コードが先）。

### 候補 146 への補い 2：塔の層も、無くす。定義も、D でなく、要る成分から作る（2026-12-03。人が決めた。監視へ。レーンの割り振りと時期は、監視に任せる）

**人の認識。**「D を外す」とは、最後の組み立ての所のほかでは、D を読み込まないこと。**「D から対象を作る定義の層」（塔の層）も、残さない。**前の補い（「消さないもの：D から対象を作る定義と、その基本の補題」）と、候補 146 の本文（「残るのは、D から対象を作る定義の層と、最後の当てはめだけ」）を、ここで直す。

**目標の状態。**D を読むのは、次のものだけ。
- `Data` の定義と、データの存在の定理。
- 主不等式の当てはめ：D から成分を取り出して、一般の定義と定理に渡す所と、大きさの比べ。
- その先（片側の評価から、リーマン予想まで）。

**いまの方針（案 2）：定義を、D でなく、要る成分から作る。**
- 空間の列は、体と、階数・本数から。重さ（ヤング図形、行の長さ）は、素点の集合と、長さの数から。レベルと指標は、体と、レベルの整数・選んだ素点から。形式の空間、持ち上げの列、ポアンカレ写像、目標の格子は、それらから。D は、最後に、成分を取り出して渡すだけにする。
- 定理だけでなく、**定義についても、D 版を無くす**（定義の D 版を、成分からの定義の当てはめとして残すのは、途中の形）。成分からの定義は、主題のフォルダと名前空間に置く。
- 成分のまとめ方は、これまでの決まりのとおり：大きな束（ほとんどの宣言が受け取る束）を作らない。まとめるなら、主題ごとの、小さな束（`code-quality.md` 7.2、7.4。候補 132 の追加、候補 137 の時の決定）。
- レーン C の「前提の定義を、D でなく要る成分で」（候補 127 の段 2 の残り）は、この向きである。定理のための、一時的な形でなく、定義そのものにする。

**理想（案 3）。いまは、目指さない。知らせるだけ。**塔の全体を、抽象的な性質で述べる（「空間の列と、持ち上げの列と、形式の空間が在って、これこれの関係を満たす」という対象についての定理にして、D からそれを作るのは、最後の一か所）。ひねり付きの格子（`TwistedLattice`）のように、うまく切り出せる所が在れば、案を、報告に。

**報告してほしいこと**（とくに、レーン C）。
- この方針で、いまの見取り図が、どう変わるか。定義を成分から作る作業の、量と順。
- 成分のまとめ方の案（どの束を、どの主題に置くか）。引数が多くなりすぎる所。
- 一番下の三つ（`Setting`・`NumberTheory`・`YoungDiagram`）の中身を、いつ、どこまで触ることになるか（重さと添字の定義が、ここに在る。**書き換えは、まだ始めない。**案を見て、人が決める）。

**確かでない所。**メインは、レーン C の見取り図を、読んでいない。定義を成分から作った時に、依存型（空間の型が、数に依る）の照合で、どこが難しいかは、見ていない。

### `REPORT_D.md` の「146-C-格子-案」「-1」「-2」への返事：署名に、直しは無い（2026-12-03。人が見て決めた。レーン D）

メインが、検査済み 627d1ce8 の `REPORT_D.md` の三つの節を読み、解説 `mainInequality.tex` \S 2.2 の「現実の形」と、\S 2.3 の計算（`star_inequality` の本文を読んで確かめたもの）に、突き合わせた。

- **署名に、直しは無い。**`mul_remainder_le_of_short_family` の仮定と結論は、\S 2.2 の (H1)〜(H7) と結論に、項ごとに一致している。単位、有限集合 `U ⊇ S` についての和の形、指数の仮定と良いひねりの族の独立、補うベクトルを「張る集合」で渡す形も、よい。
- **名前は、いまのままでよい**（二つとも）。
- **古い定理 C**（`integral_forms_long_of_targetIndexNorm_le`）は、使い手が無くなっていれば、消してよい（候補 146 への補い 1 のとおり）。文書は、こちらで直す。
- **`F` を、定義にするか、存在のままにするか。**体積の下界の出口（`exists_normalizedChainVolume_at_goodTwists`）は、いま、「`F` が在って、…」の形である。候補 145 では、`F` を定義にする形（存在より定義。`code-quality.md` 7.3）を勧めた。どちらにするか、理由と一緒に、レーンの考えを、報告に（比較作用素・行の基底・貼り合わせの格子・真空の選び方を、定義にできるか、が要点のはず）。急がない。
- 今回は、署名の案を、返事の前に実装まで進めた。結果は、頼んだ形のとおりなので、そのままでよい。**主張の形を新しく決める所は、次からは、案の段階で一度止めてほしい**（人が見るため）。

**確かでない所。**メインは、報告の中の署名を読んだだけで、Lean の本文は読んでいない（検査済みの版は、まだ、こちらの版に来ていない）。

### 「146-下界-Hecke 逆数-案」への返事：補題は承認（直しあり）。定義は、消さずに、D だけを外す（2026-12-03。人が見て決めた。レーン D）

メインが、検査済み e71ab076 の `REPORT_D.md` の節「146-下界-Hecke 逆数-案　法の冪と二つの有限積」と、いまの定義 `normalizedHeckeValueReciprocal`（`New/LowerBound/HeckeValues/HeckeValueFactors.lean`）を読み、人が決めた。

**ア. 二つの補題（打ち消し、埋め込みでの評価）は、承認。ただし、直す。**
- **置き場所と名前。**主張は、任意の複素数の有限積についてのもので、`L` 値も、類体論も出てこない。`NumberTheory/ClassField/.../LValues` でなく、土台の代数の所（`Foundations`）に置く。名前も、有限積の式として付ける（「比」「正規化」は、当てはめた時の意味）。
- **評価は、添字ごとの上界で**（`code-quality.md` 7.3.1。丸めない）：`∀ i ∈ s, ‖σ (G i)‖ ≤ exp (a i)`、`∀ j ∈ t, ‖σ (B j)⁻¹‖ ≤ exp (b j)` から、`exp (2 * (∑ i ∈ s, a i + ∑ j ∈ t, b j))`。共通の `a`、`b` の形は、そこから出る。
- **意味の無い定義は、作らない。**式 `q⁻¹ * ((∏ G) * ∏ B⁻¹) ^ 2` に名前を付けず、補題二つだけにする（定義が要るなら、理由を、報告に）。

**イ. いまの定義 `normalizedHeckeValueReciprocal` は、アの式で置き換えて消さない。D だけを外す。**
- この定義は、「どの `L` 値の比を、どう組み合わせた数か」が、定義を読めば分かる：法のノルムの冪の逆数と、主な組の逆数 `G a ϑ` の積、分岐した組の比の逆数の積の、二乗。これを、任意の添字型と任意の数に置き換えると、D は消えるが、作っているものが、呼び出す側にしか見えなくなる。
- 直した形：**臨界の組の有限族（主な組、分岐した組）、ひねり、法の指数、主な組の逆数の族を、引数に取る定義**（数論の対象は残す。D から決まる添字集合 `heckeMainIndices D`、`lowerExchangeRatioIndices D` と、段 `j` は、当てはめの側が渡す）。打ち消しと評価の証明は、アの補題を呼ぶだけにする。置き場所は、`L` 値の主題でよい。
- 臨界の組 `CriticalPair` と、ひねりの型が、まだ D を取っているなら、それらが成分からの形になるまで、いまの定義を残す（急いで消さない。補い 2 の順のとおり）。

**全レーンへの決まり（補い 3。`code-quality.md` 7.2 に足す）。**
> D を外す時、数学の対象（空間、形式、`L` 値、臨界の組、ひねり、レベル）は、引数に残す。任意の添字型と任意の数に置き換えて D を消すのは、純粋な計算の補題に限る。意味を持つ定義を、そういう補題で置き換えて、消さない。

理由：書き換えの目的は、作っているものが読めること（D を取る宣言の数を減らすことではない）。型を全部はがせば、D は消えるが、対象も消える。

**確かでない所。**メインは、案の署名と、いまの定義・打ち消しの補題を読んだ。`CriticalPair` と、ひねりの型が、いま、どこまで D に依るかは、見ていない。

### レーン D の六つの案への返事（2026-12-04。人が見て決めた。`REPORT_D.md`、検査済み 08b4372a）

メインが、六つの節を読み、人が決めた。どれも、署名の案の段階で、Lean では試していない、と報告に在る。

**そのまま承認。実施してよい（四つ）。**
- **146-下界-逆比の有限素点評価-案**（`ClassField.AutChar.norm_padic_inv_mul_lValueNormRatioProd_le`）。数論の対象（CM 体、指標の族、ひねり、素点の集合、評価点）が引数に残り、評価点ごとの上界 `a i k` の和で、丸めていない。新しい定義も無い。**この形が、手本**（補い 3、`code-quality.md` 7.3.1）。
- **146-下界-比較作用素-案**。`IsComparisonOperator` を解いて、使う補題ごとに、要る性質だけを直に渡す。新しい構造体を作らない。切り替えの順も、案のとおりでよい。
- **146-下界-Rallis 類作用素-案**（`doubleCosetSum_mem_universalLevelAlgebra`）。レベルの意味を保った一般の形で、よい。
- **146-下界-Rallis 級数-案**（`AlgHom.exists_eq_actions_of_hasSum_inner`）。土台に置く、でよい。

**146-C-F（鎖の逆体積 `F`）。案を承認。**
- `F` の式は、成分（比較作用素、空の行の組、真空の点、法の指数）を入力に取る定義にする。入力を固定して、積の不変性・非零・無限素点の評価・有限素点の評価を述べる。
- 標準の入力をそろえて `F` を出す `exists_normalizedChainVolume_at_goodTwists` は、当面、存在定理のままでよい（入力の選び方を定義にできた時に、見直す）。
- **表の「法の指数と定数」を、鎖の因子分解から直接読める署名にする所は、実施する。**ほかの入力（短い行の基底、貼り合わせの格子、真空の点）を式にする件は、急がない。

**146-下界-鎖の相殺-案。補題は承認。ただし、置き場所と名前を直す**（ヘッケの逆数の案への返事と、同じ）。
- 案の `ThetaLift.normalizedChainVolumeReciprocal_mul_eq` は、任意の型・任意の添字集合・任意の複素数についての、有限積の打ち消しである。持ち上げも、体積も、出てこない。**土台の代数に置き、式として名前を付ける。**
- **「鎖の逆体積」という名前は、実際の対象（持ち上げの列、比較作用素、ひねり）を引数に取る定義に付ける。**146-C-F の `F` の定義が、それに当たる。
- **(H1) に当たる定理は、その `F` と、実際の体積（`TwistedLattice.volume`、または鎖の持ち上げの `normDet` の二乗）についての等式として述べる。**証明が、有限積の補題を呼ぶ。
- **すでに入っている、任意の数の有限積としての `ThetaLift.normalizedChainVolumeReciprocal`**（と、同じ形の `normalizedLiftVolumeReciprocal` などが在れば、それも）は、補い 3 の点検の対象に入れて、同じ扱いにする案を、報告に。

**補い 3 への追加（全レーン。`code-quality.md` 7.2 に足した）。**
> 純粋な計算の補題（有限積の式、行列式の式など）は、土台に置き、式として名前を付ける。数学の名前（体積、`L` 値、ひねり、持ち上げ）は、その対象を引数に取る定義と定理に付ける。

### 候補 146 への補い 4：意味を持つ量の名前は、消さない。成分を引数に取る定義として、付け直す（2026-12-04。人が決めた。全レーン）

メインが、補い 3 の点検の一覧（`REPORT_{A,B,C,D,E}.md`）と、見取り図の「補い 2」（`PLAN146_{A..E}.md`）を読み、人が決めた。

**決まり（`code-quality.md` 7.2 に足した）。**
> D 版の定義を消す時、評価の中で意味を持つ量（誤差の項、損、利得、因子、素数の種類の集合、構成の途中の対象）は、成分を引数に取る定義として、名前を残す。式に展開して、名前を消さない。一か所でしか使わない、意味の薄い略記は、展開してよい。

理由：不等式を丸めずに、出どころの量のまま運ぶ（7.3.1）には、量に名前が付いていることが要る。素数ごとの評価を種類で分ける（7.3.2）には、種類に名前が付いていることが要る。D 版の定義を消す（補い 1・2）のは、成分からの定義に置き換えるためで、名前を無くすためではない。

**点検の一覧の扱い。**
- **そのままでよいもの**（対象を残して、一般の構成に付け替えたもの）。A：`initialCutPoints`、`movedDatum`、`unfoldedPeriod`、`doubleLiftRealFactor`、`cutPoints`、`cutMultiplicity`。D：`liftCompression`、`comparisonDet`、`chainDeterminant`、`singleLiftDeterminant`、`heckeMainPair`、`exchangePairAtPoint`、`gluingClassSum`。E：`liftTargetRep`、`integralRamifiedAt`、`heckeTransferScale`。B：`peterssonRestrictPoint`。C：該当なし、のとおり。
- **そのままでよいと見ているもの**（組み合わせ的な対象を、一般の型にしたもの。害が見えれば、報告に）。A：`cutSumAt`・`cutSum` → `weightedCutSum`、`lowerChainCutScale` → `iteratedCutIntegral`。B：`turnPathDatum`、`applyPathTurns`、`firstLastPathDatum`、`GridPathDatum`。
- **名前を付け直すもの**（成分を引数に取る定義として。D 版に戻すのではない）。
  - **A**：誤差の項 `restrictionLogError`、`stirlingLevelExcess`、`expandedTranslationLogBound`、`chainLogClassCount`、`chainCombinationLogError`（`compositeLiftLogError` が、名前の付いた項の和として読めるように）。シーソーのシュワルツ関数 `seesawDatum`。
  - **E**：素数の種類 `ordinaryPrimesModLifts`、`ordinaryPrimesOffModLifts`、`exceptionalSmallPrimes`、`IsLossFreePrime`。損 `ordinaryPrimeLoss`（候補 144 で作ったもの。種類ごとの損の定義と、種類ごとの和の補題が、名前で読めるように。見取り図の「補い 2」の順 1 のとおり、分類と費用を、成分から作る定義にする）。
  - **D**：正規化した逆体積の二つ（六つの案への返事のとおり。対象を持つ定義に、名前を付ける）。
- **レーンが判断して、報告するもの。**B：`firstPathIntegralFactor`、`lowerChainPairingFactor`、`lastPathPeriodTermCount`、`turnsPeriodFactor`。D：`chainGramIndexConstant`、`chainGramIndexFactor`、`chainGramCoefficient`、`chainDeterminantFactor`。評価の式（補助の形式の大きさ、鎖の行列式の因子分解）に、項や因子として現れるなら、付け直す。証明の中の、一度きりの略記なら、そのままでよい。どちらにしたかを、理由と一緒に。

**見取り図の「補い 2」について。**五つとも、受け取った。向きは、そのままでよい（C の成分の表に、ほかが合わせる。大きな束を作らない。一番下の三つは、読み取りと境界の照合まで）。一番下の三つの書き換えの案は、出た時に、人が見る。D の見取り図の `chainRatioFactor`（任意の数の積）は、補い 3 への追加（純粋な計算は土台に、式として名前を。数学の名前は、対象を持つ定義に）に合わせる。

**確かでない所。**メインは、一覧と見取り図を読んだだけで、消した定義の中身は、読んでいない。「そのままでよい」の判断は、報告の説明による。

### 移動の進め方：区切りの印ごとに、D を取らなくなったファイルを、主題のフォルダへ（2026-12-04。人が決めた。監視へ）

第 3 波（残りの約 300 ファイルを、`LiftTower`・`MainProof` へ）を、D を外す作業が全部済むまで待たない。**区切りの印を付ける時に、その時点で D を取らなくなったファイル（`Data` を、直にも、import を通しても読まないもの）を、下の層の、主題のフォルダへ動かす。**最後に残った、D を読むファイルだけを、最後の層に組む。
- 新しく書く一般の宣言は、これまでどおり、はじめから、主題のフォルダと名前空間に。
- 動かすファイルの行き先は、対応表（`study/drafts/combined-layout-3/module_map.tsv`）の主題を目安に、監視が決める。迷うものは、動かさずに、一覧にして知らせる。
- 一回ごとの量は、小さくてよい。動かすものが無い印が在っても、構わない。
- 塔の層を残さない（補い 2）ので、`LiftTower` という層は、最後には、無くなるか、ごく薄くなる見込み。最後の層の名前と中身は、D を読むファイルが絞れた時に、人が決める。

**印について。**夜の間の変化が大きい（377 ファイル）ので、区切りを待たずに、適当な所で、印を一つ付けてよい（人の指示）。こちらで取り込んで、文書を直す。

### レーン E の二つの案への返事（2026-12-04。人が見て決めた。`REPORT_E.md`、検査済み 2588fd38）

**146-追加-Bessel-写像-接続（`besselPoint`、`besselForm`）。局所の入力は、局所のベッセル系の定義と一緒に作る。**
- 点は、案の `MatchesGradedSpace.besselPoint`（対応 `X` と、無限素点ごとの局所の点から）、線形形式は、既存の `X.besselPeriodFunctional` で、よい。
- その元になる局所の二つの入力（局所の点、局所の平均の正規化と値のベクトル）は、評価する所で、その都度取り出すのでなく、**局所のベッセル系の定義と一緒に作る**。組 `(besselPoint, besselForm)` は、その系から決まる定義として、**名前を残す**（補い 4）。シーソー恒等式（`IsSeesawScale`）と、射影つきのポアンカレ写像に、同じ組を渡していることが、名前で読めるようにする。
- 一緒に作ると、局所のベッセル系の定義が重くなりすぎる、などの事情が在れば、報告に。

**146-追加-Bessel-レベル-指数（`relIndex_latticeStabilizer`）。有限イデールの条件を、仮定にする。**
- 案の署名（`IsSplitSquarefree Q (S.N : E) S.piN`、`Q.card = Core.numInfPlaces E` から、指数 `= (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E`）で、よい。この等式が使うのは、「`piN` が、分裂する `f` 個の素点で、ちょうど一回ずつ割れる」という局所の性質だけで、整数 `π : 𝓞 E` から来ることは、使わない（要る仮定だけを取る。`code-quality.md` 7.2）。
- 「整な有限アデールが `Ô E ∙ piN` に入ること」と、「`Q` での剰余が零であること」の同定は、同じ有限イデールの条件のもとの、一般の補題にする。
- 標準からは、`D.isSplitSquarefree_piNIdele` と `card_placesDividingLevelGenerator` を渡す。

**確かでない所。**メインは、二つの案の節と、一行の要約を読んだ。局所のベッセル系の定義は、読んでいない。

### すでに動かした層の中で、Data を読むモジュール（62）の扱い（2026-12-04。人が決めた。監視へ。作業は、フォルダの持ち主のレーン）

監視の一覧（`study/private/par/for-main/moved-but-reading-Data.txt`）：第 1 波・第 2 波で下の層に動かしたモジュールのうち、import の閉包で `New.Setting.Data` を読むものが 62（`KeyTheorems.GoodTwists` 32、`AutomorphicTheory.ThetaFunction` 18、`AutomorphicTheory.ThetaLift` 7、`KeyTheorems.PoincareMap` 4、`AutomorphicTheory.AutomorphicForm` 1）。メインが、印 `snap-20261203-8` のソースで見た所：61 のうち 40 は、本文に `Data` も `Parameters` も出てこない。`Data` に届くのは、`src/New` に残るモジュール（`New.NumberTheory.Twists.TameCharacters`、`New.NumberTheory.Levels.LevelM.ChosenPlaceFamily`、`New.YoungDiagram.Indices.RowIndices`、`New.YoungDiagram.Sizes.TruncatedDiagramCounts` など）を読んでいるため。`New.Setting.Data` を直に読むのは 3。

**扱い。上の層へは、戻さない。**持ち主のレーンが、段の切れ目で、次の三つに分けて、片付ける。
- **ア. import が残っているだけ**（その先の宣言を、何も使っていない）：import を外す。
- **イ. `Data` に関係ない宣言を、`Data` を読むモジュールから借りている**：その宣言を、`Data` を読まないモジュールに切り出して、下の層の、主題のフォルダへ動かす。借りる側の import を、そちらに付け替える。切り出す元が、一番下の三つ（`Setting`・`NumberTheory`・`YoungDiagram`）の中に在る時：**宣言を、そのまま、別のファイルに分けて動かすだけなら、行ってよい**（中身の書き換えではない。候補 137 の時の「置き場所だけの移動」と同じ扱い）。主張や定義を変える必要が出たら、止めて、案を報告に。
- **ウ. 本当に、`Data` から作った対象を使っている**：候補 146 の対象。済むまで、いまの場所に置いたまま、一覧に残す。

**数える。**区切りの印のたびに、この数（下の層で、`Data` を import の閉包で読むモジュール）を、監視が数えて、知らせる。ア・イ・ウの内訳も、分かる範囲で。最後に 0 になれば、「`Data` を読むのは、最後の層だけ」が、ファイルの単位でも成り立つ。道具は `study/tools/modules_not_importing.py`。

### 候補 146 への補い 5：一番下の三つ（Setting・NumberTheory・YoungDiagram）の型から、いま、D を外す（2026-12-04。人が決めた。監視へ。担当のレーンは、監視に任せる）

監視からの知らせ（下界の残り：定理 424・定義 218、A(b) の残り 25 の、ほとんどが、一番下の三つの型を待っている）を受けて、人と相談して決めた。

1. **時期：いま。**上の残りが、ほぼ全部ここを待っているので、後に回さない。
2. **範囲：まず、待たれている型と、それに直接付く定義。**
   - `YoungDiagram`：`RowIndex`、`GridIndex`、`basisNumber`、`signsW`、`TruncatedDiagramCounts`、列・重さ・各段の階数。
   - `New.NumberTheory.Twists`：`CriticalPair`、`TameChar`、`Twist`、`MFoldTwist`。
   - `New.NumberTheory.Levels`：選んだ素点の族（`chosenPlace`）、標準のレベル、レベルの素点。
   - レーン E が待っている `gain`、`collisionSum`。
   - 三つのフォルダの残り（量の定義、素数の和など）は、その次の段。
3. **形：成分を引数に取る定義にする**（補い 2・3・4 のとおり）。印 `snap-20261204-1` で読んだ限り、どの型も、D を、少数の成分を取り出すためだけに使っている：
   - `TameChar`・`Twist`：体 `E` と、素であるべき数（`D.M * D.N`）。
   - `CriticalPair`：体 `E`、無限素点 `Φ`、選んだ素点かどうか（`D.IsChosen`）、上限（`t` と `4b`）。
   - `RowIndex`：`k` と `m`（`shape_eq_rowBasisShape` が、すでに在る）。
   引数の束ね方（素点の集合を一つの構造にするか、など）は、担当のレーンが案を出す。数学の対象として意味のあるまとまり（補い 3）は、束ねてよい。
4. **進め方：旧名は、一時の略記として残してよい。**たとえば `D.TameChar` を、成分版に D の成分を入れた略記にしておけば、上のレーンは、それぞれの都合で付け替えられる。**略記は、最終形ではない**：使い手が無くなったら、消す。消す時点を、担当のレーンが、報告に書く。
5. **名前は、最後に、きちんと整理する**（人の指示）。付け替えの途中では、仮の名前、旧名の略記が残ってよいが、D を外し終えた時点で、
   - 同じものに、二つの名前（D 版と成分版、略記と本体）が残っていないこと、
   - 名前が、主張と定義の数学から付いていること（`code-quality.md` の名前の節。由来や、移行の都合で付けた名前を残さない）、
   - 名前空間が、置き場所と合っていること（`New.Data.` の下に、D を取らない宣言が残っていないこと）
   を、監視が、全体について点検する。点検の結果（残った名前の一覧と、直す案）を、報告に出す。直す前に、案を見せる。

担当と順番は、監視に任せる。上のレーンが、待たずに進められる段を先に進めるのは、そのままでよい。

### 補い 5 の三つの案（`BOTTOM146_A.md`・`BOTTOM146_D.md`・`BOTTOM146_E.md`、検査済み 483e3695）への返事：三つとも承認。新しく入れる名前のうち四つは、実装の前に、付け直す（2026-12-04。人が見て決めた。レーン A・D・E）

三つとも、形は承認。成分の取り方、置き場所、既存の定義（`AutChar.tameChars`、`LevelPlaces`、`DiscreteSeries.RowBasisIndex` など）を使うこと、束を作らず別々の引数にすること、旧名の略記、実装の順は、案のとおりでよい。三つの案どうしの接続（A の `allowed` と D の素点の述語、D の `LevelPlaces` の組み立てに A の `ϑ.Q` を渡すこと）も、案のとおり。

1. **新しく入れる名前のうち、次の四つは、実装の前に、主張と定義の数学から付けた名前の案を出し直す**（いまなら、使い手が無い）。案は、短く（名前と一行の理由）。出したら、返事を待たずに、その名前で実装を進めてよい（報告に書く。直しがあれば、後で言う）。
   - D：`NumberFields.FinPlace.DividesGenerator π w`（中身は `π ∈ w.asIdeal`）。「Generator」は、使い道（レベルの生成元）から来ている。元 `π` を素点 `w` が割る、という主張の名前に。Mathlib に、同じ述語の名前が在れば、それを使う。
   - D：`NumberFields.FinPlace.chosenPlace π p`（添字から素点を取り出す射影）。一般の場所に、「chosen」という、使い道の名前。
   - D：`AutomorphicForm.LevelPlaces.ofChosenAndTwist`。同じ。中身（素点の族と、素点の有限集合から作る）の名前に。
   - A：`TameChar.datum`。何であるか（重さ 0 の指標と、剰余指標の組）が分かる名前に。
   旧名の略記（`D.IsChosen`、`D.chosenPlace` など）は、いまの名前のままでよい。
2. **E の「At」の付いた名前（`signsWAt`、`paramWAt`、`columnCountAt`、`liftWeightAt` など）と、追加する `positiveRankAt`、`gridSignsAt`、`gridParamAt` は、いまは、そのまま。**D 版の旧名が消えた時点で、「At」を外した名前に戻すことを、最後の名前の点検（補い 5 の 5）の項目に入れる。`D.shape` に、`D.k` でなく `D.n 0` を渡すのも、移行の間だけ（最後は `k`）。
3. **A の `CriticalPair` の、型の引数に入る上限（`pointUpper`、`weightUpper`）は、今回は、案のとおり。**数学としては、臨界の組は「指標 ν と整数 z で、1 ≤ z ≤ c(v)」で、上限 `z ≤ t`、`c(v) ≤ 4b` は、有限個に限るための枠である。上限の無い型と、範囲の条件に分けることは、D を外し終えてからの、改善の候補として記録する（いま分けると、使い手の書き換えが二重になる）。
4. **D の `chosenLevelPrimeIndex` は、上の使い手が 0 件。**一般の場所（`NumberFields.FinPlace`）に移さない。持ち主のフォルダの中で、使う補題のそばに置くか、使い手が無ければ消す。どちらにしたかを、報告に書く。
5. D の利得と衝突和（`ThetaFunction.localPrimeSum`、`localPrimeSumTotal`、`gainAtPrime`、`IsCollision`、`collisionSum`）は、案のとおり。「相手の素点」を関数 `partner : ℕ → Φ` で渡す形、五つを名前付きで残すことも、よい（補い 4 のとおり）。

### レーン A の「分母消去-根から離れる指数の存在-案」への返事：存在でよい（この場所に限った判断）（2026-12-04。人が見て決めた。レーン A）

`rootAvoidingIndex`（`KeyTheorems/GoodTwists/Denominators/HeckeStrings.lean`。候補の有限集合の最小元。空なら 0）をやめて、指数を存在で運ぶ案は、**承認**。

- 理由（印 `snap-20261204-1` の定義と使い手を読んで確かめた）：使い手は一か所（補助の素点を選ぶ定理。`TaylorWilesPlaces.lean`）で、結論が存在の主張であり、指数は `γ ^ i` の証人として一度使われて、結論には現れない。使っているのは「どの根も避ける」性質だけで、最小であることも、範囲も使っていない。空なら 0、という値には意味が無い。局所的な話である。
- 案の署名のとおり、範囲（`i ≤ poly.natDegree`、`i ≤ card n`）を主張に出すこと。外側の出口は変えないこと。
- **これは、この場所についての判断で、決まりの変更ではない。**`code-quality.md` 7.3（存在より、定義）は、そのまま。定義を存在に替えたい所が、ほかに出たら、その都度、案を出して、人に確かめる（人の指示：決まりは増やさず、都度確認する）。

### レーン C の「146-ファイル-5 — 臨界値の持ち上げに渡すレベルの素点（案）」への返事：不分岐そのものを、仮定に受け取る（2026-12-04。人が見て決めた。レーン C）

`lValueData`（`New/ThetaLift/PairLifts/CharacterLiftNorm.lean`）を、D なしで書くときの、レベルの素点の受け取り方は、C が挙げた三つのうち **(b)**：レベルの素点 `places : LevelPlaces E` と、**実際に使う積の指標の不分岐**を、仮定として受け取る。

```lean
-- 形の目安（引数の名前と順番は、C に任せる）
ClassField.CriticalPair.lValueData (H : p.HasLiftRank n) (ϑ : ClassField.TameChar E levelModulus)
    (places : LevelPlaces E)
    (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1) : LValueData E n
```

- 理由：数学として要る条件は、「レベルが、指標 ν ϑ の分岐する素点を含む」ことで、構造体 `LValueData` の欄 `unramified` も、この形である。C の勧める形（`allowed ∪ ϑ.Q ⊆ places.places`）と (a)（二つの包含）は、その十分条件で、臨界の組の型の引数 `allowed`（有限個に限るための枠。あとで型から外す候補として記録してある）に触れる。定義が、それに寄りかからない方が、あとの整理が楽である。
- **補題を一つ添える**：二つの包含（`allowed ⊆ places.places`、`↑ϑ.Q ⊆ places.places`。または和集合の形）から、上の不分岐が出ること（既存の二つの `tamePart_eq_one` から）。標準の当てはめ（`D.levelPlaces ϑ`）は、この補題を呼ぶ。
- 8 つの宣言は、案のとおり、同じコミットで切り替えてよい。旧名の略記は、いままでどおり。
- 仮定の式の書き方（`p.tamePart w * ϑ.tamePart w = 1` か、`(p.tamePart * ϑ.tamePart) w = 1` か）は、`unramified` の欄と定義上で合う方を、C が選ぶ。

### 四つの案への返事：C の 146-ファイル-14、E の 146-ファイル-8・15・18（2026-12-04。人が見て決めた）

**共通の考え方。**大きさの比べ（標準のデータの数どうしの大小）は、仮定に出してよい。中身のある議論（場合分け、位数の議論、図形の勘定）まで仮定に出して、補題を足し算だけにしない。定義は、数学として要る条件そのものを仮定に取り、その十分条件（標準のデータの事情）に寄りかからない。

**1. レーン C「146-ファイル-14-因子の族」：C の勧めのとおり。**
- 共通の選んだ素点 `chosen : I → FinPlace E` を一つ取り、ひねりごとのレベルの素点は、`LevelPlaces.ofFamilyAndFinset chosen ϑ.Q` で、その場で組み立てる。仮定は、`h_apart`（各 ϑ で、`chosen` と `ϑ.Q` が、共役を含めて離れている）と、`h_unram`（`chosen` と `ϑ.Q` の外で、`p.tamePart w * ϑ.tamePart w = 1`）。
- 「選んだ素点は共通で、ひねりの素点だけが変わる」ことが、引数の形に出る。ひねりごとの `LevelPlaces` を関数で受け取って、一致を別に仮定する形（添字の同値を持ち回る）は、取らない。
- 146-ファイル-5 の返事（`lValueData` は、`places` と不分岐を仮定に取る）とは、`places := ofFamilyAndFinset chosen ϑ.Q` で、`h_unram` を、そのまま渡す形でつながる。

**2. レーン E「146-ファイル-8」（印付き素点を誘導する場所での列数）：形を変える。**
- いまの補題（`IsMarked.card_mul_transferExponent_add_sum_lowColumns_le`）の証明は、(i) 場所ごとの評価、(ii) 足す、(iii) 大きさの比べ、の三つでできている。(i) には中身が在る（印付きの素点を誘導する場所は b の素点でないので、重さが `a / x₁`。`p ≤ m` と `m ≤ p` の場合分け。後者では、`-p` の位数の議論から、その場所が a の素点に入る）。
- 案（(i) と (iii) を、どちらも仮定に取る、純粋な計算の補題）は、取らない：補題に残るのが、足すだけになり、(i) の置き場所が無くなる。
- **(i) を、成分で書いた補題として、同じファイルに残す。**印付きの素点の条件のうち、実際に使うもの（その場所での重さ、位数の条件、a の素点への所属）と、要る大きさの比べを、名前の付いた仮定として受け取る。場合分けの議論は、この補題の証明に残す。
- **和の補題は、その上に置く。**(i) を呼んで足し、(iii) の比べを、仮定として受け取る。二つを、同じコミットで入れる。場所の集合と、a の素点の集合を、別々の引数で取る点は、案のとおりでよい。

**3. レーン E「146-ファイル-15」（小さい非分解素数での、図式の比較の損）：形を変える。**
- いまの `liftDiagramLoss_le` は、すでに、四つの項を、同じ一つの数 `u = a / p / m` で抑えて `5 f u` にする形である（印 `snap-20261204-1` で確かめた）。四つの項の本当の大きさは、どれも `u` よりずっと小さく、この補題そのものが、丸めの補題である。
- **`5 * u` の形の、一般の補題（`diagramComparisonLoss_le_of_component_bounds`）は、作らない。**`diagramComparisonLoss` は、定義が四つの項の和なので、「各項が `u` の何倍以下なら、和は `5 u` 以下」は、足し算をしているだけである。同じ一つの `u` で抑える形は、標準のデータの大きさの都合で、一般の主張に持ち込まない（`code-quality.md` 7.3.1、7.3.2）。
- **丸めの補題 `liftDiagramLoss_le` は、当てはめの側に置く。**標準のデータの大きさの比べなので、D を取ったまま、`New/Setting`（大きさの比べのファイル）か、主不等式の当てはめの側に移す（LevelN.Size の件で、監視が返した扱いと同じ）。このファイルの「D を取る宣言 0」は、これを移すことで達成してよい。
- **中身のある補題 `le_divisibilityBound_sub_liftDiagramLoss` は、成分の形にする。**損は、量のまま（`diagramComparisonLoss …` のまま）主張に出す。場所ごとの重さの評価は、既存の入口（`DiagramWeightBounds`）を通す：監視の問い「同じ入口にまとめるか、別々に取るか」には、「既存の入口にまとめる」。

**4. レーン E「146-ファイル-18」（印付き素点での、正規化 Hecke 作用）：E の案のとおり。**
- `scaledSplitHeckeAtLevel` は、包含 `maxCompactAt n v ≤ J`（その素点で不分岐）そのものを、仮定に取る。「π_M π_N のノルムが p と互いに素」を、作用の入口に渡す形は、取らない（作用の定義に、標準のデータの事情を持ち込むので）。
- 標準の場合に、互いに素から包含を導くことは、補題として一つ添える。

### レーン C の二つの案への返事：146-ファイル-21（枝分かれの型）、146-ファイル-26（移送多項式）（2026-12-04。人が見て決めた）

**1.「146-ファイル-21-枝分かれの型」：C の案のとおり、一般の構造体にする。直しを一つ。**
- `SchurModule.IsBranchingMap`（三つの条件 `mul_weylRep`・`weylNormSq_le`・`spans` は、いまのまま。成分を引数に）で、よい。これは、いくつものデータを束ねたものではなく、一つの行列 `br` についての述語で、三つの条件を合わせて、「枝分かれの写像である」という、一つの数学の概念を表す。`code-quality.md` の「大きな束を作らない」には、当たらない。三つの条件を、別々の仮定として渡す形は、取らない（概念の名前が無くなり、使う側の仮定が増えるだけなので）。
- **直し**：`mul_weylRep` の、スカラーの指数（いまの `D.branchExponent τ`。制限のスカラー ∏ τ(π̄_N)^{-n_τ} の n_τ で、証明の中で意味を持つ量）は、式（`diagramWeight (rankAt N) γ (τ, 0) + e τ`）を、じかに書かずに、**成分版の、名前の付いた量**で書く（補い 4：意味を持つ量の名前は、消さない）。成分版の名前は、すでに在るもの（E の案に在った `branchingWeightSumDiff` など）を使う。無ければ、付ける。
- 上界 `bound` を、実際の評価から渡す点は、案のとおり。

**2.「146-ファイル-26-移送多項式」：C の案のとおり、指標を引数に取る。**
- `ClassField.AutChar.integralLiftHeckePolynomial (ν : AutChar E) (l : FinPlace E) (z sourceRank rankIncrease : ℕ) (hν : …) : embValRing[X]`。指標 `ν` を取り、一様化元での値を、定義の中で読む。整であることは、仮定 `hν` で受け取る。
- すでに評価した整な値 `χ : embValRing` を渡す形は、取らない（補い 3：数学の対象は、引数に残す。この多項式は、「指標 ν の持ち上げの、ヘッケ多項式の因子」で、ν が引数に見えている方が、何の多項式かが読める）。

**監視が通した二つ（A の「146-近接対の型の成分化」、C の「146-ファイル-22-係数」）は、人に見せた。直す点は無い。**

### レーン D：「146-署名案-リフト生成元の整射影」への返事（2026-12-04、人が決めた）

対象：`New.Selmer.exists_linearMap_eq_smul_mem_integralForm_of_admissibleData`（`New/LowerBound/RegularFamily/DenominatorForLifts.lean`）を、一般の主張 `GoodTwists.Selmer.exists_integral_projection_operator` に述べ直す案。

- **生成元の標準のデータを、既存の束（`LiftLevel`、`LiftRankBounds`、`LiftWeightSchedule`、`LevelPlaces`、`LiftJumpWindows`）と、ひねり・降下の対・射影子・部分空間に分けること**：よい。
- **レベルの側の束（案の `ProjectionLevelHypotheses`）**：作ってよい。入れるのは、構造の条件（選んだ素点の包含、素点が互いに素で共役と交わらないこと、レベルと類の安定化群の位数の整除）。
  - **名前を付け直す**：「〜Hypotheses」は使い道から付けた名前なので、使わない。中身を言う述語の名前にする。既存の `LiftLevel.IsSplit`、`LiftLevel.IsCommonInertiaOrder` のように、既存の束に付く述語の形がよい。
- **結晶的な側の束（案の `ProjectionCrystallineHypotheses`）**：**数の不等式は、束に入れない。**素数の下界 `h_large`、分離の条件 `h_far`、大きさの上界（`CrystallineSizes` と奇類の長さの数の上界）は、名前の付いた仮定として、主張に並べる。どの定理が、どの大きさの条件を要るかを、主張から読めるようにするためである（D を外す目的の一つ）。
  - 数の不等式を外した後に残る構造の条件（跳びの始点と重さの関係 `h_weight` など）が少なければ、束にせず、明示の仮定にする。束にするなら、名前は上と同じ決まりで。
- 許容のひねり、生成元が部分空間を張ること、セルマーの上界が有限、指定の生成元が非零を、名前の付いた仮定として明示すること：よい。結論を同じ形に保つこと：よい。
- **実装の前に、名前と欄の案を、もう一度見せる**（束の名前、欄の一覧、主張に並ぶ明示の仮定の一覧）。

### 三つの述語の案への返事と、全レーンへの目安（2026-12-05、人が決めた）

**レーン D：「146-署名案-リフト生成元の整射影-2」**
- 一つの述語（案の `LiftLevel.HasSplitPlacesAndStabilizerDivisibility`）には、まとめない。七つの欄を、三つに分ける。
  - レベルだけの条件（`split`、`inertiaOrder`）：既存の `LiftLevel.IsSplit`、`LiftLevel.IsCommonInertiaOrder` を、そのまま二つの仮定として渡す。
  - 位数の整除（`chosenGL_dvd`、`classAut_dvd`）：名前の付いた仮定として、主張に並べる。
  - 降下の対の素点が、レベルとひねりに合っていること（`chosenPlace_mem`、`twistPlace_range`、`twist_tamePart_eq`）：これだけを、降下の対に付く小さな述語にする。名前は、この一つのことを言うものに。生成元の `type_spec` から導けるなら、補題にして、述語は作らない。
- 主張に並ぶ明示の仮定（二十個前後）は、案のとおりでよい。主題ごとに並べ、注釈で区切る（ひねりと生成元／重さと跳び／局所の欠損の不等式／円分の側／奇類の側）。
- これで実装に進んでよい。新しい述語を作った場合は、最終の名前を報告に書く。

**レーン D：「146-署名案-鎖の Gram 形式」**
- 述語 `ThetaLift.HasLastLevelGramScaling` は、作らない。三つの等式（`residueCard_eq_twistNorm`、`index_eq`、`gramFactor_div_matrixCard`）を、名前の付いた仮定として、一般版の主張に並べる。欄が三つだけで、束にしても主張が短くならない。並べた方が、比の形（法のノルムの冪、群の位数の比）の出どころが、主張から読める。
- 分け方（各段で Gram 形式を出し、係数を掛け、最後に群の位数の比を相殺する部分を、一般版の証明に置く）は、案のとおりでよい。実装に進んでよい。
- 同じ三つの等式が、ほかの定理にも繰り返し出てくると分かったら、その時に、中身から名前を付けた述語を、案として出す。

**レーン A：「146-四ブロックの点形式で共有するレベルの案」**
- 述語 `ThetaLift.LValueData.IsLevelCompatibleWithBlocks` は、作らない。四つの持ち上げ（周囲 X と、Y₂・Y₃・Y₁）を、**共通の選んだ素点から組み立てる**形にする。レーン C の「146-ファイル-14」への返事と同じ：共通の選んだ素点を一つ取り、ひねりごとのレベルの素点は、その場で組み立てる。別々の `LevelPlaces` を渡して、添字の全単射と一致を仮定する形は、取らない。
- 多項式の等式、指標の積、`45 < 2 * z`、局所指標の非自明性を、個別の仮定にするのは、案のとおりでよい。
- 共通の素点から組み立てる形にした署名を、報告に書いてから実装する。うまく組めない所が出たら、止めて知らせる。

**全レーンへの目安（監視が配ったもの。目安として残す）**
- 束に入れてよいのは構造の条件。数の不等式は、名前の付いた仮定として主張に並べる。束の名前は、中身を言う述語に。
- 新しい束・述語・定義を作らず、すでに在る型の対象と名前の付いた仮定を並べるだけなら、引数が十数個を超えても、止めずに、署名を報告に書いて実装する。止めるのは、新しい束・述語・構造体を作る時、標準の D 版の主張を変える時、定義を存在に替える時。束を作る前に、定理を中身のまとまりで分けられないかを、先に考える。
- **これは目安であって、決まりではない。迷ったら、案を出す。**
- **引数が十数個を超えた主張は、区切りの時に、数と場所を、監視がまとめて知らせる。**人が一覧で見て、読みにくいものは、分け方を相談する。
- 人の見立て：この辺り（D をほどいた後の、仮定の並べ方とまとめ方）は、後で、さらに整理する必要がありそう。D を外し切った後の、配置の整理の時に、改めて見る。

### 進め方の変更：途中の当てはめを無くす（2026-12-05、人が決めた）

**分かったこと**（監視が数えた。検査済み 08221fe3d）：D が残る定理 670 のうち、途中のほかの D 版だけが使うものが 523、最後の組み立てだけが使うものは 30。当てはめの 9 割が、出口ではなく、途中に在る。理由は、下の定理の**結論**を、上の一般の定理の仮定にして切っているため（上の当てはめが、下の当てはめを呼ぶ）。人の指摘：当てはめが要るのは、最終的な出口の後だけのはず。

**決まったこと**
1. **一般の定理の証明は、下の一般の定理を、自分で呼ぶ。**下の定理の結論を仮定に押し出して切らない。上の主張は、下の定理の仮定まで引き受ける（引数は増える）。
2. **使い手が無くなった D 版は、消す**（当てはめの表に書かない）。
3. **順は、依存の下の層から。**一般の定理の証明が呼ぶ、下の一般の定理が、先に在るように。層の順は、監視が依存の表から決めて配る。レーンをまたぐ順番も、この層の順で決める。
4. **切ってよい（結論を仮定にしてよい）のは、積公式の六つの項の出口と、枠組み（格子の定理）の境だけ。**当てはめ（D 版）は、そこに置く。一つの項の中では、つなぐ。
   - 枠組み：`ProductFormula.nonneg_of_norm_le_of_sum_mul_log_le`、`ProductFormula.TwistedLattice.neg_le_covolume_add_index_of_product_formula`、`ProductFormula.TwistedLattice.mul_remainder_le_of_short_family`（すでに、六つの上界を仮定に取る形）。
   - 項の出口（いまの D 版の名前。文書 `study/notes/mainInequality.tex` の節「六つの項と、根拠の定理」`sec:MI-ground` に、項ごとの定理と次の層の一覧が在る）：
     - y・無限素点（長さ）：`span_setOf_normSqAt_projectedPoincare_le_eq_top`
     - y・有限素点（割り切れ方）：`exists_targetMinorCoordinates_projectedPoincare`
     - y の本数（ポアンカレ写像）：`exists_few_translates_finrank_map_ge`
     - F（無限素点・有限素点）：`exists_normalizedChainVolume_at_goodTwists`（良いひねりの族 `exists_isRegularFamily`）
     - z（補う族）：`exists_spanningAuxiliaryForms_at_goodTwists`
     - 当てはめと組み立て：`New.Data.mul_totalRemainder_le_of_short_target_family`、`New.star_inequality`
   - 出口の一覧は、目安である。ここに無い定理で、切るのが自然に見えるもの（一つの項の中の、大きな主題の境）が在れば、切らずに、案として出す。
5. **(甲)（短い当てはめを、当てはめの層へまとめて移す）は、1〜4 の後。**対象は、残った出口の当てはめだけ。2026-12-04 の「(甲) をやってから (乙)」は、移すものの大半が途中の当てはめだと分かる前の決定なので、順を入れ替える。
6. **引数が増えるのは、いまは受け入れる。**十数個を超えた主張は、これまでどおり、報告に一行ずつ書き、監視が区切りで一覧にする。新しい束・述語・構造体を作る時は、止めて案を出す（変わらない）。

### レーン B：「146-層1-射影と自動生成の宣言」への返事（2026-12-05、人が決めた）

既存の二つの構造体（述語）をやめて、不等式をそのまま並べる案。**案のとおりでよい。**

- `New.Data.IsIntegralAndSmall`（`New/LowerBound/CarrierForms/FirstFactorKernelBounds.lean`。欄 `weylGauge_le_one`、`weylNormSq_le`）：やめる。第一因子の一般の定理の結論に、二つの評価を連言で書く。許す素数 `allowed : ℕ → Prop`、共役の評価が要る条件 `atTrivial : Prop`、ノルムの上界 `B : ℝ` を引数に。
  - 二つの評価に付いている条件（法と素な素数で／ひねりが無いとき）は、並べた後も、そのまま保つ。
- `New.Data.IsSmallSpecialization`（`New/LowerBound/ComparisonGeometry/LineCoordinates.lean`。欄 `norm_entry_le`、`norm_value_le`）：やめる。既存の `HasWeightNormSqLeIf` の条件の引数に、二つの一様な上界を連言で渡す。比べる数 `R : ℝ` を明示する。
- 引数に出す数（`B`、`R`）は、標準の当てはめで、いまと同じ数（`exp (f * m * b * log b ^ 2)`、`D.M ^ 4`）を入れる。結論は丸めない。
- 理由：どちらも、数の上界を、名前の付いた束に包んだもの。D を外すと、その数を引数に出すことになり、述語には、二つの不等式を並べただけの中身しか残らない。使われている所も少ない（5 か所と 4 か所）。文書（mainInequality.tex、endgame-grh.tex）は、どちらの名前も引いていない。

### レーン F：主不等式の後の部分の書き換え（下書き。2026-12-05。人が、準備を始めると決めた。配るのは、監視の準備ができてから）

**何をするか。**主不等式 `New.star_inequality` の**後**の部分（主不等式 → 片側の評価 → GRH）を、短い版（`grh-compact`）で使われている、より弱い道具に替えて、短くする。主不等式の証明の側と、`New.Data` の定義には、触らない。最終の定理（`New.grh`、`New.zeros_on_line`、`New.zeta_zeros_on_line`）の主張は、変えない。公理を足さない。

**読むもの。**
- 解説 `study/notes/endgame-grh.tex` の 7 章「書き直しの議論：形式化を変えると、こうなるはず」。変えた後の議論を、予定として、式で書いてある（「予定の主張：…」という題の注意。`rem:plan-…`）。**この章が、この依頼の中身である。**章の終わりの注意「書いていて分かったこと」（`rem:plan-learned`）に、危ない所と、確かめていない所が在る。
- 短い版の該当のファイル（読むだけ。写すのでなく、いまの版の書き方——名前の付いた補題、注釈、calc——で書き直す）：`grh-compact/src/New/Endgame/OneSidedCriterion.lean`（窓の補題）、`grh-compact/src/New/Main.lean`（`eventually_primeError_le_rpow`）、`grh-compact/src/Lib/Analytic/Primes/AuxiliaryPrimes.lean`（1 の近くの円板）。
- 品質の約束 `code-quality.md`。名前は、主張の数学から付ける。数の不等式は丸めない。

**持ち場。**`New/OneSidedBound.lean`、`New/NumberTheory/DataExistence/`、`NumberTheory/ClassField/NumberTheory/Zeros/PrimeNumberTheorem.lean`・`PrimeError.lean`、`NumberTheory/ClassField/Analytic/PrimeNumberTheorem/`（`Tauberian.lean`、`ZeroFreeRegion.lean`、`LFunctionGrowth.lean`、`Primes.lean`）、`NumberTheory/ClassField/Analytic/EntireLFunction.lean`。ほかのレーンの持ち場（`New/NumberTheory/PrimeSums`、`New/NumberTheory/Sizes`、`Zeros/WeightedPrimeSums.lean` など）は、触らない。要る時は、止めて知らせる。

**段。**段ごとに、ビルドを通して、合流する。段の途中で、主張の形を変える必要が出たら（下に書いた形と違う形が要る、新しい定義・束・述語が要る）、止めて、案を報告に書く。

**段 1（木の端の、小さな変更。最初に）**
1. 床の補題 `primeRemainder_sub_primeRemainder_floor_le`（`New/OneSidedBound.lean`）を、直接の計算に替える。`⌊y⌋ ≤ n ≤ y` の範囲で和が変わらないことと、チェビシェフの評価 `sum_Icc_vonMangoldt_le_six_mul` から、両向きに：`−(y − ⌊y⌋) / (φ(q) ⌊y⌋) ≤ R y − R ⌊y⌋ ≤ 12 (y − ⌊y⌋) / y`（`y ≥ 1`。7 章の `rem:plan-floor`。式は、文書の書き手の手の計算なので、Lean で確かめる。合わなければ、合う形を報告する）。上からの評価は、いまの `26 / y`（`y ≥ 2`）より良い形で述べてよい。使い手（`eventually_primeRemainder_le_rpow`）を合わせる。
2. `isPolar_primeRemainder`（`Zeros/PrimeError.lean`）の仮定 `d % 8 = 7` を、`d ≠ 2`（と、いま在る互いに素の仮定）に弱められるかを確かめ、弱められるなら弱める（証明は、`d ≠ 2` を出す一行にしか使っていない、という調査の報告による）。使い手を合わせる。
3. `ClassField.tendsto_primeRemainder`（`Zeros/PrimeNumberTheorem.lean`）は、最終の定理から使われていない。段 2 で、素数定理と一緒に消す（いまは、注釈 `OneSidedBound.lean`・`PrimeError.lean` の「`c_q` は、`R_q → 0` となる定数」という言い方が、これに頼っているので、段 2 で注釈も直す）。

**段 2（窓の補題。この依頼の芯）**

**段 2 の、出来上がりの形（2026-12-05、人が決めた）。**前半（主不等式 → 片側の評価）の主張を、次のものに絞る。
- 入力（独立したまとまり）：**データの存在**（下の 5）。**窓の補題**（下の 4。解析の道具。ランダウの補題と対）。
- 筋：主不等式 `New.star_inequality` → **データごとの片側の上界** `Data.primeRemainder_le`（下の 6。括弧つきの、丸めない形）→ **片側の評価** `eventually_primeRemainder_le_rpow`（下の 7）。
- **整数での評価 `eventually_primeRemainder_natCast_le` は、独立した補題にしない。**片側の評価の証明の中の一段にする。素数定理の補題 `eventually_abs_primeRemainder_exp_le` も無くなるので、`New/OneSidedBound.lean` の前半は、「書き換え」と「片側の評価」の二つになる。

4. 窓の補題を足す（7 章の `rem:plan-window-now`、`rem:plan-moment`、`rem:plan-window`）。
   - **書く前に、道具を見比べる。**窓の補題と、ランダウの補題 `ClassField.IsPolar.landau`（`Lib/Analytic/Landau.lean`）は、同じ形をしている：どちらも、非負の関数のラプラス変換の、実の点でのテイラー係数がモーメントであることを使う（7 章の節「ラプラス変換を、前半と後半で、二度使うのは、なぜか」`sec:plan-twice`）。ランダウの補題は、Mathlib の `complexMGF`（測度のモーメント母関数。`iteratedDeriv_complexMGF`、`hasSum_taylorSeries_on_ball` など）で書かれている。**窓の補題も、同じ道具で書けるかを、先に確かめる。**書けて、長くならないなら、そちらで書き、ランダウの補題の隣（`Lib/Analytic/`）に置く。その場合、`Tauberian.lean` は、丸ごと消せる見込み。書けないか、長くなるなら、下の「直接の形」で書く。どちらにしたかと、理由を、報告に書く。
   - **直接の形**：変換が `(F s − F 1) / (s − 1)` の形（`integral_primeRemainder`、`primeRemainderLaplace_eq_dslope`）で、`F` が、閉円板 `|s − 4| ≤ 3` の近くで解析的、という仮定から、十分大きい `t` と `X ∈ [0, e^t]` に、`u ∈ [t, t^2]` で `E u − X * E' u ≤ e^(−t)`。道具は `Tauberian.lean` の `iteratedDeriv_transform`、`integrableOn_and_integral_pow_mul_exp_neg_mul`、`norm_iteratedDeriv_dslope_le`。置き場所は、この三つの隣（ファイルの名前は、中身に合わせて付け直してよい）。仮定の形は、いまの `eventually_abs_le_inv_pow_of_transform` の `h_transform` に合わせると、差し替えが一か所で済む見込み。
   - `s = 1` の近くでの解析性に要るのは、主指標は極なので何も要らず、ほかの指標は `L(1, χ) ≠ 0` と連続性だけ（7 章の表）。Mathlib の補題の名前としては `LFunction_ne_zero_of_one_le_re`（いまの版の `entireL_ne_zero`、`analyticAt_logDerivMean_of_one_le_re`）を使ってよい。
5. **データの存在を、独立したまとまりとして、`x₁` を引数に取る形で述べる**（7 章の `rem:plan-exists` と、小節「`x₁` を動かしても、データの存在は通るか」「データの存在を二段に分ける」）。`IsAdmissibleData` の `isLeast_b`・`log_N_mem` の `⌊exp W⌋₊` を、引数 `X₁` に。`firstMultiple_log_log_bounds` を「`X₁ ≤ e^W`」の仮定に一般化。出力の `W − 1 ≤ log x₁`（と `x^(ε/12) ≤ log x₁`）は、外す。主張の形：十分大きい `x` に、`c ∈ (0, x^ε]` が在って、`10^6 * log x ≤ log X₁ ≤ x^(ε/6)` のどの整数 `X₁` にも、`natX = x`、`natX₁ = X₁`、`logB ≤ 2 * x^ε`、`√x ≤ m`、`#aPlaces / #bPlaces = c` のデータが在る。**`c` を、`X₁` より先に出す**（`Φ_a`、`Φ_b` は `x` だけで決まる）。
   - 二段に分ける（`x`、`ε` だけで決まる前段：`n`、`W`、`m`、`r`、`s`、`q₁`、`E`、`Φ`、`q₂`、`Φ_b`、`#Φ_a`。`X₁` から決まる後段：`b`、重さ、`p₀`、`p₁`、`π_M`、`p_N`、`π_N`）のがよい、というのが文書の見立て。二段にすると、新しい中間の述語か構造が要るはず。**その形は、実装の前に、案として報告に書く**（欄の一覧と名前）。一段のまま `X₁` を引数にするだけなら、案は要らない。
   - `New.Data` の定義は、変えない。
6. `Data.primeRemainder_le`（`New/OneSidedBound.lean`）を、絶対値に落とさない形にする（7 章の `rem:plan-data-bound`）：`R_{q₀}(x) ≤ φ(q₀) * c * (log b)^5 / m + (R_{q₀}(x₁) − c * R₁(x₁))`、`c = #Φ_a / #Φ_b`。丸めない（`(log b)^6` への丸めは、次の 7 で一度だけ）。
7. 片側の評価 `eventually_primeRemainder_le_rpow` の証明を、素数定理を使わない形に書き直し、**整数での評価を、その中に畳む**（7 章の `rem:plan-x1`、`rem:plan-int`）。主張は、変えない。証明の段：
   - (i) 実数 `y` に対し、`x = ⌊y⌋`。
   - (ii) データの存在（5）から、係数 `c` を取る。
   - (iii) `t = 10^6 * log x + 1`、窓の補題（4）で `u ∈ [t, t^2]` を取り、`x₁ = ⌊e^u⌋`。段 1 の床の評価で、`e^u` から `x₁` へ移る。その `x₁` のデータ `D` を取る。
   - (iv) データごとの片側の上界（6）に入れる。**整数の点での評価** `R_{q₀}(x) ≤ (定数) * x^(−1/2 + 6ε)` が出る。
   - (v) 段 1 の床の評価で、`R_{q₀}(y) ≤ R_{q₀}(x) + 12 / y`。`⌊y⌋^t ≤ 2 * y^t`（`natFloor_rpow_le_two_mul_rpow`）で、`y` の式に直す。
   - (vi) 定数を、`ε` に吸わせる。
   - **証明の中に、段ごとの注釈を書く。**特に (iv) の所に、「ここで、整数の点での評価が出る」ことと、その式（定数まで）を、注釈に書く（人の指示。整数での評価は、独立した補題にはしないが、証明の中で、その段が読めるように）。
   - 畳んだ証明が、読みにくいほど長くなる時は、止めて、報告に書く（整数での評価を、名前の付いた補題のまま残す道に、戻せる）。
   - 補助の補題（床の評価、`natFloor_rpow_le_two_mul_rpow`、`dvd_two_mul_succ_and_not_dvd_succ`）は、片側の評価の筋の中でなく、対象の定義の近く（剰余 `primeRemainder` の定義の在るファイルなど）に、一般の事実として置く。
8. 使われなくなったものを消す：`eventually_primeRemainder_natCast_le`（7 に畳んだ後）、`eventually_abs_primeRemainder_exp_le`、`eventually_abs_primeRemainder_le`、`tendsto_primeRemainder`、`Zeros/PrimeNumberTheorem.lean` の素数定理に固有の補題、`countError` の系統（`countError`、`abs_countError_le`、`intervalIntegrable_countError_div_sq`、`primeRemainder_eq_integral_countError_sub`、`abs_primeRemainder_sub_le`、`abs_primeRemainder_exp_sub_le`。使い手が残っていないことを確かめてから）、`Tauberian.lean` の、窓の補題に要らない補題。`eventually_norm_logDeriv_entireL_le`（`ZeroFreeRegion.lean`）は、段 3 で。

**段 2 の続き（後半のゴールの定理を、仮定の無い形で立てる。2026-12-05、人が決めた。段 2 の項 4〜8 の後に）**
- いまの `New.LFunction_ne_zero_of_primeRemainder_le`（`New/Criterion.lean`）は、前半の結論（剰余の片側の評価 `h_bound`）を、**仮定**に取っている。人の指示：後半の中心の定理は、それを仮定にせず、**証明済みの定理 `eventually_primeRemainder_le_rpow` を使う**形で述べる。仮定の付いた方（片側の判定法）も、いまの名前と主張のまま、残す。
- **新しく立てる定理**（名前は、主張から付ける。案を報告に書く）：
  ```lean
  theorem … {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) (ψ : DirichletCharacter ℂ q₀)
      {s : ℂ} (hs_ne : s ≠ 1) (hs_re : 1 / 2 < s.re) : ψ.LFunction s ≠ 0
  ```
  「法が 18480 の倍数のディリクレ L 関数は、`Re s > 1/2`（`s ≠ 1`）で消えない」。証明は、いまの `New.grh`（`New/OneSidedBound.lean`）の証明の、中ほどの部分：`β` を `1/2` と `re s` の間に取り、`d₀ = q₀ / 2 − 1`、`h_bound` を `eventually_primeRemainder_le_rpow` から出して、`New.LFunction_ne_zero_of_primeRemainder_le` に入れる。`β` は、主張に出ない（証明の中で選ぶ）。置き場所は `New/OneSidedBound.lean`（`eventually_primeRemainder_le_rpow` の後）か、それを読み込むファイル。
- `New.grh` は、この定理を、法 `18480 * q` に当て、`LFunction_changeLevel` で法を下げるだけの、短い証明にする（`s = 1` の場合分けは残す）。主張は変えない。
- **仮定の付いた方（`New.LFunction_ne_zero_of_primeRemainder_le`）は、道具として残す**（主不等式と関係のない、一般の主張：`8 ∣ q₀`、類のどの素数 `d` でも剰余の片側の評価が在れば、零点の無い半平面）。主張も、名前も、注釈の題（「One-sided criterion」。文書では「片側の判定法」）も、変えない。
- 注釈に、次のことを書く（人との議論で、はっきりしたこと。文書の、片側の判定法の節にも書いてある）：(i) 仮定が「類の**すべての**素数 `d` について」なのは、`exists_entireL_quadTwist_ne_zero` が、良い `d` の存在だけを言い、どれかを選べないから。(ii) 符号の段 `h_nonneg`：ひねった側の位数が `d` の選び方で `0` になるので、留数は、ひねっていない側の位数の和 `n(s)` を `φ(q₀) s (1 − s)` で割ったもので、実軸の `β < x ≤ 1` で `≥ 0`。重みが非負であること（`lambdaKResidueClass_nonneg`）は、ここでは使わない。

**段 3（素数の窓の入力。上流が 28 モジュールなので、一つのコミットに分ける）**
9. `ClassField.exists_prime_modEq_one_log_mem`（`Primes.lean`）の入力 `eventually_norm_logDeriv_entireL_le_near_one` を、古典的な零点の無い領域を経由しない証明に替える（7 章の `rem:plan-Lbound`、`rem:plan-disc`）：固定した円板での `|L(s, χ)| ≤ C_r * q^(2r)`（テータ級数のメリン変換。材料は `Lib/Analytic/DirichletTheta.lean` に在る）、Mathlib の 3-4-1 `norm_LFunction_product_ge_one` を `s = 1 + η` で、コーシーの評価。平方が自明な指標は、法 `M^2` の有限個の指標に帰着。`exists_prime_modEq_one_log_mem` の**主張は、変えない**。
10. `Primes.lean` の import から `ZeroFreeRegion` を外す。**このコミットは、ほかの変更と混ぜない。**外した後、`Primes.lean` を import の閉包で読む 28 モジュールを、指定してビルドする（推移的な import に頼っているものが在れば、そこで落ちる。落ちたら、そのモジュールに、要る import を足す——ほかのレーンの持ち場なら、止めて知らせる）。
11. 使われなくなった `ZeroFreeRegion.lean`、`LFunctionGrowth.lean` の宣言を消す（使い手が残っていないことを確かめてから。`Primes.lean` の、主不等式の閉包が使う宣言——`le_totient_mul_log` など——は消さない）。

**段 4（後で。いまは手を付けない）**
- `p₀`、`p₁` を、`X₁` によらない窓から選ぶ。データから `p_N` を外して「窓の中の素数の存在」を持たせる（データの定義を変える）。後半（片側の判定法、`d` の選び方）で、直線 `Re s = 1` の上の非零性を使う所の見直し（文書の側で、調べている）。

**報告に書くこと。**段ごとに：変えた宣言と、消した宣言の一覧（数と行数）、足した宣言の主張、文書の予定の主張と違う形になった所（どこが、なぜ）、定数の変化、確かめられなかったこと。文書の書き手が、それを 7 章に戻し、済んだ所から、本文（1〜6 章）を書き直す。

**大きさの見込み**（調査による。機械の集計と推測）：消えるのは、約 53 宣言・約 1,140 行。足すのは、170〜220 行。

### レーン F へ：項 8（消す）のついでに見てほしいもの（2026-12-05、文書役。文書の最後の章を検査済み 7bcc22901 と照らして出たもの）

どれも小さい。項 8 の中で、無理のない範囲で。合わないと判断したら、理由を報告に。

- `AdmissibleFieldBounds` の欄 `floor_lower : W - 1 ≤ log ⌊exp W⌋₊`（Existence.lean）：定義のほかに使い手が無い（grep）。消せるなら消す。
- 古くなった注釈：OneSidedBound.lean の冒頭（「the prime number theorem at a much larger cut-off x₁」）。FieldTower.lean と Data.lean の docstring が `New.eventually_exists_data` を引く所。`primeRemainder` の docstring が `tendsto_primeRemainder` を引く所。
- 重複：`New.primeRemainder_sub_primeRemainder_floor_le`（ClassField の版をそのまま返す）。旧 `eventually_exists_data` が最後の定理に使われないなら消す（使われない、の基準は、最後の定理に使うか）。残すなら、新しい定理の特殊化として一、二行に。
- 置き場所・公開（窓の系、`laplace_moment_le`、Tauberian.lean の名前）は、配置の整理の時。いまは動かさない。

### レーン F へ：段 3（B）に含めるもの——窓の系を、s = 1 の近くの円板だけで（2026-12-05、人の決定）

段 3（s = 1 の近くの円板での非零性で、古典的な零点の無い領域を使わなくする）に、次を含める。段 2 の項 8 が済んでから。

- いまの窓の系（OneSidedBound.lean の非公開の `eventually_exists_window_primeRemainder_sub_mul_le`）は、閉円板 {|s − 4| ≤ 3} の上の解析性を、Re s ≥ 1 の全体の解析性（`analyticAt_primeRemainderLaplaceNumerator`。直線 Re s = 1 の上の s ≠ 1 での非零性 `entireL_ne_zero` を経る）から出している。
- 閉円板 {|s − 4| ≤ 3} が直線 Re s = 1 に触れるのは s = 1 の一点だけ。だから要るのは、Re s > 1 での解析性（オイラー積）と、s = 1 の近くの小さな円板での解析性（段 3 の円板の補題）だけのはず。この形に書き直し、前半の議論が、直線の上の s ≠ 1 での非零性を経ないようにする。
- 目的は、最後の定理が、数学として何に依るかを、はっきりさせること（件数や行数ではない）。長くなりすぎる・不自然になるなら、試した形と理由を報告に。

### レーン F へ：片側の評価の証明を、三つに分ける（2026-12-05、人の決定。項 8 と合わせて）

検査済み 7bcc22901 の `eventually_primeRemainder_le_rpow`（OneSidedBound.lean）は、証明が 181 行。整数の段を畳んだ結果で、一つの証明としては長い。次の三つに分ける。行数を減らすのが目的ではなく、一つの証明を読める長さにし、埋まっている段を主張として読めるようにするため。

1. **窓の系を、整数の点の形に。** いまの非公開の `eventually_exists_window_primeRemainder_sub_mul_le` に、床の評価の段（いまの定理の証明の `hu_exp` から `h_at_x₁` まで）を入れ、主張を整数の点にする。形の案：十分大きい t と、c ∈ [0, e^t] に、自然数 x₁ が在って、t − 1 ≤ log x₁ ≤ t²（いまの `log_floor_exp_mem_Icc` の与える範囲で）、R_{d,q}(x₁) − c·R_{d,1}(x₁) ≤ e^{−t}(3 + 12c)。データにも主不等式にも依らない、剰余だけの主張。
2. **整数の点での評価を、独立した補題に戻す。** 十分大きい自然数 x で R_{d,q₀}(x) ≤ (32 φ(q₀) + 1) x^(−1/2+6δ)。いまの段 (ii)〜(iv)。旧 `eventually_primeRemainder_natCast_le`（素数定理を使う証明）は、この証明に置き換える（名前と、主張の形は、残してよい。定数は 32 φ(q₀) + 1 に）。先の「整数の段を畳む」は、畳んだ結果が長いので、取り消す。
3. **定理は、段 (i)、(v)、(vi) だけに。** 整数部分を取り、2 を使い、実数へ戻す。

併せて：
- 窓の補題 `eventually_exists_window_laplace_sub_mul_le` の仮定は、Fin 2 の族 `![E₁, E₂] i` でなく、二つの関数について、仮定を二つずつ書く形に（読みやすさ。証明が大きく伸びるなら、理由を報告に）。
- `eventually_exists_data_at_natX₁` は、欄の名前から付いた名前。主張から付ける案を、報告に出す（変えるのは、案を見てから）。
- 項 8（消す）と同じ所を触るので、合わせて行う。

### レーン F へ：後半（片側の評価 → 非消滅）の整理（2026-12-05、人の決定。段 2 が検査済みに入ってから。段 3 と合わせて）

人が決めた方針：後半は、数学としては、これ以上短くならない（重さは、ひねった L の実の零点を、d を動かして避けることから来る）。やるのは、**何に依存するかを、はっきりさせる**ことと、**読みやすくする**こと。主張が補題として決まっている所は、短いほうがよい（詰めて読めなくするのではなく、要らない中間の宣言や、同じ事実の二重の述べ方を、無くす）。

1. **（訂正、2026-12-05）極の型の定義。** 先に「`IsPolar` の条件のうち、(s − 1)Φ(s) が Re s ≥ 1 で解析的、は使われていないので外す」と書いたが、**誤り**：その条件は短い版（grh-compact）の定義のもので、いまの版の `IsPolar`（EntireLFunction.lean）には、もう無い。いまの版で弱められるのは、`Meromorphic Φ`（ℂ 全体）→ `MeromorphicOn Φ {s | 0 < s.re}` と、`IsPolar.landau` の `0 < β` → `0 ≤ β`（調べの試しのファイルで通った）。効き目は小さい（「判定法が使う変換の接続は Re s > 0 まで」が主張に見える）。入れるかは任せる。あわせて、`IsPolar.landau` の仮定「十分大きい v で E v ≤ e^{(β−1)v}」は、定数倍 K e^{(β−1)v} を許す形にできるはず（読んだ判断）。そうすれば、片側の評価の証明の最後の段（定数を指数の余りに吸収する）が、要らなくなるかを見る。
2. **ラプラス変換の入口を、一つに。** 剰余のラプラス変換が (G(s)/s − c)/(s − 1) である、という一つの事実を、いま、後半のための `isPolar_primeRemainder` と、前半（窓の補題）のための `primeRemainderLaplaceNumerator`、`primeRemainderLaplace_eq_dslope`、`analyticAt_primeRemainderLaplaceNumerator`、`tendsto_primeRemainderLaplace_one` の、二通りで述べている。一つの形に揃える（どちらに寄せるかは、任せる。1 の後なら、窓の補題が要る解析性は、s = 1 の近くの円板についての一つの補題にできるはず＝段 3 の円板の話と同じ所）。
3. **留数の補題二つ**（`tendsto_sub_mul_logDerivMean`、`tendsto_logDerivMean_residue`）：前のものが、後のものにしか使われないなら、一つに。
4. **三線定理の帯を Re s ≤ 2 に**（`three_lines_bound_of_LFunction_eq_zero`、`eventually_rpow_lt_thetaTailIntegral`。Lib/Analytic/QuadraticTwist.lean）。下界の長方形を [1/2, 2] にすれば、Re s = 1 の上の非零性（Mathlib）を借りず、Re s > 1（オイラー積）だけで済む（文書役が、試しのファイルで通ることを確かめた：主張の ≤ 1 を ≤ 2 に、長方形の 1 を 2 に、2 行を 3 行に）。これで、後半の議論が、直線の上の非零性を使う所が無くなる。
5. **ランダウの補題の書き方。** いまの版は約 210 行、短い版（grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean）は 61 行で、筋は同じ（Mathlib の complexMGF）。読める形を保ったまま、短くできる所を寄せる。段の注釈は残す。
6. **名前。** `IsBadPrime` は役目から付いた名前。主張の数学で付ける案を、報告に（変えるのは、案を見てから）。
7. d の選び方の主張（箱の全体で非零）は、**弱めない**。判定法が実際に使うのは一点と実の区間だけだが、零点密度の評価は箱の形で述べるのが自然で、弱めても証明は短くならない。

1・2・4 が済むと、最後の定理が、数学として依るのは、L(1, χ) ≠ 0 の型の事実（ディリクレの定理：Σ log p / p の発散）、オイラー積（Re s > 1 の非零）、主不等式、になる見込み。済んだら、依存を、報告に書く（どの宣言が、Mathlib の `LFunction_ne_zero_of_one_le_re` を、まだ引くか。引く所が残るなら、どこで、なぜ）。

### レーン F へ：使われていない仮定を外す（2026-12-05、文書役の調べ。検査済み 7bcc22901 で、試しのファイルを Lean で通したものと、読んだ判断を分けて書く。段 3・後半の整理と合わせて）

試しのファイルの写し：study/private/endgame-second-half/unused-hyps/（T1_landau、T2_1680、T3_class、T5_three_mod_eight、T6_one_mod_eight）。目的は、主張から要らない条件を取り除き、最後の定理が何に依存するかを、主張の形で読めるようにすること。

- **(a) 18480 → 1680（Lean で通した、T2）。** `eventually_primeRemainder_le_rpow` の `18480 ∣ q₀` のうち、使うのは `Parameters.dvd_q₀ : 1680 ∣ q₀` だけ。因数 11 は、どこにも使われていない。`grh` も q₀ = 1680 q、d₀ = 840 q − 1 で通る。仮定の無いゴールの定理も、1680 の倍数で述べる。
- **(b) d の選び方の `h_class` の重複（Lean で通した、T3）。** `exists_entireL_quadTwist_ne_zero` の `h_class` の「N.Coprime d」は、`IsUnit a` と d ≡ a から出る。外す。
- **(c) `Data.primeRemainder_le`（読んだ判断）。** データの欄 `towerDeg_le_card_bPlaces_mul`（#Φ_a ≤ #Φ_b log b）は、#Φ_b > 0 を出すためだけに使っている。そのことが分かる形に（注釈、または、#Φ_b > 0 の補題を一つ）。
- **(d) データの存在の結論 c ∈ (0, x^ε]（読んだ判断）。** 使い手が使うのは 0 ≤ c と c ≤ x^ε。小さい。任せる。
- **(e) 窓の補題の、変換の等式の範囲（読んだ判断）。** 「Re s > 2 のすべての s」のうち、使うのは s = 4 の近傍。小さい。任せる。
- **(f) 人の判断を待つもの（まだ、やらない）：d ≡ 7 (mod 8) を、d の選び方から外す。** 悪い素数の数え上げ `exists_card_zero_quadTwist_le` は、d ≡ 3 (mod 8)（係数に (−1)^{v₂(n)} を入れる。T5）でも、d ≡ 1 (mod 8)（係数に (−1/n°) を入れる。T6）でも、同じ証明で通った。類を mod 8 で分ければ「d は奇数」で足りる見込み（ここは読んだ判断）。そうすると、片側の判定法の `8 ∣ q₀`、`d₀ % 8 = 7` は「2 ∣ q₀」程度になり、7 (mod 8) は主不等式の側（Parameters の d ≡ q₀/2 − 1）だけの要請だと、主張の形から読めるようになる。ただし、証明は場合分けで長くなる。

### レーン F へ：d ≡ 7 (mod 8) を外す——まず、案を（2026-12-05、人の意向。先の (f)「やらない」を改める）

人の意向：「悪くない素数が在る」の証明が、簡単なまま済むなら、条件は外したい。長くなる・場合分けで証明が重なるなら、やらない。**実装の前に、案（主張の形と、増える行数の見立て）を報告に出す。**案を見てから、人が決める。

考え方（文書役。endgame の解釈「d ≡ 7 (mod 8) は、外せる」に書いた）：
- 相互法則は、素数 d ≠ 2 と n = 2^e n° について (n/d) = ε_c(n)·(−d/n°)、ε_c は c = d mod 8 だけで決まる絶対値 1 の因子（c = 7：1、c = 3：(−1)^e、c = 1：(−1/n°)、c = 5：(−1)^e (−1/n°)）。
- 平均値の評価は、|α| ≤ 1 のどの α でも成り立つので、`exists_card_zero_quadTwist_le` は、α = ψ·ε_c に替えるだけで、証明がそのまま通る（c = 3、1 は、試しのファイル T5、T6 で通した。study/private/endgame-second-half/unused-hyps/。読むだけ）。偶奇 j は d mod 4 で決まる。
- だから、**証明を類ごとに写すのでなく、c（または α と j）を引数にした一つの補題**にできるはず。相互法則の補題は、四つの類を一つの主張で（ε_c を定義するか、α についての仮定「∀ d ∈ S, ∀ n, ψ(n)(n/d) = α(n)(−d/n°)」の形で抽象する）。
- 一般の類 a mod N では、d mod 8 の四つに分けて、零点密度を足す。あるいは、「8 ∣ N」は残して「d ≡ 7」だけを外す（分けて足す段が要らない）。どちらが短く、主張として自然かを、案で比べる。
- 片側の判定法 `New.LFunction_ne_zero_of_primeRemainder_le` の仮定 `8 ∣ q₀`、`d₀ % 8 = 7` が、どこまで外れるかも、案に書く。最後の定理の筋は、いまのまま（d ≡ 7 の場合しか使わない）。

### 五つのレーンへ：D を外す時の補い（2026-12-05、人が決めた。code-quality.md の 7.7）

上界の側で D を外し終えた所を、前の印と比べて点検した（文書役。記録は refactor-ideas.md の同じ日の追記）。一般の定理の主張は良くなった。一方、**当てはめが厚くなり**（`localSourceModule_gauge` 70 → 328 行、`exists_targetMinorCoordinates_projectedPoincare` 108 → 248 行、下界の側の `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` 199 → 641 行）、略記を消した所で**長い式をくり返し書く**ようになり（161 か所）、**丸めが一般の補題の仮定に移っただけ**の所が在る（19 か所）。

これからの作業は、**code-quality.md の 7.7 の (a)〜(i)** に従う。要点：
- (a) 出口を厚くしない：当てはめの中で、種類ごと・段ごとの主張が要るなら、それを D を取らない一般の定理として立てる。目安 150 行。「切ってよいのは出口だけ」は、この形に改める。
- (b) 当てはめの層には、一行の略記を残してよい。略記を消す前に、成分を引数に取る定義を作る。
- (c) 一般の補題は、丸める前の評価で止める。
- (d)〜(i) D の欄を写した仮定、種類ごとの和を宣言に、include で仮定を入れない、二重の一般補題、注釈、文字。

順番：**残りの主題（下界の側、保型形式、テータ持ち上げ）を、この決まりで進めるのが先。** 済んだ主題（上界の側）の直しは、その後（別に、一覧を配る）。区切りの報告に、D を取る宣言の行数（上位五つ）と、五つ以上の名前を取る include の数、`Rewritten from`／`former` の数を書く。

### 五つのレーンへ：決まり 7.7 の書き直しと、(j) の追加（2026-12-05、人が決めた）

code-quality.md の 7.7 を、「こう書く」の形に書き直した（人の指示：決まりは、「〜しない」でなく、「こうする」で書く。避けたい形は、目印として添えた）。中身は、(a)〜(i) は同じ。**(j) を足した**：一般の定理は、それだけで読める主張にし、二つ以上の所から使える形にする。下の補題を組み合わせる段は、使い手の証明の中に書くか、仮定を構造についての条件にまとめて、名前の付いた主張にする。同じ仮定の列が、いくつもの定理に出る時は、その列を、一つの条件にする。出どころは、監視の側の調べ（D を外した跡の、仮定の多い定理の読み。下界の側に多い）。

### 五つのレーンへ：次の段——出口の側から畳む（2026-12-05、人が決めた。順番と持ち主は、表が出てから）

一般の定理づくりは、ほぼ終わった（まだ一般の定理の無い D 版の定理：今朝 約 500 → 45）。次の段は、**出口の側から畳む**：
- 出口（六つの項と、枠組み。七つ）の証明が、**一般の定理を、直に呼ぶ**ようにする。厚くなる所は、code-quality.md 7.7 の (a)(j) の形で、D を取らない中間の定理を立てる（それだけで読める主張、二つ以上の所から使える形）。
- 当てはめの層に**残すもの**：D についての事実（素数である、0 でない、合同、大きさ。一般の定理の仮定に渡すもの）と、一行の略記と、その補題（7.7 (b)）。
- **無くすもの**：途中の定理（一般の定理を D に当てはめただけの、出口でないもの）。出口が一般の定理を直に呼ぶようになると、使われなくなって、まとめて消える。下の D 版の証明は、書き直さない。
- **順番と持ち主**は、各レーンの「当てはめを三つに分けた表」（事実／略記とその補題／途中の定理〔使い手を添える〕）が出そろってから、文書役と監視で案を作り、人が決める。出口はレーンをまたぐので、表が出るまで、途中の定理は消さない。
- つなぎの指示（使い手の無い D 版を消す、表を出す）は、そのまま。C・D も、残りが済んだら、同じ表を出す。

### レーン F へ：小さな直し（2026-12-05、人が了承。段 3 の後。すぐ始めてよい）

主不等式より後の部分で、文書を合わせていて出てきたもの。中身（主張の数学）は変えない。
1. **変数を、文書と同じ字に**：L 関数の変数は `s`、止めた点は `s₀`。片側の判定法 `New.LFunction_ne_zero_of_primeRemainder_le` と、留数の補題（PrimeError.lean）が `ρ` を使っている所を、`s`／`s₀` に（主張、証明の中の名前、注釈）。同じファイルの中で、字を揃える。
2. **窓の補題のファイルの注釈**（「Source: undetermined」）に、何であるかを書く：ラプラス変換のモーメントの評価から、窓 [t, t²] の中の一点を選ぶ補題。文献の定理ではなく、この証明のために立てたもの（短い版の `IsPolar.exists_window_sub_mul_le` と同じ結論）。
3. **窓の系（整数の点の形）と、モーメントの評価を、公開の補題に**（`eventually_exists_window_primeRemainder_sub_mul_le`、`laplace_moment_le`）。文書が主張として引いている。注釈の一文目に、主張の式。
4. **非公開の `exists_window_of_laplace_moments` の書き方を、公開の補題に揃える**（二つの関数について、仮定を一つずつ並べる形。添字つきの族 `![E₁, E₂] i` は、証明の内部だけに）。
5. **ファイルの名前の案を、報告に出す**（動かさない）：フォルダ `PrimeNumberTheorem/` の `Tauberian.lean`・`Primes.lean` は、素数定理もタウバー型の定理も持たなくなった。中身に合う名前の案と、読み込んでいるファイルの一覧。動かすのは、配置の整理の時。

### レーン F へ：証明を、読みやすく・短くできるかを考える（2026-12-05、人の指示。上の小さな直しが済んでから）

持ち場（主不等式より後の部分：片側の評価、窓の補題と窓の系、データの存在の中の素数の窓の入力、剰余のラプラス変換と留数、極の型、ランダウの補題、片側の判定法、d の選び方〔零点密度〕、最後の定理へのつなぎ）の**証明**を、読みやすく・短くできるかを、考えてほしい。主張の整理は済んだので、今度は、証明の中。

目指す形：
- **証明が、数学の段の並びとして読める。** 段ごとに、何を示すかが、注釈の一行と、`have` の主張で分かる。一つの証明は、読み切れる長さ（目安 60 行）。長い証明は、段を、それだけで読める主張の補題にする（code-quality.md 7.7 (j)）。
- **同じ議論は、一度だけ書く。** 二つ以上の証明に出る、同じ形の計算・評価を、一つの補題にする（例の候補：ラプラス変換の積分可能性と項別の微分、`rpow`・`exp`・`log` の大きさの比べ、床の評価、指標についての有限和と極限の交換）。
- **一般の事実は、Mathlib の補題で言う。** Mathlib に在る補題で置き換えられる所を探す。Mathlib に無い、一般の補題（ポリヤ–ヴィノグラードフ、ランダウの補題、モーメントの評価など）は、一般の形で、一か所に。
- **大きさの比べは、まとめて、名前を付ける。**「十分大きい t で」の条件を、証明の頭で、一度に取り、後は、名前で引く。
- 短い版（`grh-compact`。読むだけ）の、同じ補題の証明と、比べる：短い版が短いのは、書き方（詰めているだけ）か、議論の組み立てが違うのか。組み立てが違う所は、取り入れられるかを見る。

進め方：
1. まず、**持ち場の証明を、長い順に並べた表**（宣言、行数、段の数、何をしているかの一言）を、報告に出す。
2. 長いもの・読みにくいものから、**案**を出す（どの段を、どんな主張の補題にするか。どの計算を共有するか。Mathlib のどの補題に替えるか。見込みの行数）。**主張が変わらず、一つの証明の中で閉じる整理**（段の注釈、`have` の並べ直し、同じ計算の共有、Mathlib の補題への置き換え）は、案を待たずに進めてよい。**補題を足す・分ける・移す**ものは、案を出してから。
3. 数は、結果として報告する（行数、宣言の数、最長の証明の行数）。目的は、読めること。行数を減らすために、詰めて書かない（一行に、いくつもの手を、つなげない）。
4. 変えないもの：最終の定理の主張、`star_inequality`、`New.Data`、公開の補題の主張（上の小さな直しで決めたものを除く）。

### レーン F へ：補題の分け方が適切かも、考える（2026-12-05、人の指示。「証明を、読みやすく・短くできるかを考える」に足す）

証明の中だけでなく、**補題への分け方**（どこで切って、何を一つの補題にしているか）が適切かも、持ち場の全体について、考えてほしい。

目指す形：
- **一つの補題は、一つの数学の主張。** 名前と注釈の一文で、何を言っているかが言え、仮定を読めば、何についての主張かが分かる。
- **切れ目は、数学の切れ目に在る**：対象が替わる所（一般の解析の補題／L 関数についての補題／この証明の量についての補題）、一般から特殊へ移る所、局所から大域へまとめる所、等式から不等式へ移る所、丸める所。
- **粒度が揃っている。** 筋の上の補題は、同じくらいの大きさの段を、一つずつ受け持つ。筋を追う時に、補題の名前を順に読めば、証明のあらすじになる。
- **使い手の数と、置き場所が、主張の一般さに合っている。** 一般の主張は、一般の形で、対象の定義の隣に在り、いくつもの所から使える。一つの定理のためだけの段は、その定理の証明の中か、すぐ前に在る。

見てほしいもの（表にして、報告に）：
- **分けすぎ**：使い手が一つで、それだけでは主張として読めない補題（証明の途中の算術を切り出しただけ、仮定の列が使い手の文脈そのまま）。使い手の証明に戻すか、いくつかを合わせて、一つの主張にする候補。
- **分け足りない**：一つの補題・証明が、二つ以上の主張を抱えているもの（結論が ∧ でつながる別々の事柄、証明の中の `have` が、それだけで補題になる大きさで、ほかでも使えるもの）。
- **切る所がずれている**：一般の事実と、この証明に固有の事情が、一つの補題に混ざっているもの。同じ議論が、二つの補題に半分ずつ入っているもの。前後の補題で、仮定と結論の形が合わず、使い手が毎回つなぎの計算をしているもの。
- **並びと名前**：筋の上の補題を、順に並べた一覧（名前と、主張の一文）。その一覧が、証明のあらすじとして読めるか。読めない所。
- 文書（study/notes/endgame-grh.tex。主不等式からリーマン予想まで）の、定理・補題の立て方と比べる：文書は、筋を「主不等式を剰余の言葉に → 入力（データの存在、窓の補題）→ 片側の評価 → 入力（極の型、ランダウの補題、d の選び方）→ 片側の判定法 → 非消滅とリーマン予想」と立て、d の選び方の証明は「分ける・原始指標に替える → 原始指標ごとに数える（関数の性質／数論の入力／数え上げ）→ 尺度を変えて足す → 最後のステップ」と立てている。Lean の補題の切り方が、この立て方と合っているか。合っていない所は、どちらを直すのがよいか（Lean か、文書か）の意見も。

進め方は、証明の検討と同じ：分け方を変える（補題を足す・合わせる・分ける・移す）ものは、**案を出してから**。案には、前と後の補題の一覧（名前と主張の一文）を並べる。

### 五つのレーンへ：出口を畳む順と持ち主（2026-12-05、人が決めた。段 1 を配る）

案の下書き（監視の側の調べ。study/private/par/for-main/fold/PLAN_DRAFT.md。公開しない場所）の、**段の割り振りのとおりに進める**。下書きは、調べ手が出口の証明を読んで作ったもので、監視も文書役も、中身を自分では確かめていない。各レーンは、自分の持ち場について、実際のコードと照らし、**食い違いは、段の初めに、報告に書く**。

| 段 | A | B | C | D | E |
|---|---|---|---|---|---|
| 1 | A(a) を畳む | 補助の形式の、中間の一般の定理 | 比較作用素の、中間の一般の定理 | 良いひねりを畳む。鎖の体積の逆数の、中間の一般の定理。Voronoi.lean:164 を Re s > 1 の補題に | A(b) の、素数の種類ごとの、中間の一般の定理 |
| 2 | シーソーの D を外す | 続き | 主不等式の当てはめを畳む | 体積の逆数（下界）を畳む | A(b) を畳む |
| 3 | 主不等式を畳む | 空いたものを消す | 空いたものを消す | 補助の形式を畳む | 空いたものを消す |

人が決めたこと：
1. **段 1 は、いま、配る。**
2. **主不等式のフォルダ（New/MainInequality/）の持ち主**：主不等式の当てはめ（`mul_totalRemainder_le_of_short_target_family`）は C、`star_inequality` は A。
3. **シーソーは、D を取らない一般の定理にする**（段 2、A。217 行の証明を、段ごとの一般の定理に）。出口の中に畳み込まない：それだけで意味の在る、証明の要の等式として、立てる。上界の二つの出口が、シーソーを仮定に取る形は、それまでの途中の形。
4. **補助の形式の、未解決の段**（添字をそろえる段）：B は、段 1 の初めに、見込みを報告に出す。終わらなければ、D の段 3（補助の形式を畳む）を、後ろへずらす。
5. **分類**：`isLiftSetting_of_*` の類（D が、ある構造の条件を満たす）は、「D についての事実」（残す側）。途中の定理に分類されたが、定義から使われていて消えないもの（`liftTamePart_eq_one_of_notMem_levelPlaces`、`filling_fits`、`ramifiedSourceForm_eq_range`）は、残す側に移す。
6. **`DiagramWeightBounds`**（構造の条件と数の不等式が混ざった述語）は、そのまま（7.7 (d) の、数の束の扱い）。**`exceptionalPrimeLoss` の sSup**（埋め込みの選び方を上限で消す形）：E は、段 1 の初めに、案を報告に出す（埋め込みに依らないことを示せるなら、そう述べる形。示せないなら、いまの形の理由を、注釈に書く）。

進め方（どのレーンも）：
- 決まりは code-quality.md 7.7（(a)〜(j)）。出口の証明は、一般の定理を呼び、D の成分を入れるだけにする。厚くなる所は、D を取らない中間の定理（それだけで読める主張）。残すのは、D についての事実と、一行の略記とその補題。
- **同じ段で、一つのファイルを、二つのレーンが触らない**（段ごとの、触るファイルの表は、下書きの 8 節。監視が、各レーンの指示に、その行を写す）。
- レーンをまたぐ途中の定理は、使い手の側の出口を先に畳む。使われなくなったものは、**次の段の頭で**、持ち主が消す。
- 出口の周りの、済んだ主題の直し（丸めの移植、使い手が一つの包み、使われていない仮定、二重の一般補題、include、Rewritten from／former）は、その出口を畳む手入れの中で、一緒に済ませる（下書きの、出口ごとの「一緒に済ませたい直し」の欄）。
- 区切りの報告に：出口の証明の行数（前 → 後）、直に呼ぶ D 版の数（三分けごと）、立てた中間の定理の一覧（名前と、主張の一文）、消えた D 版の数。

### 五つのレーンと F へ：パラメータ P の条件の、小さな直し（2026-12-05、人が了承。出口を畳む作業・証明の整理の、ついでに。持ち場のファイルだけ）

パラメータ P = (q₀, d) の条件が、どこで、どう使われているかを、全部調べた（記録は refactor-ideas.md の同じ日の追記）。その中の、小さな直し。**上流のファイル（Parameters の定義、FieldTower.lean、FieldsAndPlaces.lean など）に補題を足す必要が在るものは、足さずに、報告に案として書く**（上流は、配置の整理の時に、まとめて動かす）。

望む形：条件から出る事実は、**名前の付いた補題で引く**。同じ導きを、証明の中で、その場で書き直さない。仮定は、証明が使う分だけにする。
- その場で導き直している所を、補題で引く形に：「4 ∣ q₀」（`(by norm_num : 4 ∣ 1680).trans P.dvd_q₀` の類。CyclotomicDifferent.lean:303、Existence.lean:517、BehrendPlaces.lean:139、DataScales.lean:228）、「1680 ∣ q₁」（4 か所）、「分解しない素数 p は q₁ を割らない」（`chiK_eq_one_of_dvd` の対偶。PrimeDecomposition.lean:367、JetNormalForm.lean:164、ResolutionForms.lean:83、NormalForm.lean:115、NearPairs.lean:75）、gcd(q₀, d) = 1（2 か所）、d ≠ 2（2 か所）、`d_prime.pos`（6 か所）。補題の名前の案：`four_dvd_q₀`、`q₀_dvd_q₁`、`not_dvd_q₁_of_chiK_ne_one`、`coprime_q₀_d`、`d_ne_two`。置き場所が上流になるものは、案だけ。
- 補題が在るのに、導き直している所：RepresentationData.lean:41（`two_dvd_q₀` が在る）、:70（`three_dvd_q₀` が在る）。
- 仮定を、使う分だけに（持ち場の中で、主張が変わるので、変えたら報告に）：`not_q₂_dvd_mul_pow_mul` の 5 は 3 で足りる（読んだ判断）。`lettersReadThick`（CrystallineDefectData.lean:73）の「p ≥ 7」「primorial 7」は、6 で足りる見込み（読んだ判断。Lean で確かめてから）。`leastCongruentDegree_lt`、`primePairNormElement_spec` は、d ≡ 7 (mod 8) を「d > 3」の意味でしか使っていない。d が素数であることを「d > 0」にしか使っていない 6 か所。
- 素数性の取り方が、`P.d_prime`（明示。14 か所）と `Fact.out` で混ざっている：持ち場の中では、どちらかに揃える（どちらにしたかを報告に）。

**いまは、やらないもの**（人の決定：適当な時期に。配置の整理の時の、検討の材料）：一般の理論の `[PrimeSevenModEight d]` を、mod 8 を使わない宣言で弱めること。塔を、数 (q₀ d) の上に置いて、条件を使わない宣言（449）を P から切り離すこと。5040 乗根を 84 乗根に縮めること。

### レーン E へ：切り方が二通り以上ある定義 11 個の、切り方（2026-12-05 夜。文書役の見立て。Lean は読んでいない。E の表「成分の境界を決める案」だけから決めた）

選ぶ基準は四つ。**(一) すでに在る一般の構造・述語・定義を引数や部品に使う**（同じ議論を一か所にする）。**(二) 式は変えない**（この段では、同じ式のまま、成分を引数に取る）。**(三) 引数は、もとのもの（空間、素点の族、同型）を渡す**。目印：導いたものと「それが正しい」という証明を組で渡す形、存在の証明だけを渡す形。**(四) 主張をまたいで同じ写像・同じ量になる側を選ぶ**（補題の左辺と右辺が、定義を開かずに合う）。

| 定義 | 切り方 | 理由 |
|---|---|---|
| `filling` | 既設の `IsSplitSquarefree` から、分裂の欄を埋める | (一)。`BesselSeriesData` の欄と条件は変えない |
| `besselSystemWithAverage` | 前半を切り出し、既設の `BesselAverageData` を組み立てる | (一) |
| `besselAveragePoint` | 基底の同型を外で与え、既設の `IsSteep.stationaryBesselPoint` の当てはめにする。`stationaryBesselPoint_spec_for_initialColumns` は、その当てはめの補題になる | (一)。最小 K 型の方向を中で決める一般化は、この段ではしない |
| `gradingY` | `Grading.mk` で、固定される非零元を外で作る | (二)。文字定数の構成の一般化は、別の仕事 |
| `indexEquivY` | 最初の段の同型と、後続の段の濃度の族を取る | (二)。E の見立てのとおり |
| `spaceY` | 既設の `exists_space_isStd_above_and_gradedGram_below` の各引数を受ける。選び方（choose）は、そのまま | (三)。存在の証明を引数にすると、何から作ったかが定義から読めない。選んだ結果を式で与える形に替えるのは、式が変わるので、この段ではしない（案として記録する） |
| `integralRamified` | 始域・射影の部分空間を受けて、`IntegralFormAt` を中で作る | (一)(三)。使い手に、その形でない格子が要る所が在れば、知らせる |
| `fullMarkLoss`、`uniformFullMarkLoss`、`exceptionalPrimeLoss` | 損は、印を外から受ける。全部の印を作るのは、別の定義（順と誘導の素点を受ける）にする | 「印から損を出す」と「印を作る」を分ける。前者は、ほかの印にも使える |
| `poincare` | 既設の平均を引数にし、`MatchesGradedSpace.besselPeriodInputs` から点・汎関数を得る | (四)。`rieszMap_besselPeriodOn_eq_poincareMap_comp` の左辺が、同じ写像になる |

- 余長の損 `markedColengthLoss` の、共有の成分の版は、**レーン D が、自分の持ち場に置く**（定義の持ち主が置く）。E は、それを引く。D が置くまでは、E の三つの損は、いまの D 版のままでよい。
- 上の切り方で、一つの定義が 40 行を超える、または、型の照合が重くなる時は、もう一方の切り方に替えてよい。替えた時は、理由を報告に一行。
- 切り方を決めた時に出た、式を変える案（`spaceY` の選び方を式に、`gradingY` の文字定数の一般化、`besselAveragePoint` の方向を中で決める一般化）は、報告に「案だけ」で残す。

### 全レーンへ：D の略記は、出口の定理のファイルにだけ置く（2026-12-05 夜。人が決めた）

- **一行の略記（`abbrev`。右辺は、成分を引数に取る一般の定義に、D の成分を入れた一行）は、出口の定理のファイルに置く。** 主題のフォルダのファイルには、一般の定義と一般の定理だけを置く。決まりは `code-quality.md` 7.7 (b)。
- **これから作る略記**（定義の層の作業で、D 版の定義を「一般の定義＋一行の略記」に分ける時）：略記は、初めから、それを使う出口のファイルに置く。使う出口が一つなら、そのファイル。二つ以上の出口が使う略記の置き場所は、まだ決まっていない（文書役が、人に確かめている）。決まるまでは、いちばん下流の出口のファイルに置かず、**いまの場所に置いたまま、報告の表に「共有。使う出口：…」と書く**。
- **いま主題のフォルダに在る略記**：動かすのは、配置の整理の最初の項目。いまは動かさない。ただし、使い手が出口だけになった略記で、持ち場のファイルどうしの移動で済むものは、動かしてよい。
- **使い手が出口でない略記**（一般の定理の主張が、略記で述べてある）：主張を、成分を引数に取る定義で述べ直す。これは、いまの作業（途中の定理から D を外す）と同じ。
- 出口の定理の「150 行」の目安は、この作業では厳密でなくてよい（人が決めた）。行数でなく、中身を見る：数学の議論の段が出口に戻っていない、大きさの比べが名前の付いた事実にまとまっている、途中の D 版の中身がそのまま写っていない。

### レーン F へ：印の条件の切り方と、半位数の引数（F-6-marked-boundary への返事。2026-12-05 夜。文書役の見立て。Lean は読んでいない）

- **印の幾何の条件は、(一) 述語を立てる。** 「共役で交わらない」「像に含まれる」「共役で覆う」は、ひとまとまりで一つの概念（像の中の、共役で交わらない部分集合／それが像を覆う）なので、束にしてよい（`code-quality.md` 3.4）。例外性と `p < x₁` は、述語に入れず、要る定理にだけ、名前の付いた仮定として渡す（F の案のとおり）。
  - 名前は、主張の数学から付いていて、よい。**置く名前空間は、Mathlib の `Finset` の下でなく、主題の名前空間にする**（Mathlib の名前空間に、こちらの述語を足すと、Mathlib の側に同じ名前ができた時にぶつかる。`Finset` をドットで引けることより、置き場所がはっきりしていることを取る）。どの主題の名前空間に置くかは、F が、使い手の在る所を見て決める。述語を、`Finset` についての一般の事実として使う補題（`Finset.firstConjugateImage_card_eq_and_mem_iff` の類）が、もう `Finset` の下に在るなら、それと同じ所に揃えてよい。その時は、報告に、置いた理由を一行。
  - 完全な印の側を、前者に条件を一つ加えた、別の述語にするのは、よい。二つの述語の関係（覆う → 交わらない）を、補題で一つ置く。
- **半位数は、(一)** `halfOrderOf (g : G) : ℕ := orderOf g / 2`（類を引数に取る）。引数は、もとのものを渡す、の決まり（2.2）のとおり。負の整数の類を中で作る形（二）は、塔の対象に寄りかかるので、取らない。
  - ただし、**定義にするかは、意味で決める**（2.2）：`orderOf g / 2` が、主張に項として出て、意味を持つ量（例えば、共役の対の数）なら、定義にする。一、二か所で、式 `orderOf g / 2` のまま書いて読めるなら、式のままにする。F が、使い手を見て決め、決めた理由を、報告に一行。定義にする時は、`orderOf g` が偶数である時の `2 * halfOrderOf g = orderOf g` を、補題で添える。

### レーン E へ：鋭さの次数の、付値の評価の案（146-直し-鋭さの次数）への返事（2026-12-05 夜。文書役。下の補題 `New.add_partnerErrors_le_padicValNat_ascFactorial` の主張と証明の頭、いまの使い手 `TestFormPairings.lean:1697-1703` を、検査済み d400bf064 で読んだ）

- **案のとおり、進めてよい。** 変換 `IsDegreeInWeightInterval.toSharpnessDegreeConditions` が、付値の評価を仮定に受ける形から、自分で下の補題を呼ぶ形にする（`code-quality.md` 3.2：一般の定理は、下の一般の定理を自分で呼ぶ。中身のある議論は、補題の証明に置く）。束 `SharpnessDegreeConditions` は、そのまま。
- **`h` と、定数 6・81 について**（監視の気になる点）：
  - `h = ⌈6 b / k⌉₊` と `(81 s + 1) w ≤ b / (k k)` は、**下の補題の主張に、もう入っている**（`count := ⌈6 * b / k⌉₊`、`h_scale`）。変換の側で `h` を固定するのは、下の補題に合わせるだけなので、今回は、それでよい。
  - ただし、下の補題の証明を読むと、どちらも、丸めた形である：`81 s + 1` は、`l₀ s ≤ 81 s`（`l₀_le_mul`）で `l₀ s + 1` を抑えたもの。`⌈6 b / k⌉₊` は、証明が使うのは `6 * (b / (k p)) ≤ count / p`、つまり `6 b / k ≤ count` だけ。4.1（一般の補題は、丸める前の評価で止める。「これこれが c 以下なら」の形）に合わせるなら、**下の補題を、`count : ℕ` を引数に取り、仮定を `h_count : 6 * b / k ≤ count` と `h_scale : (l₀ s + 1) * w ≤ b / (k * k)` にした形**が、自然。`⌈6 b / k⌉₊` を入れ、`l₀ s ≤ 81 s` で丸めるのは、当てはめの側。
  - **順番**：まず、案のとおりに（変換が下の補題を呼ぶ形に）する。そのうえで、下の補題と変換を、上の、丸める前の形に直せるかを見る。直しが小さければ（目安：二つの宣言の主張と、証明の数行）、続けて行う。大きい、または、`h` を引数に戻すと束 `SharpnessDegreeConditions` の欄や、ほかの使い手に響く時は、案だけを報告に書く（10.2）。
- **使い手は、A の持ち場**（`TestFormPairings.lean`）。変換の署名を変えると、A の呼び出しが通らなくなるので、**E の変更と、A の呼び出しの付け替えを、一つの区切りで入れる**（監視が、順を決める。E が、付け替えの後の呼び出しの形を、報告 F-6-ask と同じ形＝「いまの呼び出し → 新しい呼び出しと、渡す成分」で書く）。
- 定数 6 の出どころ（なぜ 6 か）が、下の補題の docstring から読めないなら、一文、足す（7 章：直書きの数は、何であるかを書く）。

### レーン E（と D）へ：分裂する素数の積をノルムに持つ元、の述語（146-直し-2 への返事。2026-12-06。文書役。`finrank_goodTupleFamilies_grid_ne_zero` の主張、`Data` の欄 `levelPrime_*`・`piMBar_mul_star`、既存の `LiftLevel.IsSplit` を、検査済み d400bf064 で読んだ）

- **述語を立ててよい。** 四つ（素数である、互いに異なる、`≡ 1 mod q₁ d`、`a * star a = ∏ p i`）は、ひとまとまりで一つの概念（「$E$ で完全に分解する、相異なる素数の積を、ノルム $a\bar a$ に持つ元」）で、構造についての条件（`code-quality.md` 3.4）。八か所以上に同じ並びが出ている（3.2：同じ仮定の列は、一つの条件に）。
- **名前**は、主張の数学から。使い道（`Level`）と、数（`TwoPrime`）は、名前に入れない。欄の中身を言う名前にする：分解する（`Split`）、素数の積（`PrimeProduct`）、ノルム（`a * star a`）。例：`IsSplitPrimeProductNorm`（E が、Mathlib の命名に合う形に整えてよい。決めた名前と、docstring の一文＝式つき、を報告に）。
- **族の添字**：いまは `p : Fin 2 → ℕ` と `p 0 * p 1`。述語と、それだけを使う補題は、**有限の添字型 `ι` と `∏ i, p i` で述べられるなら、そう述べる**（数 2 が、主張から消える）。`Fin 2` であることを本当に使う定理（損の和 `loss 0 + loss 1 < 1` の類）は、その定理の側で `ι := Fin 2` とする。一般の添字にすると、既存の補題（`FinPlace.ofAbovePrimeDividing a p` など）が `Fin 2` を要求していて、直しが広がる時は、`Fin 2` のままでよい（理由を報告に一行）。
- **欄**：`prime : ∀ i, (p i).Prime`、`injective : Function.Injective p`、`modEq_one : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d]`、`mul_star : a * star a = ((∏ i, p i : ℕ) : 𝓞 (P.E s))`。大きさの条件（`(2 * card n) ^ 2 < p i` など）は、入れない（数の不等式は、主張に並べる）。
- **置き場所と持ち主**：名前空間は `CyclotomicTower.Parameters`（塔のパラメータ `P`、`s` についての述語なので）。**ファイルは、下の層の既存のファイルに足さず、`Parameters` を読む、新しい小さなファイルに置く**（上流のファイルを変えると、全部のレーンが作り直しになる。新しいファイルなら、読むのは使い手だけ）。場所は、塔のパラメータのフォルダの下。**作るのは E**（言い出した側）。D は、できたものを使う。配置の整理の時に、置き場所を見直す。
- **データの側の事実**（当てはめの層）：`D.levelPrime`、`D.piMBar` が、この述語を満たすこと（`≡ 1 mod q₂²` から `≡ 1 mod q₁ d` を出す所を含む）を、D についての事実として、一つ置く。いま、その場で導いている所は、それを引く。持ち主は、いま `D.levelPrime_*` の写しを一番多く使っているレーン（監視が決める）。
- **既存の `LiftLevel.IsSplit` との関係**：欄の形が違う（あちらは、素点の族についての条件）。**いま、両方が同じ定理に出る所が在る時だけ**、片方から片方を導く補題を置く。使い手の無い橋渡しは、作らない（10.5）。
- **順**：E が述語と、`finrank_goodTupleFamilies_grid_ne_zero` の付け替えを入れる → 検査 → D（`ChainVolumeBounds`、良いひねり）が、自分の所の四つの並びを、述語に替える。レーンをまたぐので、監視が区切りを決める。

### レーン A へ：シーソーの D の層を、一般の定理に分ける案（146-直し-シーソーの層）への返事（2026-12-06。文書役。A の案の文面だけを読んだ。Lean は読んでいない）

- **四つの段（二段の組の評価 → 段ごとのフーリエ係数 → 有限素点での台と消滅 → 終段の積分）の切り方と順で、進めてよい。** 切れ目が、数学の切れ目（対象が替わる所、局所から大域へ）に合っている（`code-quality.md` 3.3）。行き先は、すでに在る、D を取らない `ThetaLift.Seesaw.seesaw_identity`。新しい一般の定理は、その仮定を、一つずつ満たす形にする。
- **段ごとに、主張を先に見せる**（10.2）：各段を実装する前に、その段で立てる一般の定理の主張を、Lean の署名の形で、報告に書く（段 1 から。四つをまとめて待たなくてよい）。新しい束・述語・構造体を立てない、式を変えない段は、署名を書いたら、返事を待たずに実装してよい。新しい述語が要る、切り方が二通り在る、の時は、そこで止める。
- **段 1 の「二案」**（`evaluatedDatumScale` と `doubleLiftEvalY` の切り方。「既報のとおり」と在るが、文書役は、まだ読んでいない）：二案と、A の推す方を、段 1 の署名と一緒に、もう一度書いてほしい。選ぶ基準は、これまでと同じ：すでに在る一般の定義・構造（`DoubleLiftData`、`IsAdmissibleEval`）を使う／式は変えない／引数は、もとのもの（組、評価点）を渡す／主張をまたいで、同じ写像になる側。基準で一つに決まるなら、A が決めて進め、決めた理由を一行。
- **段 3 は、素点ごとの主張にする**（一つの有限素点での、台と消滅）。素点についてまとめるのは、段 4 の側（4.2 と同じ考え方：局所の主張と、まとめを、別の宣言に）。「係数が非零なら、格子が要る範囲に入る」と「スカラーの移動で指標が変わるなら、係数が消える」は、別の定理にする（一つの補題に、一つの主張）。
- **標準の側（D を取る側）に残すもの**を、段ごとに、はっきり書く：尺度の選び方、ひねりの指標と最後の組の選び方、選んだ素点・レベルの素点・ひねりのイデールが条件を満たすこと、終段の形式への制限と尺度の合わせ。これらは、D についての事実か、出口の中の当てはめ（5.3）。**四つの段が済んだ時に消える D 版**（`New.Data.seesaw_identity`、`lowerChainCutScale_spec`、`latticeBounds_of_nonzero_standardUnfoldStage`、`gluedVacuumScale_seesawDatum_spec`、`exists_unfoldStage_eq_algFormCoeff_of_sourceFn`）と、残る D 版を、報告の表に。
- 名前は、主張の数学で（7 章）。「シーソー」「フーリエ係数」「台」は、数学の言葉なので、よい。`unfoldStage`、`cut` の類が、主張から意味の読めない名前なら、付け替えの候補として、報告に挙げる（この作業の中で、無理に替えなくてよい）。

**A の、前からの案（共有の定義二つ：`ThetaLift.flatLiftConjugateNormBound`＝空行の共役の上界、`characterGeometricMean`＝指標の平均の式）について**：
- **足してよい。ただし、定義にするのは、意味を持つ量で、主張に項として出るもの**（2.2）。二つとも、その式が、二つ以上の定理の主張（仮定か結論）に、項として出ているなら、定義にする。一つの証明の中にしか出ないなら、式のままにする。
- 名前は、主張の数学で。`characterGeometricMean` は、何の幾何平均か（文書では、重さの幾何平均 $\bar w$）が、名前か docstring の一文目の式から分かること。`flat` は、何を指すか（空行＝重さ 0 の行、の意味か）が、名前から読めないので、中身を言う名前に（例：空の行なら `emptyRow…`。A が、定義の式を見て決める）。
- 定義の式と、docstring の一文目、使う定理の一覧を、報告に書いてから、実装してよい（返事は待たなくてよい）。

### レーン C へ：核の分離の丸めと、重さの条件の述語（146-直し-型1、型2 への返事。2026-12-06。文書役。`integrable_tail_and_integral_le` の主張と証明、下の層の `DiscreteSeries.integral_tail_le` の使われ方、既存の三つの述語の定義を、検査済みの版で読んだ）

**型 1（丸めを外す）：案の向きで、進めてよい。**
- 一般の側を、丸める前の量で述べ、標準の側（`carrierCoefficientIntegral_spec`、`eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing`）の主張は、そのまま、丸め（`Γ ≤ D.b^d`、`ε ≤ (D.b^(20d))⁻¹`）を、そこで一度だけ行う（`code-quality.md` 4.1）。`h_scale`、`2^25 ≤ b`、`14 ≤ t` は、当てはめの、名前の付いた事実へ（5.3）。
- **尾の積分の上界の式**（監視の気になる点 (b)）：`8·(2000(n + L + 1)^6)^(2n²)·2^(10n³)` は、下の層の `DiscreteSeries.integral_tail_le` の結論を、`c = 10 n³` で使った形そのもの（`integrable_tail_and_integral_le` の証明の `obtain ⟨hint, hle⟩`）。だから、これは、C の層での「最初の自然な上界」で、新しい定義の中身として、よい。2000・6 は、下の層の定理の数で、そこを直すのは、別の話（下の層は、いまは動かさない）。`2^(10n³)` の `10 n³` は、ここで選んだ `c` なので、docstring に、そう書く。
- **新しい定義二つの名前**：中身を言う名前に（7 章）。`tailIntegralBound` は、何の尾か（形式次数を掛けた、行列のノルムの負冪の積分）が、名前か docstring の一文目の式から分かること。`holomorphicMinorIntegralMultiplier` の `Multiplier` は、役目の言葉なので、何の上界か（`∫‖holMinorsPi‖²` に掛かる、尾の積分の上界の積）を言う名前に。C が決めて、定義の式と docstring の一文を、報告に。
- **置き場所**：C の持ち場の、使う定理の隣（下の層のファイルには足さない）。配置の整理の時に、下の層の `integral_tail_le` の隣へ移すかを見る。
- **ほかの「丸める前の形」**（近似の係数 `(100(degree + 2(2d))/ρ²)^(2d)`、周期の誤差 `2εΓ‖F₀ 1‖·maxOpNorm h^(6d)`、数の仮定 `(4Γ + 1)(2εΓ) < 1`）は、それぞれ、いまの証明の中の、どの `have`・どの補題の結論かを確かめ、**証明に出ている形そのまま**にする（新しく丸め直さない）。100 などの定数が、ここで選んだ数なら、docstring に「任意に選んだ数」と書く。
- **進め方**：下から順に（尾の積分 → 積分の評価 → 山の評価 → 近似 → 係数の積分 → 消滅）。各段で、署名を Lean で通してから、次へ。途中で、標準の側の主張が変わらないことを、毎回、確かめる。主張が変わる宣言の、前と後を、報告の表に（ほかのレーンの使い手が在れば、その一覧も）。「大きい」ので、ほかの直し（`h_volume`、Formerly、`h_length`、使い手の無い宣言）を先に済ませてから。

**型 2（述語 `IsKernelWeight`）：述語を立ててよい。名前は、中身から。**
- 三つ（`IsPosFirstOrder s o`、`∀ τ, IsKDominant s o (u τ)`、`∀ τ, HasHolGap s (u τ) gap`）は、同じ `(s, o, u)` についての、構造の条件で、いつも一緒に出る（7 宣言）。一つの概念（正の符号を先に並べる順 `o` について、各素点の重さが、支配的で、正則の隙間 `gap` を持つ）と見てよい（3.4）。
- **名前**：`KernelWeight` は、使い道（核に使う）から付いている。欄の中身を言う名前に（支配的、正則の隙間、素点の族であること）。C が決めて、報告に。docstring の一文は、案のもの（式つき）で、よい。
- 階数、重さの値の上界、尾の積分の上界、誤差の小ささを、述語に入れず、個別の仮定にするのは、案のとおり。
- **置き場所**：名前空間は `DiscreteSeries`。ファイルは、下の層の既存のファイルに足さず、C の持ち場の、使う定理の手前（新しい小さなファイルでもよい）。型 1 の署名の書き直しと、同じ区切りで入れると、署名を二度変えずに済む。

**型 5・7 の表（二つ以上の出口が共有する量・事実）**：配置の整理の、共有の当てはめのファイルの材料として、受け取った。いまは、動かさない。

### レーン B へ：転回の 5 定理の、指標の条件の述語（146-直し-2-HasGridTurnCharacters への返事。2026-12-06。文書役。B の案の文面と、既存の `HasLastPathCharacterData` の定義を読んだ。5 定理の主張は、読んでいない）

- **述語を立ててよい。ただし、欄を、一つの概念に絞る。** 案の四つの欄のうち、後ろの三つ（`χ.HasWeight 0 ω`、`∀ w ∉ chosen, ω w = 1`、`∀ n ∈ powers, ∀ w, (ω ^ n) w ≠ 1 ↔ w ∈ chosen`）は、同じもの（レベルの指標 `χ`、その有限成分 `ω`、素点の集合 `chosen`）についての条件で、一つの概念（重み 0 の指標で、有限成分 `ω` の台が `chosen` に入り、指定した冪 `ω ^ n` の台が、ちょうど `chosen`）。これは、述語にする。
- **一つめの欄 `χ₀.HasWeight (fun v ↦ -(w₀ v : ℤ)) 1` は、述語に入れず、仮定として、並べる。** 別の指標 `χ₀` についての条件で、後ろの三つと、数学の上の関係が無い（`code-quality.md` 3.4：互いに関係の無い条件の寄せ集めは、述語にしない）。しかも、もう、名前の付いた述語 `HasWeight` を一つ当てただけの、一行の仮定である。並べたほうが、基の指標の重み `-w₀` が、定理の主張から直に読める。
  - 5 定理の主張を読んで、「基の指標とレベルの指標は、いつも対で一つの対象（転回の所の、指標の対）で、対としての条件が在る」と B が判断するなら、四つのままでもよい。その時は、対としての条件が何かを、docstring の一文に書き、理由を報告に。
- **`powers : Set ℤ` を引数にするのは、よい**（定理ごとの強さの違いを、主張に残す。4.1 の「仮定の数から、結論を出す」と同じ考え方）。各定理が渡す `powers`（対角の一つの指数、狭義の上三角、対角を含む上三角）を、名前の付いた集合か、式で、主張に書く。
- **名前**は、中身から（7 章）。`GridTurn` は使い道、`Has…Characters` は、何を持つかを言っていない。後ろの三つの中身（重み 0、有限成分の台、冪の台）を言う名前に。B が決めて、名前・docstring の一文（式つき）を、報告に。欄の名前も、`level_…` でなく、中身で（`hasWeight`、`eq_one_off`、`pow_ne_one_iff` の類）。
- **既存の `HasLastPathCharacterData` との関係**：あちらの欄 `base_eq_one : ∀ w ∉ chosen, base w = 1`、`twist_eq_one : ∀ w ∉ Q, twist w = 1` と、こちらの `∀ w ∉ chosen, ω w = 1` は、同じ形（局所の指標の族の台が、素点の集合に入る）。**いま、一つにまとめなくてよい**（二つの述語は、対象が違う：あちらは、道の辺ごとの指標の族、こちらは、一つのレベルの指標）。ただ、「台が、集合に入る」を言う、小さな定義が在れば、三か所が、同じ言葉で書ける。在るかを grep し、無ければ、今回は、式のままでよい（候補として報告に）。`HasLastPathCharacterData` の名前（`LastPath` は使い道、`Data` は中身を言っていない）は、付け替えの候補として、一覧に残す（今回は、変えない）。
- **置き場所**：`ThetaLift` の名前空間、B の持ち場の、5 定理の手前のファイルで、よい。
- 大きさ・階数・偶奇と、対角の空間の照合を、述語に入れず、各定理の引数にするのは、案のとおり。
- 実装の前に、**5 定理の、前と後の署名**を、報告に並べる（仮定がいくつ減るか。述語を導く側＝標準の当てはめで、何を示すことになるか）。

### レーン B へ：最後の道の 3 定理の、三つの条件（146-直し-2-IsLastPathLevelCompatible への返事。2026-12-06。文書役。B の案の要約だけを読んだ）

- **述語にせず、三つを、名前の付いた仮定として、並べたままにする。** 三つの欄（有限のデータ `Ψ` が道の辺に適合する／各辺の局所の作用 `k` が Weil の作用である／二つの始端の形式 `φ` が、始端のレベルの空間に入る）は、対象が別々で、互いを決める関係が無い。「最後の道のレベルに合っている」は、使い道からの呼び名で、一つの数学の概念ではない（`code-quality.md` 3.4：寄せ集めは、述語にしない。転回の述語で、基の指標の欄を外したのと、同じ基準）。
- 引数が十数個の述語は、署名が、三つの仮定を並べるのと同じ長さになり、定理の主張から、何を仮定しているかが、かえって読みにくくなる（3.4：欄が二、三個で、束にしても主張が短くならない）。
- 三つとも、もう、名前の付いた述語か、一つの等式・所属の形（`IsGridPathDatum …`、`(k z j).ω = pairWeilFinite …`、`φ ∈ …`）なので、仮定の名前を、3 定理で揃える（`h_datum`、`h_action`、`h_initial` の類）だけで、足りる。
- 3 定理が、同じ文脈（法 `M`、還元 `ρ`、段、指標の族）を共有しているなら、その文脈は、section の `variable` に置いてよい（主張の頭に、どの対象についての定理かが出る形を保つ。`include` で仮定を入れる形にはしない。3.1）。
- B が、3 定理を読んで、「三つは、いつも、一つの補題から、まとめて導かれる」ことが分かったら、その補題の結論を、三つ組（`∧`）で述べ、使う側で分けて渡す、でよい。

### レーン A へ：シーソーの標準の側の畳み方（146-直し-シーソーの標準への返事。2026-12-06。文書役。A の案の文面だけを読んだ。Lean は読んでいない）

**案 2 で進める。ただし、いまは「一般の定理を直につなぐ」所まで。置き場所は、いまのファイルのまま。**

- 段をまたぐ議論を、その段の数学の入力で、一般の定理（係数の公式、台の条件、周期の公式、真空の係数の許容性）に渡す。出口の本文は、係数を読む → 台で切る → 積分を真空のデータと合わせる、の順に、一般の定理を呼ぶ形にする（code-quality.md の 5 章。議論の段は一般の側、出口は一般の定理を呼ぶ）。
- 標準の層に残すものは、A の挙げたとおり（適合点、尺度、選んだ素点とひねりについての包含・付値、有限の行列を数える等式、終段の形式への制限と正規化）。標準の計算は、標準の事実として、名前を保つ。名前は、主張の中身から付ける。
- 「共有の側に略記と事実、定理は主不等式の側」の分け方は、配置の整理の時に行う（共有の当てはめのファイルは、その段階で作る、と決めてある）。いまは、宣言を動かさない。**どの宣言を、どちらへ置く見込みかを、区切りの表に書いておく。**
- `New.Data.IsSeesawScale` は、A(a) と A(b) の宣言部が引くので、いまの場所と名前のまま。主張を変える時は、またぐ変更の三段で。
- 案 1（出口の証明の中に、長い当てはめを畳む）は、取らない。出口の本文に、一般の議論が集まる形になる。

### レーン B へ：補助の形式のノルムの上界の定義（146-直し-1-auxiliaryFormLogNormSqBound への返事。2026-12-06。文書役。B の案の要約だけを読んだ。Lean は読んでいない）

**向きは、B の案のとおり。定義の差し替えは、配置の整理の時に行う（いまは、定義に触らない）。**

- 一般の主張は、`ThetaLift.span_auxiliaryLifts_of_gridRestriction` の右辺（係数の和と類の数の因子 ×（フック数 × 周期の分母 × 周期の族のノルムの上界）²）を、そのまま使う。丸めた和 `x^99 + x^202·b²` は、D の略記にして、共有の当てはめのファイルに置く。これが最終の形（code-quality.md の 4 章、5 章）。
- 使う出口が四つ（補助の形式、下界 C、体積の積公式、主不等式）で、レーンも三つにまたがる。二つ以上の出口が使う略記は、共有の当てはめのファイルに置く、そのファイルは配置の整理の時に作る、と決めてある。いま B のファイルに仮に置くと、三段の付け替えを、二度することになる。だから、差し替えは一度、配置の整理の時に。
- **いま、してよいこと**（B の持ち場の中で、またがないもの）：二つの因子を抑える、標準の事実（第一の因子 ≤ exp(D.x^99)、第二の因子 ≤ exp(D.x^202·D.b²)）を、因子ごとの補題として、名前を付けて揃えておく。差し替えの時に、`mono_normBound` と `Real.exp_add` でつなぐだけになる。
- 区切りの表に、「`ThetaLift.auxiliaryFormLogNormSqBound`：一般の名前空間に在る、丸めた数。配置の整理で、D の略記に替えて共有の当てはめのファイルへ。使う出口：補助の形式、下界 C、体積の積公式、主不等式」と書いておく。

### レーン D へ：埋め込みごとの、良いひねりの条件（146-畳む-埋め込みごとの良いひねりの条件を共用する案への返事。2026-12-06。文書役。D の案の文面を読んだ。Lean は読んでいない）

**進めてよい。埋め込みごとの述語を一つ置き、族の述語は、その ∀ で言い直して、最後に消す。**

- **素点ごとの形が、基になる**。述語は、埋め込み ι を固定した形で一つ。族についての主張は、`∀ ι, … (θ ι) (b ι)` と、その場で書く。上界が素数の番号だけで決まる場合は、`b := fun ι ↦ ratioBound ι.prime` を渡す。これで、鎖の評価（上界が ι ごと）も、補助の形式（上界が素数ごと）も、同じ述語で受けられる。
- **二つの欄は、一つの概念として束ねてよい**。互いに素は、その素点で逆比を測るための前提（構造の条件）で、評価は、上界 `b` を引数で受ける（丸めた数は入らない）。束の決まり（構造の条件はまとめる、数の不等式は引数で受ける）に合う。先の B の二件（対象が別々の条件を、使い道の名前でまとめる）とは違い、同じひねり ϑ と同じ ι についての二つの条件。
- **名前と引数の順**：ひねりの性質なので、ひねりの名前空間に置き、ひねりを先頭の明示の引数に（`ϑ.〜 ι b` と書ける形）。名前は、主張の中身から、短く：`ClassField.MFoldTwist.HasInverseRatioBoundAt`（「ι で、逆比のノルムが exp b 以下」。互いに素は、その欄）。もっと合う名前が在れば、D が決めてよい。`HasCoprimeModulusAnd…` と、欄を並べた名前にはしない。
- **族の既存の述語 `HasCoprimeModuliAndInverseRatioBounds` は、最終形に残さない**。同値の補題でつないだままにせず、使い手（補助の形式ほか）を `∀ ι, …` の形に付け替えて、消す。使い手がほかのレーンに在れば、三段で。途中の同値の補題は、付け替えが済んだら消す。
- `HasPrimewiseTwistBounds.exists_iff_pointwise` の右辺も、同じ述語で述べ直す。
- 置き場所は、案のとおり `RegularFamily/Statement.lean` でよい（ひねりの定義の隣が合うなら、配置の時に移す。区切りの表に書く）。

### レーン E へ：鎖の二つの述語の受け方（146-UpperRow-引き受け への返事。2026-12-06。文書役。E の案の文面と、検査済みの版で、三つの一般の述語と二つの D 版の述語の在りかを確かめた。定義の中身は読んでいない）

**案のとおり：新しい述語は作らず、既に在る一般の述語（`IsAdmissibleCoeffs`、`IsPairedTensorInvariant`、`IsJointlyInvariant`）を、別々の仮定として受ける。進める順も、案のとおり。**

- **一般の定理は、要る条件だけを取る**。係数の許容性だけ、不変性だけ、で足りる定理は、その一つだけを仮定にする。これが基本の形。
- **D 版の `IsChainDatum`・`IsWeakChainDatum` は、最終形に残さない**。条件を取り出す継ぎ目（`.toIsAdmissibleCoeffs` と、不変性の欄）は、付け替えの途中だけ使い、使い手が無くなったら、述語ごと消す。出口（A(b)・シーソー）では、標準の鎖について、二つの条件を、それぞれ D についての事実として示して、渡す。
- **両方を同じ型で渡す使い手が残る場合の、共通の述語**：いまは作らない。付け替えが済んだ時に、**同じ引数で、二つを並べて取る一般の定理が三つ以上**残っていたら、その時に、成分を引数に取る述語の案（欄、名前、使う定理の一覧）を出してほしい。名前は、中身から（「鎖のデータである」は、使い道の名前。係数の台と整性、テンソルの不変性、を言う名前に）。二つ以下なら、並べたままにする。
- **強い鎖と弱い鎖の違い**（平行移動の分母を許す法が `q * N` か、係数が整となる法は `q` のまま、不変性が対のテンソルか、真空の和か）は、引数の違いとして、定理の主張に見える形にする。弱い鎖を別の述語にしない。強い条件から弱い条件を出す所（`IsChainDatum.isWeakChainDatum`）は、一般の補題二つ（係数の台を広げる、対のテンソルの不変性から和の不変性）として、それぞれの述語の名前空間に置く。
- `ChainDatumExpansion` の 2 件と `ChainValuation` の 1 件は、引き継ぎの時に、監視が持ち場を確かめる。C が `ColumnLiftData.lean` を編集中なので、C の引き渡しの報告を待ってから、編集を始める。

### レーン E へ：`LocalDivisibility.lean` の分け方（146-LocalDivisibility-分け方 への返事。2026-12-06。文書役。E の案の文面だけを読んだ）

**案のとおり、進めてよい。素数の種類ごとに分ける切り方は、決まり（素数は種類で分けて評価する。code-quality.md 7.3.2）にも合う。**

- 一つの証明（`localSourceModule_gauge`、270 行）が、レベルの素数・通常の素数・例外の素数の三つの評価を選んでいる。これを、**種類ごとの補題**（通常の素数のゲージの評価／印の付いた作用素のゲージの評価／レベルの素数のゲージの評価）に分け、出口の側は、場合を分けて、それぞれを呼ぶだけにする。種類ごとの補題は、主張を、その種類の量のままで述べる（一律の式にまとめない）。
- 置き場所は、案の表のとおり（代表元の補題 → `AdaptedGaugeCoordinates`、局所の加群の選択 → 源の形式の側、三つの評価 → `Divisibility` の下に種類ごとのファイル、終段の制限の共通の部分と振り分け → `LocalDivisibility`）。import の向き（局所の加群 → 各評価 → `LocalDivisibility` → A(b)。例外の側が通常の側を読むのは、その向きだけ）も、案のとおり。
- 一般の補題（D を取らないもの）は、主題の側のファイルに。D を取る当てはめは、出口の側か `MainProof/Data/`。分ける時に、混ぜない。
- 新しく述べる補題の主張は、いまの証明の中の段を、そのまま切り出す（式を変えない）。式や仮定の形を変える必要が出たら、止めて、署名を見せる（10.2）。
- 済んだら、分けた後の単体の時間（ファイルごと）を、報告に。UpperRow の 18 件と、順は E が決めてよい（同じファイルに触るものを、まとめて）。

### レーン A へ：`SeesawIdentity.lean` の分け方（146-シーソー-分割の見立て への返事。2026-12-06。文書役。A の見立ての文面だけを読んだ）

**進めてよい。一般の 12 宣言（約 530 行）を、一般の側のファイルへ出す。**

- 行き先は、`AutomorphicTheory/ThetaLift/Seesaw/`（9 章の決定：上界の一般の定理は `AutomorphicTheory/ThetaLift` の下。二段めの名前は、いまのまま）。`Weil` の下ではなく、こちらに。層の向き（行き先より上の層を読んでいない）は、A が import で確かめる。読んでいる所が在れば、動かさずに、どの宣言が何を読むかを報告に。
- `Parameters` を取る補題（主イデアルのノルム、平行移動の台）と、標準の段・`IsSeesawScale`・標準の定理は、いまのファイルのまま。
- 標準の側から直に読む、非公開の一般の補題は、公開にしてよい。名前が、切り出した文脈だけで通じるものは、主張の中身から付け直す。
- 「定理の本文だけの変更を、射影の主題へ波及させない」ための import の分け方（尺度 `IsSeesawScale` の宣言と、定理の使い手を分ける）は、案を出してほしい。`IsSeesawScale` は、A(a) と A(b) が直に書くので、置き場所は `MainProof/Data/` の共有のファイル（`ProjectedPoincare`）になる見込み。尺度だけを先に共有のファイルへ移せば、`ProjectedPoincare.lean` と二つの出口は、`SeesawIdentity` を読まずに済むはず。そうなるかを、確かめてほしい。
- 済んだら、分けた後の単体の時間を、報告に。

### レーン A へ：シーソーの尺度と、標準の定理の置き場所（146-シーソー-尺度のimport案 への返事。2026-12-06。文書役。A の案の文面だけを読んだ）

**案のとおり、進めてよい。**

- `IsSeesawScale` は、`MainProof/Data/ProjectedPoincare.lean`（共有）へ。A(a) と A(b) が直に書くので、決まりのとおり。
- 標準のシーソーの定理（`New.Data.seesaw_identity`）と、その非公開の準備は、主不等式の側へ。直に書く出口が、主不等式の一つだけなので、出口の側（すぐ手前のファイル）に置く、という決まりのとおり。ファイルは **`New/MainInequality/SeesawIdentity.lean`**（`Application/` の下には置かない。その名前の下のファイルは、出していく予定）。
- これで、射影・A(a)・A(b) から、標準のシーソーの定理のファイル（単体 163 秒）に届かなくなる。主不等式だけが読む。
- import の付け替え（`ProjectedPoincare.lean` から外す、E の `ProjectedPoincareLocalBounds.lean` に `MainProof.Data.ProjectedPoincare` を足す、`MainInequality.lean` が新しいファイルを読む）は、A の表のとおり。E の出口の一行は、監視が入れる。
- `IsSeesawScale` の定義が、係数の条件 `IsChainDatum` を読んでいる。これは E が、一般の述語二つに置き換えて消す途中（「レーン E へ：鎖の二つの述語の受け方」）。移す時は、いまの形のまま移し、E の付け替えが来たら合わせる。E に、`IsSeesawScale` が使い手であることを知らせる。
- 移動と直しは、別のコミットで。済んだら、主不等式までの指定ビルドの時間と、射影の主題だけを触った時の指定ビルドの時間を、報告に。

### レーン F へ：`QuadraticTwist.lean` と `Landau.lean` の分け方（F-配置 の段 (4) への返事。2026-12-06。文書役。F の案の文面と、検査済みの版 e3d096072 で二つのファイルの宣言の並びを読んだ）

**二つとも、案のとおり、進めてよい。**

- `QuadraticTwist.lean`：`section ThreeLines` の 12 宣言（`mollifier`、`thetaTailIntegral`、三線定理、`eventually_rpow_lt_thetaTailIntegral`）を、同じフォルダの `ThetaTailIntegrals.lean` へ。残りは、ヤコビ記号の和と、素数の個数の評価、存在の結論。ファイルの冒頭の説明（docstring の段の番号）を、二つのファイルに分けて、互いを指すようにする。
- `Landau.lean`：`ClassField.IsPolar.landau` より前の 5 補題（測度、モーメント母関数、解析接続の条件だけ）を、土台の層の `Foundations/Analysis/…/LaplaceAbscissa.lean` へ。フォルダは、いま在る二段めに合わせる。名前空間は、`ClassField` でなく、土台の主題のものに（中身が、数論を使わないので）。`Landau.lean` には、`IsPolar.landau` が残る。
- 名前が変わるもの（名前空間の付け替え）は、旧 → 新の対応表を報告に。文書（endgame-grh.tex）は、こちらで合わせる。
- これらは、移動の係の仕事の合間でよい。

### レーン F へ：動かさずに置いたファイルの扱い（F-配置-移動 への返事。2026-12-06。文書役。F の報告の文面だけを読んだ）

**F の確かめ方（いまのソースで、D を取る宣言が無いこと・推移的な import の向きを見てから動かす）は、そのまま続ける。表の行き先は案で、いまの依存が優先。**

- **基本の決め方**：表の行き先より上の層を読んでいるファイルは、二通りに分ける。
  (ア) 読んでいる相手が、その内容に本当に要るもの → **実際の下限の層**の、合う主題に置く（表の行き先を替える。報告に、替えた理由を一行）。
  (イ) 読んでいる相手が、下の層に在るべき定義（置き違い）→ 動かさず、「F-配置-置き違い」に、定義・いまの場所・下ろす先の案・使い手の数を書く。
- 個別：
  - `DescentCentres`：`AutomorphicTheory.Weil.YoungDiagram.Parameters.GridCentres` を読むなら、(ア)。行き先を `AutomorphicTheory/Weil/YoungDiagram/Grids` に替える（表でも、Grids の 4 つは Weil へ行く）。
  - `Indices/TargetParameter`：F の見立てのとおり、`Representations/SchurModule/YoungDiagram` の側へ（主張が `SchurModule` の二つの定義の関係なので）。
  - `RowSize`・`TruncatedDiagramCounts`・`MarkedDiagramCounts`：(ア)。読んでいる層（`ThetaLift.Kernels`、`ThetaFunction` の `ThetaJets`）の主題へ。`ExceptionalPrimeBounds` は、F が主張を読んで、行き先の案を報告に（決めてから動かす）。
  - `BehrendPlaces`・`PrimeWindowNorms`・`DataScales`：`Setting/Data.lean` の D を取らない宣言を下ろすのを待つ（置き違いの一件。時機は監視が決める）。`LevelN.LevelRange` を読む分は、その行き先（`AutomorphicTheory`）より下には置けないので、どの宣言が要るかを「置き違い」に書く。
  - `Weights`：D を取る `WeightParameters` を読むので、待つ（D 版が抜けた後）。
  - `TrivialTwist`：`TameCharacters` を通って `GaloisRepresentations…ValuationSubringCoercion` に届く件は、(イ) の候補。何が要って届いているのかを「置き違い」に。
  - `SourceMinorCoordinates`・`ExceptionalMinorCoordinates`：`AdaptedGaugeCoordinates`（保型の層）を読むなら、(ア)。数論でなく、保型の層の `Divisibility` の側へ。E がいま `LocalDivisibility` を分けていて、代表元の補題を `AdaptedGaugeCoordinates` へ移す所なので、E の分割が検査済みに入ってから。
- 次の回の 3 ファイルと、import だけのファイル（import 元が 0 と 1 のもの 11）は、案のとおり。編集中のファイル（`PairLifts`、`UpperRow/HeckeTransfer`）が import 元に在る 2 つは、持ち主の区切りを監視に見てもらって、同じ回に。
- 一回の指定ビルドが 10 分前後（565 秒、621 秒）かかっているので、**一回に動かす数を増やす**（層ごとにまとめる決まり）。2〜3 ファイルずつにしない。

### レーン F へ：置き違いの定義を下ろす案（F-配置-置き違い への返事。2026-12-06。文書役。F の案の文面と、同じ版（93f911dcd）で別に行った調べ `study/private/par/for-main/LAYOUT_BLOCKERS_20261206.md` の 3 章を突き合わせた。Lean は動かしていない）

**一件を除いて、案のとおり、進めてよい。除くのは、付値の型クラス（定義は動かさず、優先度を下げる）。** 順は、効き目の大きい L 関数から。全部を、監視の広い作り直しの回に寄せる。一件ずつ別のコミットで、移動だけ（名前と主張は変えない）。

| 件 | 返事 |
|---|---|
| `ClassField.AutChar.L`・`HasWeight.L_inv`・`L_ne_zero`・`charUnramifiedAt`・`atUniformizer_star` | 進めてよい。行き先は数論の層の `ClassField`。ファイルは、`eulerProd`・`heckeCoeff` の定義の隣（`HeckeL/` の下）と、F の案（`HeckeCharacter/NormOneEulerProducts.lean`）の、どちらでも、import が輪にならないほうを F が選ぶ。**一緒に下ろすものが二つ在る**（別の調べで分かった。F の案に無い）：`Set.conjClosure`・`Set.Finite.conjClosure`（いま表現の層の `UnitaryArithmetic/ComponentsAndBlockSums.lean`。→ 数論の層の有限素点の所）、`HasWeight.exists_baseChange_finPart_locIdele`（いま保型の層の `Weil/TameAndSplittingCharacters/SplitTameCharacters.lean`。→ `ClassField/HeckeCharacter`）。どちらも数論と土台だけを使う、との調べ。F が確かめる。`Weil.WeilData.charUnramifiedAt_upsilon` も数論だけ。`toAlgebraic` と `baseChange_mul_upsilon_zpow_inv_apply` は `[WeilData E]` を取るので、保型の層の `Weil` へ（F の案のとおり）。 |
| `Exchange.lValueProd` | 進めてよい。L 関数の後。定義だけを、同じ数論のファイルへ。`lValueProd_pos`・`lValueProd_succ`（`SplitTameChar` を取る）は残す。名前空間 `Exchange` は使い道の名前なので、`ClassField.AutChar.lValueProd` に直すのがよいが、**名前の付け替えは、移動とは別のコミットで、後から**（使い手が New に 10、鍵の定理に 6。またぐので三段）。 |
| 付値の型クラス `ValuativeArc`・`instValuativeArcComplex` | **定義は動かさない。** 中身が幾何（スキームの写像）なので、土台へ下ろすと、境界を切る仕事が増える。代わりに、親への射影の優先度を下げる：`attribute [instance 10] ValuativeArc.toIsDomain ValuativeArc.toValuationRing`（100 では、`ValuationRing ℂ` が、まだこの instance を選ぶ、との調べ）。これで、`IsDomain ℂ`・`ValuationRing ℂ` の探索が Mathlib の道に戻り、保型の層の 13 モジュールの、偶然の依存が消える見込み。どちらの class も Prop なので、主張は変わらない。**確かめること**：`ValuativeArc` を使う側（ガロア表現の層の幾何）の証明が、通るか、遅くならないか。全体のビルドで。通らない所が出たら、止めて、形を報告に。 |
| `ValuationSubringCoercion.lean`（scoped の `CoeFun`） | 進めてよい。ファイルごと、土台の層へ（import が `Foundations.LinearAlgebra.Base` だけなので）。scope と優先度は、そのまま。 |
| `exists_injective_mulChar`・`faithfulChar_injective` | 進めてよい。`faithfulChar` と `IsFaithfulMulChar` の隣（土台の `FiniteFieldCharacters.lean`）へ。 |
| `Selmer.CMFieldWithRoot5040` | 進めてよい。数論の層の `NumberFields` へ。親 instance は、そのまま。名前空間 `Selmer` は、下ろした先では合わないが、付け替えは別のコミットで、後から。 |
| `HeckeColength.FrobeniusCycle` | 進めてよい。ファイルごと（定義・`map`・偶奇の事実）。行き先は、F の案（数論の層の `NumberFields/General/Algebra`）でよい（別の調べは「土台でも置ける」。中身が Frobenius の合同なので、数論の側に）。名前（由来の名前）の付け直しは、後から、別に。 |
| `classSum_stdRatPoints_eq_mass`・`mem_stdRatPoints_iff` | 進めてよい。表現の層の、`mass` の定義の側へ。 |
| `New.Data.le_constantBound` | 進めてよい。`P.constantBound` の定義の隣（保型の層）へ。型に D が無いので、名前空間は `CyclotomicTower.Parameters` に（これは、同じコミットでなく、次のコミットで）。 |
| `Parameters.logLevelMin_mem_Icc` | 進めてよい。`logLevelMin` の隣へ。`ValuationSubringCoercion` を下ろした後に、依存を確かめ直してから。 |
| （F の案に無い）`Nontrivial (𝔸f E)` の instance | 表現の層の `StrongApproximation.lean` に在る、ただ一つの instance。数論の層の 7 モジュールが使っている（向きの違反）。数論の層の、有限アデールの基本のファイルへ下ろす。同じ回に。 |

- 済んだら、報告に：下ろした宣言と行き先、全体のビルドの結果、`layer_blockers.py direction` の違反の数の前後（監視が回す）。
- 名前の付け替えの候補（`lValueProd`、`CMFieldWithRoot5040`、`FrobeniusCycle`、`le_constantBound`）は、一覧にして、報告に。こちらで、主張を読んで、名前を決める。

### レーン D へ：下界 C の出口を、段の補題に分ける案（146-案-下界 C を段の補題に分ける／146-案-標準の対象の書き方 への返事。2026-12-06。文書役。D の案の文面と署名を読んだ。Lean は動かしていない）

**向きは、案のとおり（四つの段を、別の宣言・別のファイルに）。直す所が四つ在る。**

1. **置き場所は、主題のフォルダでなく、出口の手前のフォルダに。** 四つとも D を取る補題なので、`ChainDeterminants/`・`ComparisonOperators/`・`RegularFamily/` の下（主題のフォルダ。後で `KeyTheorems` へ行く）には置かない。出口の名前のフォルダを一つ作り、そこに段ごとのファイルを並べる：
   `New/LowerBound/NormalizedChainVolume/{ComparisonOperatorFamily, GoodLiftSpan, GoodLiftStages, FalseLiftMembership}.lean`（名前は目安。中身から）。出口のファイルは、これらを import して、並べるだけにする。最後は、出口と一緒に `MainProof/LowerBound/` へ動く。ファイルの名前に `OfData` は付けない（D から作った、という由来の名前）。
2. **主張に `let` を書かない。** `let O := D.descentPair ϑ j` を主張の中で使うと、読む側にも、照合にも、展開が一つ増える。降下の対は、**主張の中でも、いつも `D.descentPair ϑ j` のまま**書く（長ければ、補題の前に `local notation` か、出口の側の略記を一つ。二通りの書き方を作らない、が要点）。良い形式への制限作用素（いまの `rallisOnGoodAt(V, t, j)` の式）は、案のとおり、名前の付いた定義に（出口の手前のファイルに、D を取る一行の略記として。右辺は、一般の `LinearMap.restrictOfHasSumInner` に成分を入れた形）。
3. **段の補題（`stageGoodLift_spec`）は、三つの主張に分ける。** 単射性、Gram の公式、行列式の等式を、連言の一つの定理にせず、それぞれ定理に：`goodLift_injective`、`inner_goodLift_goodLift`（か `inner_goodLift_eq_…`）、`det_rallisOnGood_spaceW_eq`（名前は、主張の左辺から）。三つが同じ準備を共有するなら、準備を非公開の補題に出す（連言の非公開の補題から、三つを取り出す形でもよい）。名前に `_spec` を付けるのは、選んだ値の性質（`choose_spec`）に限る。
   同じ理由で、`comparisonOperatorAt_spec` は、主張の述語から `isComparisonOperatorFamily_comparisonOperatorAt` に。`comparisonOperatorAt bases j L` を定義にするのは、よい（出口と補題が同じ式を引くため。`Gmap` と同じ写像なら、一つの名前に揃える、も案のとおり）。
4. **偽の持ち上げの所属は、含意でなく、等式で。** 両辺を同じ降下の対で書けば、部分空間の等式 `projectedLiftOrthogonal_eq_goodLift_range_orthogonal` から、`falseLiftsAt … (goodLift の像)ᗮ = falseLiftsAt … (projectedLiftOrthogonal …)` が、書き換え一つで出るはず。補題を立てるなら、この等式の形で（使う側は `rw`）。それで足りて、補題が要らなくなるなら、立てなくてよい。22 秒が、どちらの形でどうなるかを、計測して報告に。

- `goodLift_range_le_span_hasLiftHeckePolynomial` は、案のとおり。
- **標準の対象の書き方の表は、案のとおりでよい。** 降下の対・分割と貼り合わせの格子・主レベルの持ち上げと制限・良い形式の上の Rallis の作用素・主の対の正規化した逆数、について、「使う略記」の列の形に揃える。表を、全レーンの決まりにする（付け替えを用意する側は、標準の対象を、この表の略記で書く。展開した形を、差分に書かない）。`descentPair` が `def` で、展開が重い所は、展開せずに済む書き換えの補題（`descentPair_…` の射影ごと）を使う。`abbrev` に替えるかは、計測してから（替えて速くなるなら、案を）。
- 順：計測の大きい順（比較の作用素の性質 67 秒 → 張ること → 段 → 所属）。一つ分けるたびに、出口の本文の行数と、出口・補題それぞれの単体の秒を報告に。主張（署名）が上の形から変わる時は、止めて見せる。
- 分けている間、D 宛ての付け替えの受け入れは、止めてよい。分けた後は、付け替えは、段のファイルに当たる（出口の本文でなく）ので、作り直しが、その段だけで済む。

### レーン D へ：良いひねりの出口を分ける案（146-段-正則族 への返事。2026-12-06。文書役。D の案の文面と署名を読んだ。Lean は動かしていない）

**進めてよい。** 両方を作り直す時に 28 秒増えるのは、受け入れる：下流（体積の積公式、主不等式）が読むのは出口のファイルで、そこが 80 → 16 秒になる効き目のほうが大きい。射影のファイル（91 秒）は、触らない限り、作り直されない。

- 補題 `hasProjectionAndPairingBounds_of_selmer` の署名は、案のとおりでよい（結論の述語から名前が付いている。仮定は、一般の定理の前提を、標準のデータに当てはめたもの）。主張の中の `L`・`ranks`・`weights`・`sel` は、局所の記法か略記で、**出口と補題で同じ書き方**に（標準の対象は同じ形で、の決まり）。
- **置き場所**：出口の手前のフォルダに。案の `RegularTwists/` は、主題のフォルダ `RegularFamily/`（鍵の定理の層へ行く）と紛らわしいので、出口の名前に寄せる：`New/LowerBound/RegularFamilyExistence/ProjectionBounds.lean`（名前は目安。下界 C の `NormalizedChainVolume/` と同じ並び）。
- `regularMainPairLift`（主の対の正規化した持ち上げの式を、族の述語と分母の評価で共用）は、よい。D を取る一行の略記として、同じフォルダか、共有のファイルに。
- **最後の段落の案（二つの安定した宣言を共有へ移して、定理 C を、存在の証明の import から切り離す）も、進めてよい。** `two_mul_rank_sq_lt_firstLevelPrime` は、共有のファイル（`MainProof/Data/`）へ。`HasRegularTwistBounds` は、族の述語を埋め込みごとの述語に置き換えて消す途中のものなので、移す前に、まだ残すか（使い手が定理 C と自分だけなら、置き換えを先に済ませて、移さずに消す）を、D が決める。
- 済んだら、報告に、出口・補題の行数と秒（前後）。下界 C と同じ形で。

### レーン D へ：`rowHyperbolicRank` の展開を抑える試し（146-案-行の双曲階数の展開 への返事。2026-12-06。文書役。D の案の文面と、定義 `rowHyperbolicRank m = m / 2 - 1` を読んだ）

**局所の試しは、進めてよい（射影の宣言にだけ、`attribute [local irreducible]`、または `seal … in`）。全体の既定の展開は、変えない（変えるなら、もう一度、案を）。**

- 試しで測るもの：同じ一手（張ることの `exact` 64 秒、次の `refine` 24 秒）の秒と、`rowHyperbolicRank`・`Nat.casesOn` の展開の回数の、前後。通らなくなった所（`rfl` での添字の同一視など）の一覧と、そこに要る等式。
- **あわせて、元を探してほしい**：188,416 回という回数は、同じ型の添字（たとえば `Fin (… + 1)`、`RowBasisIndex …`）が、**二通りの形で書かれていて、Lean が、自然数の割り算と引き算を開いて、同じだと確かめている**ことを示している見込み（例：片方が `D.ϱ`、もう片方が `rowHyperbolicRank D.m`、または `(2 * ϱ + 2) / 2 - 1` の類）。重い `exact` の所で、`set_option trace.Meta.isDefEq true in` を、その一手だけに掛けて、**照合している二つの式**（左と右）を、上から数個、報告に書いてほしい。二つの形が分かれば、展開を抑えるのでなく、**同じ形で書く**（一般の補題の主張の添字の形を揃える、渡す前に `▸`／`cast` の補題で形を合わせる、`D.ϱ` の略記を主張の側にも使う）で、照合そのものを無くせる。こちらが、本筋の直し。
- 順：(1) 局所の irreducible で、秒が落ちるかを見る（落ちれば、元が展開であることの確かめになる）。(2) 照合している二つの式を出す。(3) 形を揃える直しの案（署名に触るなら、案で止める）。(1) で通って速くなるなら、(3) が済むまでの間、局所の irreducible を残してよい（その宣言にだけ。注釈に理由を一行）。
- 同じ型の重さが、C の二宣言と、D の比較の作用素の性質にも出ている。(2) の結果は、C にも回す。

### レーン D へ：照合している二つの式が分かった後の直し（146-計測-rowHyperbolicRank の照合 への返事。2026-12-06。文書役。D の報告の文面を読んだ）

**D の案（標準の射影の帰結を、`D.goodLift` の像・`D.RowIndex`・`D.principalRep (D.spaceW j)` の形で受け渡す）で、進めてよい。** `seal` の効き目が 2 割だったので、元は、階数の計算そのものより、三つの組の照合（像、添字の型、主レベルの形式の空間）である、という読みでよい。

- **形を揃える所は、一度だけにする**：一般の定理の結論（`descentPair` の言葉：`(D.descentPair ϑ j).W`、`.PrincipalFormW D.paramW`、`RowBasisIndex (D.n 0) D.m`）を、標準の言葉（`D.spaceW j`、`D.PrincipalForm (D.spaceW j)`、`D.RowIndex`、`D.goodLift ϑ j` の像）に言い直す所を、**D を取る当てはめの補題として、一つ立てる**（出口の手前のフォルダの、小さなファイルに。使い手がその出口だけなら、そこに）。照合の費用は、その補題の中で一度だけ払い、使う側（張ることの `exact`、射影とペアリングの `refine`）は、標準の言葉で書かれた補題を、そのまま呼ぶ。補題が別のファイルに在れば、出口や段を触っても、作り直されない。
- **型の同一視は、`rfl` 任せにせず、名前の付いた等式に**：`(D.descentPair ϑ j).W = D.spaceW j`、`D.RowIndex = RowBasisIndex (D.n 0) D.m` の類を、補題（`rfl` で示せるなら、それで）として立て、言い直しの補題の中で、明示して使う（`▸`、`cast` の補題、`rw`）。使う側に、定義を開いての照合を残さない。既に在るなら、それを使う。
- 一般の補題の署名を作り替えるのは、上で足りない時だけ（その時は、案で止める）。
- **`seal` は、形を揃える直しが済むまで、その宣言に残してよい**（注釈に理由を一行）。
- 済んだら、重い一手の秒と、展開の回数（`Nat.casesOn`、`rowBasisShape`）の前後を、報告に。指定ビルドの全体が延びた件（定理 C 83 → 106 秒、比較の作用素 62 → 69 秒）は、共有の 3 宣言の移動の影響か、計測の揺れかを、同じ条件で一度測り直してほしい。
- 同じ三つの組は、C の射影の直交性と、比較の作用素の性質にも出ているはず。言い直しの補題が出来たら、名前を C に知らせる。

### レーン D へ：旧い族の述語をやめて、下界 C の入力を素点ごとの二つに（146-案-正則族の旧い族の述語の撤去 への返事。2026-12-06。文書役。D の案の文面を読んだ）

**案のとおり、進めてよい。** 今朝の返事（埋め込みごとの述語を基にして、族の述語は ∀ で言い直して消す）と、利用者の決定（Lean を、素点ごとの形に直していく）の、そのままの続き。

- 下界 C の入力は、`θ` と、**素点ごとの二つの仮定**：`h_ratio : ∀ ι, (θ ι).HasInverseRatioBoundAt …`（逆比の評価）と、`h_projection : ∀ j ι, HasProjectionAndPairingBounds … (θ ι) …`（各段の射影とペアリングの評価）。二つは、別々の名前の付いた仮定のまま並べる（一つの述語に束ね直さない）。
- 一般の逆の体積の定理の署名を保てる、という点も、よい。
- 手順は、案のとおり（三段）：新しい入力を取る下界 C を足す → 積公式で、素点ごとの存在から族を得る既存の一手を共用して、付け替える → 旧い入口と `D.HasRegularTwistBounds` を消す。積公式は C の持ち場なので、差分と前提のコミットを書いて、C が当てる。
- **名前**：旧い出口の `exists_normalizedChainVolume_at_goodTwists` の `_at_goodTwists` は、使い道の名前。新しい入力を取る版は、仮定の中身から付ける（例：`exists_normalizedChainVolume_of_inverseRatioBounds_of_projectionBounds`。長ければ、D が、主張に合う短い形を決めてよい。補助の形式の出口 `exists_spanningAuxiliaryForms_of_inverseRatioBounds` と、揃う形に）。
- 良いひねりの出口（`exists_isRegularFamily`）の結論も、同じ素点ごとの形で返す形になるはず。結論の述語（`IsRegularFamily`）の中に、旧い族の述語が残らないことを、確かめてほしい。
- 済んだら、報告に：新しい出口の署名（前と後）、消した宣言、出口の行数と秒。文書（主不等式の文書の、下界 C と良いひねりの定理の主張）は、こちらで合わせる。

### レーン B へ：三角形の共有する組み立て（146-ChainDeterminants-三角形の共有する組み立ての案 への返事。2026-12-06。文書役。B の案の文面を読んだ。Lean は読んでいない）

**向きは、案のとおり（D 版の `exists_isTriangle` をやめて、成分を取る一般の定理 `ThetaLift.Exchange.exists_isTriangle_of_grid` を立て、三つの出口が、格子の成分と数の事実を渡す）。実装の前に、署名を見せてほしい**（新しい定理を立てるので。B も、次の区切りに記録する、と書いている）。署名を書く時に、次の三点を。

1. **結論を、`z` の場合分けで束ねない。** 案の結論 `∃ d, IsTriangle … ∧ (z = false → HasSquareModuli …)` は、真偽の旗で、主張を出し入れしている。三者の使い方は、(B) `z = true` で `IsTriangle`、(C) `z = false` で `IsTriangle`、(D) `z = false` で両方、なので、**主張を二つに分ける**：三角形であること（`z` は引数のまま）と、`z = false` の格子での、法が平方であること。二つが同じ `d` についての主張である必要が在るので、下の 2 と合わせて決める。
2. **`d` は、作れるなら、定義にする**（2.1：データを書ける場合は、データを書く）。`d`（三角形のデータ）が、格子の成分から式で書けるなら、成分を取る定義にして、`isTriangle_…` と `hasSquareModuli_…` を、その定義についての、別々の定理にする。元の `MatrixAlgebra.Exchange.exists_isTriangle_of_firstColumn` が存在の形で、`d` を選ぶしかないなら、存在のままでよいが、その時は、二つの主張を一つの `∃ d, … ∧ …` で述べる（`z = false →` でなく、`z = false` の格子に対する別の定理として）。どちらかを、理由と一緒に、案に書く。
3. **仮定は、名前の付いた条件で、種類ごとに並べる**（入力が多い：底の番号付け、格子の階数と重みの隔たり、ブロックの挿入に要る分離、指標の重み、空間、Rallis の公式の条件、法の入力、臨界の組）。既に在る述語（今朝からの、転回の指標の述語、分裂する素数の述語、など）で受けられるものは、それで。新しく束ねたいものが在れば、欄と名前を、案に。数の不等式は、束ねずに、引数で。

- **持ち場**：`ChainGramForms.lean` は、16:45 に、B から F へ移してある。この案を、B が実装するか（知っているのは B）、F が受けるかは、監視が決める。B が実装するなら、そのファイルを B に戻す。
- 三者での代入の形（B・C・D の出口が、何を渡すか）を、署名と一緒に。出口の側は、標準の対象を、決まりの表の略記で書く（6.3）。

### レーン B へ：三角形の共有する組み立ての署名（146-ChainDeterminants-三角形の共有する組み立て-署名 への返事。2026-12-06。文書役。B の署名の案の文面を読んだ。Lean は動かしていない）

**署名は、案のとおりでよい。進めてよい。** 前の返事の三点は、反映されている：主張は二つの定理に分かれ（`exists_isTriangle_of_grid`、`exists_isTriangle_and_hasSquareModuli_of_lowerGrid`）、`d` が存在でしか取れない理由（第一列の随伴の剰余のデータが、実コンパクトの畳み込みの関数 `α` の存在から来る）が書かれ、仮定は、名前の付いた条件で並び、新しい構造は立てていない。

実装の時に、次の二点を。

1. **紙面の略記（`N`・`sgn`・`l`・`F`・`rep`・`a`・`w`・`embed`・`M`・`χRight`・`χLeft`・`quot`・`χq`）のうち、定理の主張と、出口の側の両方に出るものは、成分を引数に取る、名前の付いた一般の定義にする。** とくに、持ち上げ `a`、群の位数 `w`、行の等長写像と `embed`。出口の側の `D.triangleLift z`・`D.triangleGLCard z`・`D.triangleRowIsometry z`・`D.triangleBase z` は、その一般の定義に D の成分を入れた、**一行の略記**にする（5.4）。そうすれば、一般の定理の結論と、出口が受ける形が、文字のうえで同じになり、「照合と移送」は、要らなくなる（6.3：同じ対象は、いつも同じ形で書く）。「共通の適用部で、一度、照合する」は、それで足りない所だけに。主張の中に `let` は書かない。
2. **置き場所と公開**：一般の二定理と、上の一般の定義は、`KeyTheorems/ChainVolume/ChainDeterminants/` の**新しいファイル**に（既存の、みんなが読むファイルに足さない）。途中の補題は `private`。三者で共用する、標準の当てはめ（`D.isTameFor_triangleModulus_quotient z`、`D.gridSquare_character_product z` ほか）は、使う出口が三つなので、共有のファイル（`MainProof/Data/` の新しい小さなファイル）に。いま `private` の二つは、そこで公開にする。

- 仮定の中の数（`500 * (…)^3 ≤ 2 * halfGap - t - 2`、`r + 6 ≤ t`）は、一般の補題（ブロックの挿入）の前提を、そのまま受けているものとして、よい。どの補題の前提かを、docstring に一言。
- 手順は三段：一般の二定理と定義を足す → 三つの出口（B・C・D）を付け替える（C・D には、差分と前提のコミットを。持ち主が当てる）→ `New.Data.exists_isTriangle` を消す。これで、途中の D 版が、B の分は 0 になる。
- 持ち場：`ChainGramForms.lean` ほか、要るファイルが F に移っているなら、監視に戻してもらう。

### 格子を、まとめる所だけに：最初の一件（正方形の定理を、四つの空間の定理に）（2026-12-07。文書役。利用者の決定。`exists_squareLaw_grid_hasAbsUpToNormPower` と `Exchange.one_square_identity_of_isEdgeFamily` の主張、`gridEdgeResidueCharacter`・`gridLiftTamePart`・`turnRatio` の定義を、印 snap-20261207-1 で読んだ。Lean は動かしていない。持ち主は、監視が決める）

**方針（利用者、2026-12-07）**：格子（grid）の話は、まとめる所だけに。一つ一つの段の定理は、格子を持ち出さずに述べ、格子は、それらを並べてつなぐ所（組み立て）と、格子の式から段の条件を出す所（照合）にだけ現れる形にする。調べは `study/private/par/for-main/REVIEW_GRID_20261207.md`。

**最初の一件**：`ThetaLift.exists_squareLaw_grid_hasAbsUpToNormPower`（`KeyTheorems/ChainVolume/AuxiliaryForms/TurnPeriodTransfer.lean`。いまは、全部の節点 `(i, j)` の族 `ι`・`s`・`V`・`k` と、全部の `(i, j)` についての階数・符号の式を取る）を、**四つの空間についての定理**として述べ直す。

- **取るもの**：四つの空間 `V' : Space E n s`、`U₁ : Space E n₁ s₁`、`U₂ : Space E n₂ s₂`、`V : Space E n' s'`（格子で言うと `(a,b)`・`(a,b+1)`・`(a+1,b)`・`(a+1,b+1)`）と、その型 `k'`・`k₁`・`k₂`・`k`。手本の `one_square_identity_of_isEdgeFamily` と同じ並べ方・同じ文字で。
- **四つの間の関係（仮定）**：`card n' = card n + 2 * t`／`negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s`／`2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂)`／四つの階数 `≤ 2 * finalRank`、`finalRank ≤ halfGap`。これらは、手本の定理の仮定に、そのまま渡る形にする。
- **二つの段の番号**：`p q : ℕ`（いまの `a + 1`・`b + 1`）。格子の位置としてでなく、**辺の指標 `liftChar χ₀ χ (2 * halfGap) … p`・`… q` の段**として取る。重さの上界は、この二つの段についてだけ（`liftWeightAt (weight v) halfGap p ≤ 2 * B`、`q` も）。指標の台の条件 `HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen) {(p + q : ℤ)}`。
- **向きの旗 `z` は、主張から外す**：いまは `bif z then … else …` で、どちらの辺にひねりを掛けるかを切り替えている。段の定理では、「ひねりを掛ける側の辺の指標」と「掛けない側の辺の指標」を、二つの指標の族 `A`・`A'` として、そのまま書く（`z = true`／`false` の二つの使い方は、組み立ての側が、引数の入れ替えで作る）。`if z then turnRatio … t b a else turnRatio … t a b` も、「ひねりを掛ける段」と「掛けない段」の番号で、一つの式に。
- **結論の中の剰余の指標**：`gridEdgeResidueCharacter (M ϑ) (gridLiftTamePart ω ϑ.tamePart) (columnEdge z a b)` は、定義を開くと `(M ϑ).charOfTamePart (ω ^ p * ϑ.tamePart ^ p)`（ひねりを掛ける側）と `(M ϑ).charOfTamePart (ω ^ q)`（掛けない側）。格子の辺（`columnEdge`・`rowEdge`・`GridNode`）を経由せず、この式で直に書く（段の指標の馴の部分に、名前の付いた定義が在れば、それで）。
- **結論**：いまと同じ（`∃ κ c`、`HasAbsUpToSomeNormPower … (turnRatio …)`、`SquareLaw …`）。「L 値の積 → 転回の比」の言い換えも、一つの段の話なので、この定理の側に置く。
- **名前と置き場所**：格子の語（`grid`）と、図の上の語（`turn`）を、名前から外す。主張から付ける（四つの空間の交換の係数の絶対値、の意。案：`exists_squareLaw_hasAbsUpToNormPower_of_isEdgeFamily`。`turnRatio` の名前は、後の回で見る）。置き場所は、手本と同じ `KeyTheorems/Exchange/Squares/` の、新しい小さなファイル。
- **格子の側に残すもの（照合）**：格子の式（`card (ι i j) = baseRank + z.toNat + i * (t + z.toNat) + j * (t - z.toNat)`、`negCount (s i j) = (m - j + z.toNat) / 2`）から、上の四つの関係を出す補題。いまの定理の証明の頭に在る計算を、そのまま切り出す。組み立ての側のファイルに。
- **手順**：三段（段の定理を、新しいファイルに足す → いまの格子の定理を、段の定理と照合の補題を呼ぶだけの形にする → 使い手が、段の定理と照合を直に呼ぶ形に替わったら、格子の定理を消す）。**実装の前に、段の定理の署名を、Lean の形で見せてほしい**（10.2）。上の文字や条件が、手本の定理に渡らない所が在れば、そこを書いて。

**続き**（同じやり方で、一つずつ、いまと直した後を、利用者に見せてから）：角での和の法則（節点の型を引数に）、角での周期の受け渡し、鎖（最初の道・最後の道）、対角の節に線を足す所。B の三角形の一般の定理（一段めを足した所）も、この方針と突き合わせる。

### 格子を、まとめる所だけに：二件め・三件め（角での和の法則、角での周期の受け渡し）（2026-12-07。文書役。`GridCorner`・`IsTurn`・`columnFourier`・`turned`・`IsTurn.sum_eq_of_squareLaw`・`sum_tuplesOn_oldEdges`／`newEdges`・`IsGridPathDatum`・`sum_formMap_eq_of_squareLaw`（private）の定義と主張を、印 snap-20261207-2 で読んだ。Lean は動かしていない。持ち主は、監視が決める。**実装の前に、署名の案を見せてほしい**）

**結論**：角の話は、「段」と「書き込み」に分かれる。段は、節点も辺の組も出ない、三つの行列の変数の和の等式になる。書き込み（全辺の組の和を、残り・角の行列・線の列に分ける）は、組み立ての側の仕事で、格子の言葉のまま残してよい。**`GridNode` を一般の節の型に取り替える書き換え（約 1,100 行）は、しない。**

**いまの形**（`KeyTheorems/Exchange/Squares/GridTurnLaw.lean` の `IsTurn.sum_eq_of_squareLaw`）

- 受け取るもの：角 `c : GridCorner ι B T`（六つの節点と三つの添字の対応）、`hc : c.IsTurn G χ w`（道の残りの辺 `w`、全節点の群 `G`、全ての辺の指標 `χ`）、全辺の組の上の関数 `Ψ Ψ' : GridEdgeTuple R ι → ℂ`、添字 `f : GridEdgeTuple R ι → Matrix T B R → J` と `DependsOn f w`。
- 結論：`∑ S ∈ gridTuplesOn R ι (c.oldEdges w), Ψ' S * ∑ v', ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S) = C * ∑ S ∈ gridTuplesOn R ι (c.newEdges w), Ψ S * L (f S (c.newRow S)) (c.newMatrix S)`。
- 証明の筋（三行）：(一) `sum_tuplesOn_oldEdges`・`sum_tuplesOn_newEdges` で、和を「残りの組 `S`」「角の行列 `y`（または `x`）」「線の列 `v`（または行 `v'`）」に分ける。(二) `v` の和を `columnFourier` にまとめる。(三) `S` と `v'` ごとに、`SquareLaw.sum_eq_of_areMatched` を一回使う。
- `IsTurn` の条件のうち、この定理が使うのは `fst_ne_snd` と `endpoints_notMem`（どちらも、(一) の分け方のため）だけ。角の中身（`edgeChar_fst`・`apply_highExt`・`updateLow_spec`・`vertical`）は、仮定 `h_match` を作る側（`isGridPathDatum_turned`）で使う。

**直した後の形**

1. **段（節点なし）**。置き場所は `KeyTheorems/Exchange/Squares/`、`SquareLaw` の隣（新しい小さなファイル）。名前空間 `Exchange`。型 `lo hi W B T`（`V'`・`V`・`W₁`・`W₂`・線の添字）、`ε : lo ⊕ hi ≃ W ⊕ B`、`χ : MulChar R ℂ`、`ψ : AddChar R ℂ`。
   - 関数 `Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ`（古い二辺の行列 `y` と、線の列 `v`）、`Ψ : Matrix hi (W ⊕ B) R → Matrix T B R → ℂ`（新しい二辺の行列 `x` と、線の行 `v'`）。
   - 線の列についてのフーリエ変換を、節点なしの定義に：`H v' y = ∑ v : Matrix B T R, ψ (v' * v).trace * Ψ' y v`。いまの `columnFourier` は、これに `oldTuple` を入れたもの。
   - 仮定：`∀ v', AreMatched ⊤ ε χ (fun x ↦ Ψ x v') (H v')`、`∀ j, SquareLaw χ ε C (L j) (L' j)`、添字 `j : Matrix T B R → J`。
   - 結論：`∑ y, ∑ v, Ψ' y v * ∑ v', ψ (v' * v).trace * L' (j v') y = C * ∑ v', ∑ x, Ψ x v' * L (j v') x`。
   - `T = Empty` の時は `SquareLaw.sum_eq_of_areMatched` そのもの、`T = Unit` の時は、対角の「線を一本足す」場合。二つを一つの定理で述べる（いまも、そうなっている）。
   - 同じ単位で、`turned` の中身も節点なしで述べる：`matchOf χ ε (H v')` が `H v'` と対になること（`areMatched_columnFourier` の中身。条件は、`H v'` の台が、`y` の二つの塊の一方の左逆を持つ所に在ること、`GL lo R` の作用で `χ ∘ det` 倍になること。`areMatched_matchOf` の仮定そのもの）。台と変換の性質は、`Ψ'` の性質から出す補題を、節点なしで一つずつ。
2. **書き込み（組み立ての側。格子の言葉のまま）**。`GridCorner`、`oldTuple`・`newTuple`、`sum_tuplesOn_oldEdges`・`sum_tuplesOn_newEdges`、`IsTurn` のうち道の条件（`fst_ne_snd`・`ne_low_and_ne_lowExt`・`endpoints_notMem`）は、「一つの正方形を、全辺の組の中に置く」ための道具。組み立てのフォルダへ（いまの `AutomorphicTheory/ThetaLift/Grid/` の側）。`IsTurn.sum_eq_of_squareLaw` は、「分ける → 段の定理 → 戻す」の三行になる。
3. **`IsTurn` を二つに分ける**。角の中身の条件（向かい合う辺の指標が等しい、`Ṽ` には `V` の群だけが働く、`V'` には任意の `k` が `k ⊕ 1` で働く、古い辺の一方が縦）と、道の条件（角の節点と残りの辺が重ならない）を、別の述語に。前者は、段の補題（1 の最後の項）の仮定に対応する。
4. **角での周期の受け渡し**（`TurnPeriodTransfer.lean` の `sum_formMap_eq_of_squareLaw`・`transfersPeriods_off_diagonal`、`DiagonalTurnKernels.lean` の `TransfersGridPeriods.of_column_row_comparison`）は、**そのまま、組み立て**。中身は、「道 = 前 `q`・角・後 `r`。前と後の写像は、残りの辺にだけ依る（`gridPathFormMap_congr`）。だから、角の和の等式が、道の周期の等式になる」。正方形の中身に依らない。いまは非対角の版（private）と対角の版が別に在る。直した後は、`T` を引数にした一つの定理にして、二つをその当てはめに。仮定 `h_law`（`L x = l (down x.toCols₂ (right x.toCols₁ f))` と `L' y = l (right y.toRows₂ (down y.toRows₁ f))` の `SquareLaw`）は、最初の一件（正方形の定理）の結論を、そのまま受ける。
5. `periodSum_eq_of_columnFourier_and_squareLaw` は、角の型に `GridNodeIndex I t false (j + 1) j` が書いてある（格子の式が、段の定理の型に漏れている）。中身は、1 の結論の左辺に定数 `c` を掛けただけ。1 の定理の系として、一般の `B` で述べ直す（か、使い手の側の二行に畳む）。

**順**：1（段の定理と、節点なしのフーリエ変換の定義）を、新しいファイルに足す → `sum_eq_of_squareLaw` を、それを使う形に → 3 → 4。1 は、足すだけなので、ほかを待たない。3 と 4 は、最初の一件（正方形の定理）の署名が決まってから。

**確かめていないこと**：`isGridPathDatum_turned` の証明の中で、節点の群 `G` の作用（`columnFourier_tupleAction`）が、節点なしの補題と「残りの辺への作用」に、きれいに分かれるか。分かれない所が在れば、そこは書き込みの側に残して、何が残ったかを知らせてほしい。

### F へ：実素点のベッセル系の組み立ての署名の案（146-案-F）への返事（2026-12-07。文書役。案の署名と、いまの `AdmissibleData.besselSystemWithAverage`（`MainProof/Data/LocalBesselSystems.lean`）を、印 snap-20261207-2 で読んだ。Lean は動かしていない）

**署名は、案のとおりでよい。実装に進んでよい。** 選ぶ成分（列の数 `columns`、HC パラメータ `l`、停留点 `x`）と、表現・値ベクトルを `unitarySchurRep`・`unitarySchurVector` で一度だけ組む形は、そのまま。数学の選択は無いので、利用者には結果だけ知らせる。次の四つを守ってほしい。

1. **仮定の数は、使う補題の仮定の形のまま**（`2000 ≤ b`、`100 ≤ 𝔰.r`、`m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2` など）。新しく丸めた数を足さない。一般の定義の仮定が、既存の補題（`LocalBesselSystems` の構成）の仮定と、一対一に対応するように。対応しないもの（D の数に合わせて作った仮定）が在れば、知らせてほしい。
2. **D の側は、当てはめだけ**。`AdmissibleData.besselSystemWithAverage v` の本文は、`ofHCParam` に成分と仮定の証明を渡す一つの式に。いま定義の中に在る `have h_point`（60 行ほど）は、名前の付いた補題（長さの上界、体積の上界）に出して、別に述べる。定義の本文に、長い証明を入れない。
3. **列の数の長い式**（`columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)`、いまの定義に 5 回）は、A の略記 `D.liftColumnCounts` が入ったら、それで書く。入る前なら、そのまま出して、後で一括で替える。
4. **結果の型 `Σ B : BesselSystem 𝔰 b f, BesselAverageData B l` は、いまは、そのまま**（標準の版との `rfl` の一致を保つため）。系と平均の資料を別の宣言に分けるかは、使い手（`.1`・`.2` の取り出し方）を見て、後で。分けたほうが使い手が短くなるなら、案を出してほしい。

置き場所 `KeyTheorems/PoincareMap/BesselPoincare/BesselSystemFromHCParam.lean` と、名前 `PoincareMap.BesselSystem.ofHCParam` は、案のとおり。

### 署名の案への返事：B の正方形の定理、A の二件、D の二件（2026-12-07 未明。文書役。REPORT_A・B・D の案の節を読んだ。元の定理の本文は、一部しか読んでいない。Lean は動かしていない。利用者は就寝中。数学の選択が要るものは無い、と判断した。朝、結果を利用者に見せる）

**共通**：五件とも、方向は案のとおりでよい。実装に進んでよい。一般の定理は、新しい小さなファイルに**足す**所から（足すだけなら、ほかを止めない）。出口・標準の側の付け替えは、足したものが検査済みに入ってから、まとめて一度。付け替えの前後で、出口の型が同じことを確かめる。作り直しの秒数を報告に。

**B：`Exchange.exists_squareLaw_hasAbsUpToNormPower_of_isEdgeFamily`（格子の最初の一件）**　直してから実装へ。

1. **主張の `let M ϑ := …` を外す**（6.3：主張に `let` を置かない）。`(LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)).levelModulus e` に、一般の層で名前を付ける（引数は `chosen`・`apart`・`e`・`ϑ`）。格子の側（いまの定理、`gridEdgeResidueCharacter`）も、同じ名前で書く。同じ対象を二通りに書かない。
2. **空間の名前と添字の名前を、手本に合わせる**。案は `V' : Space E n s`、`V : Space E n' s'` で、ダッシュが食い違っている。`Exchange.one_square_identity_of_isEdgeFamily` の文字の割り当てを、そのまま使う。
3. **比 `turnRatio … (q : ℕ).pred (p : ℕ).pred` の `pred` を無くす**。`turnRatio` を小さなモジュールに出す時に、**段 `p q` をそのまま取る定義**を立て、格子の側は「位置 `(a, b)` の比 = 段 `(a + 1, b + 1)` の比」の一行で結ぶ。名前（`turnRatio` は図の上の位置から）は、いまは変えなくてよい。格子の名前の直しと一緒に。
4. **使わない仮定は、載せない**。`h_card` の四つのうち、証明が使うのは中の二つ（`card n₁`・`card n₂`）、と書いてある。両端は、私の依頼の書き方が広すぎた。証明が使うものだけに。`finalRank` を経ずに `2 * halfGap` と直に比べられるなら、`finalRank`・`h_finalRank` も外す。
5. `HasWeightZeroAndPowerTameSupport`・`squarePair` を小さなモジュールに出すのは、案のとおり。旧いモジュールからの公開の import は、付け替えが済んだら外す（橋渡しを残さない）。
6. ファイルの名前 `TwistNormLaw.lean`、段 `p q : Set.Icc 1 m`、重みの仮定（`≤ 2 * B` を二つ）、指標の積の仮定 `h_chars` の形、結論の剰余の指標 `(ω ^ (p + q) * ϑ.tamePart ^ p)⁻¹` は、案のとおり。

**A：`AdmissibleData.seesaw_identity` の四段**　案のとおり。

- 四つの段（切り口／分裂する格子での消滅／有限評価の同変性／周期の三つの義務）と置き場所（`AutomorphicTheory/ThetaLift/Seesaw/` の四つのファイル）、`DoubleLiftData` と適合点を別々に取る案（新しい組の構造を作らない）、**消滅は素点 `w` を一つ固定して述べ、素点の全体は周期の段でだけ扱う**、のどれも、決まり（局所と大域、D は当てはめだけ）に合っている。
- 四つの署名は、まだ Lean で検査していない、と在る。**一段ずつ、署名を型検査してから証明へ**。一つめ（切り口）から。型検査で形が変わったら、変わった所だけ知らせてほしい（返事は待たなくてよい）。
- private の 10 定義は、表のとおり、一般の項に成分を渡す形に。標準の側に残るのは、当てはめの略記だけ。`twistIdele` は、四段の後で。

**A：`AdmissibleData.exists_uniformCarrierPeriodApproximation`**　案のとおり。一点だけ。

- 重みの二つめの等式に `−∑ h, columns h + (m − (m − q))` と在る。「内側の `m − q` は整数の差」なら、`m − (m − q) = q` で、`q` と書ける。**自然数の切り捨ての差が混ざっているなら、主張に、切り捨ての差を出さない形**（`q ≤ m` を仮定して `q`、または場合を分ける）にしてほしい。どちらなのかを、報告に。
- 列の数と符号から決まるものを仮定にせず、定理の中で計算する。`5b`・`√b`・`b^23` へ落とすのは標準の側。結論の誤差 `2 * ε * Γ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * kernelSeparationExponent …)` を、丸めずに出す。主張に `let` を置かない。どれも、案のとおり。

**D：`isComparisonOperatorFamily_comparisonOperatorAt` の三段（類和／第一因子／直交）**　案のとおり。

- 三つとも、既存の一般の補題の引数を引き継いで、標準の値（`D.M`、類数の評価、`B = exp (D.f * D.m * D.b * D.logB ^ 2)`、`D.goodTupleFamilies` からの `h_labels`）は当てはめの側、でよい。
- 第一因子：`degreeBound`・`denominatorBound`・`countBound` を引数にして、`h_degree`・`h_hook`・`h_count` で受ける形でよい。結論の三つ（`scale ≠ 0`、許された素数での `weylGauge ≤ 1`、自明なひねりでの `weylNormSq ≤ B`）は、**別々の定理に分けられるなら、分ける**（使い手が要るものだけを読めるように。証明が共通なら、共通の補題を private に）。
- 直交：Lean の中で、線形写像を `classMap`、群を `G` と呼び分けるのは、案のとおり。

**D：`AdmissibleData.HasRegularProjectionAndPairingBoundsAt`（8 行の式の名前）**　案のとおり。

- 素点（`ι : PrimePadicIso`）と段 `j` とひねり `ϑ` を引数にした、素点ごとの述語。置き場所は `MainProof/Data/RegularTwistBounds`（二つ以上の出口が使うので、Data。存在の証明を import しない）。
- 下界 C の `h_projection`、良いひねりの結論、射影の手前、積公式の四か所を、同じ略記で書く。積公式の側は、受け手に差分を渡す（三段：足す → 使い手を替える → 旧い式を消す）。

### 署名の案への返事：B の角の和の法則の段、F の `WeilArithmeticData` の置き場所（2026-12-07 未明。文書役。REPORT_B・REPORT_F の案の節を読んだ。Lean は動かしていない）

**B：`Exchange.lineColumnFourier`・`sum_eq_of_squareLaw_and_lineColumnFourier`・`areMatched_matchOf_lineColumnFourier`**　案のとおり。直す所は無い。

- 線の列のフーリエ変換を、既存の `Analysis.Exchange.matrixFourier` を `y` ごとに当てる略記で書くのは、よい（同じ対象を、一つの形で）。格子の側の `GridCorner.columnFourier` も、二段めで、`lineColumnFourier` に `oldTuple` を入れた形に書き直す。
- 対になることの定理の仮定が、台（`y` の二つの塊の一方が左逆を持つ）と、`GL lo R` の右からの作用の二つだけになっているのも、よい。節点の群 `G` と辺の指標から、この二つを作るのは、組み立ての側。
- 二段め（`IsTurn.sum_eq_of_squareLaw` を三行に、`areMatched_columnFourier` を当てはめに）で、`GridTurn*` のファイルの持ち主が F なら、監視が B に移す。

**F：`Weil.WeilArithmeticData` を `NumberTheory/ClassField/SplittingCharacters/WeilArithmeticData` へ**　案のとおり。進めてよい。

- 型クラスの本体・射影・`j_ne_zero` を、名前・型・本文のまま、ひとかたまりで動かす。親の instance の名前と優先度を保つ。動かした後に、`SplittingChar E` が両方の経路で合成できることを確かめる。ここまで、案のとおり。
- **旧い入口での再公開は、最初のコミットだけ**。全体のビルドが通ったら、使い手（直に import しているのは二つ）を新しいファイルの直の import に替えて、旧いファイルは消す（橋渡しを最終の形にしない。使うものの在るファイルを直に import する）。
- 名前空間 `Weil.` は、いまは変えない（名前空間は対象から付ける。置き場所の層とは別）。変えるなら、解析の名前空間の案と一緒に、後で。
- 残りの六つ（`WeilData` ほか）も、同じ形（import が下の層だけで足りる／ひとかたまり／名前と型と本文のまま）なら、**案は短くてよい**：動かすもの、行き先、型クラスなら instance の経路、の三行。形が違うもの（本文を変える、分ける、上の層の宣言を使っている）だけ、詳しく。

### A へ：ひねりのイデールの署名の案（03:11-A）への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**案のとおり。進めてよい。** `LevelPlaces.generatorDivChosen` を一般の定義にして、`AdmissibleData.twistIdele` は成分を渡す略記に。既存の `LevelPlaces.valued_generatorDivChosen` の左辺を、この定義で書き直す（同じ商を、二通りに書かない）。

- 中に出る法 `(LevelPlaces.ofFamilyAndFinset chosen Q h_apart).levelModulus e` は、B が、正方形の定理（`Exchange.exists_squareLaw_hasAbsUpToNormPower_of_isEdgeFamily`）のために、一般の層で名前を付ける所。**同じ名前を使う**。先に入った側の名前に、後の側が合わせる。B と重ならないよう、監視に順を見てもらう。
- 名前の `Chosen` は、D の言葉（選んだ素点）から来ている。いまは、既存の補題の名前に合わせておく。名前の直しの回で、まとめて見る。

### E へ：A(b) の素数の種類ごとの段、例外の素数の高さ一の列の署名の案への返事（2026-12-07 未明。文書役。案の節と、`AdmissibleData.allowedLoss` の定義（`primeLossByKind` で、通常・例外・水準の三つの損失を分ける）を、印 snap-20261207-2 で読んだ。Lean は動かしていない）

**A(b) の三つの段（`exists_ramifiedSourceCoordinates_at_levelPrime`／`…_at_exceptionalPrime`／`…_at_ordinaryPrime`）**　分け方、置き場所（出口の側のフォルダの三つのファイルと `SourceCoordinates.lean`）、共通の略記は、案のとおり。**結論の形を一つ直してから、実装へ。**

1. **結論の上界を、種類ごとの量で述べる**。案は、三つとも共通の `ι.prime ^ (D.allowedLoss ι.prime * finrank)` で結んでいる。これだと、段の定理を読んでも、その種類で実際に何が出るのかが見えない（決まり 7.3.2：素数は種類で分けて評価する。一律の式にまとめるのは、最後に一度）。
   - 水準の素数：`D.levelPrimeLoss` で。
   - 例外の素数：`D.exceptionalPrimeLoss p` で。
   - 通常の素数：説明に「余長 0」と在る。そのとおりなら、結論は `colengthNorm … ≤ 1`（または、等式）。`ordinaryPrimeLoss` を持ち出さない。
   - 三つを `D.allowedLoss` の一つの式にまとめるのは、出口（A(b) の本文）で、`primeLossByKind` の場合分けを一度だけ開いて。
2. 仮定の `hm : p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p` と、その否定は、`primeLossByKind` の場合分けと同じ形・同じ順にする（出口で、場合分けと段の仮定が、そのまま合うように）。
3. 三つの段の中身（Up 作用の所属と整性、印の付いた Hecke 積の余長、恒等点の整座標）が、D を取らない一般の定理（下の層）の当てはめになっているかを、実装の時に見てほしい。段の補題の本文が 60 行を超えるなら、一般の定理に出せる部分が残っている印。
4. 出口の型は同じ、を、付け替えの前後で確かめる。出口のファイルと三つの段のファイルの、作り直しの秒数を報告に。

**`SchurModule.sum_heightOneColumns_columnCountsAt_filterPreimage`**　案のとおり。進めてよい。有限集合と写像だけを取る等式で、例外の素数の側は `inducedPlace` と `D.fullMark` を渡すだけ。衝突の和は、既存の事実で。

### 署名の案への返事：B の角の条件と周期の受け渡し、D の第一因子の二件、E の図形の比較、C の 11 宣言（2026-12-07 未明。文書役。REPORT_B・C・D・E の案の節を読んだ。Lean は動かしていない。数学の選択が要るものは無い、と判断した）

**B：`GridCorner.HasDisjointTurnEdges`・`HasCompatibleTurnSides`・`HasDisjointTurnEdges.sum_eq_of_transported_forms`**　案のとおり。進めてよい。

- `IsTurn` を、道の条件（辺が重ならない）と、角の中身の条件（縦の辺、向かい合う辺の指標、`Ṽ` と `V'` での群の働き方）に分け、和を分ける所は前者だけを読む。頼んだ形になっている。`IsTurn` を二つの継承で残すのも、よい（組み立ての側の述語）。
- 周期の受け渡しの共通の一手を、`first`（前の道が運んだもの）・`last`（後の道と線の行が決める汎関数）・`oldMove`・`newMove` で述べ、非対角（`T = Empty`）と対角（`T = Unit`）を一つの定理にするのも、頼んだ形。前後の道が残りの辺にだけ依ること、二つのシーソーは、それぞれの組み立ての側。
- 一つだけ：`updateLow_spec` の主張の `let g' := c.updateLow g k` は、ついでに外す（`c.updateLow g k` を直に書く。四か所）。
- **三角形の二段め**：正方形の定理と角が入ったので、待ちを解く。ただし、`ChainGramForms.lean` の古い 33 宣言（`GridTriangles.lean` に同じ名前の private の写しが在り、出口はそちらを通る）を、二段めの中で片付ける：一方を消して、一つの版に。どちらを残すかは、置き場所の決まり（一般の定理は公開で、主題のファイルに）で。消す前に、ソースでの名指し（`simp [..]`・`rw [..]`）を確かめる。

**D：第一因子の二つの核の評価の共有、有限・無限の評価を別々に述べる案**　どちらも、案のとおり。進めてよい。

- 有限の素点の評価（`weylGauge … ≤ 1`。一つの素数 `p` について。円板の半径・類数・次数と鈎の長さの上界・共役のノルムを使わない）と、無限の素点の評価（`weylNormSq … ≤ B`。一つの共役 `φ` について。基底の整性・法・安定化群の位数・素数 `p` を使わない）を、**それぞれが使う仮定だけで**述べる。先の返事の「分けられるなら、分ける」の形。素点ごとの主張になっているのも、よい。
- 二つの private の補題を新しいモジュールに出して、`import all` を外すのも、よい。持ち主（C か）に差分を渡す時は、三段（足す → 使い手を替える → 旧いものを消す）で。

**E：`ThetaFunction.gammaPrime_mul_le_div_of_two_mul_le`、`ThetaFunction.columnBoxOverlapBound_zero_le_of_ne_placeClass`**　案のとおり。進めてよい。

- 一つめは、`1 / (p - 1) ≤ 2 / p` で丸める一歩に名前を付けるもの。丸めが一か所（この補題）に集まるなら、よい。**標準の側で、同じ丸めを別の形でもう一度していないか**を、付け替えの時に見てほしい（在れば、この補題に寄せる）。
- 二つめの仮定に三度出る `columnCountsAt k t gap firstWeight (firstRowExcessAt aPlaces a)` は、一般の定理なので、そのままでよい（`D.liftColumnCounts` は標準の側の略記）。
- 公開の標準の評価の右辺 `5 * D.f * D.a / p` は、変えない。列・重なり・ジェット・誤差の四つの上界を、段ごとに別々に扱う、は案のとおり。

**C：標準のデータを取る `ThetaLift.Rows` の 11 宣言**　**名前空間を `AdmissibleData` に替える**（最後の名前はそのまま。`D.hookNumberMinus`、`D.GluingLattices`、`D.firstFactorSeries` のように、点の記法で呼べるように）。主張と本文は変えない。使い手の付け替えは、三段で。

- ただし、`firstFactorSeries`・`firstFactor`（と、`exchangePair`・`thirdExchangeKernel`）は、監視から「一般の定義＋略記に」の署名の案を頼んである。その案の中で、一般の定義は `ThetaLift.Rows`（か `Exchange`）に、標準の略記は `AdmissibleData` に、と分ける。名前空間だけを先に替えて、二度手間にしない。
- `Selmer.projectionDenominatorValuationBound`（`MainProof/Data/RegularTwistLogBounds`）は、持ち主（D か）が、同じ基準で見る：D を取るなら `AdmissibleData` へ、取らないなら下の層へ。

### 署名の案への返事：A の「主張の中の let」と長い D 版、B の let・手前の定義・長い D 版（2026-12-07 未明。文書役。REPORT_A・REPORT_B の 04:35 の節を読んだ。Lean は動かしていない）

**基準（A・B 共通）：主張の `let` を外す時、名前を付けるのは、数学の量として意味の在るものだけ。** それ以外は、式をその場に書く。名前を付けたものは、同じ量が出る全部の所（ほかの主張、ほかのファイル）で、その名前を使う。

**A：主張の中の局所の定義**

| 案の略記 | 返事 |
|---|---|
| `shortProjectedLiftLogNormSqBound D B` | **よい。** A(a) の結論の指数で、主不等式に入る量そのもの。文書もこの名前を引く。置き場所は、A(a) の出口と主不等式の両方が読む所（`MainProof/Data` の、話題の合うファイル）。各項（`D.mainAmount`、`D.m * D.totalRemainder`、利得の和、`B`、`D.compositeLiftLogError`、類の数の因子の対数）の順は、主不等式で打ち消し合う相手と並ぶ順に。 |
| `placesDividingNat E n` | よい。一般の定義。先に、同じ集合（`{w | ↑n ∈ w.asIdeal}`）に既に名前が無いかを探す（`levelPlaces`・`placesAbove` の類）。在れば、それを使う。 |
| `mainPairTestLevelFrame D`、`rowHolomorphicMinorTailIntegralBound D`、`emptyRowConjugateBound D m` | よい。出口のファイル（か、二つ以上の出口が使うなら `MainProof/Data`）に。 |
| `ThetaLift.emptyRowClassCountFactor P s G rank` | よい。ただし、`exp (… * log (…) + … * log G)` の形は、積 `(…) ^ (…) * G ^ (…)` と書けるなら、そちらで（何の個数の何乗なのかが読める形）。書けない事情が在れば、そのまま。 |
| `piMGeneratorDivStar D`（private） | よい。ただし、先に返事をした `LevelPlaces.generatorDivChosen`（ひねりのイデール）と同じ `generatorIdele D.piM …` を使っている。二つの略記の関係（一方が他方から書けるか）を見て、書けるなら、そう書く。 |

`isScalingAtM_piM_one_and_last` の `β := algebraMap (𝓞 D.E) (Ô D.E) D.piM` を、その場に書くのは、案のとおり。

**A：長い D 版の仕分け**　仕分け（事実／議論が残る）は、受け取った。**実数だけの三つの補題（`le_exp_of_restrictedChainLogBounds`、`le_exp_add_log_of_mul_exp_bound`、`le_add_dim_div_card_mul_costs`）は、作らない。**

- 三つとも、中身は足し算と単調性で、名前は使い道から付いている（決まり 7：名前は主張の数学で）。一般の補題として残す値打ちが無い。読む人は、補題の名前を追うより、その場の計算を見たい。
- 代わりに、**本文の中の `calc`** で書く。一行が一つの置き換えで、右に理由（どの上界を入れたか）。主不等式（`star_inequality`）の最後の「次元で割る」所は、とくに、`calc` で見えるように（主定理。文書も、この計算を追う）。
- 本文が長くなるのは、`calc` の前に、入れる上界を集める所。そちらを、**主張に意味の在る D の段の補題**に出す（例：A(a) なら「制限した鎖のノルムの対数 ≤ `D.shortProjectedLiftLogNormSqBound B`」の手前の、行の予算・鎖の費用・分岐のノルムの三つの上界を、それぞれ一つの補題に）。段の補題の名前は、上界する量から。
- `seesaw_identity`（288 行、事実）と `compositeLiftLogError_le_errorUnit`（78 行、事実）は、いまは、そのままでよい。後者は、丸める所（`errorUnit` へ）が一か所に集まっていることだけ、確かめてほしい。

**B-2：最後の道と停留点の主張から `let` を外す**　案のとおり。進めてよい。`lastPathBranchingTermCount R m rank` に名前を付けるのも、よい（二つの定理が同じ個数を組み立てている）。対数の式を変える二つの定理は、前の式と等しいことを確かめる、は案のとおり。

**B-3：`numberedLastPathDatumOfModuli`・`firstPathDatumOfReduction`**　案のとおりでよいが、**急がない**。

- どちらも、組み立ての側（格子の言葉のままでよい所）の定義。同じ組み立てを二か所に書いているのを一つにする、という直しとして、正しい。
- ただし、最初の道・最後の道は、格子の直しの次の項目（鎖。下）で、主張の形が変わる。**鎖の直しの後に、まだ要る形だけを作る。** いまは、`AdmissibleData.gridSubdiagonalMatching` の一行の略記と、`lastPathDetExp` の共用（上向きの import を避ける）だけ、先に。

**B-4：`periodOnGrid_last_eq_mul_normalizedBranchingClassPeriod`**　**署名を、鎖の形で出し直してほしい。** これが、格子の直しの四件め（鎖）の最初の一件になる。

- 案の結論は `periodOnGrid M V κ down right P (.last m) Ψ g x = …` で、主張に `TwoGridPath.last`・`gridTuplesOn … (TwoGridPath.last m).edges`・節点 `ι (false, 0, m)` が出る。中身は、説明のとおり、「二本の行（鎖）の到着する形式が、代数的な鎖に等しい時、その対の周期が、正規化した類の周期の定数倍になる」。**鎖の主張**で、道の組み合わせは使っていない。
- 直した形：二本の鎖 `V₀ → V₁ → … → V_m`（各段の空間、写像、行列の族 `∀ i, Matrix (ι (i + 1)) (ι i) R`）と、終わりの対 `P` について述べる。添字は鎖の段 `i ≤ m` だけ。和は、鎖の辺の行列の族の上の和（有限の直積）。格子の側は、「最後の道の辺の組 = 二本の鎖の行列の族」の書き込みの補題を、組み立てのファイルに一つ。
- 既存の `descendingChain` と `GridPath.row_formMap_eq_ofAlgForm_smul_chain_of_vacuumDatum`（行の写像 = 代数的な鎖）が、ちょうど、その橋。後者も、同じ形（鎖の主張と、書き込み）に分かれるはず。
- 型が大きく変わるので、**署名の案を先に**。Lean で型検査まで。証明は、返事の後。難しい所（鎖の形にすると、かえって長くなる所）が在れば、そこを知らせてほしい。その場合は、朝、利用者と相談する。

### B へ：二本の鎖と終わりの対の署名（04:48-B-4）への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**形は、これでよい。** 主張に出るのは、鎖の段 `i`、段ごとの行列の族、終わりの対だけで、道も節点も `gridTuplesOn` も無い。頼んだ形になっている。次の四つを直してから、証明へ。直した署名は、見せなくてよい（型検査が通れば、進める。形が大きく変わる時だけ、知らせる）。

1. **仮定に名前を付けて、引数に**。コロンの後ろの三つの `→`（二本の鎖の到着する形式が代数的な鎖の定数倍であること、定数 `β` の等式）を、名前の付いた仮定（`h_arrive_false`・`h_arrive_true` の類）にして、コロンの前へ。
2. **`β` と法 `T` を、主張から外す**。`β = (C g * scale false * scale true / stdLevelIndex K) * card (GL (n false 0) T.ResidueRing)` で、結論の右辺は `β * (… / card (GL …))`。`card (GL …)` は掛けて割っているだけ。段の定理の結論は、`C g * scale false * scale true / stdLevelIndex K * branchingClassPeriod …` と、**打ち消した形**で述べる。`T` での正規化（`normalized…` の形に合わせる所）は、当てはめの側の一行。定理の名前も、`normalized` を外して、結論の形に合わせる。
3. **`exists_lastPathMatricesEquiv` は、存在でなく、定義に**。`def lastPathMatricesEquiv : ↥(gridTuplesOn R ι (TwoGridPath.last m).edges) ≃ (∀ z (i : Fin m), Matrix …)` と、`@[simp] lemma lastPathMatricesEquiv_apply : … = S.val (rowEdge z i.val m)`。作っているものが読める形に（存在の定理を、構成に）。置き場所は、組み立ての側（格子の言葉のファイル）。最初の道の列についても、同じ形の対応が要るはずなので、行と列で一つの定義にできるかを見る。
4. **`h_kernel ▸` を、主張から外せるなら、外す**。`kernel false m = k d` を等式で受けて運ぶ代わりに、`k`・`d` を取らずに、`kernel false m` と、その共役の相手の核を直に受けて、`IsConjKernelPair` に当たる条件を、その二つについて述べる、などで。外すと、かえって読みにくくなるなら、そのまま（理由を一言、報告に）。

`compUpToWithMatrices`（段 `i < m` の行列だけを読む合成）と、段の添字 `n : Bool → ℕ → Type`（二本の鎖を `Bool` で束ねる）は、案のとおり。係数の等式を引数で渡す（段ごとのレベルの比較は、別の項目）も、いまは、それでよい。

**次（鎖の続き）**：同じ形で、(a) `GridPath.row_formMap_eq_ofAlgForm_smul_chain_of_vacuumDatum`（行の写像 = 代数的な鎖。上の定理の仮定 1 を出す側）、(b) 最初の道の二本の列（`transposedChain_eq_sum`、`formRep_formMap_column_tupleAction`、`diagonalPeriodForm_transposedChain_eq`）を、鎖の主張と書き込みに分ける。(a) から。署名の案を先に。

### D へ：比較の作用素の対数の評価の量を揃える案への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**案のとおり。進めてよい。** 同じ式を別々に組み立てている所に、一つの名前を付ける直し。三つとも、名前は量から付いている。

- `ThetaLift.carrierArchLogBound` が、既存の `ThetaLift.comparisonOperatorArchLogBound` の三分の一なら、**既存の定義を `3 * carrierArchLogBound …` と書き直す**（同じ量を、二つの式で持たない）。三つの寄与が何なのか（第一因子、…）が、定義から読めるように。
- `Exchange.gluingDenominatorExponentBound` は、一般の定理 `Exchange.pow_denominatorExponent_sq_mul_le_exp_of_column_bounds` の主張でも使う（持ち主に差分を、三段で）。
- `AdmissibleData.comparisonGluingScaleLogBound` は、比較の作用素の族のファイルに（丸めと構成の両方が読む所）。
- 公開の定理の主張・各量の式・仮定は変えない、は案のとおり。付け替えの後、出口の型が同じことを確かめる。

### B へ：行の写像と代数的な鎖の署名（05:01-B-4a）への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**形は、これでよい。証明へ進めてよい。** 鎖の定理は、段の空間・指標・レベル・一段ずつの行列だけで述べてあり、格子の側は、行の写像を `compUpToWithMatrices` に読み替える補題一つ。二つだけ。

1. **`advance` と `vacuumStep` の `local notation`**。主張を読む人には、`let` と同じに見える（展開した式が、主張の本体）。どちらも、数学の量として意味が在る（一段の持ち上げを点のデータで取ったもの／真空のデータで取った核の持ち上げ）。**二つ以上のファイルで同じ形が出るなら、名前の付いた定義に**（先の、二本の鎖の定理の引数 `advance`・`lift` に渡すものと、同じ形のはず）。一か所だけなら、`local notation` のままでよい。
2. 係数の `lastPathLiftCoeff` は、鎖の定理の中では、名前が合っていない（図の上の位置からの名前）。中身は「鎖に沿った持ち上げの係数の積」。**いまは変えなくてよい**。格子の名前の直しの回で、`FirstPath…`・`LastPath…` と一緒に替える。替える候補の一覧に足しておいてほしい。

結論の係数 `lastPathLiftCoeff … * stdLevelIndex (K m) / stdLevelIndex (K 0)`（真空の規格化を含む持ち上げの係数と、両端のレベルの指数の比）を、そのままの形で出しているのは、よい。先の定理の `scale false`・`scale true` に入るのが、これ。

次は、(b) 最初の道の二本の列。同じ進め方で（署名の案 → 型検査 → 返事）。

### C へ：交換と第一因子の一般の定義の署名（04:35-C）への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**案のとおり。進めてよい。** 一点だけ。

- `AdmissibleData.exchangePair`：既存の `Exchange.threeExchangeCriticalPair` に成分と事実を渡す略記に。点の上界、各無限素点での重みの下界と上界 `≤ 4 * D.b`、持ち上げの重みを、名前の付いた補題（当てはめのファイルの private）にして渡す。案のとおり。
- `Exchange.thirdExchangeKernelAtRows`・`Exchange.firstFactorSeriesAtRows`：どの行を取るか（`rows`）、類の基底の行列（`Y`）、番号付け（`order`・`insertPos`）を引数に出す形。置き場所 `KeyTheorems/ChainVolume/CarrierForms/ExchangeKernelsAtRows`。案のとおり。
- **`Exchange.firstFactorOfSeries` は、作らない**。値が `fun h ↦ star (scale • series h)` の一行で、一般の定義として名前を持つ中身が無い。`AdmissibleData.firstFactor` の右辺に、その一行を直に書く（`star (D.leftSideSeriesScale j • D.firstFactorSeries … h)`）。D の第一因子の評価の定理（`weylGauge (star (scale • series)) ≤ 1` など）が、同じ形 `star (scale • series)` で述べてあるので、そのまま合う。
- 名前空間：一般の定義は `Exchange`、標準の略記は `AdmissibleData`（`D.firstFactorSeries`・`D.firstFactor`・`D.thirdExchangeKernel`・`D.exchangePair`）。残りの 9 宣言（`hookNumberMinus` ほか）の名前空間の付け替えも、続けて。
- 長い D 版の判定（C の行は 0 件、`fitsParams_descentPair` は当てはめ）は、受け取った。

### F へ：Colength が使う相対長さと DVR を下ろす案への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**案のとおり。進めてよい。** 名前・型・本文のまま、二つのファイルへ。instance の名前と優先度、`PadicIntegerRing` からの経路を保つ。再公開は最初のコミットだけで、通ったら使い手を直の import に替えて、旧い入口から外す。

- **`NumberFields.DVR` は、Mathlib と重なる定義の候補**（`IsDomain` と `IsDiscreteValuationRing` を束ねた自前の型クラス）。**いまは、動かすだけ。** Mathlib の述語で述べ直すかは、利用者と一件ずつ相談する決まり（朝に諮る）。外部の参照が 487 宣言・55 モジュール、という数は、その相談の材料として受け取った。
- 行き先の二つめのパス `Foundations/LinearAlgebra/NumberTheory/General/…` は、基礎の層の中に `NumberTheory` という名前のフォルダが在る形。既に在るフォルダなら、いまはそこでよい（フォルダの名前の直しは、主題の下のフォルダの整理の回で）。新しく作るのなら、作らずに、`Foundations/Algebra/`（か、いま離散付値環の補題が在るフォルダ）へ。

### B へ：最初の二本の列を降下の鎖で述べる署名（05:24-B-4b）への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**形は、これでよい。証明へ進めてよい。** 三つの定理（重みを付けた行列の和への展開／段の作用の移り方／二本の鎖の対）は、線形写像の鎖と行列の族だけで述べてあり、テータ持ち上げも格子も出ない。格子の側は、行列の族との対応（定義）と、列の写像の読み替えの補題一つ。頼んだ形。

1. **置き場所と名前空間**。三つの定理と `descendingChainWithMatrices`（と、先の `compUpToWithMatrices`）は、中身が線形代数だけなので、**基礎の層**（`LinearMap.descendingChain`・`compUpTo` の在るファイルの隣）に、名前空間 `LinearMap` で。`ThetaLift` の名前空間にしない。
2. **添字の形を一つに**。上りの鎖（`compUpToWithMatrices`）は `i : Fin m`、下りの鎖は `i : ↥(Ico b m)` で、`b = 0` の時に、同じ添字の集合が二つの型で書かれる。どちらかに寄せる（途中の段 `b` で止める使い方が要るので、`Ico b m` に寄せるのが自然。上りは `Ico 0 m`）。寄せると、行と列で、行列の族との対応（`lastPathMatricesEquiv`・`firstPathMatricesEquiv`）も、同じ形の一つの定義から出せるはず。寄せると、かえって証明が重くなるなら、そのまま（理由を一言）。
3. `diagonalPeriodForm_transposedChain_eq` の、類の集合による平均とレベルの指数の比較を、書き込みの側に残すのは、いまは、それでよい。残った所が、段ごとのレベルの比較（先の 4 の返事で「別の項目」とした所）と同じものなら、まとめて一つの項目として、後で見る。何が残ったかを、報告に。

これで、鎖の (a)(b) の署名は出そろった。証明と付け替えが済んだら、`AuxiliaryForms/` のうち、鎖の主張だけになったファイルと、書き込みだけになったファイルを、一覧にしてほしい（フォルダの組み直しの材料）。

### E へ：局所の源の加群の一般の定義、長い D 版の残る議論の署名への返事（2026-12-07 未明。文書役。案の節を読んだ。Lean は動かしていない）

**`AutomorphicForm.localSourceModuleAtWithMarkedHecke`**　**形を変えてほしい。素数の種類の場合分けを、一般の定義の中に入れない。**

- 案の定義は、`small : Finset ℕ`、`exceptional : Prop`、`level : ℕ`、`atLevel : p = level → Submodule …` を取り、仮定も `p ∈ small → exceptional → …` の形。標準のデータの三つの分岐（水準／例外／通常）が、そのまま、一般の層の定義の引数になっている。`exceptional : Prop` は、中身の無い命題の引数で、一般の定義として読めない。
- 直した形：**種類ごとに、一つの一般の定義**。
  - 例外の素数：印の付いた分裂の Hecke の積で作る部分加群。引数は `marks`、`h_sph : ∀ l ∈ marks, maxCompactAt n l ≤ J`、`h_split : ∀ l ∈ marks, l.IsSplit`（**条件なしで**）、`order depth cut`、`exponent`、`integral`。これだけが、新しい定義。
  - 水準の素数：上向きの作用素の逆像。既に在る対象なら、それを使う。
  - 通常の素数：`integral` そのもの。
  - 三つから選ぶのは、既存の `localSourceModuleAt`（枝の選択）で、標準の側の `AdmissibleData.localSourceModule` の中で一度だけ。`h_sph`・`h_split` は、例外の枝の中で、下の補題から渡す。
- これで、A(b) の三つの段（`…_at_levelPrime`・`…_at_exceptionalPrime`・`…_at_ordinaryPrime`）が、それぞれ、自分の種類の加群だけを読む形になる（決まり 7.3.2）。
- `marks.attach.toList` の順で積を取る所は、積が順に依らない（可換）なら、`Finset` の積（`∏` か、`Finset.noncommProd` と可換性の証明）で書けるかを見てほしい。リストの順が主張に出るのを、避けたい。書けないなら、そのまま（理由を一言）。

**長い D 版の判定と、二つの補題**　判定は受け取った。二つの補題は、案のとおり。進めてよい。

- `NumberFields.IsConjugateDisjointImage.isSplit_and_maxCompactAt_le`：例外のゲージ・余長・局所の源の加群の三か所で使う、とのこと。上の、例外の種類の定義に渡す `h_sph`・`h_split` も、これから出る。`open scoped Classical in` でなく、**`[DecidableEq (FinPlace E)]` を引数に**（主張に、古典的な決定可能性を入れない。Mathlib の書き方）。結論の `∧` は、三か所とも両方を使うなら、そのまま。片方だけの使い手が在るなら、二つに。
- `ThetaLift.Kernel.omega_translatedSchrodingerOp_directDatum_of_levels`：既存の補題と同じ外側の変数で、二つの元を水準の元として取る形。案のとおり。

### A へ：標準のシーソーの次の切り分け、連言の結論を分ける案への返事（2026-12-07 朝。文書役。案の節を読んだ。Lean は動かしていない）

**標準のシーソーを四つの段の補題に**　案のとおり。進めてよい。

- 出すのは四つ（偶数段と終わりの段の係数／指定の素点で格子が分裂しないこと／末の段への制限と Bessel の周期の比較／重みを付けたテンソルの不変性）。出口に残すのは、切り口を作って初めの段のレベルに合わせる所と、最後の `Seesaw.seesaw_identity` への組み立て。置き場所は `MainProof/MainInequality/SeesawIdentity/` の下の三つのファイル。出口の型 `∃ scale : ℂˣ, IsSeesawScale t g scale` は同じ。
- 守ること（6.3）：段の補題の主張に `let` を置かない。段の補題どうしで、同じ対象（切り口の点と重み、有限の評価）を、同じ形で書く。`Classical.skolem` で族を取り出す所は、取り出した後の族を、段の補題の結論（`∃ L : ∀ …, …` の形）で直に出せるなら、そう述べる。
- 「分裂しない」の段は、素点 `w` を一つ固定した主張に（先の四段と同じ）。
- 付け替えの前後で、出口のファイルと三つの段のファイルの、作り直しの秒数を報告に（いま 71 秒）。

**連言の結論を分ける四件**　案のとおり。進めてよい。分けない、とした二件（`exists_uniformCarrierPeriodApproximation`、`gluedScaledVacuumTensor_restrictChainTranslation`）も、その判断でよい。

- `spaceY_gradedGram` と `exists_spaceY_latticeBasis_mul_integralChange`：存在の中の二つの性質は、同じ行列 `k` についてのものなので、一緒に保つ。案のとおり。
- `mainPairLastBlockRank_bounds` → `twelve_le_mainPair_z`・`mainPairLastBlockRank_le_t`：よい。
- `not_isChosen_of_N_mem` を二つの非所属に分ける案は、B に渡す（三段で）。

### F へ：`NumberFields.valRingCp` を基礎の層へ下ろす案への返事（2026-12-07 朝。文書役。案の節を読んだ。Lean は動かしていない）

**案のとおり。進めてよい（動かすだけ）。** 名前・型・本文のまま、補題五つと instance 五つをひとかたまりで。instance の経路（`ValuationRing`・`IsFractionRing`・`IsIntegrallyClosed` → `IsLocalRing`・局所化の `Module.Flat`）を保ち、動かした後に五つの `inferInstance` と全体のビルドで確かめる。再公開は最初のコミットだけで、通ったら使い手を直の import に。

- **`valRingCp` は、Mathlib と重なる定義の候補**（Mathlib の `PadicComplexInt`。届かない宣言の調べに、`OC_eq_padicComplexInt` という、二つが等しいことの補題が出ている）。`NumberFields.DVR` と同じ扱い：**いまは、動かすだけ。** Mathlib の定義に合わせて述べ直すかは、朝、利用者に諮る。外の参照 775 宣言・86 モジュールは、その材料として受け取った。
- 型クラスの instance を含む「動かすだけ」の案は、これからも、この形（三行＋ instance の経路と確かめ方）でよい。**返事を待たずに進めてよい**（直す所が在れば、後から言う）。待つのは、定義の本文や名前を変える案、Mathlib の定義に替える案だけ。

### E・D へ：直した局所の源の加群の署名、主対の試験係数の案への返事（2026-12-07 朝。文書役。案の節を読んだ。Lean は動かしていない）

**E：`AutomorphicForm.markedHeckeSourceModule` と、枝の選択 `localSourceModuleAt`**　**これでよい。実装へ。**

- 例外の枝の加群は、印・分裂・局所のコンパクト性を条件なしで取り、右辺は `integral.map (Y ^ depth) ⊔ (p : embValRing) ^ cut • integral`。積は、可換性を示して `marks.attach.noncommProd` で（リストの順が主張から消える）。頼んだ形。
- `localSourceModuleAt` が、作用素と指数でなく、枝ごとの部分加群を受ける形になるのも、よい。標準の側は、選択を一度だけ呼び、各段は自分の枝の等式（`localSourceModuleAt_eq_…`）を使う。
- 一つ、気づき（**いまは直さない**。朝、利用者に見せる）：素数の種類で選ぶ式が、`primeLossByKind small IsExceptional N …`（損失）と `localSourceModuleAt p level small exceptional …`（加群）の二つ在り、種類の表し方が違う（述語 `ℕ → Prop` と、命題 `Prop`）。種類を一つの形（たとえば、三つの値を持つ型）で表して、損失も加群も、その上の場合分けにする、という直しが考えられる。実装の時に、二つの場合分けの順と条件が同じ形になっているかだけ、見ておいてほしい。

**D：`ThetaLift.mainPairTestCoefficientOfBlockValues`**　**条件つきで、案のとおり。**

- 値は `testFormMultiplier P s M lossCount degree y emptyRowValue (finiteProductGeometricMean fourRowValue lastBlockValue)` の一行。**一般の評価の定理の主張が、この同じ式で述べられる**（案に「一般の評価定理は、同じ式を使う」と在る）なら、名前を付ける値打ちが在る：標準の係数と、一般の定理の対象が、同じ名前で合う。その場合は、進めてよい。
- 一般の定理の主張が、この形で述べられない（定義として等しいことが確かめられない）なら、**一般の定義は作らず**、標準の `AdmissibleData.mainPairTestCoefficient` の右辺に、その一行を直に書く。二つの値の族（`emptyRowPairAtLastBlock_spec`・`emptyRowPair_spec` から作るもの）を局所の定義に分けるのは、どちらの場合も、案のとおり。
- `Fin 12 × Unit` の 12 は、既存の式のまま（ここでは変えない）。

### D へ：分母と最後のブロックの連言を分ける案への返事（2026-12-07 朝。文書役。案の節を読んだ。Lean は動かしていない）

**案のとおり。進めてよい。**

- `stackedMinorDenominator_pos`・`stackedMinorDenominator_le`：よい。
- `mainPairLastBlockRank_bounds` は、A が、もう `twelve_le_mainPair_z`・`mainPairLastBlockRank_le_t` に分けて、合流に入っている。**A の名前を使う**（同じ事実に、二つの名前を作らない）。
- 試験係数の三つ（`mainPairTestCoefficient_ne_zero`／共役のノルムの上界／素数 `p` ごとの試験の形式の存在）：非零・無限の素点・有限の素点（素数を一つ固定）に分かれていて、よい。一般の定理への当てはめを一か所に残すのも、案のとおり。`TestFormPairings.lean` は A の持ち場なので、差分を ready に（三段で）。
- `firstFactorSeries_bounds` の連言を保つ判断（唯一の使い手が一緒に受け取る）も、それでよい。
- `mainPairTestCoefficientOfBlockValues` の件が、二つの値の族（`mainPairLastBlockValue`・`mainPairFourRowBlockValue`）に名前を付けて、標準の定義の本文を `finiteProductGeometricMean …` で書く形で入ったのなら、それでよい（先の返事の、後ろの枝）。一般の定義は、作らないまま。

### B へ：格子の続きの順（2026-12-07 朝。文書役。REVIEW_GRID_20261207.md の 3.5・5.1 と、これまでの返事から。新しくコードは読んでいない）

次の順で。1 と 2 は、もう返事済みで、待ちは無い（04:36 に配った返事に、「三角形の二段めの待ちを解く」と書いた。届いていなければ、ここで改めて）。

1. **三角形の二段め**（待ちは解いてある）。旧い `exists_isTriangle` を引退させた続きで、`ChainGramForms.lean` の古い 33 宣言と、`GridTriangles.lean` の同じ名前の private の写しを、一つの版にする。一般の定理は公開で、主題のファイルに。消す前に、ソースでの名指し（`simp [..]`・`rw [..]`）を確かめる。
2. **角での周期の受け渡しの実装**（署名は返事済み：`HasDisjointTurnEdges.sum_eq_of_transported_forms`）。非対角の `sum_formMap_eq_of_squareLaw`（private）・`transfersPeriods_off_diagonal` と、対角の `periodPairing_sum_eq_of_columnFourier_and_squareLaw`・`TransfersGridPeriods.of_column_row_comparison` を、その当てはめに。`periodSum_eq_of_columnFourier_and_squareLaw`（角の型に `GridNodeIndex I t false (j + 1) j` が書いてあるもの）は、一般の `B` で述べ直すか、使い手の二行に畳む。
3. **対角の段：線を一本足す**（新しい一件。**署名の案を先に**）。`exists_transfersGridPeriods_at_numberedDiagonal`（`DiagonalTurns.lean`、187 行）は、三つが一つの定理に入っている：(ア) 対角の段の中身（空間 `V` と `V ⊕ 線` の対での二つのシーソー `rowPeriod_mem_span_of_diagonalLinePeriod`・`diagonalLinePeriod_proportional_of_columnPeriod` と、線のフーリエの反転）、(イ) 道の全体への受け渡し（2 の定理の `T = Unit` の当てはめ）、(ウ) 格子の添字からの照合（`GridNodeIndex`・`gridSquareEquivAt`・全ての `(i, j)` についての `h_neg`）。
   - (ア) を、**二つの空間 `V`・`V ⊕ 線`（と、相手の `W₁`・`W₂`）についての定理**として述べる。格子の添字を出さない。対角の空間の関係は、いまと同じく `IsReindexOf` の仮定で受ける。結論は、2 の定理に渡す `SquareLaw`（`T = Unit`）と、スカラー（線の反転の定数）。置き場所は、線の話題の在る所（`AutomorphicTheory/ThetaLift/Weil/` の線の切り口の隣か、`Seesaw/`）。
   - (ウ) は、照合の補題（`gridNodeSpace_diagonal_eq_sum` の類）として、組み立ての側へ。
   - 定理 187 行が、(ア) の当てはめ・2 の当てはめ・照合の三つを呼ぶだけになる見込み。
4. **組み立ての本体を、残った定理だけで書き直す**（3 の後）。`exists_transfersGridPeriods_along_numberedTurns`（107 行）は、帰納の中で、正方形ごとの計算（`h_few_neg` を `h_card`・`h_neg` から出す、`σ := gridSquareEquivAt`、正方形の定理の当てはめ）をしている。照合を補題に出して（`gridSquare_outer_bounds` と同じ形）、本体を「正方形か対角かを振り分けて（`exists_transfersGridPeriods_of_turn`）、合成する（`exists_transfersGridPeriods_first_last_of_modulusNormPowers`）」だけに。`…_of_diagonalSpaces`（89 行）も同じ。
5. 名前だけ格子の付いた、一つの辺の補題（REVIEW_GRID 3.1 の 21 件。`gridLiftChar…` を `liftChar` の側へ、など）は、**いまは触らない**。名前の直しの回で、`FirstPath…`・`LastPath…`・`turnRatio`・`lastPathLiftCoeff` と一緒に。候補の一覧だけ、続けて足しておいてほしい。

3 の署名の案は、(ア) の定理一つで足りる。型検査まで。難しい所（線の反転の定数が、格子の位置に依る、など）が在れば、そこを知らせてほしい。

### B へ：対角で線を一本足す段の署名（06:55-B-3）への返事（2026-12-07 朝。文書役。案の節を読んだ。Lean は動かしていない）

**この定理（`ThetaLift.diagonalLinePeriods_and_squareLaw`）は、作らない。** 調べてくれた中身で、段がもう四つの別々の事実に分かれていることが分かった。それを束ねる定理は要らない。

- 案の結論は、四つの連言：(一) 列のシーソー、(二) 行のシーソー、(三) 線の反転（`modKernelWeightAtLeft_eq_sum_lineFlip`）、(四) 正方形の法則の古い側に線の係数を掛けたもの。説明に、「(一)(二) は既存の二定理から個別に出る、(三) は既存の定理、(四) は一般の四つの空間の正方形の法則を受け取って係数を掛ける」と在る。**四つは、互いの結論を使っていない。** 束ねると、主張が 80 行（局所の記法が 11 個。`let` と同じ）になり、使い手は、また `.1`・`.2.1` で取り出すことになる（連言を分ける直しの、逆）。
- 対角の段は、次の四つの、**別々の、格子なしの定理**でできている、と整理する。
  1. 列のシーソー：`rowPeriod_mem_span_of_diagonalLinePeriod` の相手（いまの `diagonalLinePeriod_proportional_of_columnPeriod`）。
  2. 行のシーソー：`rowPeriod_mem_span_of_diagonalLinePeriod`。
  3. 線の反転：`modKernelWeightAtLeft_eq_sum_lineFlip`。
  4. 正方形の法則の係数を掛ける一歩：`SquareLaw χ σ C L L'` から `SquareLaw χ σ (c * C) L (fun Y ↦ c * L' Y)`。これは、`SquareLaw` の一般の補題（`SquareLaw.const_mul` の類）として、`SquareLaw.lean` に足す。二行で済むはず。
- **頼むこと**
  - (a) 1〜3 の主張に、格子の言葉が残っていないかを見る。案の局所の記法では、指標が `gridLiftChar base levelChar gap (twist o) false j (card n)`（格子の段 `j` と、上下の格子を選ぶ `Bool`）で書いてある。1〜3 の定理そのものが、任意の指標の族 `a₀`・`a₁` と、それに要る条件（辺族であること、奇数の階数での分裂の指標、など）で述べてあるなら、そのままでよい。`gridLiftChar` に固定してあるなら、**条件で受ける形に直す**（署名の案は、直す定理だけ）。
  - (b) 4 の補題を足す。
  - (c) `exists_transfersGridPeriods_at_numberedDiagonal`（187 行）の本文を、1〜4 と、角での受け渡し（`sum_eq_of_transported_forms`、`T = Unit`）と、照合の補題を呼ぶ形に書き直す。**書き直した後に、まだ長い所が残れば、そこが、補題になっていない議論。** どこが何行残ったかを報告に（その分を、次に見る）。
- 案に書いてくれた量の対応（前の線の符号 `-ε`・後の線 `ε`、後の線の移動量 `q₁ o = q o * (M o).flipScalar Unit`、いまの格子では `ε = (-1)^(j+1)`・`q o = (M o).flipScalar^j`、転回の係数 `line o * C o`）は、照合の補題と、(c) の本文の注釈に、そのまま使える。`ε` と `q` を、段の添字 `j` の式でなく、変数で受けるのは、案のとおり。
- 置き場所：1〜3 は、いま在る所（線の話題）。4 は `KeyTheorems/Exchange/Squares/SquareLaw.lean`。下の層から `SquareLaw` を読む向きは、作らない（案の指摘のとおり）。

三角形の二段め（27 宣言を一つの版に、残り 6 は参照を確認）と、角での受け渡しの照合は、受け取った。残り 6 の宣言の名前を、報告に。

### B・A へ：対角の二つのシーソーの指標の条件、シーソーの評価点・有限のデータ・実のベクトルの署名への返事（2026-12-07 朝。文書役。案の節を読んだ。Lean は動かしていない）

**B：`rowPeriod_mem_span_of_diagonalLinePeriod`・`diagonalLinePeriod_proportional_of_columnPeriod` を、指標の族と二つの等式で受ける形に**　**案のとおり。進めてよい。**

- 格子の指標 `gridLiftChar … j (card n)` の代わりに、任意の族 `a` と、証明が実際に使う二つの等式（行：`a o J' = a o J * WeilData.upsilonU1`、`a o I' = a o I`／列：`a o J' = a o J` と、もう一つ）を取る。頼んだ形。
- 列の側の `a o I' = a o I * 1` は、`a o I' = a o I` と書く（`* 1` は、行の側と形を揃えるための名残に見える。証明で `mul_one` が要るなら、証明の中で）。
- 線の反転は直さない、束ねる定理は取り下げる、`Exchange.SquareLaw.const_mul` を足した、のどれも、それでよい。
- 続けて (c)（187 行の本文の書き直し）。済んだら、どこが何行残ったかを。

**A：シーソーの private の定義を、一般の定義＋略記に**　方向は、案のとおり。**一行の定義は、二か所以上で使うものだけ作る。**

- 既存の一般の定義（`middleDoubleLift`・`lastDoubleLift`・`unfoldBesselChainFromForm`・`unfoldBesselStageFromForm`・`LevelPlaces.generatorDivChosen`・`pairComponent`）へ直に渡すもの：案のとおり。条件の証明を、D の名前の付いた補題に出して渡す。
- `DoubleLiftData.evaluationPointOfBlockOrders`：`middlePairPoint`・`lastPairPoint`・`map_evaluatedDatum_of_conj_mem` の三か所が同じ座標の順を書いている、とのことなので、**作ってよい**。`…_isAdapted` も。
- `evaluatedPairedChainDatum`：中身は、`evaluatedPairDatum` に添字 `2 * i`・`2 * i + 1`・`2 * i + 2` を渡す一行。**使い手が `evaluatedDatum` の一か所だけなら、作らない**（標準の略記の右辺に、その一行を直に）。段の補題（切り分けた四つ）の主張が、同じ式を取るなら、作る。
- `gridRealPairVector`：同じ基準（一か所だけなら、作らない）。作るなら、**名前に `grid` を付けない**（格子の言葉を、新しい名前に増やさない。中身は「持ち上げの重みの組から作る、実の素点の Weil のベクトル」）。`DiscreteSeries.gridWeightAt` の名前は、ヤング図形の主題を立てる時に、まとめて見る。
- 待たずに進めている、とのこと。上の二つ（`evaluatedPairedChainDatum`・`gridRealPairVector`）を、もう作っていたら、使い手の数を見て、一か所だけなら畳む。
- 主不等式の出口のファイルを分けた結果（本文 125 → 92 行、ファイル 698 → 356 行、出口の作り直し 6.5 秒）は、受け取った。

### B へ：対角の段の残りと、次の一件（2026-12-07 朝。文書役。報告「07:40-B」の内訳から。コードは読んでいない）

対角の定理 187 → 129 行、内訳は受け取った。残りの 129 行のうち、**道と有限の和を、シーソーの定理の形に合わせる所が 62 行**（二本の到着する形式・線の重み・道の辺・有限の和の組み立て 29、列のシーソーに渡す比較 15、行のシーソーに渡す比較 18）。ここが、補題になっていない議論。次の順で。

1. **対角の角での書き込みの補題（二つ）**。「古い道の周期の和 = 有限の和 `∑ i ∈ W o, u o i * diagonalLinePeriod … (y o i) (…)`」と、新しい道についての同じ形。シーソーの定理が取る `W`・`u`・`matrix`・`y`・`z` を、道の辺の組と前後の道の写像から作って、等式を一つずつ述べる。行と列（先の `lastPathMatricesEquiv`・`firstPathMatricesEquiv`）と同じ役目の、対角の版。置き場所は、組み立ての側（格子の言葉でよい）。これで、定理の本文は、照合 → 書き込み（古い道）→ 列のシーソー → 線の反転 → 正方形の法則（`exists_numberedSquareLaw`）→ 行のシーソー → 書き込み（新しい道）、と、段の名前が順に並ぶ形になるはず。**署名の案は要らない**（主張の中身は、いまの本文の `have` を外に出すだけ）。済んだら、本文の行数を。
2. **`exists_numberedSquareLaw`**：対角と非対角の両方が、四つの空間の正方形の法則をこれ経由で受ける、照合の定理。名前の「番号付き」は、数学の中身でない（`gridSquareEquivAt` を使う、の意味）。**いまは、そのまま**。名前の直しの候補に足す。主張に `let` や局所の記法が在れば、外す。
3. **組み立ての本体**（`…_along_numberedTurns`、`…_of_diagonalSpaces`）：「実装・検査した」とのこと。前後の行数と、本体に残った計算が在るか（振り分けと合成だけになったか）を、報告に。
4. **次の一件：最初の道の周期と、持ち上げた Petersson の積分**（**署名の案を先に**）。`integral_compUpTo_eq_firstPathPeriod_of_levelPlaces`（107 行）と `integral_compUpTo_eq_firstPathPeriod_of_peterssonFormula`（93 行）、`diagonalPeriodForm_transposedChain_eq`（110 行）。REVIEW_GRID の (M) の残り。中身は、(ア) 鎖の主張（二本の下りの鎖の対 = 一つの周期。Petersson の公式を使う所）、(イ) 格子の辺の組への書き込み、(ウ) 選んだ素点の扱い、が一つになっている。4b で出した `pairing_descending_weighted_matrix_sums` と `firstPathMatricesEquiv` を使って、(ア) を、鎖と終わりの対だけの定理に。(ウ) は、仮定で受ける（素点ごとの条件の形で）。
5. その後：最後の道の和の上界（`IsGridPathDatum.lastColumnPeriodTermCount_spec` 139 行、`sum_lastColumnPairing_omega_invariant` 94 行、`norm_branchingClassPeriod_le_of_classCount_le` 112 行）。鎖の形（`lastPathMatricesEquiv` の上）で述べ直せるかを見る。これは、4 の後に、内訳（どの行が鎖の議論で、どの行が書き込みか）だけ先に出してほしい。

`AuxiliaryForms/` の、鎖の主張だけのファイルと、書き込みだけのファイルの一覧は、4 の後でよい。

### A へ：ジェットの余分の評価の署名、残る証明の内訳への返事（2026-12-07 朝。文書役。報告「08:02-A」の三つの節を読んだ。Lean は動かしていない）

**`ThetaLift.jetMapConjugateExponentAt_sub_half_rowSize_le_of_towerBounds`**　案のとおり。進めてよい。

- D を取らず、塔の数（`a k t m halfGap`）と、短い重み・長い重みの上界だけを仮定にして、右辺を丸めずに出している。標準の側に残すのは、階数の照合と、右辺を `D.x ^ 50` と比べる所だけ。よい形。
- 説明の注釈に在る `rank j := columnStageRank k t j` と `columns := columnCountsAt …` は、主張には、式のまま書く（`let` や局所の記法にしない）。`columns` の式が長いので、既に名前が在れば（先に C が揃えた、列の数の一般の定義）、それを使う。

**試験の形式の五つの証明**　計測（合計 34.56 秒、遅い段は無い）と、二つの `_spec` の連言を分けない判断（使い手が全部の成分を使う）は、受け取った。遅くないなら、段に分ける目的は、読めることだけ。**本文の中に、段の境目が注釈で見えていれば、無理に補題に出さなくてよい。**

**残る証明の内訳**　受け取った。見立てを書く。

- **主不等式（92 行、五つの段）**：段の並び（短い独立な射影の像と各共役での上界 → 素点での小行列式と指数の和 → 積公式で短い族の評価をまとめる → 次元の比と補完の費用を加えて最後の上界へ）が、文書の筋（積公式の各項を上から評価して、打ち消し合わせる）と、そのまま合っている。**これ以上、補題に出さなくてよい。** 代わりに、五つの段の頭に、一行の注釈（その段で得る不等式を、式で）を置き、最後の 27 行は `calc` で。利用者が朝に見るので、主張と本文が、いまの形で読めることを優先する。
- **標準のシーソー（110 行）**：いちばん長い「真空・制限・終域、一般のシーソーに渡す係数と不変性の型」の 42 行は、型を合わせる当てはめ。事実。**いまは、ここまででよい。** 「最後の段の添字をそろえる二か所」（9 行）は、型の運び（`▸`・`cast`）なら、名前の付いた等式の補題に（6.3 の、定義を開く所と同じ扱い）。
- **一般の切断の積分（55 行）**：三つの段が、そのまま三つの入力。いまは、ここまででよい。

### B へ：最初の道の Petersson の積分と二本の鎖の署名（08:02-B-4）、対角の残り、最後の道の内訳への返事（2026-12-07 朝。文書役。報告「08:02-B」の節を読んだ。Lean は動かしていない）

**`integral_compUpTo_eq_weighted_descending_chain_pairings`・`sum_firstPointDatum_eq_sum_descendingChainPairings`**　**形は、これでよい。証明へ進めてよい。**

- 一つめは、積分を、行列の族の上の二本の下りの鎖の対の和にする定理で、主張に節点も道もレベルの指数も無い。Petersson の公式・転置の持ち上げであること・原点のデータの不変性を仮定で受ける。二つめは、格子の辺の組の和を、その行列の族の和に移す書き込み。頼んだ形。
- 選んだ素点の扱いを、「法の外の各素点 `w ∉ M.places` で `base w = 1`、`twist w = 1`」という、素点ごとの条件で受けるのも、よい（標準の側で `Set.range chosen ∪ ϑ.Q ⊆ L.places` から渡す）。
- 仮定の名前の頭の `_` は、検査用の `def … : Prop` のためのもの。定理にする時に外す。`_h_down` の両辺に `c false i •` が掛かっているのは、`c false i ≠ 0` が無くても使えるように、という理由なら、そのまま。そうでないなら、掛けない等式で。
- 格子の側に残る二つ（類の平均 `sum_firstPathDatum_mul`、指数の積を `firstPathLevelFactor` と類の個数に分ける計算）は、いまは、それでよい。

**対角の段（129 → 128 行）**　書き込みの補題を出しても減らなかったのは、受け取った。残りは、線の係数のノルム、有限の和に入れる到着する形式と指標の選び方、とのこと。**対角は、いまは、ここまで。** 組み立ての本体が 49 → 32 行、振り分けと合成だけになったのは、よい。`exists_numberedSquareLaw` → `exists_squareLaw_of_gridIndexConditions` は、名前の直しの候補の一覧に。

**最後の道の三つの評価の内訳**　受け取った。鎖の議論（24・31・28 行）と、書き込み・類の扱い（32・30・35 行）が、ほぼ半々。**いまは、分けない。** 最初の道（上の二つ）の証明と付け替えが済んだら、格子の直しは、いったん区切る。区切りの時に、次の三つを報告に。

1. `KeyTheorems/ChainVolume/AuxiliaryForms/` と `AutomorphicTheory/ThetaLift/Grid/` のファイルを、(ア) 段の定理だけ（格子なし）、(イ) 書き込み・照合だけ、(ウ) 組み立て、(エ) まだ混ざっている、に分けた一覧（行数つき）。
2. 主張に格子の言葉（`GridNode`・`GridPath`・`TwoGridPath`・`gridTuplesOn`・`GridNodeIndex`）が出る定理の数の、前（印 snap-20261207-1 の 419）と後。道具は `study/tools/grid_spread.py`。
3. 名前の直しの候補の一覧。

この三つを、利用者に見せて、フォルダの組み直し（段／書き込み／組み立て）と名前の直しを決める。

### 素数の種類を、主張の外側に出す（2026-12-07。文書役。利用者の決定。`ThetaLift.primeLossByKind`、`AutomorphicForm.localSourceModuleAt`、`AdmissibleData.allowedLoss`・`IsExceptional`、A(b) の三つの段の主張を、印 snap-20261207-3 で読んだ。Lean は動かしていない。持ち主は E。**署名の案を先に**）

**利用者の方針**：「素数の種類が、主張の外側に出てきてほしい。主張そのものを、種類ごとに場合分けした形にして、最後に、まとめたものを一つ」。

**いまの形**：種類の場合分けが、二つの定義の中に入っている。

- 損失：`primeLossByKind small exceptional level ordinaryLoss exceptionalLoss levelLoss p`＝`if p ∈ small then (if exceptional p then exceptionalLoss else ordinaryLoss) else if p = level then levelLoss else 0`。
- 加群：`localSourceModuleAt p level small exceptional integral atExceptional atLevel`＝同じ形の場合分け。
- 分け方がずれている：損失は四つ、加群は三つ（「小さい非分裂で例外でない」と「それ以外」が、加群では同じ `integral`）。A(b) の三つの段は、加群の三つに合わせてある。

**直した後の形**（利用者が決めた三点）

1. **種類は、四つの述語で表す**（型にしない）。主張の仮定に、条件がそのまま読めるように。
   - 例外：`p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p`
   - 小さい非分裂で、例外でない：`p ∈ D.smallNonsplitPrimes ∧ ¬ D.IsExceptional p`
   - 水準：`p ∉ D.smallNonsplitPrimes ∧ p = D.N`
   - それ以外：`p ∉ D.smallNonsplitPrimes ∧ p ≠ D.N`
   - 「どの素数も、ちょうど一つに入る」ことを、定理で一つ（場合分けに使う形で）。一般の層にも、同じ四つを `small`・`exceptional`・`level` で述べたものを。
2. **種類の数は、四つ**（損失の分け方）。加群の側は、二つの種類で同じ `integral` になる、と述べる。
3. **場合分けを中に持つ定義（`allowedLoss`・`localSourceModule`）は、和を書くためにだけ残す**。段の主張には出さない。

**段の主張**：種類を仮定に持つ形で、一つずつ。その種類の量で結ぶ。

- A(b) の源の座標：いまの三つを四つに（`…_at_ordinaryPrime` の仮定 `¬ (p ∈ small ∧ exceptional)` かつ `p ≠ N` を、「小さい非分裂で例外でない」と「それ以外」に分ける。結論は、どちらも `colengthNorm … ≤ 1` のはず。証明が同じなら、共通の private の補題から二つ）。結論の加群は、`D.localSourceModule p` でなく、**その種類の加群を直に**（例外：`markedHeckeSourceModule …`、水準：上向きの作用素の逆像、ほか：整な加群）。
- 損失の評価（`MainProof/Data/PrimeLossBounds`・`PrimeSumsDivisibility` と、`ThetaLift/Divisibility/` の種類ごとのファイル）：各種類で、何が出るかを、その種類の式で。和の所で出る、二つめの細分（`m` を法として `±1` に合同か）は、和の評価の中の場合分けとして、そこに。
- ほかに、素数ごとの量を `allowedLoss`・`gainExponent`・`localSourceModule` 経由で述べている定理が在れば、一覧に（主不等式に入る `∑ p, D.gain p * log p` の側も）。

**まとめの主張**：最後に一つ。全ての素数についての和の上界。証明は、種類の定理で場合分けして、段を呼ぶ。`allowedLoss` の四つの `_eq_of_…`（種類を仮定に、その種類の式に等しい）は、ここで使う書き換えの補題として。

**署名の案に入れるもの**：(a) 四つの述語の書き方（名前を付けるか、条件を直に書くか。直に書いて読めるなら、名前は付けない）、(b) 段の定理の一覧（いまの名前 → 直した主張）、(c) まとめの定理、(d) `allowedLoss`・`localSourceModule`・`primeLossByKind`・`localSourceModuleAt` のうち、残すものと、使い手の数。文書（mainInequality.tex）に、種類の表を、この四つで書く（文書役が、署名が決まったら）。

### B へ：格子のファイルの配置（2026-12-07。文書役。利用者の決定。B の案「09:28-B-2」のとおり）

**配置は、案のとおり。動かしてよい。**

- 段の 23 ファイルは、案の表の行き先（既存の主題のフォルダ）へ。書き込み・照合の 18 は、`AutomorphicTheory/ThetaLift/Grid/` と `KeyTheorems/ChainVolume/GridPaths/` へ。組み立ての 17 は、新しい二つのフォルダ `AutomorphicTheory/ThetaLift/PathPeriods/` と `KeyTheorems/ChainVolume/PeriodAssembly/` へ。`AuxiliaryForms/` は無くなる。
- **書き込みと組み立ての側では、いまは、図の上の位置の言葉を名前に使ってよい**（利用者）。ファイルの名前の候補（`FirstColumnPeriodAssembly`・`TerminalRowPeriodAssembly`・`DiagonalLinePeriodTransfer`・`DiagonalPeriodAssembly`・`OffDiagonalPeriodTransfer`・`FirstToLastPeriodTransfer`・`BlockInsertionWeights`・`LiftCharacterNormRatios`）は、移動と同じ回で付けてよい（ファイルの名前は、動かす時に決まるので）。
- **宣言の名前の直し（`turnRatio`・`lastPathLiftCoeff`・`gridLiftChar`・`GridCorner.low` など）は、別の回**。今回は、宣言の名前・主張・本文は変えない。
- 案に書いてある、移す順に関わる依存（`diagonalLinePeriod` の二宣言を格子に依らない側へ、`triangleLevelFactor`・`edgeVacuumScale` の直の読み先、`LastPathData` の旧い import）は、移動の中で、案のとおりに。
- 手順：道具 `move_modules.py` で、まとめて。全体のビルドは、できるだけ少ない回数で（段 → 書き込み → 組み立ての三回か、一回）。ほかのレーンの持ち場のファイルが import を替える必要が在る時は、import の行だけなので、監視が合流の写しで当てる。
- 済んだら：段のファイル（23）の import の閉包に、格子の四つのフォルダが無いことを、機械で確かめて、報告に。層の向きを逆にする辺が増えていないことも。

### `MainProof/Data` の組み直し：決定（2026-12-07。文書役。利用者の決定。案は `study/private/par/for-main/DATA_REGROUP_20261207.md`／`.tsv`。印 snap-20261207-2 の版で作ったもの）

**案のとおり、進める。ただし、始めるのは、格子の波（波 5）の後。表は、その時の印の版で作り直す**（夜のあいだに Data の宣言が増えたので）。

1. 話題は 11、D から作る順：Defs → Sizes/（6 ファイル）→ Existence → ChosenPlaces → PrimeLosses → HermitianSpaces → LevelsAndForms → ThetaLifts → PoincareMap → CriticalPairs → 格子と三角形。関連する中身は、一つのファイルに（700 行前後まで）。
2. 一つの出口だけが使う宣言（137 件ほど）は、**話題をまとめる同じ回で、その出口の側へ出す**。下の層へ下ろせる一般の宣言と、消す候補は、別に一覧にして、その回で。
3. 素数の損失（PrimeLosses）は、素点（ChosenPlaces）の直後。**中身は、素数の種類の署名（E）が決まってから**。ほかの話題は、それを待たない。
4. 格子の核の 15 宣言（`GridIndex`・`signsY`・`paramY`・`gridSigns`・中心など）は、**HermitianSpaces へ移す**（中身は、空間の添字と符号の式）。名前は、ヤング図形の主題を立てる時に。
5. 格子のファイルから、補助の形式だけが使う 17 件を出すのは、格子の波の後。
6. 名前 `ChosenPlaces`、CriticalPairs に対数の許容量を入れること、は案のまま。

**進め方**：波として（対応表を作って、監視が合流の写しで）。下から順に三つにまとめて、全体のビルドは 3 回＋直し。最初の回（Sizes）で、`HasLogBound` の instance の宣言の順が変わっても、選ばれる `l` が変わらないことを確かめる（案の 7 節の手当て）。作り直した表は、文書役が出す。

### 解析的な数論の定理の名前空間：決定（2026-12-07。文書役。利用者の決定。案は `study/private/par/for-main/NAMESPACE_ANALYTIC_20261207.md`／`.tsv`。印 snap-20261207-1 の名前で書いてある。持ち主は F。**対応表を作って、見せてから**）

**案のとおり、進める。**

1. 新しい名前空間：`DirichletTheta`（47 宣言）、`LegendrePrimeSum`（30 宣言。中の定義は `weight`・`partialSum`・`logDerivMean`・`remainder`・`laplaceNumerator`）、ルートの述語 `HasLaplaceResidues`（いまの `ClassField.IsPolar`）。
2. `entireL`・`quadTwist` を、`NumberFields` から `DirichletCharacter` へ下ろす。補題も `DirichletCharacter` へ。
3. 基礎の層の `Analysis` 名前空間は、今回の 6 宣言（`LaplaceAbscissa`）だけ、Mathlib の名前空間へ出す。`Analysis` の全体（370 宣言）は、別の件。
4. フォルダ：主題 `NumberTheory/DirichletL/`、中は平らに、作る順（`CharacterSums` → `ZeroSymmetry` → `EntireLFunction` → `DirichletTheta` → `ThetaTailIntegrals` → `QuadraticTwist` → `PrimesInLogWindow` → `LegendrePrimeSum` → `OneSidedCriterion`）。主題と同じ名前の名前空間は、置かない。数論を使わない解析の 15 宣言は、`Foundations/Analysis` へ。
5. `zeros_on_line`・`zeta_zeros_on_line` のファイルは、`MainProof/Endgame` に残す。
6. 名前の付け直し（62 件）は、名前空間の付け替えと同じ回で。**確かさ「低」の 19 件は、今回は名前を変えない**（名前空間だけ替える）。一件ずつ、後で相談。

**F への頼み**

- 案の TSV（168 行）を、いまの版（snap-20261207-3 以降。夜に、判定法と窓の補題が動いている）に合わせて作り直し、旧 → 新の対応表にする。確かさ「高」「中」は案の名前で、「低」は名前空間だけ。
- 重複（`ClassField.integrableOn_laplace_of_abs_le` と `Analysis.integrableOn_laplace_of_abs_le`）は、一方を消す。
- **Mathlib で置き換えられそうな 4 件**（`exists_isPrimitive_changeLevel_eq`、`laplace_pow`、`integrableOn_and_integral_pow_mul_exp_neg_mul`、`LSeriesHasSum_mul_vonMangoldt`）は、Mathlib に合わせる案（`DVR`・`valRingCp` と同じ形）に加える。
- 進め方：名前空間の付け替え（`rename_namespace.py`）とフォルダの移動（`move_modules.py`）を、一つの波で。対応表を先に、文書役に見せる（endgame の文書が、ここの定理を名前で引くので、文書の側の付け替えの元にする）。格子の波（波 5）と、Data の組み直しとは、別の波に。

### 最後の定理から届かない宣言：決定（2026-12-07。文書役。利用者の決定。一覧は `study/private/par/for-main/UNREACHABLE_20261207.md`／`.tsv`。印 snap-20261207-2 の版）

1. **残す値打ちの在るもの（判断した 47 件と、それだけが使う補助）は、独立のディレクトリ `src/Unused/` へ**。中は、元の主題に合わせて。`Unused` は七つの層を読んでよく、七つの層と `Main` は `Unused` を読まない。全体のビルドと検査に含める。**`Unused` の中は、直しの対象にしない。**
   - 例外：`PadicHodge.OC_eq_padicComplexInt`・`NumberFields.valRingCp_eq_padicComplexInt` は移さない（Mathlib に合わせる作業の材料。合わせた後は要らなくなる）。
2. **消す**：値が決まる版 18 件（`hermiteFin`・`QZ.finiteExtension`・`firstArchApproximation`・`fieldSkewElement`・`liftLocalFamily`・`wittTransport`・`colengthExponent` と `_spec`）、`NormalFormExamples` の 5 件、`TruncatedEdgeColength` の 4 件（作業の途中のものでないことを、監視の記録で確かめてから）、格子の一般の版 2 件と鎖 6 件（夜の直しで置き換わったことを確かめてから）、一覧で「消す」の 96 件（`ChainGramForms` の古い版は、B がもう片付けた分を除く）。
3. **simp 属性の無い rfl の書き換え補題 17 件**：対象が一般の定義なら `@[simp]` を付けて残す。証明の途中の構成なら消す。
4. **定義に付く基本の simp 補題 61 件、誤検出 183 件**：残す。
5. これからも：使わないが残す値打ちの在るもの → `Unused`、使わず値打ちの無いもの → 消す。一覧を利用者に見せてから。

**進め方**：一覧は、最新の印で、文書役が数え直す（夜のあいだに、宣言が動いた）。行き先の表（宣言 → `Unused/…` のファイル／消す）を作って、波として。順は、格子の波（波 5）→ 解析の名前空間の波 → Data の組み直し → この波。消す分は、主題ごとにまとめて、全体のビルドで確かめる。lakefile に `Unused` を足すのは、監視。

### E・F へ：素数の四つの種類と A(b) の源の座標、Mathlib に合わせる二つの案への返事（2026-12-07。文書役。案の節を読んだ。Lean は動かしていない）

**E：素数の四つの種類（09:46-E）**　**形は、これでよい。四つ直してから実装へ**（直した署名は、見せなくてよい）。

- 種類ごとの段が四つ（例外／小さい非分裂で例外でない／水準／それ以外）、結論はその種類の加群と、その種類の量。損失は、種類を仮定にした四つの等式（`allowedLoss_eq_of_…`）と、種類ごとの評価。まとめは `exists_ramifiedSourceCoordinates` と `sum_allowedLoss_mul_log_le_errorUnit`。利用者の方針どおり。例外の評価の右辺を `5 * D.f * D.a / p + 17 * D.f * D.a / p` と、二つの項のまま出しているのも、よい。

1. **`primeKind_partition`：主張の `let` を外す**。条件を、そのまま書く。結論は、**場合分けに使う形だけ**（四つの選言）。排他性（六つの組）は、定義から自明で、使い手が無ければ、述べない。使う所が在るなら、別の定理で。
2. **段の主張の `let : PadicPlace ι.prime := ι.place` を外す**。加群を直に書くために instance が要る、という事情なら、**`ι` を取る略記**にする（いまの `D.ramifiedIntegralLatticeAt ι` と同じ形。たとえば、例外：`D.exceptionalSourceLatticeAt ι h`、整：`D.integralSourceLatticeAt ι`、水準：`D.upIntegralSourceLatticeAt ι`）。略記の右辺に、`comap (… .restrictScalars ι.integers)` まで入れる。主張は、`coordinateLattice ι cs ≤ D.…SourceLatticeAt ι …` の一行になる。
3. **水準の段の仮定を、ほかの三つと同じ形に**。案は `(iso : ℂ ≃+* PadicAlgCl D.N) (h : D.N ∉ small)` を取って、主張の中で `ι` を組み立てている。`(ι : PrimePadicIso) (h : (ι.prime : ℕ) ∉ D.smallNonsplitPrimes ∧ (ι.prime : ℕ) = D.N)` で述べられるなら、そう述べる（場合分けの四つの枝が、そのまま四つの段の仮定に合う）。型の都合（`PadicPlace D.N` の instance）で無理なら、いまの案の形を private の補題にして、公開の段は、そろえた形で。
4. 名前：`…_at_ordinarySmallNonsplitPrime`・`…_at_remainingPrime` は、よい。

**F：`NumberFields.DVR` を Mathlib の `IsDomain`＋`IsDiscreteValuationRing` に**　**案のとおり。進めてよい**（利用者の決定：Mathlib に合わせる）。

- 三段で（共有の補題を Mathlib の仮定で述べる → 使い手の束縛子を展開 → 自前のクラスを消す）。最後に、`DVR` と、その親の instance を残さない（橋渡しを最終の形にしない）。
- 波として扱う（使い手 41 モジュール、ほかの持ち場をまたぐ）。対応と手順を監視に渡して、合流の写しで。全体のビルドは 3〜4 回。**波 5 と波 6 の後**。

**F：`NumberFields.valRingCp` を Mathlib の `PadicComplexInt` に**　**案のとおり。進めてよい。ただし、`DVR` が済んでから。**

- `rfl` で通らない所が在る（付値の作り方が違う）ので、機械の置き換えは 86% の見込み、とのこと。**先に、個別に確かめる 56 か所を一覧にして**、持ち主ごとに分ける。`PadicHodge.OC` も、同じ回で、`PadicComplexInt` に合わせる（`OC` と `valRingCp` と Mathlib の三つが在る状態を、一つに）。
- 済んだら、二つの橋の補題（`valRingCp_eq_padicComplexInt`・`OC_eq_padicComplexInt`）は消す。`Module.Flat` の instance は、Mathlib に無いので、自前で一つ（`IsLocalization.flat` から）。置き場所は、基礎の層。
- 使い手 80 モジュール。全体のビルド 3〜5 回。途中で、型クラスの探索が遅くなった・通らなくなった所が出たら、そこで止めて知らせる。

**F：波 6（解析の名前空間）の対応表**　先に、これを。`DVR` と `valRingCp` は、その後。

### `MainProof/Data` の組み直し：表と進め方（2026-12-07。文書役。利用者の決定。表は `study/private/par/for-main/DATA_REGROUP_snap4.md`／`.tsv`。印 snap-20261207-4 の版。依存の表で確かめた。ビルドはしていない）

**この表で進める。波として（監視が段取り。動かす人は、監視が決める）。**

- 行き先：宣言 673 行の一つ一つに、行き先（話題のファイル／出口：〜／下の層：〜／消す候補）が書いてある。Data に残るのは 488 宣言・22 ファイル・約 4,500 行。出口の側へ 156 件・約 2,350 行。下の層へ 2 件。消す候補 11 件。
- 輪：話題の順、Sizes の 6 ファイルの順、ファイルの中の節の順で、逆向きの辺 0。
- 利用者が決めた四点：(1) 夜のあいだに出口から Data へ入った 11 件は、**出口の側へ戻す**（使う出口が一つ。出口のフォルダの中に置いて、段のファイルどうしで共有する）。(2) `ExchangeModuli` の 2 件は ChosenPlaces へ（ファイルは消える）。(3) `exists_isTriangle_and_hasSquareModuli_standard` は Data に残す。(4) **消す候補 11 件は、組み直しの前に、別の小さい区切りで消す**（消す前に、ソースでの名指しを確かめる）。
- 手順：宣言の単位で動かす（表の md の 7.1 節：対応表、新しいファイルの作り方、旧いファイルから消す順、import の付け替え、話題ごとの部分のビルド、ビルドの後の機械での確かめ）。三つの回（1,590 行／2,210 行／1,530 行。Data の外の import の行は 202／403／137）。全体のビルド 3 回＋直し 1〜2 回。
- 落とし穴：`HasLogBound` の instance の宣言の順（7 つ。一回めで確かめる）。`simp only` で使う rfl の補題 6 件は依存の表に出ない（表には、grep で足してある。import を狭める時に落とさない）。
- PrimeLosses の話題は、場所だけ。中身は、素数の種類の実装（E。済んだ、との申告）が検査済みに入った版で、振り分けを確かめ直す。
- **夜のうちに、また Data に宣言が足されると、表が古くなる**。波を始める時に、全レーンに「Data に新しい宣言を足さない。足すなら、出口のフォルダに」と配る。始める直前に、表と、その時の版の差（足された・消えた宣言）を機械で出して、差の分だけ、文書役に知らせる。
- 順：波 6（解析の名前空間）の後。

### D へ：族の述語 `ThetaLift.Selmer.HasPrimewiseTwistBounds` を消す（2026-12-07。文書役。利用者の了承。`KeyTheorems/GoodTwists/RegularFamily/Statement.lean` と、積公式の出口の使い方を、印 snap-20261207-4 で読んだ。Lean は動かしていない。主張を変えない直しなので、署名の案は要らない）

- いまの形：一般の層に、族の述語 `HasPrimewiseTwistBounds`（`θ : PrimePadicIso → MFoldTwist …` と、ι ごとの二つの条件を束ねた構造体）が残っている。使い手は、積公式の出口（`TotalRemainderOfShortFamily.lean`）が、ι ごとの存在（`AdmissibleData.exists_twist_with_inverseRatio_projection_and_pairing_bounds`）を、`HasPrimewiseTwistBounds.exists_iff_pointwise` で族の存在に言い換える一か所。欄 `hasDenominatorsLe` の主張に `let` が在る。docstring の「This generalizes `AdmissibleData.HasPrimewiseTwistBounds`」は、もう無い名前を指している。
- 直した後：積公式の出口は、ι ごとの存在から、`choose` で `θ : PrimePadicIso → MFoldTwist …` と、ι ごとの二つの性質（`HasInverseRatioBoundAt`、`∀ j, HasRegularProjectionAndPairingBoundsAt …`）を、直に取り出す。`HasPrimewiseTwistBounds` と `exists_iff_pointwise`（と、その下の補題）は消す。体積の側・補助の形式の側は、もう ι ごとの仮定（`h_ratio`・`h_projection`）を取るので、変わらない。
- 同じファイルの `HasProjectionAndPairingBounds` の docstring「This generalizes `AdmissibleData.HasProjectionAndPairingBounds`」も、いまの名前（`AdmissibleData.HasRegularProjectionAndPairingBoundsAt` が、その標準の当てはめ）に合わせて直す。
- 積公式の出口のファイルは、いま A の持ち場（C から移した）。差分は、A に（三段でなく、一つのコミットでよい：使い手が一か所なので）。
- 文書の側は、族の定義（「正則な族」）を消して、ι ごとの条件だけにする（文書役が、印に入ってから）。

### A へ：`isAdmissibleCombination_seesawDatum_of_pairCombinations` の主張から `let` を外す（2026-12-07。文書役。利用者の了承。`AutomorphicTheory/ThetaLift/Seesaw/SeesawIdentity.lean` の主張を、印 snap-20261207-4 で読んだ。Lean は動かしていない）

- いまの形：主張の結論の頭に `let` が四つ（`q := ∏ w ∈ Q, w.q`、`B := absNorm (span {β}) ^ rank ^ 2`、`places := {w | ↑q ∉ w.asIdeal}`、`admissible j := translations (X (j + 1) × X j) q (star β)`）。三つの仮定が、その後ろに `∀ (_hIntegral : …) (_hDivides : …) (_hPair : …), …` の形で並ぶ（名前の頭が `_`）。
- 直した後（6.3：主張に `let` を置かない。仮定は、名前を付けて、コロンの前の引数に）：
  - `B` は、数学の量として意味が在る（階数 `rank` の行列の、法 `β` での個数の上界）。**名前の付いた一般の定義に**。標準の側の `residueMatrixCardBound` と、`residueMatrixCardBound_eq_pow_absNorm` で結んでいる量と同じものなら、同じ名前で（同じ量を、二つの式で持たない）。
  - `q` は、`∏ w ∈ Q, w.q` をその場に書くか、既に名前が在れば（`MFoldTwist.normQ` と同じ形の、素点の集合のノルム）それで。
  - `places`・`admissible` は、その場に書く（一行ずつ）。
  - 三つの仮定は、`(hIntegral : …) (hDivides : …) (hPair : …)` として、コロンの前へ。
- 主張の意味は変えない。使い手は `seesaw_identity` の一か所。署名の案は要らない（直した後の主張を、報告に貼ってほしい。文書の補題の `\leanhead` と照らす）。
- 同じファイル・同じフォルダ（`ThetaLift/Seesaw/`）のほかの定理の主張にも、結論の頭の `let` と、`_` で始まる仮定が在れば、同じ直しを。

### 主な組の逆数の二つの一般の定理の主張から `let` を外す（2026-12-07。文書役。利用者の了承（直せる所は依頼する）。`KeyTheorems/ChainVolume/HeckeValues/MainPairReciprocal.lean`・`KeyTheorems/ChainVolume/MainPairFiniteBounds.lean` の主張を、印 snap-20261207-4 で読んだ。Lean は動かしていない。持ち主は、監視が決める）

- `ClassField.CriticalPair.testFormReciprocalAtLevel_mul_ratio`：結論の頭に `let` が五つ（`level ψ`、`unram pair ψ`、`A`、`lift ψ`、`G ψ`）。結論は `G ϑ * p.ratio ϑ = G .one`。
- `ClassField.CriticalPair.norm_padic_testFormReciprocalAtLevel_le`：結論の頭に `let` が二つ（`X`、`φ`）、三つの仮定が、その後ろに `→` で並ぶ（名前が無い）。
- 直した後（6.3）：
  - `level ψ`（選んだ素点の族と、ひねりの導手の素点から作るレベル）は、B が正方形の定理のために立てた共通の名前（`ThetaLift.twistLevelModulus` の元になる `LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)`）と同じ対象。**同じ名前の定義で書く**（無ければ、レベルそのものに名前を付ける）。
  - `G ψ` は、数学の量として意味が在る（文書の「正規化した逆数 $G$」）。**名前の付いた一般の定義に**（引数は、二つの組、選んだ素点、生成元、係数、ひねり）。標準の側の `AdmissibleData.normalizedMainPairReciprocal` は、その当てはめの略記に。二つめの定理の結論の `testFormReciprocal (ϑ.normQ ^ (card n - 1)) A c φ` も、同じ形になるなら、同じ名前で。
  - `A`・`lift ψ`・`X`・`φ` は、その場に書くか、上の定義の中に入れる。
  - 二つめの定理の三つの仮定は、名前を付けて（`h_test`・`h_pairing`・`h_ratio`）、コロンの前の引数に。
- 主張の意味は変えない。直した後の主張を、報告に貼ってほしい（文書の補題・定理の `\leanhead` と照らす）。急がない。

### 主張に `let` が残っている一般の定理（文書の照合で見つけた分。2026-12-07。文書役。印 snap-20261207-4 の署名を読んだ。持ち主は、監視が決める。急がない）

文書の定理環境を、Lean の主張の形に書き直していて見つけた。どれも、6.3（主張に `let` を置かない。仮定は名前を付けて、コロンの前の引数に）の直しの対象。主張の意味は変えない。

| 宣言 | 場所 | いまの形 |
|---|---|---|
| `UnitaryGroups.Grading.integral_mul_besselRieszMap` | `AutomorphicTheory/AutomorphicForm/General/BesselRieszMap.lean:33` | 結論の頭に `let P := rieszMap (Y.besselPeriodOn …) φ`。`P` は、ポアンカレ写像の値そのものなので、名前の付いた定義（`besselRieszMap` の類。標準の側の `D.poincareAt` は、その当てはめ）に |
| `UnitaryGroups.Grading.integral_algFormCoeff_inclX_eq_mul_inner` | `AutomorphicTheory/ThetaLift/UpperRow/FinalRestriction.lean:45` | `let` が三つ（`basis`、`σ`、`c`）、仮定が四つ、コロンの後ろに `∀ (hσ …), … → … → …` で並ぶ |
| `UnitaryGroups.Grading.IsIntegralBoundedOrbitCover` の欄 `multiplicity_dvd_explicit_pow` | `AutomorphicTheory/ThetaLift/Weil/Periods/BesselOrbitCuts.lean:33` | 欄の主張に `let n := coverMultiplicity …` |

（先に頼んだ分：`isAdmissibleCombination_seesawDatum_of_pairCombinations`＝A、`testFormReciprocalAtLevel_mul_ratio`・`norm_padic_testFormReciprocalAtLevel_le`＝C。）

### B へ：補助の形式のスカラー γ の式を与える段を、公開の定理に（2026-12-07。文書役。利用者の決定。`MainProof/LowerBound/SpanningAuxiliaryForms.lean` の三つの定理の主張を、印 snap-20261207-4 で読んだ。Lean は動かしていない。**署名の案を先に**）

- いまの形：公開の定理は `AdmissibleData.exists_spanningAuxiliaryForms_of_inverseRatioBounds` 一つ。良いひねりの族 `θ` と、ι ごとの比の上界 `hθ` を仮定に取り、「`γ` が在って、`γ ≠ 0`、補助の形式が張り、`‖ι (‖γ (θ ι)‖²)⁻¹‖ ≤ exp (…)`」を結論する。その手前の段（private）に、数学の中身が在る：
  - `span_auxiliaryForms_of_pathData`（private）：`γ 1 = 1`。
  - `exists_spanningAuxiliaryForms_and_scalarNorm`（private）：`∃ γ e, (∀ ϑ, γ ϑ ≠ 0) ∧ span … = ⊤ ∧ ∀ ϑ, ‖γ ϑ‖ = ϑ.normQ ^ (e / 2) * ∏ i < m, ∏ j < m, turnRatio … i j ϑ`。
- 利用者の決定：**`‖γ ϑ‖` の式を与える段を、公開の定理にする。** 式（導手のノルムの冪と、L 値の比の積）は、数学として意味の在る主張で、ι ごとの評価は、そこから出る補題。局所（ι ごとの評価）と大域（式）を、別々の定理として見えるようにする。文書も、この二つを、別々の定理として書く。
- 頼む形：
  1. 段の定理を公開に：「`γ` と `e` が在って、`γ ≠ 0`、補助の形式が張り、すべての `ϑ` で `‖γ ϑ‖ = …`」。名前は主張から（`…_and_scalarNorm` は、使い道の名前でないので、近い形でよい。`exists_spanningAuxiliaryForms_with_norm_eq_normQ_rpow_mul_prod_turnRatio` の類。長すぎるなら、右辺の積に、名前の付いた定義を。`turnRatio` の名前の直しは、名前の回で）。`γ 1 = 1` も、結論に入れられるなら入れる（使い手が要るかを見る。要らなければ、入れない）。
  2. ι ごとの評価：「`‖γ ϑ‖` が、その式で与えられ、`ϑ` が、ι で、比が `ρ` 以下なら、`‖ι (‖γ ϑ‖²)⁻¹‖ ≤ exp (…)`」を、**一つの ι と、一つの ϑ についての補題**として（族 `θ` を取らない。いまの `ThetaLift.norm_padic_inv_sq_le_of_turnRatio_product` が、その形なら、それを使う）。
  3. いまの公開の定理 `…_of_inverseRatioBounds` は、1 と 2 を合わせる数行に（積公式の出口が使う形のまま、残してよい）。
- `γ` が存在で与えられている（式で与えられていない）点は、いまは、そのまま。
- 署名の案を、REPORT_B に。型検査まで。

### B の「11:35-B 補助形式のスカラーの大域式と局所評価の署名」への返事：三つとも承認／F の DVR の二段めの時機（2026-12-07。文書役。B の案は REPORT_B.md の署名を読んだ。Lean は動かしていない）

- **B の三つの署名は、案のとおり実装する。**
  1. `AdmissibleData.exists_spanningAuxiliaryForms_with_turnRatioNorm`（大域の式。公開）：`γ` と指数 `e : ℤ` が在って、`γ ϑ ≠ 0`、張ること、`‖γ ϑ‖ = (ϑ.normQ)^(e/2) · ∏ turnRatio` の三つ。式を与える段と、素数ごとの評価が、主張の上で分かれる。
  2. `ThetaLift.norm_padic_inv_sq_le_of_turnRatio_product`（局所の評価）：一つの埋め込み `ι`、一つのひねり `ϑ`、一つの数 `γ : ℂ` についての主張にする。仮定は、その `ϑ` での絶対値の式と、その `ι` での比の上界だけ。
  3. `AdmissibleData.exists_spanningAuxiliaryForms_of_inverseRatioBounds`（出口）：型は現行のまま。1 を `θ ι` に当てて、2 に渡す。
- 実装で見る所：正規化 `γ 1 = 1` を、1 の結論から外すのは、使い手が無いことを全 src で確かめてから（報告に在るとおりなら、外す）。1 の定理の注釈に、指数 `e` が `ϑ` によらないことを一行で書く。
- **F の DVR の二段め（41 モジュールの束縛子の切り替え）**：印 snap-20261207-5 の直後に始めてよい。Data の二回め（A）と並べてよい。始める前に、監視が、F の 41 モジュールと、A の二回めの表のファイルを突き合わせ、重なるファイルが在れば、そのファイルは A が先（F は、A の合流の後に当てる）。
- C の二件（対リフトの対数差・挿入段差・核の上界／担体積分と偽持ち上げの周期）は、読んでいる。返事は別の節に書く。

### C の「10:41-C 一般の署名案」二件への返事（担体積分と偽持ち上げの周期の 4 署名／対リフトの対数差・挿入段差・核の上界の 3 署名。2026-12-07。文書役。REPORT_C.md の署名と、grh-view/src の使い手を、調べの作業が読んだ。Lean は動かしていない）

七つとも、標準のデータを取らず、主張の `let` は消えている。そこは良い。署名ごとの返事：

| 署名 | 返事 |
|---|---|
| `mul_carrierIntegral_mem_rapidOfLevel_of_targetParameter` | 実装する。新しい定義 `targetCarrierTracePolynomial`・`targetCarrierIntegral` は、同じ多項式を `let` で書いている、同じファイルのほかの定理（`exists_mul_thirdExchangeLeftSide_eq_carrierIntegral`、`exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter`）にも使う（同じ対象は一つの定義で書く。使い手が二か所以上になる）。`abbrev` にするなら、理由を注釈に一行。前提の `targetDetIndex` の案が入ってから。 |
| `isAdelicHol_carrierIntegral_of_targetParameter` | 直してから。展開した `fun a ↦ if signsWAt … = 1 then … else r - 1 - number a` が主張に 6 回、`positiveFirstOrder …` が 3 回出る形になっている。この添字の付け方を、数学の名前の定義一つにして、同じ `let labels` を持つほかの二つの定理と共有する。 |
| `sum_inner_adjoint_gluedClassProducts_eq_zero` | 直してから。使い手は同じファイルの一か所なので private。名前は、主張に出る写像（`scaledClassSumOfProductForms`）に合わせる。`classProductMap` は、`scaledClassSumOfProductForms` にレベルと点を入れた形と同じ対象なので、片方を、もう片方で定義する（同じ対象に二つの定義を置かない）。 |
| `sum_modKernelStdSpace_adjoint_eq_zero_of_allowedPolynomials` | `let` を外す形で実装する。名前は、結論に出る対象（`secondFactorKernel`、`classProductMap`）で付け直す（いまの名前は、展開した中身から付いている）。 |
| `log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_eq` | 案のとおり実装する。 |
| `doubledHCParameterWithInsertedBlock_step` | `let` を外す形で実装する。使い手は同じファイルの一か所なので private。連言の仮定（`h_rank` の三つ、`h_columns` の二つ）は、別々の仮定に分ける。 |
| `M_pow_mul_card_mul_exp_le` | 直してから。`k * (2 * log M) + k * (2 * log M)` を `k * (4 * log M)` に畳まない（出どころが別：分母 `(M^2)^k` と、剰余環の行列の数。丸めない、の決まり）。外すのは `let k` だけ。名前は、主張（`modKernelConjugateBound … ≤ exp …`）から付ける（例：`modKernelConjugateBound_le_exp`）。使い手（`FirstFactorBounds.lean`）の照合が変わらないかを、実装の時に確かめる。 |

- 急がない。Data の波の区切りの後でよい。直した署名は、もう一度、報告に置く（返事は要らない形になっていれば、そのまま実装してよい）。

### F の「F-12:09 DVR の第 2 段階」（型クラスの探索の時間切れ）への返事：先に原因を絞る（2026-12-07。文書役。REPORT_F.md を読んだ。Lean は動かしていない。進め方の最後の決定は、利用者に諮る）

- 時間切れになった探索は、`Nonempty`、剰余体から代数閉包への `Algebra`、`IsBezout F[X]` で、DVR そのものの instance ではない。束縛子を Mathlib の二つの class（`IsDomain` と `IsDiscreteValuationRing`）に替えたことで、関係の無い探索が、遠回りの経路に入った、と読める（推測）。
- **先にやること（F の報告に在る計画のとおり）**：親（`PadicIntegerRing` の親の変更）と、束縛子の切り替えを、別々に当てて、どちらで探索が延びるかを見る。失敗した五か所のうち一つで `set_option trace.Meta.synthInstance true` を付け、どの instance の経路で時間を使うかを、報告に書く（経路の名前と、試した回数の多い instance）。
- **原因が分かった後の進め方**：
  - 原因が、少数の instance（優先度や、循環に近い経路）なら、その instance の側を直す（優先度を下げる、`instance` を `theorem`／`def` にして、要る所で渡す）。これが、いちばん望ましい。
  - 失敗が、その二つのファイル（と、その下流の六つ）に限られ、原因の instance を直せないなら、その場所で instance を明示して渡す（案 (a)）。局所の `instance` を足す時は、理由を注釈に書く。
  - 案 (b)（DVR を束ねた class を残して、Mathlib の class の拡張にする）は、橋渡しを最終形にしない、の決まりに当たるので、採らない。どうしても要る時は、利用者に諮る。
  - 案 (c)（二つのファイルを残して先へ）は、旧い class と新しい class が混ざるので、採らない。
- `maxHeartbeats` を上げて通すのは、しない。

### C の二件への返事：「10:41-C 非公開の対リフトの整性と共役の署名」は承認、「11:56-C 任意の列数で共用する担体積分」は直してから（2026-12-07。文書役。REPORT_C.md の署名と、grh-view/src の定義・使い手を、調べの作業が読んだ。Lean は動かしていない）

**対リフト（4 署名と、private の略記）：案のとおり実装する。**
- `pairLiftWithVacuumAndJetScale`（private abbrev）、`denom_smul_pairLift_mem_integralForm`、`integralAlgebraicPart_mem_integralAway_of_pairLift`、`exists_common_log_norm_term_atLevel`、`exists_map_inner_jetScaledPairLift_eq_mul`。使い手は同じファイルの中だけで、private は合っている。主張の `let` は消えている。
- 検討を一つ（承認は止めない）：略記の中身は、既存の `CriticalPair.normalizedPairLiftAtLevel`（`CharacterLiftNorm.lean`）で `t = star π` と置いた形と同じ対象に見える。違いは指数の書き方（`boxes …` と `rowLengthSum`。等しいことは補題 `boxes_columnCount`）。一つの定義に寄せられるかを見て、結果を報告に書く。
- ついでに：`exists_map_inner_jetScaledPairLift_eq_mul` の `(k : ℕ) … card n = 2 * k` は、偶数の条件にしか使っていない。`Even (card n)` にする（公開の `exists_norm_map_inner_jetScaledPairLift_eq_mul` も、一緒に）。

**担体積分（2 定義）：直してから。同じ対象の二つめの定義になっている。**
- `Exchange.carrierIntegralAtColumns`：既存の `Exchange.carrierTracePeriod`（`ComparisonData.lean`）と同じ積分。新しい定義は作らず、定理の主張を `carrierTracePeriod` で書く。使い手（`ComparisonOperatorFamily.lean`）の `unfold … carrierTracePeriodAtChoice carrierTracePeriod` での照合が、要らなくなるはず。
- `Exchange.carrierTracePolynomialAtColumns`：同じ多項式が、既存の `carrierTracePeriodAtChoice` の中に書いてある。`rowAt`・`positive`・`columns` を引数に取る一つの定義にして、`carrierTracePeriodAtChoice` も、それを使う。名前は、中身の数学で（「AtColumns」は引数の種類を言っているだけ）。
- 前の案の `targetCarrierTracePolynomial`・`targetCarrierIntegral` は、上の形にすれば要らなくなる。残さない、と報告に書く。
- 使う側の四つの定理（`exists_mul_thirdExchangeLeftSide_eq_carrierIntegral`、`exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter` ほか）の、書き直した主張を、報告に並べる（いまは `let P₀`・`let W`・`let cols`・`let labels` が残っている。消えた形を見せてほしい）。

### 名前の直しの回の方針（2026-12-07。利用者の決定。候補の表は for-main/NAME_CANDIDATES_20261207.{md,tsv}。実施は、波（Data、Unused、DVR、大きいファイルの分割）が全部終わってから）

1. **一つの回の範囲**：格子の宣言の、案の在る 9 件（`turnRatio` → `liftCharacterLValueRatio`、`lastPathLiftCoeff` → `chainLiftCoeff`、`gridLiftChar` → `stageLiftChar` など）と、解析的な数論の確かさ「低」22 件を、同じ回に入れる。「低」は、一件ずつ、文書役に相談してから。
2. **`Chosen`・`Standard`／`std`・`Marked`**：D の当てはめの意味で使っている所だけ直す。数学の言葉としての `std`（標準の空間、標準の加法指標）は残す。まず、ファイルとフォルダの名前（候補の表の 3 節の 14 件）から。
3. **`…Data` の構造体**：`AdmissibleData` は残す。小さいもの（`PlaceData`、`LValueData`、`DoubleLiftData` など）は、対象の名前に付け直す。`BesselSeriesData`（下に 1,704 宣言）は、この回では残す。
4. **名前空間とフォルダのずれ（971）**：名前空間を、フォルダ（主題）に合わせる。宣言は動かさない。大きい組から一つずつ（`KeyTheorems/ChainVolume` の中の `ThetaLift.` 189 と `Exchange.` 116、保型形式の中の `UnitaryGroups.` 99、テータ関数の中の `CyclotomicTower.` 74）。よその主題の構造体に付く補題は、いまのまま。
5. **`_spec`（888）**：この回の対象から外す。
6. **式をそのまま名前にしない**：定義は、その量が何であるかを言う言葉を残す（`jetRowSize`、`tameCupExponent`、`chainSquaredNormExcess`）。式を並べた長い名前（`Nat.threeMulSqMulSuccSqAdd150MulSumSucc` の類）にはしない。定理は、主張の中身で付ける。
7. **`matched`／`partner`／`datum`**：文書役が、意味の表の案を作る。名前の直しは、その後。
8. **80 字を超える宣言（365）**：3 と 4 の結果を見てから。

### F の「F-12:21 DVR 探索の調査」への返事／D の次の仕事（2026-12-07。文書役。F の調査は、監視の要約（束縛子の切り替えだけなら成功、`PadicIntegerRing` の親の付け替えだけで同じ五か所が時間切れ、`IsBezout F[X]` から新しい `toIsDiscreteValuationRing` への経路）で読んだ。報告の本文は、for-main の写しに未だ無かった。Lean は動かしていない）

**F：原因は、親の射影が、どこからでも届く instance になったこと、と読む（推測）。**
- `class PadicIntegerRing (O) (ℓ : outParam ℕ) [Fact ℓ.Prime] [CommRing O] extends …, IsDiscreteValuationRing O, …` にすると、射影 `PadicIntegerRing.toIsDiscreteValuationRing` が instance になる。Mathlib の探索が、関係の無い環（`F[X]` など）で `IsDiscreteValuationRing` を探すたびに、`PadicIntegerRing ?O ?ℓ`（`ℓ` は決まらない、`Fact ?ℓ.Prime` も決まらない）を試す。以前は、親が自前の `DVR` だったので、Mathlib の探索は、ここへ来なかった。
- **試す順**（どちらも、束ねた class を残す形ではない。橋ではない）：
  1. 親の射影の優先度を下げる：`extends` はそのまま、`attribute [instance low] PadicIntegerRing.toIsDomain PadicIntegerRing.toIsDiscreteValuationRing`（数は、Mathlib の同じ形の例に合わせる）。五か所が通るかを、指定ビルドで見る。
  2. 1 で通らなければ、**混ぜ込みの形**にする：`class PadicIntegerRing (O) (ℓ) [Fact ℓ.Prime] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] extends Algebra ℤ_[ℓ] O, CharZero O, …`。`IsDomain` と `IsDiscreteValuationRing` は、親でなく、引数に取る（命題の class は、引数に取る、が Mathlib の書き方）。使い手は、束縛子を二つ足す（二段めで、どうせ束縛子を替える所）。
- どちらで通ったか、五か所の探索の時間（前後）を、報告に書く。`maxHeartbeats` は上げない。局所の `instance` を足して通す形は、1・2 のどちらも通らない時だけ（その時は、先に報告）。

**D の次（監視の案のとおりでよい）：**
- 持ち場の docstring の残り、1,000 行を超えるファイルの切り方の案、E の計測の表が出たら、D の分の上位を直す。
- 長い三つ（比較の作用素 240 行、下界 C の出口 174 行、良いひねり 75 行）は、**先に計測する**（code-quality.md 6.3 の手順）。宣言ごとの時間を測り、遅い所（目安：一つの宣言で 10 秒以上）が在れば、その段を、主張で名前の付く補題に出す。遅くなければ、いまのまま（主不等式の本体と同じ基準：見える段を残し、これ以上、補題に出さない）。計測の数を、報告に書く。

### C の「12:23-C 既存の担体跡周期を使う四つの署名」への返事：承認（2026-12-07。文書役。REPORT_C.md の、共通の定義二つと、初めの二つの定理の署名を読んだ。残りの二つは、同じ形と見て、全部は読んでいない。Lean は動かしていない）

- **案のとおり実装する。** 頼んだ三点が、満たされている：積分は、既存の `Exchange.carrierTracePeriod` で書く（新しい積分の定義は無い）。多項式は、`paddedCarrierTracePolynomial` 一つを、四つの定理と `carrierTracePeriodAtChoice` で共用する。主張に `let` は無い。前の案（11:56）の二つの定義は、取り下げでよい。
- 実装で見る所：`carrierTracePeriodAtChoice` の中身を替えた後、使い手（`ComparisonOperatorFamily.lean`）の `unfold … carrierTracePeriodAtChoice carrierTracePeriod` での照合が、要らなくなるか、短くなるかを、報告に書く。前提（`targetPositiveColumnCounts`・`targetDetIndex` の案）が検査済みに入ってから。
- 残り：前の返事で「直してから」とした三つ（`isAdelicHol_carrierIntegral_of_targetParameter` の添字の式、`sum_inner_adjoint_gluedClassProducts_eq_zero`、`M_pow_mul_card_mul_exp_le`）の、出し直しを待っている。

### B の「12:20-B-2 1,000 行超のファイルの分け方」と、C の「12:55-C 目的図形の列数と行列式添字の置き場所」への返事（2026-12-07。文書役。`DetIndex` の場所を、印 snap-20261207-5 で確かめた。B・C の報告の本文は、監視の要約で読んだ。Lean は動かしていない）

- **B：`GridTriangles`（1,342 行）を、階数・符号／辺の随伴と正方形／三角形の組み立て、の三つに分ける案は、そのとおりでよい。** 切るのは、波（Data の三回め、Unused）の後。ファイルの名前は、中身の数学で付ける（格子の四つのフォルダの中なので、位置の言葉は、いまは使ってよい）。
- **C：置き場所は、`MainProof/Data` ではない。** `DetIndex` は `KeyTheorems/ChainVolume/ComparisonGeometry/ComparisonData.lean:278` に在る（同じ名前のファイルが `MainProof/Data/ComparisonData.lean` にも在るが、別物）。二つの略記は、どちらもデータ D を取らない一般の定義なので、**鍵の定理の層の側**に置く。
  - `targetDetIndex`：`DetIndex` の直後（`KeyTheorems/…/ComparisonData.lean`）。案のとおり。
  - `targetPositiveColumnCounts`：`DetIndex` を使わず、`positiveColumnCounts`・`targetParameterAt`・`liftWeightAt` だけで書ける。`targetParameterAt` の在る `Representations/SchurModule/YoungDiagram/General/TowerWeights.lean` の側に置けるなら、そこ（`positiveColumnCounts` が、そこから import できる時）。できなければ、`targetDetIndex` と同じ所でよい。どちらにしたかを、報告に。
  - `MainProof/Data` に足す形ではないので、Data の三回めを待たずに入れてよい。もし、C の案が、本当に `MainProof/Data/ComparisonData.lean` に置く形なら、それはしない（一般の定義を Data に置かない）。その時は、報告に、そう書いて知らせてほしい。
- **遅い宣言の配り方は、そのとおりでよい**（証明の本文だけ。主張・名前は変えない）。直した前後の秒数を、報告に。1 位の `isMulLeftInvariant_haar_inv`（281 秒。一手が 267 秒）は、何に時間を使っているか（型クラスの探索か、定義の展開か）を、先に書く。code-quality.md 6.3 の表には、文書役が足す。

### C の「13:27-C-3」・D の「13:27-D-3」（使い手が一か所以下の定義の仕分け）への返事（2026-12-07。文書役。二つの報告の、畳む・使い手 0 の行を読んだ。Lean は動かしていない）

- **畳む二件は、案のとおりでよい。**
  - C：`UnitaryGroups.cornerLevel`（標準の三角形の `triangleCornerLevel` だけが呼ぶ二分岐）を、既存の略記の中に畳む。
  - D：`AdmissibleData.thirdExchangeLeftSide`（比較の作用素の交換の恒等式の一か所）を畳み、一般の `Exchange.thirdExchangeLeftSide` に、標準の引数を、その場で渡す。同じ対象に、一般の定義と、データに当てはめた定義の二つを置かない、の決まりにも合う。
- **使い手 0 の `AdmissibleData.integralAlgebraicPartGeometricMean`**（A の `TestFormPairings`）：届かない宣言の表（for-main/UNUSED_snap6.tsv）の仕分けに従う。表に無ければ、「消す」に足す（定義一件、名指し・記法・属性の参照が無い、と D が確かめている）。A の Unused の波で、一緒に消す。
- 「残す」の 29 件（C 14、D 15）は、そのままでよい（名前に数学の意味が在る、と仕分けたもの）。
- **監視の一覧の数（717＋845）は、構造体の射影・欄を含むので、「畳める定義の数」としては使わない。** 手書きの分だけを数える道具に直すなら、宣言の表の列だけでなく、ソースの `def`・`abbrev` の行で拾う。急がない。

### Unused の波：消す・動かすの一覧が決まった（2026-12-07。利用者の了承。表は for-main/UNUSED_snap6.{md,tsv} と、手順の案 UNUSED_snap6_PLAN.tsv。印 snap-20261207-6 で作った。Lean は動かしていない）

- **A が、手順の案（UNUSED_snap6_PLAN.tsv）の順に実施する。lakefile に `Unused` を足すのは、監視。**
  - 消す：表の「消す」91 件のうち、**下の二つを除いた 89 件**。丸ごと消せるファイルは 6（`ApartLevelPlaces`、`DeepLevelRestriction`、`LocalPrimeSums`、`ThetaLift/PathPeriods/ColumnPointMaps`、`NormalFormExamples`、`TruncatedEdgeColength`。うち 4 は、ほかのファイルの import を外す）。`carrierSplittingSecondRowsFirst` は、`ComparisonGluingData` の `open … (…)` の並びからも外す。C・D の仕分けで出た `AdmissibleData.integralAlgebraicPartGeometricMean` も、ここで消す。
  - `src/Unused/` へ動かす：48 件（全部、宣言の切り出し）。`Unused` は、証明の側（届く宣言）だけを import し、証明の側からは import しない。ビルドと検査はする。中は、今後、直しの対象にしない。順番は、消すのが先。
  - `@[simp]` を付ける：10 件（一般の定義についての、基本の rfl の補題）。
  - 誤検出 209 件は、そのまま。
- **消さない二つ（E へ）**：`AdmissibleData.ordinaryPrimeLoss_le_of_ordinarySmall`、`AdmissibleData.exceptionalPrimeLoss_le_of_exceptionalSmall`（今朝、E が足した、素数の種類ごとの損の上界）。いまは、どこからも使われていない。**消さずに、和の証明で使う形にする。**
  - いま：和 `sum_allowedLoss_mul_log_le_errorUnit` は、一般の `ThetaLift.sum_primeLossByKind_mul_log_le` を一度呼び、その中で、和を「ふつうで ±1 mod m でない／ふつうで ±1 mod m／例外／レベル」の四つに分けて、private の補題で抑える。種類ごとの上界の補題は、使わない。
  - 頼むこと：種類ごとの、素数ごとの上界（例外、ふつう、レベル）を、仮定として受ける形の和の補題にして、データの側は、種類ごとの上界の補題を渡す。ふつうの素数の上界は、衝突の項を残さずに、合同（±1 mod m かどうか）で分けた二つの上界（`7fa/p`、`7mfa/p` に当たるもの。丸めない形）を、公開の補題にする。**署名の案を先に**（報告に置く。文書役が見る）。素数は、種類で分けて評価する、の決まり（code-quality.md 7.3.2）。
- **迷う 49 件**：うち 18 は、レーンが作業中のもの（B の格子の書き直し 10、C 3、D の第一因子 5。一覧は UNUSED_snap6.md の「迷う」の節）。B・C・D が、「これから使う／もう要らない」を、報告に一行ずつ書く。残り 31 は、表の案（Unused へ 17、消す 14）のとおりにしてよい。
- 文書が名を挙げている宣言が 7 件在る（消す 4、迷う 2、Unused へ 1）。文書の側は、文書役が、印の取り込みの時に直す。
- 済んだら、監視が、届かない宣言を数え直す（Unused を別に数える）。

### 手すきの間の仕事：直せる所を探す調査（2026-12-07。利用者の指示。「作業待ちの間は、ほかにリファクタリングできる所が無いかを調査させる」）

- **手すきのレーン（待ちの在るレーン）は、自分の持ち場で、直せる所を探して、表にする。調べるだけ。コードは変えない。** 表は、報告に `proposal` として置き、文書役が見る。通ったものだけ、実施する。
- **探すもの**（利用者の方針：速度、Mathlib との対応、いま在るコードの整理。code-quality.md の節の順）：
  1. **重複**：同じ対象の二つめの定義（一般の定義と、データに当てはめた定義。引数を入れただけの別名。表示だけ違う同じ式）。同じ主張の二つの補題（仮定の並びだけ違う、`.symm` の関係、片方がもう片方の特別な場合）。同じ証明の段が、二つ以上のファイルに写して在る所（共通の補題に出せる）。
  2. **Mathlib との重なり**：自前の定義・補題で、Mathlib に同じもの（か、少し一般のもの）が在る所。Mathlib の名前と、主張の差を書く。**合わせるかどうかは、一件ずつ利用者に諮る**ので、表にするだけ。
  3. **主張の形**：結論に効かない仮定（証明で使っていない仮定。`_h`）、連言の仮定・結論で、分けられるもの、同じ条件を、名前でなく、連言で繰り返している所（述語にできる）、データ D を取っているが、必要な欄だけを仮定にできる定理、主張の `let`。
  4. **公開と非公開**：使い手が同じファイルだけの公開の補題（private にできる）。逆に、private だが、数学として名前の付く主張（文書が、中心の主張として引くもの。for-main/LEAN_CANDIDATES_FROM_DOC.md と、for-main/DOC_PREREAD_BACK_C_20261207.tsv に、文書の側から見た候補が在る。自分の持ち場の分を見る）。
  5. **速度**：E の「10 秒以上の全部の一覧」のうち、自分の持ち場の分。一手で時間を使っている所（`simp` の引数の無い呼び出し、大きい `rw` の列、型クラスの探索）と、段に分けられる長い証明。
  6. **名前**：名前の直しの回の方針（この文書の「名前の直しの回の方針」）に当たる、自分の持ち場の宣言で、候補の表（for-main/NAME_CANDIDATES_20261207.tsv）に無いもの。
  7. **丸め**：途中の定理で、量を丸めている所（丸めるのは、主不等式で一度だけ。code-quality.md 4.1）。
- **表の形**（一件一行）：種類（上の 1〜7）、宣言とファイル:行、いまの形（一言）、直すなら（一言）、効き目（どの使い手が、どう読みやすくなるか／何秒）、手間（小・中・大）、確かさ（確かめた／推測）。**数を競わない。確かなものを、効き目の大きい順に、持ち場ごとに 20 件まで。**
- 範囲は、自分の持ち場。持ち主の居ないファイル（旧 Lib の側）は、監視が、層ごとにレーンに割り振る。`src/Unused/` は、対象にしない。
- 文書役が見る観点：数学として、その方が読めるか。文書（主不等式の証明の解説）が引く主張に、近づくか。

### Mathlib の linter を調べる／全体の maxHeartbeats を下げる（2026-12-07。利用者の決定。「両方ともやりましょう」）

**1. Mathlib の linter を、調べるだけ掛ける（E か F。監視が割り振る。コードは変えない）**
- いま：lakefile に linter の設定は無い。Lean 本体の既定の警告と、Mathlib の linter の一部（「Overlapping instance parameters」が出ているので、何かは動いている）だけ。どれが動いていて、どれが動いていないかを、まず確かめる。
- やること（試しの写しで。検査済みの版は変えない）：
  - (a) 動いている linter の一覧（Lean 本体の `linter.*` と、Mathlib の `linter.*`・`linter.style.*` の、既定で on のもの・off のもの）。Mathlib 自身が、自分の lakefile で on にしているもの（`weak.linter.…` の並び）との差。
  - (b) Mathlib が on にしている linter を、このプロジェクトでも on にして、全体ビルドの警告を、**種類ごと・層ごとに数える**（一覧と、種類ごとの代表の三件）。時間が掛かりすぎる時は、層を一つずつ。
  - (c) `#lint`（環境の linter：`simpNF`、`unusedArguments`、`docBlame`、`defLemma`、`dupNamespace`、`checkUnivs` など）を、層ごとに掛けて、種類ごとに数える。**`unusedArguments`（使っていない引数）は、主張の形の決まり（code-quality.md 3 章）に、そのまま当たるので、一覧を全部出す。**
- 出すもの：報告に proposal として、種類ごとの数の表と、「直す値打ちの在る種類／このプロジェクトでは合わない種類（理由）」の案。直すかどうか、どの linter を lakefile で on にするかは、数を見て、利用者に諮る。

**2. 全体の `maxHeartbeats = 4000000`（既定 200,000 の 20 倍）を、段階的に下げる**
- 時機：速度の直し（10 秒以上の 141 件）と、探索の上限の 12 か所が、一回り済んでから。
- やること（監視が、検査済みの版の写しで試す。レーンは、落ちた宣言を直す）：
  - (a) 下げた値で全体ビルドを掛け、落ちる宣言を一覧にする。順に、2,000,000 → 1,000,000 → 400,000 → 200,000（既定）。それぞれの段で、落ちた数と、宣言の名前・層。
  - (b) 落ちた宣言は、持ち主が、証明を直す（段に分ける、`simp` の引数を絞る、型を先に固定する。code-quality.md 6.3）。直せないものは、その宣言に限って `set_option maxHeartbeats … in` を、理由の注釈つきで（数を、報告に）。
  - (c) 落ちる宣言が 0 になった段で、lakefile の値を、その値に下げる（監視。一つのコミット）。最後の目標は、lakefile から `maxHeartbeats` の行を外すこと（既定）。そこまで行かない時は、どの段で止めたかと、残った宣言の一覧を、記録に。
- `--tstack=400000` も、同じ試しの中で、既定に戻して通るかを見る（落ちる宣言が在れば、一覧に）。**訂正（2026-12-07 夜）**：`maxSynthPendingDepth = 3` は、試しの対象から外す。Mathlib 自身の lakefile と同じ値で（`autoImplicit = false`、`pp.unicode.fun = true` も同じ）、上げている上限ではなく、Mathlib を使うプロジェクトの標準の設定である（監視が確かめた）。既定に戻して通るかを見るのは、`maxHeartbeats = 4000000` と `--tstack=400000` の二つ。
- 速度の数（遅い宣言の上位、全体ビルドの時間）は、code-quality.md 6.3 の表に、文書役が足す。

### E の「13:41-E 種類ごとの損失から作る和の署名」、B の「13:42」「13:40」、D の「13:42-D」への返事（2026-12-07。文書役。三つの報告と、印 6 のソース（grh-export/src）・grh-snapshot を、調べの作業が読んだ。Lean は動かしていない。Mathlib との重なりの三件は、利用者に諮っている）

**E：和の署名は、三点を直してから実装。** 形は良い（D を取らない。種類ごとの、素数ごとの上界を仮定に受ける。主張に `let` が無い。右辺で、種類ごとの寄与が、足し算の項として見える。衝突の項が残らない。丸めは、当てはめで一度だけ）。
1. `ordinaryPrimeLoss_le_of_ordinarySmall_modLifts` の `(_hmod : IsPlusMinusOneModLifts D.m p)` は、証明で使っていない。外す。同じく、`¬IsExceptional` を使っていない所（いまの `ordinaryPrimeLoss_le_of_ordinarySmall` は `h.1` しか使わない）も、外せる範囲を示す（仮定は、証明が使う分だけ）。
2. 類の外（±1 mod m でない）の、素数ごとの衝突の上界（非例外から、始めの指数が `p.clog m + 1` 以上）は、いま、D を取らない一般の private の補題 `sum_loss_offModLifts_mul_log_le` の中に在る。これを、D 版の補題の中に移さない。**素数ごとの衝突の上界を、D を取らない一般の補題にして、D 版は、それを一行で当てはめる。**
3. 仮定の形を、一つに揃える：和の補題はカリー化（`∀ p ∈ small, ¬exc p → …`）、データの側の補題と `primeKind_partition` は連言（`p ∈ small ∧ ¬exc p`）。後で、種類に名前を付ける時に、一様に置き換えられるように。
- あわせて、報告に書くこと：いまの一般の和の補題 `sum_primeLossByKind_mul_log_le` と、private の四つの和を、**消すのか、新しい補題で置き換えるのか**（同じ対象は一つ）。ふつうの素数の既存の上界 `ordinaryPrimeLoss_le_of_ordinarySmall` は、新しい二つの補題の中の一段でしか使わないなら、private にするか、畳む。
- 類の中の上界は `(m·2fa + 5fa)/p` で、文書の `7mfa/p` より鋭い。文書は、文書役が合わせる。

**B の調査（12 件）**
| # | 候補 | 返事 |
|---|---|---|
| 1 | 補助の形式の評価の、二度の丸め（`lastPathBranchingPeriodOnGrid_norm_le`・`auxiliaryPeriodNormFactor_le_exp`） | 直す（丸めは一度）。手間が大きいので、急がない。署名の案を先に |
| 2 | 速度の三件 | 計測してから（6.3）。速度の直しの一覧に入れる |
| 3 | `FiniteGL.StableSubspace` と Mathlib の `Module.End.invtSubmodule` | **利用者に諮っている**。返事まで触らない |
| 4 | `IsEtaleChart.map_tangentCoords_eq_zero` の `_hz` | 外す（使い手 4 か所の呼び方も） |
| 5 | `GraphClosure.exists_forall_eq_apply_mk_of_translate` の `_hc` | 外す |
| 6 | `lastPathPeriodDenominator_ne_zero_and_le_exp` を二つに | 分ける（`.1` と `.2` の使い手が、別のファイル） |
| 7 | `IsPeriodMap.finrank_eq_abelianDim`（仮定を使わない別名） | 元の補題を直に呼び、別名を消す |
| 8 | `sourceSumThetaIntegrand_add`・`_sub` を private に | **しない**（公開の定義の線形性。基本の補題）。docstring の「Formerly …」だけ消す |
| 9 | `prod_zpow_eq_zpow_sum` | **利用者に諮っている**（Mathlib に、整数の冪の版は無い） |
| 10 | `TangentBoundData` の名前 | 名前の直しの回へ。新しい名前は、中身（生成元・局所化元・対数・持ち上げ）から。`LocalTorsionLifts` は、中身を言い尽くしていない |

**B の「迷う」10 件への答え**：そのとおりでよい（要らない 4 は消す、使う 6 は残す）。`areMatched_matchOf_lineColumnFourier` は、**消さない**（B が正しい。Unused の表の注記「格子の一般版を消すなら一緒に」は誤り）。
**B の返事待ちの二つ**：
1. `GridTurnLaw` の `IsTurn.areMatched_columnFourier` を、一般の `areMatched_matchOf_lineColumnFourier` で証明し直す：**承認**（主張は同じ。同じ証明の重複が消える）。時機は監視が決める（A の Unused の波が、同じファイルの二つの宣言を消す。その後に）。
2. `AuxiliaryPathTransfer` の `h_last`（最後の道を、行列の族二つの鎖として読み、`sum_chainPairings_eq_mul_branchingClassPeriod` で出す）：**承認**（最後の道の和を、二本の鎖の定理で読む形）。使う予定の三つ（`sum_chainPairings_eq_mul_branchingClassPeriod`、`lastPathMatricesEquiv`、`_apply`）は、これで使い手が付く。時機は監視が決める。

**D の調査（9 件）**
| # | 候補 | 返事 |
|---|---|---|
| 1 | `range_projectedPrincipalLift_le_span_…` と `range_thetaLiftAtPrincipalLevel_le_span_…` の、同じ 7 行 | 共通の補題に出す。あわせて、両方の主張の `let ρ` を外し、`(lift)(h_lift : lift = …)` を受けて `subst` する余分な引数 `lift` を無くす |
| 2 | `scaledCupLattice_spec` を二つに | 分ける（第一の枝は、既存の `relLength_iInf_comap_deepConstants_le` そのもの）。主張の `let V` も外す |
| 3 | `weylGauge_firstFactor_le_one` と無限素点の側の、設定の共有 | 共有する補題の署名を、先に出す |
| 4 | SplitPrimeReciprocity の生成元と共役 | 署名の案を先に |
| 5 | `isSafe_and_mem_of_mem_iff` と `isSafe_of_notMem_image_below` の二行 | **見送り**（補題に出しても、読みやすさが変わらない） |
| 6 | `ceilDiv` | **利用者に諮っている**（証明の中の一か所） |
| 7 | `pow_smul_constantAt_mem_deepConstants` の `_hb_gt` | 外す |
| 8 | `sum_cost_zero_le` を private に | する |
| 9 | `LiftGeneratorData` → `LiftGeneratorWitness` | 名前の直しの回へ。`Witness` も役目から付けた名前。中身（固有系・表現・降下対・惰性元・係数）から |

**D の「迷う」5 件**（`hookNumber_reflected_bounds` と、その鎖）：消してよい（印 6 以降の版で。使い手は、古い一括の評価だけ）。A の Unused の波に足す。

### Mathlib との重なり三件：利用者の決定（2026-12-07）

- **B の #3 `FiniteGL.StableSubspace` は、Mathlib の `Module.End.invtSubmodule` に合わせる（やる）。** 自前の定義をやめて、Mathlib の定義で述べ直す。橋渡し（自前の名前を、Mathlib の定義の別名として残す形）を、最終形にしない（途中の段で置くのは、よい）。
  - 進め方（B。DVR の時と同じ、段に分ける）：(1) 使い手の一覧（4 ファイル：HallAlgebra、CuspidalFunctions、Shintani/LabelCharacters、GoodTwists/Denominators/HeckeStrings。宣言の数と、`StableSubspace` を型に持つ宣言）と、型の作りの差（自前は、部分加群の部分型の abbrev。Mathlib は、sublattice の元）で、書き換えが要る所を、先に報告に（署名の前後を、代表の三つで）。(2) 文書役が見てから、切り替える。(3) 自前の定義と、それに付く補題を消す。Mathlib に在る補題と重なるものは、Mathlib の名前で。
  - 一人で作用する自己準同型でなく、群の作用で保たれる部分空間（すべての元で保たれる）として使っている所は、Mathlib の側の形（`⨅ g, invtSubmodule (ρ g)`、または表現の不変部分加群）のどれに当たるかを、報告に書く。合う形が Mathlib に無い時は、その旨を先に知らせる（その時は、もう一度、利用者に諮る）。
- **B の #9 `prod_zpow_eq_zpow_sum` は、残す**（Mathlib に、整数の冪の版が無い）。置き場所が、一般の補題のファイル（基礎の層）で、名前空間が `Finset` なら、そのまま。
- **D の #6 `ceilDiv` は、見送り**（証明の中の一か所。効き目が小さい）。

### B の「13:58-B 調査 #3 Mathlib の不変部分加群への切り替え」への返事：承認。切り替えてよい（2026-12-07。文書役。REPORT_B.md の表と、代表の三例を読んだ。Lean は動かしていない）

- **段 (2) に進む。** `FiniteGL.StableSubspace g`（`{W : Submodule k V // ∀ x ∈ W, g x ∈ W}`）を、Mathlib の `g.invtSubmodule` の元に替える。使い手は三つのファイル（HallAlgebra の型に出る 14 宣言、CuspidalFunctions の 2 宣言、LabelCharacters の証明の中の一か所）。`HeckeStrings` は、既に Mathlib の形なので、そのまま。
- 代表の三例（制限、商、逆像）の形で、よい：
  - 制限は `g.restrict (… W.property) : End k W.val`、商は `W.val.mapQ W.val g (…)`、逆像は、台が `U.val.comap p` の `g.invtSubmodule` の元。
  - **制限・商のためだけの別名（`endOnSub`・`endOnQuot`）は、残さない**（報告のとおり）。ただし、所属の条件の書き換え `g.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property` が、主張の中に何度も出て読めなくなる時は、「不変部分加群の元から、点ごとの条件を出す」補題が Mathlib に在るかを見て（`Module.End.invtSubmodule` の周り）、在れば、その名前を使う。無い時に、自前の短い補題を一つ置くのは、よい（その時は、報告に）。
  - 逆像を、不変部分束の元にする証明は、和の補題（`sum_comap`）と共用する（報告のとおり）。
- 群の作用で保たれる部分加群は、Mathlib の `Subrepresentation ρ`（`apply_mem_toSubmodule`）。使っている所が在れば、その形に。
- 済んだら、自前の `StableSubspace` と、それに付く補題（`fintypeStableSubspace` を含む。Mathlib の側の有限性の instance で足りるかを見る）を消す。前後の型の指紋の差（どの宣言の主張が変わったか）を、報告に。全体ビルド。

### C の「13:42-C 既存コードの改善候補」（9 件）と、「迷う」3 件への返事（2026-12-07。文書役。印 6 のソースで、九つの宣言と使い手を、調べの作業が読んだ。Lean は動かしていない。文書は、九つのどれも引いていない）

| # | 候補 | 返事 |
|---|---|---|
| 1 | `realFrameGram_eq_conjTranspose_mul`（`RealPlace.realFrameGram_eq` と同じ主張の別名） | 消して、使い手の一か所で、元の補題を直に呼ぶ |
| 2 | `conjTranspose_inclMatrix_mul_mul_inclMatrix` の証明を、Mathlib の補題の組み合わせに | **見送り**（主張は同じで、証明の三行を替えるだけ。効き目が小さい一か所。`ceilDiv` の時の利用者の決定と同じ扱い） |
| 3 | `hasCongruentLiftsWithSizeBound_last_quotient_of_close` の `_hx` | 外す |
| 4a | `norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection`（private）を公開に | **公開にする。** 文書が、一本の持ち上げの F_j の、ι での上界として引く主張（for-main/DOC_PREREAD_BACK_C_20261207.tsv）。D を取らない一般の主張 |
| 4b | `norm_padic_inv_chainNormQRatioFactor_le`（private）を公開に | **公開にする。** 鎖の F の、ι での上界を、公開の `norm_map_normalizedChainVolumeReciprocal_le` と合わせて、二つの補題で述べられる |
| 4c | `norm_prod_mul_le_prod_mul`・`posSemidef_prod_mul` を private に | する（使い手は同じファイルだけ）。`posSemidef_prod_mul`（シューアの積定理の、有限個の積の版）は、二つめの使い手が出たら、基礎の層へ公開で出す |
| 5 | `normalizedPairLiftAtLevel_apply_eq_sum_smul`（27 秒） | 先に計測（挙がっている三つの一手は、合わせて約 7 秒。残りの約 20 秒の内訳を `trace.profiler` で出してから、手を決める） |
| 6 | `edgePairingWeights_spec` の名前 | 名前は、いまは変えない（`_spec` は、この回の対象の外）。docstring（「対が存在する」→「与えた重みが満たす」）は、いま直す |
| 7 | `hasMatrixSize_sub_one_of_forall_stableProducts` の丸め（`9 + (4·5+12)ϱ + 4` を `99n` に） | **署名の案を先に。** 案のままだと、丸めが、一つ上の途中の定理に移るだけ。二つの定理とも、丸めない指数（か、名前の付いた量）を返す形にし、`99n` が下流のどこまで伝わっているか（`10n·99n` など）を書いてから、最初に丸める場所を決める。定数 `5`・`12` が何の量かを、docstring に |

- 公開・非公開を変えるもの（4a・4b・4c）と、公開の宣言を消すもの（1）は、下流の作り直しを起こすので、区切りで一度にまとめて入れる。
- **「迷う」3 件**：`Exchange.targetDetIndex`・`Exchange.targetPositiveColumnCounts` は、残す（通った署名が使う。次の印で、使い手を確かめる）。`ClassField.CriticalPair.norm_padic_testFormReciprocalAtLevel_le` は、残す（文書が引いている。D の `VacuumPointReciprocalAtPrime.lean` から直に呼ぶ差分は、持ち主の D に回す）。

### D の「13:55-D 調査 3・4」の署名への返事／F の valRingCp の二段めの進め方（2026-12-07。文書役。REPORT_D.md の二つの署名を読んだ。Lean は動かしていない）

- **D の調査 3（第一因子の二つの評価で共有する設定）：案のとおり実装する。**
  - `AdmissibleData.twistNorm_mul_M_sq_mem_twistModulus`（法への所属。一般の補題の一行の当てはめ）と、略記 `AdmissibleData.firstFactorPositiveColumnEquiv`（列の番号付け。一般の `Exchange.positiveColumnEquiv` に、データの引数を入れたもの）。
  - 置き場所は、**出口の側**（`MainProof/LowerBound` の、第一因子の評価のファイルの近く）。`MainProof/Data` には置かない。どちらも、有限素点の評価と無限素点の評価の、二か所以上で使うこと（一か所でしか使わなければ、その場に書く）。略記は、出口のファイルだけ、の決まりの範囲。
- **D の調査 4（馴分岐の生成元と、その共役）：案のとおり実装する。** `tameGenerator_mem_splitSubgroup`（private の補題）と `conjugateTameGenerator`（private の定義）。同じファイルの三つの証明で共用する。関係式を得る方向と、コサイクルを作る方向の両方で、同じ元を使う形になる。
- D の調査 1・2（主水準の持ち上げのヘッケ多項式、カップ格子）は、返事のとおりに実装済み、と読んだ。
- **F の `valRingCp` → `PadicComplexInt` の二段め（使い手の切り替え）**：監視の案のとおり、**F が、一つのコミットで替える**（この波に限り、E の持ち場のファイルに F が触る。その間、E は、その 51 か所のファイルに触らない）。DVR の時と同じく、`diff_ignoring.py` で、束縛子と名前の置き換えのほかに、主張が変わった宣言が無いかを確かめて、残りを一覧にする。橋二つ（`valRingCp` と `OC` の間）は、最終段で外す。

### Mathlib の linter：どれを直して、常に掛けるか（2026-12-07。利用者の決定。E の調べ「13:54-E」＝for-main/layout/LINT_SURVEY_9dd994419.tsv を見て）

**一つめの組：直して、常に掛ける。**
- 対象：`#lint` の `unusedArguments`（372 宣言・430 引数）と `simpNF`（11）、ビルドの時の `unusedFintypeInType`（431）・`unusedDecidableInType`（292）。合わせて約 1,100 件。
- 直し方：**使っていない引数・束縛子を、主張から外す**（code-quality.md 3 章「仮定は、証明が使う分だけ」）。名前を `_` にして黙らせない。`@[nolint]`・`set_option linter.… false` で切らない。`variable` から入る束縛子は、`omit … in` でなく、できれば `variable` の範囲を分ける（使う宣言だけが束縛子を持つように）。外すと、定理の型が変わるので、使い手の引数も直す。
- 例外（外さないもの）：構造体の欄・instance の引数で、型の形を揃えるために要るもの、型の検査のために要る幽霊の引数。その時は、宣言ごとに理由を書いて、報告に一覧（数を、少なく保つ）。
- 進め方：**層ごとの波**（監視が配る。一つの層は、一つのレーン。下の層から：Foundations 14 → NumberTheory 8 → Representations 25 → AutomorphicTheory 106 → GaloisRepresentations 58 → KeyTheorems 160 → MainProof 1。`unusedFintype`・`unusedDecidable` も、同じ波で）。下の層で主張が変わると、上の層の使い手が変わるので、下から。波ごとに、前後の型の指紋の差（主張が変わった宣言の一覧）を、報告に。**文書が引く宣言**（study/notes の `\lean{…}`）の主張が変わったものは、別に一覧にする（文書役が、文書を直す）。
- 全部の層が済んだら、監視が、lakefile に、この四つを on にする設定を足す（`#lint` の二つは、環境の検査のジョブとして、印を付ける手順に足す）。Mathlib の設定を一式で入れない（Batteries の二つの linter が切れるため）。採る項目だけを足す。
- 時機：速度の直しと、いま進んでいる波（Unused、valRingCp、StableSubspace）の、区切りで。

**二つめの組**
- `docBlame`（説明文の無い公開の定義。35）：**いま直す**（軽い）。説明文は、その定義が何であるかを、一文で（由来・使い道でなく、中身。code-quality.md の説明文の決まり）。持ち主が、速度の直しの合間に。
- `flexible`（引数の無い simp の結果に、後の手が依存。536）と `style.show`（196）：一つめの組が済んでから、数を見て、利用者に諮る。

**保留・合わない**
- 行の長さ（13,518）・ファイルの長さ：体裁は、最後にまとめて。ファイルの分け方は、数学のまとまりで決める。
- Mathlib の著作権のヘッダ、Mathlib 固有のスクリプトの検査：このプロジェクトには当てない。
- `defsWithUnderscore`（37）：名前の直しの回の候補に足す。

### C の「14:52-C-7 相対位置の指数の署名案」への返事：承認（2026-12-07。文書役。REPORT_C.md の定義と二つの署名、伝わり方の表を読んだ。Lean は動かしていない）

- **案のとおり実装する。** 丸めない指数に名前を付ける：`relativePositionSizeExponent 𝔰 := 9 + (4 * 5 + 12) * 𝔰.ϱ + 4`（定数の意味が、説明文に在る：9＝最後の商の大きさ、5＝短い双対の大きさ、12＝商の段の固定の費用、4＝長さから行列の成分へ）。二つの定理（`hasMatrixSize_sub_one_of_forall_stableProducts`、`hasMatrixSize_sub_one_of_stableProducts`）は、どちらも、この指数を返す。
- 伝わり方の表のとおり、`99 * n` を、二つの位置の評価と、その使い手に残さず、**実の場所は、球の指数と作用素ノルムの計算まで、有限の場所は、分母を払う元まで、指数 `e` のまま渡し、既に在る殻の条件・体積の評価の予算（`b ^ (700 * n * r)` など）と比べる所で、初めて丸める**。
- 実装で見る所：(1) 固定の費用 `12 = 3 + 1 + 6 + 2` の内訳も、説明文に書く（報告に在る四つ）。(2) 丸める境界の不等式（`relativePositionSizeExponent 𝔰 ≤ 99 * 𝔰.n` に当たるもの）は、一つの補題にして、丸める所だけで使う。(3) `hasMatrixSize_of_nearTranslate` の `99 * n^2`（別の床の因子）は、今回は、そのまま（報告のとおり）。同じ形の丸めなら、次の候補として、報告に一行。
- #5（`normalizedPairLiftAtLevel_apply_eq_sum_smul`。21.7 秒のうち、elaboration が約 15 秒）は、計測の結果のとおり、いまは、ソースを維持でよい。主張の型付けに時間が掛かっているなら、主張の中の長い式に名前を付ける（定義に出す）と、縮む見込みが在る。急がない。

### F の「valRingCp の二段めの中断」への返事：先に原因を絞る（2026-12-07。文書役。監視の要約で読んだ。Lean は動かしていない）

- **DVR の時と同じく、先に原因を絞る**（監視の候補の (a)）。F の言う次の一手（`norm_jet_minorProd_le_of_charges_factorialLoss` の 285 行の `norm_jet_columnDetProd_subst i' w g y ϖ F` の適用を、引数と結果の型を明示した小さな試しにして、どの照合が重いかを見る）で、よい。見る所：
  - 適用する補題の主張の中の、どの項（環、部分環への所属、ノルム、係数の型）が、`valRingCp` と `PadicComplexInt` の、**定義を開いての照合**になっているか。`set_option trace.Meta.isDefEq true`（その宣言だけ）か、`trace.profiler` の、isDefEq の内訳で。
  - 重いのが、(i) 環そのものの照合（台の集合が、定義として等しくない）か、(ii) その上の構造（`Algebra`・`Module`・ノルムの instance）の照合か。(ii) なら、instance の経路が二通り在って、それが定義として等しいことを Lean が確かめている。
- **原因が分かった後**：
  - 所属の述語（`x ∈ valRingCp` ↔ `‖x‖ ≤ 1` ↔ `x ∈ PadicComplexInt`）の照合なら、**先に、補題で書き換えてから当てる**（候補の (b)）。その定理の周りだけでなく、同じ形の適用が、ほかの使い手にも在るはずなので、「所属を、ノルムの条件に直す」補題を一つ決めて、切り替えの時に、一様に使う。
  - instance の経路の照合なら、使い手の側で、型（係数の環）を、`PadicComplexInt` の側の形で、先に固定する（`show`・型の注釈）。それで足りなければ、経路が一つになるように、片方の instance を、補題・定義にして、要る所で渡す。
  - **`valRingCp` を irreducible にして開かせない形は、採らない**（監視の見方のとおり。橋を残すことになる）。上限は上げない。
- 切り替えた 46 ファイルの差分は、取っておく（原因が分かれば、残りの 38 と一緒に、続きから）。`MinorJetDivisibility` のように、**切り替えの前後で、一つのモジュールの時間が大きく変わる所**（5.1 → 279 秒）が、ほかにも無いかを、切り替えた 46 の、前後の時間の比べで見る（時間切れにならなくても、遅くなっている所は、同じ原因）。
- E の待ちを解くのは、そのとおりでよい。

### 文書から見つけた Lean の直し（34 件のうち 32 件を依頼。2026-12-07。利用者の了承。一件ずつの中身は for-main/LEAN_CANDIDATES_FROM_DOC.md（番号は、その表の #）。文書を Lean に合わせる中で、文書の元の形の方が、数学として自然だった所）

**進め方**：監視が、持ち主に配る。**どれも、署名の案を先に**（報告に proposal。文書役が見る）。主張が変わるもの・公開にするものは、区切りで、まとめて入れる。linter の波（使っていない仮定を外す）と重なるものは、そちらで片付けてよい。急がない（速度・linter・Mathlib の後でよい）が、手の空いたレーンから。済んだら、文書役が、文書の解釈（「この形の宣言は、いまの Lean に無い」と断ってある所）を、定理の環境に上げる。

**ア. 文書では中心の主張なのに、非公開か、証明の中の一段 → 公開の定理にする（名前は、主張の数学で）**
- #2 整な格子の座標が、余長のノルム 1 で取れる（「ふつう」と「残り」の二つの定理を、仮定の無い一つに）。#3 素数ごとの加群の上での、合成持ち上げの割り切れ方（`compositeLift_gauge_onLocalSourceModule`。`primeKind_partition` で分ける形に）。#19 その、元についての形（定理 A(b) の芯）。#23 図形の比べの損の、芯の補題。
- #9 利得の和の等式（`two_mul_sum_gainAtPrime_mul_log`）。#15 類の数の因子 K_cl と slack の上界ほか。
- #11 シーソーの「支え」（ほどいた段の関数が 0 でなければ、格子の包含。いまは `standardSeesawPairing_eq_weightedCutSum` の証明の中）。#12 頂上の補題（`integral_mul_star_eq_topRestrictionCoefficient_mul_inner`）。
- #24 源と目標の次元の評価。#25 目標の次元の下界（`finrank_targetForm_ne_zero` を、その系に）。
- #32 すべてのひねりでの Θ_ψ の単射性。#33 リベの方法：生成元から、分母を払う作用素を出す定理。

**イ. 同じ条件を、連言で繰り返している → 述語にする**
- #1 **素数の四つの種類に、名前を付ける**（四つの述語。段の定理・損の等式・覆う補題・和の補題の仮定を、その名前で）。#22 段の定理の仮定も、同じ述語で。
- #10 許される係数（`IsAdmissibleCoeffs (weightedChainTranslations … ∩ translationsSupportedOn …)` の連言）を、D を取らない一つの述語に。
- #29 表現のユニタリ性（`∀ s x y, ⟪ρ s x, ρ s y⟫ = ⟪x, y⟫` の繰り返し。Mathlib に同じ述語が在れば、それを）。
- #34 良いひねりの、比の条件と分母の条件（文書の (1)(2) が、二つの名前に一対一に対応するように）。#35 良いひねりの側の、費用の種類（素数は、種類で分けて評価）。

**ウ. 途中の定理で、丸めている → 丸めない形を返し、主不等式で一度だけ丸める**
- #8 `Gain − Ĝain ≤ u + b`（公開の補題に。いまは証明の中の一段）。#26 定理 B の当てはめ（結論を、丸めない不足に。4/b² への丸めは、主不等式の側へ）。#28 二次モーメント・ほぼ等長の誤差（`9b^{-40}` → `b^{-12}` などの丸めを、出口へ）。#36 素数の和の、`5fa/m ≤ 5fa`。

**エ. 一つの主張が二つの宣言に／同じ量に二つの定義 → 一つに**
- #14 定理 A(a)（段の定理と、exp/log の書き換えだけの出口）。#18 合成持ち上げの誤差など（一般の定義と、`AdmissibleData.*` の略記。略記は、出口のファイルだけ）。#27 ポアンカレ写像の二つの正規化（`𝒫_s` と `s𝔭`）。

**オ. 定義の形**
- #7 **正規化した逆体積 F に、名前の付いた定義を置き、(H1) 等式・(H2) 無限素点・(H3) 有限素点を、別々の定理に。** #6 尺度を掛けた核に名前（二か所以上で使うなら）。#21 `gammaPrime` を、級数の形で書いた等式の補題。
- **見送り**：#5（c_q を極限で特徴づける定理）、#17（上限ノルムの定義）。

**カ.** #16 使い手の無い補題を、消すか `src/Unused/` へ。

**主張の形そのもの（三つ。主不等式の筋に関わる。署名の案を、特に丁寧に）**
- **#30 定理 C を、共体積の形に。** 共体積と、指数を仮定に取り、main の下界を結論にする定理を立て、いまの出口 `mul_totalRemainder_le_of_short_target_family`（短さの仮定に main − m·rem + 2 Gain + ε、指数の和に −n·Ĝain + δ）を、その系にする。「格子の一般の定理」と「体積の側の出口」を分ける。芯は、いまの `neg_le_covolume_add_index_of_product_formula`。
- **#20 定理 A(b) の結論から κ を外す。** `exists_targetMinorCoordinates_projectedPoincare` は「κ が在る」と言い、その上限の対数を使うが、主不等式は、κ を上界でしか使わない。結論を、直に、座標の小行列式のノルムの上界（指数 `#𝔱·err_p·dim − n·g_p`）にする。
- **#13 シーソーの、形式の等式。** 内積を取った対の形（`standardSeesawPairing_…`）から、内積の非退化性で、形式の等式 `Θ_ψ(𝒫φ) = c₀·res(θ_ψ(Φ_ψ)φ)` に直した補題を置き、`seesaw_identity` は、それを使う。

### F の「F-15:45 Mathlib と重なる解析四件の続案」と、「valRingCp 二段めの原因と計測」への返事（2026-12-07。四件は、利用者の決定。文書役が REPORT_F.md の二つの節を読んだ。Lean は動かしていない）

**解析の四件：四つとも、F の案のとおり。**
1. `ClassField.exists_isPrimitive_changeLevel_eq` → **Mathlib に合わせる。** 使い手の三か所（`ZeroSymmetry`、`CharacterSums`、`QuadraticTwist`）で、`χ.conductor` と `χ.primitiveCharacter` を直に使い（`conductor_dvd_level`、`conductor_ne_zero`、`primitiveCharacter_isPrimitive`、`changeLevel_primitiveCharacter`）、自前の補題を消す。`QuadraticTwist` の、`choose` で取っていた族は、`M ξ = ξ.conductor`、`ψ ξ = ξ.primitiveCharacter` と、式で決まる形にする。
2. `ClassField.laplace_pow`（複素数の係数。`re s > 0`）→ **残す**（Mathlib に在るのは、係数が正の実数の版だけ）。名前空間は、波 6 の決定のとおり（解析の層）。
3. `integrableOn_and_integral_pow_mul_exp_neg_mul` → **同じファイルで private にする**（証明は、既に Mathlib の定理。自然数の冪と階乗の形を、`LaplaceWindows` の三か所で共有するための補助）。
4. `ClassField.LSeriesHasSum_mul_vonMangoldt` → **公開の主張は、いまの形で保つ。証明を、Mathlib の定理（L'/L まで）と、補正の等式に分ける。** 補正の等式 `logDeriv (entireL χ) s = logDeriv χ.LFunction s + (if χ = 1 then 1 else 0) / (s - 1)`（`re s > 1`）は、数学として名前の付く主張なので、**公開の補題**にする（名前は、主張から。例：`DirichletCharacter.logDeriv_entireL_eq_logDeriv_LFunction_add`）。仮定（`re s > 1` か、もっと弱く書けるか）を、署名に明示する。

**valRingCp の二段め：その直しで、残りの 38 ファイルに進んでよい。**
- 原因（`↑(p ^ w)` と `(↑p) ^ w` の、型の変換の形の違いを、定義を開いて照合していた）と、直し（`Nat.cast_pow` で形を揃える。係数の型を、先に `PadicComplexInt p` と明示する。ノルムの条件から所属を示す所は、既に在る `PadicComplexInt.mem_iff_norm_le_one` に揃える）は、よい。上限を上げていないこと、46 モジュールの前後の時間で、3 秒を超える増加が 0 であることも、確かめてある。
- 残りの切り替えでも、**自然数から係数の環への変換を伴う適用**は、同じ形になる。切り替えの時に、一様に、同じ直し方を使う（その場その場で、別の書き方をしない）。
- 済んだら、`diff_ignoring.py` で、置き換えのほかに、主張が変わった宣言が無いかを確かめ、モジュールの時間の、前後の比べを、84 ファイルの全部で出す。その後、三段め（自前の `valRingCp` と、橋二つを消す）。

### A の「16:07-A-文書 #8」「#9」への返事：承認（2026-12-07。文書役。監視の要約で読んだ。Lean は動かしていない。#11 以降は、まとめて見る）

- **#9**：`ThetaFunction.two_mul_sum_gainAtPrime_mul_log` を、同じ名前・同じ型で、公開にする。案のとおり。
- **#8**：`Gain − Ĝain ≤ u + b` を、`AdmissibleData.gain_sum_sub_roundedGain_sum_le` として公開にする（いまの証明の中の `h_gain` と同じ式。仮定の追加なし）。案のとおり。置き場所は、出口の側（主不等式の、長さの誤差のファイル）。主不等式（`star_inequality`）の証明は、この補題を呼ぶ形にする（同じ式を、二か所に書かない）。
- 文書の側は、印に入ったら、4 章の解釈 int:MI-gain と、組み立ての段 (6) で、この二つを引く。
- **文書からの直し（#N）の署名の案は、これから、まとめて見る**（監視が、for-main/REPORT_*.md の写しを 10 分ごとに更新する、とのこと。頭の proposal の行を、こちらの区切りで読んで、節を立てて返す）。

### A の署名の案 11 件（文書からの直し）への返事（2026-12-07 17:3x、文書役）

根拠は `study/private/par/for-main/REVIEW_A_doc_signatures_20261207.md`（調べの作業が、依頼・決まり・snap-20261207-7 のソースと照らした。読んだだけで、Lean は動かしていない。型が通ることは、A の確かめに頼る）。戻すものは無い。

| # | 判定 | 直す点 |
|---|---|---|
| 10 | 直して通す | 依頼に在る一般の側の二か所（`expandGluedChainDatum_spec_of_support_and_rank`、`ProjectedPoincareNorm`）も、同じ述語で書く。台の集合は `placesDividing` に揃える |
| 11 | 直して通す | 古い `hasLatticeBounds_of_shift_and_not_splits` の使い手は一か所なので、新しい補題にまとめる（公開の補題を二つ並べない）。`value`／`h_ne`／`h_vanish` は `h_not_splits` と同じ中身 |
| 12 | 通す | 体裁だけ：束縛をコロンの前に、`_hF` を `hF` に |
| 13 | 直して通す | 形はよい（c₀ が ϑ・φ によらない式 `seesawRealFactor` で、強い形）。右辺は、開いた `weightedCutSum` でなく `seesawDatum`（一般の側の新しい hPeriod と同じ書き方）で書き、名前も合わせる。一般の `seesaw_identity` が内積を使わなくなるなら、`H` の型クラスを弱める |
| 14 | 通す | 出口が重くなるなら、段の定理を private の補題として残す（先に時間を測る） |
| 15 | 直して通す | `standardLogBudget` は使い道の名前。右辺 `32*(f*a*logB)` を言う名前に |
| 18 | 通す | 同名の組（一般の定義と、出口の略記）は残ってよい。文書は名前空間つきで引く |
| 24 | 直して通す | 主張の中の `let` をやめて直に書く。群の位数は `Nat.card` に揃える |
| 25 | 直して通す | `b⁻⁸` は丸めた量。データの補題は、捨てる割合のまま（丸めない形）で述べる。空間 W と目標の同一視の段の署名を足す |
| 26 | 通す | — |
| 27 | 直して通す | 同じ式が一般の定理の `himage` にも在るので、定義は D を取らない形で一般の側に置く。依頼の動機（`himage`／`projected` を消す）は、まだ残る。案が在れば、別に出す |

実装は、いまの順（速度・linter・Mathlib の後）でよい。急がない。

### D の piMBar の案と、E のファイルの分割案への返事（2026-12-07 18:3x、文書役）

根拠は `study/private/par/for-main/REVIEW_D_piMBar_E_split_20261207.md`（調べの作業が、snap-20261207-7 のソースを読んだ。Lean は動かしていない）。

**D「15:24-D-調査-piMBar」：直して通す。**
- 二か所（`IntegralLValueMeasure` の 30 行め、`RegularFamilyExistence/ProjectionBounds` の 234 行め）の四行は、同じ。ほかに、同じ事実の示し方が二つ在る（`NormalizedChainVolume` の 357 行めの `isSharpnessLevel_piMBar.coe_ne_zero`、`OrdinaryPrimeStandardBounds` の 143 行めが `D.piMBar_ne_zero` の本文を示し直している所）。
- D を取らない一般の補題は立てない（中身は Mathlib の `RingOfIntegers.coe_eq_zero_iff` と `ZeroMemClass.coe_eq_zero` で足りる）。データの補題 `piMBar_coe_ne_zero : (D.piMBar : ℂ) ≠ 0` を、`Data/ChosenPlaces.lean` の `piMBar_ne_zero` の後ろに置き、使い手の四か所を、これと `D.piMBar_ne_zero` に揃える。本文は、Mathlib の二つの補題で一行になるなら、それで（型は、確かめていない）。
- `piN` も、整数環の中の `≠ 0` を示す同じ一行が三か所に在る。別件として：整数環の版 `piN_ne_zero` を Data に置き、いまの体の版は `piN_coe_ne_zero` に改名。

**E「09:58-E-1000行超のファイルの分割案」（8 ファイル）。** 共通：前の部分が後ろを使う辺は 0、private を公開にする必要は無い、行数は印 7 と合う。元のモジュール名をどの部分に残すか、importer の import の付け直しは、実装の報告に書いてほしい。

| ファイル | 判定 | 直す点 |
|---|---|---|
| Cuspidality | 通す | — |
| GLn/Dual | 通す | 切る行 1039 → 1040 |
| EdgePairs/Evaluation | 直して通す | 二つの構造（699–767）と二つの組み立て（1000–1103）を一つのファイルに。`zeroTerm_hom_omega` は GradeZeroSplitting へ |
| EdgePairs/NeighbourLattice | 直して通す | 水準 N の剰余の補題（618–749。使い手は第三の部分だけ）を Cosets へ。C の持ち場なら、C に確かめる |
| LagrangianZeroTerms | 通す | — |
| DescentVanishing | 通す | 名前 `BlockPeriods` が、別の主題の既存のファイルと重なる。改名 |
| AdelicRepresentation | 直して通す | 五つでなく三つに：局所作用素は作用の側へ、θ 関数の法則は ThetaFunctionalOfSpace へ |
| FiniteMultiplier | 直して通す | `GaussSumSign` は、このファイルで使われていない。唯一の使い手 FiniteCocycle（か、一般の場所）へ。第三の部分の名前は `SaturatingMatrices` |

時機は、linter の波の区切りで（同じファイルを二つの作業で触らない）。

### A と F の、1,000 行を超えるファイルの切り方の案（41 件）への返事（2026-12-07 20:5x、文書役）

根拠は `study/private/par/for-main/REVIEW_AF_split_20261207.md`（調べの作業が、grh-view（3d06da68d）の 41 ファイル全部で、案の範囲ごとに宣言を割り振り、逆向きの参照と private のまたぎを字句で照らした。Lean は動かしていない。「逆向き 0」は、申告と合う）。**通す 28、直して通す 13、戻す 0**（A：18・7・0、F：10・6・0）。

**全件に付ける条件**
- 元のモジュールを、分割先を import し直すだけの入口として残さない（code-quality「直に import する」）。部分の一つが元の名前を引き継ぎ、importer は、使う部分を直に import する。
- 行の範囲は、実施する時の版で取り直す。
- 名前は、リポジトリ全体で読み違えない名前に。汎用の語（`Definitions`、`Assembly`、`Applications`）と、二つの主題を `And` でつないだ名前は避ける。

**直して通すもの**

| レーン | ファイル | 直す点 |
|---|---|---|
| A | Theorem（A2） | 二つめの名前 `AlgebraicallyClosedFieldExtension` は場面の名前。主張の名前に |
| A | ReciprocityComponentBounds（A4） | 案のままだと 1,078 行のファイルが残る。531 行の `##` で切り、private の補題四つを公開にして、三つに |
| A | FamilyFromPoints（A6） | `ThetaFamilyAssembly` を、元の名前に戻す |
| A | LineBundles（A13） | `LineBundleDefinitions` を、元の名前 `LineBundles` に |
| A | Etale/Basic（A18） | `CohomologyDefinitions` を、見出しの数学から（例 `CohomologyAsExt`）。五つに切るのは通す |
| A | Ainf（A19） | `ThetaKernel` は、テータ持ち上げの核と読み違える。`AinfThetaKernel` など |
| A | TorsionTheories（A22） | 五つを三つに。486–1027 行が、元の名前を引き継ぐ |
| F | ArtinMap | 一つめの中身は大域の Artin 写像なのに、名前が `LocalReciprocityData`。名前を直し、ノルムの部分は構成に入れて、四つに |
| F | FirstMinimumShortBases | `Applications` は使い道の名前。直交和の部分は `FirstMinimumBounds` へ、残りを `EffectiveAdelicApproximation` など |
| F | FloorGroups | 四つめの名前を、中身の主役（Bessel 部分群）から |
| F | TiedTraces | 見出しが二つ、節が三つなので、五つを三つに |
| F | RealPlaceGauge | `Assembly` を、元の名前 `RealPlaceGauge` に戻す |
| F | HallAlgebra | 五つを三つに（Hall 代数／ブロック平均／随伴） |

ほかの 28 件は、案のとおり。気付き：F の `ParabolicThetaPeriods` は通すが、同じフォルダの `ParabolicThetaTerms` と主題が重なる（切る時に、境目を見てほしい）。時機は、linter の波の区切りで（同じファイルを、二つの作業で触らない）。

### D の署名の案 6 件（文書からの直し #7・#30・#32・#33・#34・#35）への返事（2026-12-07 21:1x、文書役）

根拠は `study/private/par/for-main/REVIEW_D_doc_signatures_20261207.md`（調べの作業が、grh-view（3d06da68d）で確かめた。#30・#32・#33 は証明まで、#7・#34 は型まで通した。確かめ用のファイルは scratchpad/reviewD/）。**通す 2、直して通す 4、戻す 0。**

| # | 判定 | 直す点 |
|---|---|---|
| 30 | 直して通す | 名前だけ。案の `mainAmount_mul_dim_le_of_targetCovolume` は、左辺の dim·(main − 誤差) を言っていない（例：`targetDim_mul_mainAmount_sub_le_of_covolumeLe`）。新しい定理は証明まで通り、いまの定理は系として出る。丸めは無い。入れると、一般の `mul_remainder_le_of_short_family` の使い手が無くなる見込み：消すか、D を取らない共体積の形に替えるかは、実装の時に決めて、報告に |
| 7 | 直して通す | (1) 三つの補題の分け方を、一般の補題と文書の 17 章に合わせる：等式／（F(1) ≠ 0 ∧ 無限素点の上界）／有限素点の上界。案の第一の補題は、等式に要らない仮定（真空の積分 ≠ 0）を取っている。(2) 等式には、private の `normalizedChainVolumeReciprocal_mul_normDet_sq_eq` を公開にする。定義の式は、一般の出口の中の f と一致 |
| 32 | 通す | — |
| 33 | 直して通す | `classAut_dvd` を、K = stdLevel の形に弱める（新しい定理が使うのは、その場合だけ。弱めた形で、証明まで通る）。零空間の場合分けは要らない |
| 34 | 通す | — |
| 35 | 直して通す | (1) 述語は D を取っているが、中身は、どれも p ∣ a。**D を取らない形に**。S_R だけは、割る整数が p によるので、i(p) で二つに分ける。(2) 名前は、使い道でなく、割る整数で付ける。(3) 種類ごとの上界の補題は、一般の層に置き、既存の和の補題の証明を、それで組み直す。文書の六つの集合とは一対一。集合は重なってよい（案のとおり）。**五つを Mathlib の `Nat.primeFactors a` で書くかは、利用者に確かめている**（Mathlib と重なる定義は、一件ずつ相談の決まり）。返事が出るまで、(1)〜(3) のうち、D を外す所から進めてよい |

確かめの時の注意（全レーンに）：`lake env lean <ファイル>` だけでは、lakefile の `maxSynthPendingDepth = 3` が効かず、いまの元のファイルも型エラーになる。`-DmaxSynthPendingDepth=3 -DautoImplicit=false -DmaxHeartbeats=4000000 --tstack=400000` を付ける。

### 文書から見つけた Lean の直し・その 2（2026-12-07 夜。文書の重複の直しと、第二部を証明の章にする直しで見つかったもの）（文書役）

利用者の指示で、依頼にする。進め方は、その 1（#1〜#36）と同じ：**先に署名の案（型検査まで）を報告に出し、文書役が見てから実装**。急がない（linter の波と、ファイルを切る作業の区切りで）。番号は、候補の表 `study/private/par/for-main/LEAN_CANDIDATES_FROM_DOC.md` の続き。レーンの割り当ては案（監視が、持ち場で配り直してよい）。場所は、印 snap-20261207-7 のもの。

**ア．文書が定理・補題として引いているのに、private のもの（公開にする。主張は変えない）**

| # | 宣言（場所） | 文書での扱い | 案のレーン |
|---|---|---|---|
| 40 | `MainProof/Endgame/OneSidedBound.lean` の四つ：`AdmissibleData.primeRemainder_le`（データごとの片側の上界）と、整数の点での評価、片側の評価、法が 1680 の倍数の時の非消滅 | 3 章の系・命題・定理（cor:Rx、prop:int、thm:onesided、thm:goal）。外から引けるのは、最後の定理だけ | A |
| 41 | `compositeLift_gauge_onLocalSourceModule`（`ProjectedPoincareMinorCoordinates.lean:160` の近く） | 15 章、局所の加群の解釈の (3) の根拠 | E |
| 42 | `exists_inner_chain_eq_of_rallis`（ラリスの内積公式の鎖の形）。`normalizedChainVolumeReciprocal_mul_normDet_sq_eq` は、#7 の返事のとおり | 17 章の定理（thm:C-rallis）と、等式 (i) の補題 | D |
| 43 | 定理 C の入口の二つの誤差の定義 `chainVolumeArchLogError`、`chainVolumeFiniteLogError` | 12 章の定理 C の証明が、この二つの名前で段を書いている（文書の Err、A） | D |
| 44 | 補助の形式が張る定理の本体 `span_auxiliaryForms_of_pathData`（公開の定理は四行で、γ(1) = 1 が private の段にだけ在る）。公開の補題にして、γ(1) = 1 も結論に | 19 章 | D か B |

**イ．文書に在って、Lean に宣言が無いもの（足す）**

| # | 足すもの | 文書の所 | 案のレーン |
|---|---|---|---|
| 45 | 利得の和 Gain、Ĝain を、名前の付いた定義に（いまは `star_inequality` の証明の中の `let`）。D を取らない一般の形と、出口の略記 | 6 章の記号の約束、8・12 章の組み立て | A |
| 46 | 等式 `(1/f) Σ_{τ ∈ Φ} s_fin(a, τ) = s_main + (a/f) Σ_{τ′ ∈ Φ} R_{d,1}(a / w(τ′))`（s_main が、Φ 全体での平均の主項であること。いまは、Φ_a での和の等式 `card_mul_weightedLogMean_of_two_values`（private）だけ）。一般の形（D を取らない）で | 3 章の解釈「s_main は、平均の主項」、10 章の注意。「書き手の計算」と断っている | F |
| 47 | 和の補題（補助の形式）の、データでの当てはめ（b_γ = 2m²t·x_1）の公開の宣言 | 19 章 | D か B |
| 48 | 六つの種類の述語（#35）に続けて：「六つのどれにも入らない素数では、c_p = (1 + 2t)·2^{-p}」の補題 | 7 章の (H3) の注、18 章の素数の種類 | D |
| 49 | 六つの欄（y・z・F × 無限・有限）を一つにした主張：F の二つの上界を、**無限素点と有限素点に分けて**受け取る、格子の定理の入口の形（訂正：はじめ「素点の種類で分けて」と書いたが、素数の四つの種類のことではない。返事の節を参照）（いまは、F の和の補題 `chainReciprocalLogBound_add_sum_le_of_level_and_weights` と、格子の定理の二つに分かれている） | 8 章「何が消えて、何が残るか」の表 | A（#30 の後。D と相談） |

**ウ．形を直すもの**

| # | 直すもの | 理由 | 案のレーン |
|---|---|---|---|
| 50 | 素数についての和の補題 `AdmissibleData.sum_allowedLoss_mul_log_le_errorUnit`（`MainProof/Data/PrimeLosses.lean:1079` の近く）を、丸めない結論に（#36 と同じ趣旨。証明を読んで確かめた：5fa/m ≤ 5fa と丸めて 57fa にしてから u と比べている。調和級数で抑えるので log x_1 一つ分大きい）。u に丸めるのは、主不等式の側で一度 | 決まり「丸めるのは主不等式で一度だけ」。文書は、丸めない形を主に書いた | E |
| 51 | 格子の定理 `mul_remainder_le_of_short_family` と、芯の補題 `neg_le_covolume_add_index_of_product_formula` で、変数 `A` と `δ` が、同じ字で別の意味（`NormalizedGramProductFormula.lean`、`ShortFamilyBound…`）。片方の字を替える（文書は、補題の側を α、δ′ にした） | 読み違える | F |
| 52 | 一般の出口 `exists_normalizedChainVolumeReciprocal_of_rallis` の仮定が約 40 個。鎖のグラムの材料（`IsTriangle`、`HasSquareModuli`、`HasRallisFirstArrowSums`、`HasRallisTerminalLevel`、h_inner）は、等式 (i) にしか効かない：一つの構造に束ねる。比較作用素の族の欄 `base_ne_zero` は、出口で使われていない：外せるか | 主張が読める | D（#7 と一緒に） |
| 53 | ベッセル群の定義が二つ（`Grading.besselGroup` と `Shape.Form.besselS`）。同じものなら、一つに。別のものなら、つなぐ補題か、名前で区別 | 文書が、名前と記号を一つに揃えられない | C |
| 54 | 例外の素数の損 `exceptionalPrimeLoss` を、利得の側と払い戻しの側の二つに分ける | 15 章の、例外の素数の勘定の解釈 | E |

見送り（記録だけ）：データの構造体を段ごとに束ねる（#37。効き目が小さい）。「ι ごとの良いひねり」と族の形の同値の補題（文書は ι ごとの形だけで書くことにした）。

### A の署名の案（文書 #40・#45・#49）への返事（2026-12-07 22:4x、文書役）

根拠は `study/private/par/for-main/REVIEW_A_doc_signatures2_20261207.md`（調べの作業が、grh-view で、三つとも Lean を通して確かめた）。**直して通す 2、戻す 1。**

| # | 判定 | 直す点 |
|---|---|---|
| 40 | 直して通す | 四つとも、型も場所も変えずに公開にできる（ファイル全体が通った。主張は、文書の四つの環境と一致）。直すのは名前の一つだけ：`AdmissibleData.primeRemainder_le` は左辺しか言っていない。右辺の形を名前に入れる。D を取るのは、この一つだけで（主不等式の当てはめ）、そのままでよい |
| 45 | 直して通す | 式は、`let` と文書に一致（rfl で確かめた）。(1) 一般の `gainLogSum` は、重み w が任意なので、「利得」は使い道の名前になる。式から名前を付ける（例 `weightedLogSum`）。出口の略記の側が Gain の名前を持てば足りる。(2) 展開した同じ和が、五か所に残る：`star_inequality`、private の `shortLengthLogCost_add_gainGap_le`、`gain_sum_sub_roundedGain_sum_le`（名前も揃える）、`sum_projectedPoincareMinorExponent_mul_log_le`、一般の `shortLengthGainLogCost`。全部を、定義で書く。(3) 一般の定義は `def` なので、和に展開する補題を一つ添える |
| 49 | **戻す（依頼の文が、あいまいだった。こちらの書き方の誤り）** | 下 |

**#49 の出し直し。** 依頼の表に「F の二つの上界を、素点の種類で分けて受け取る」と書いたが、**ここでの「素点の種類」は、無限素点と有限素点のこと**（有限の素数の四つの種類 `primeKind` のことではない）。A の案は、素数の種類ごとの足し算を、D の #30 の一般の定理の上に被せた形で、二つの一般の定理が同じ中身を持つことになる。頼みたい中身は、次のとおり：
- F の和の補題 `chainReciprocalLogBound_add_sum_le_of_level_and_weights`（F の無限素点の上界と、有限素点の上界の和を、一度に抑えている）を、**無限素点の側（≤ −dim·M_∞ + E_∞ の形）と、有限素点の側（≤ dim·M_fin + E_fin の形）の、二つの主張に分ける**。
- そのうえで、六つの欄（y・z・F のそれぞれの、無限素点の上界と、有限素点の上界）を、別々の仮定として受け取り、**結論に、打ち消し（短い行の分 main が、y と F で、無限素点どうし・有限素点どうしで消えること）が見える**主張にする。文書の 8 章「何が消えて、何が残るか」の表（ブロック CPT5 の列、RSDC、BZKW）が、その形。
- D の #30（定理 C を、共体積と指数を仮定に取る形に）と重ならないように：#30 が入った後で、D と相談して、どちらの定理が、どこまでを持つかを決める。急がない。
- 案の形の細かい点（出し直す時に）：名前が `neg_le` なのに結論が `0 ≤`、主張の中の `let`、`Classical` で filter を取っている所。
出し直す形の案は、根拠のファイルに在る。

### B・C・F の署名の案（文書 #44・#47・#53・#46・#51）への返事（2026-12-07 23:0x、文書役）

根拠は `study/private/par/for-main/REVIEW_BCF_doc_signatures_20261207.md`（調べの作業が、grh-view で、五つとも Lean を通して確かめた。確かめ用のファイルは scratchpad/reviewBCF/）。**通す 3、直して通す 2、戻す 0。**

| # | レーン | 判定 | 直す点 |
|---|---|---|---|
| 44 | B | 通す | 任意：末尾の含意を、名前の付いた仮定に。はじめの三つの結論は、一般の `firstPathScalarRatio_spec_of_liftWeights` の繰り返しなので、結論を、張ることだけに絞ってもよい |
| 47 | B | 通す | 注釈（docstring）を付ける。`mul_totalRemainder_le_of_short_target_family` の中の、同じ当てはめの式を、この宣言で置き換える（通ることを確かめた）。別の件：一般の補題の名前が、主張に出てこない D だけの定義を指している（名前の直しの時に） |
| 53 | C | 直して通す | (1) 共通の `MatrixAlgebra.partialUnitriangular` と、既存の `unitriangular` の関係を書く（列の条件を True にすると `unitriangular` に等しい。確かめた）。(2) 冪単の組にも、対応する等式 `map_unipotent_eq_besselU` を足す。(3) 案が、直す文書に mainproof.tex・mainInequality.tex を挙げている：対象は grhProof.tex だけ。二つの群は、違う型の上の、同じ群の二つの座標の取り方（`adelicEquiv` で、一方が他方にちょうど写る）：C の見立ては正しい。`besselS` を `besselGroup` に改名する件（44 ファイル・265 か所）は、別に相談 |
| 46 | F | 通す | 主張は、文書の式と一致（重さは一般の関数、和は Φ の全体、定数 c_{d,1} は `mainPrimeSum` の中）。F が確かめたのは主張だけ：**実装では、証明を付ける**（調べの作業が証明した。scratchpad/reviewBCF/Review46.lean） |
| 51 | F | 直して通す | A・δ のほかに、同じ種類のぶつかりが、もう二つ在る：`G`（格子の定理では Gain、芯の補題では補うベクトルの和の上界）と、`c`（格子の定理では素数ごとの分母、芯の補題では共体積。芯の補題は、その分母を `g` と呼ぶ）。一緒に直す：芯の補題の `G` → `C`、格子の定理の `c` → `g`（呼び手の一か所の、名前つきの引数 `(c := …)` も） |

### E の署名の案 11 件（文書 #2・#3・#19〜#23・#36、#41・#50・#54）への返事（2026-12-07 23:1x、文書役）

根拠は `study/private/par/for-main/REVIEW_E_doc_signatures_20261207.md`（調べの作業が、grh-view で確かめた。主張の形を変える #20、#36／#50、#54 は証明まで。#3／#41・#19・#2・#23 も Lean で。#21・#22 は読んで。確かめ用のファイルは scratchpad/reviewE/）。**通す 5、直して通す 4、戻す 1**（#3 と #41、#36 と #50 は、それぞれ同じ宣言・同じ趣旨なので、一つに数えた）。

| # | 判定 | 直す点 |
|---|---|---|
| 2 | 通す | 任意：`ColengthAtOrdinaryPrime` は、種類の名前のファイル。種類によらないこの定理だけが残るなら、`SourceCoordinates` などへ |
| 3／41 | 通す | 同じ宣言なので、実装は一度に |
| 19 | 通す | — |
| 20 | 通す | 定理 A(b) の結論から κ を外す形。主不等式の `e p` と、項の順まで一致し、そこの `he` の三行が消える。任意：「p の冪の指数は、大きくしてよい」の段は D によらないので、一般の定理の系（κ なし）として置く |
| 21 | **戻す** | 同じ主張の公開の宣言 `ThetaFunction.hasSum_gammaPrime`（`PrimeNotation.lean:244` の近く。印 7 にも在る）が、もう在る。Lean には足さない。文書の側が、それを引く（文書役が直す） |
| 22 | 直して通す | 段の定理の仮定を、述語で書く部分は通す。衝突の iff は落とす（案の中で、E 自身が「片向きで足りる」と書いている。依頼の括弧の条件に当たる） |
| 23 | 直して通す | 証明が使う仮定は `p < x₁` だけ。そこまで弱める（使い手ごと通った）。名前は、依頼どおり見直す |
| 36／50 | 直して通す | 二つは重ならず、一つの案にまとまっている。(1) 名前の `unrounded` は経緯の語：`sum_allowedLoss_mul_log_le` に。(2) 右辺の `7fa`・`22fa` を、出どころのまま `(2fa+5fa)`・`(5fa+17fa)` に（文書の式と同じ形。この形で、証明まで通る）。(3) 丸める方の補題（u と比べる）の名前と型も、案に書く |
| 54 | 直して通す | 余長の側の新しい定義は、既存の `AdmissibleData.markedColengthLoss D.fullMark` と `rfl` で同じ：新しい定義は作らず、これを使う。割り切れ方の側の名前は、役目でなく中身（dg_p + max(0, nb)）から。払い戻しの定義は、そのまま通す |

**E と相談したいこと（依頼の外。急がない）。** 文書の 15 章の、例外の素数の節に、「各定理は、使わない分を足して、err_p に揃えている」と在る（Lean の形の説明）。これは、途中の定理で、不等式を緩めていることになる。#54 で部分に名前が付けば、**各定理は、要る分のままで述べ、err_p に揃えるのは、まとめの所（`exists_ramifiedSourceCoordinates` か、和の補題）で一度**にできる。決まり（丸めるのは一度だけ）に合う。E の見立てを、報告に書いてほしい（できる／できない理由）。

### D の署名の案（文書 #42・#43・#48・#52）と、A の #49 の改訂への返事（2026-12-07 23:2x、文書役）

根拠は `study/private/par/for-main/REVIEW_D2_A49_20261207.md`（調べの作業が、grh-view で、五つとも Lean を通して確かめた。確かめ用のファイルは scratchpad/reviewD2/ の T42・T43・T48・T49・T52b。つながりの案の表も、ここに在る）。**五つとも、通す・直して通す。戻すものは無い。D は、#42・#48・#52 から進めてよい。**

| # | レーン | 判定 | 直す点 |
|---|---|---|---|
| 42 | D | 通す | private を外しても、ファイル全体が通る。#52 を下の形にするなら、構造を取る定理にする（一般の出口と字がずれている所も揃う） |
| 43 | D | 直して通す | 有限素点の誤差を、「総和 − 無限素点の誤差」の差でなく、**式で置く**。いまの Err（= A_∞ + dim·main）は、有限素点から来る −dim·M_fin を中に含む。#49 の形（E_∞、E_fin、M_∞、M_fin を式で置く）で公開にする。定理 C の主張は変わらない。**#49 と一緒に入れる**（急ぐなら、案のまま公開にして、#49 で中身を差し替えてもよい） |
| 48 | D | 直して通す | 主張は正しく、証明まで通る。条件は四つで足りる（S_R と S_1 は、予算に出ない）。**使う所を書く**：#35 の和の補題の、2^{-p} の項に使う（使わないと、最後の定理に使われない宣言になる） |
| 52 | D | 直して通す | (1) 構造を、ratio と blockRank で一般の形にし、#42 を、その構造から出る一行の定理に（通った）。(2) `base_ne_zero` は外す（使う所は、reindex が欄を運ぶ所だけ。外した構造は通った）。(3) #7 の後、一般の出口に使い手が残るかを確かめる。残らなければ、`src/Unused/` か削除（どちらかを報告に） |
| 49（改訂） | A | 直して通す | (1) 無限素点の側は、等式（ring だけ。仮定は要らない）。(2) 有限素点の側は、いまの和の補題から、無限素点の項を除いたもの。**いまの和の補題二つは、消す**。(3) 集計の補題は、D を名前にしか使っていない：**D を取らない形に**。残り (n − dim)(M_∞ − M_fin) を、結論に残す。(4) 旧い出口の証明で使う。#30 とは重ならない |

**つながり（A と D の持ち分）。**
- A：F の一般の上界二つ（無限素点、有限素点）と、打ち消しの補題（どちらも D を取らない）。
- D：#43 を、素点ごとの式で置き、定理 C の証明と、旧い出口の証明を差し替える。#7 と #30 の一般の定理は、変えない。
- 定理 C は、体積の側だけの主張のまま。y と F の打ち消しは、旧い出口の中で見える。#52 は、#49 とは別に進められる。
- 確かめていない所（実装で見る）：旧い出口の証明で、y の欄を M・L の形に直す段（2·Gain = M_fin + L_fin を使う）。

### データの構造体 `AdmissibleData` を、段に分ける（文書 #55。2026-12-07 夜、利用者の了承）（文書役）

下調べ：`study/private/par/for-main/ADMDATA_SPLIT_SURVEY_20261207.md`（調べの作業が、grh-view（3d06da68d）で確かめた。試しの Lean のファイルは `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/admdata/` の A_Repro.lean・A_Diag3.lean・B_Staged.lean・C_Derived.lean。どれも通る）。受け持ちは A（`MainProof/Data`）。**四つの段に分けて、一つずつ**（一度に変えると、どこで壊れたかが分からなくなる）。1 は、すぐやってよい。2〜4 は、先に署名の案（構造体の定義の形）を報告に。

**1. `simpNF` が止まる原因は、二つの等式の向き（構造体の大きさではない）。**
欄 `binaryPowerIndex_spec : m = 2 ^ (rankPowerIndex 2 m + 1) ∧ …` と `ternaryPowerIndex_spec : r = 3 ^ (rankPowerIndex 3 r + 1)` が、左辺を、自分を含む式に書き換える形をしている。linter は仮定を `simp [*]` に入れるので、書き換えが終わらない（この二つを外すと 3 ms で通る。向きを `2 ^ (…) = m` に変えると、45 欄のままで `mk.injEq`・`mk.sizeOf_spec` が通る。`maxRecDepth` を上げても直らない）。**等式の向きを変える**（直すのは、rw・obtain の 11 か所と、`IsAdmissibleData.toData` の 2 か所ほど）。これで、`simpNF` の「除く指定」は要らない（監視：lakefile に足す時の、この 2 件の扱いは、これで決まり）。

**2. 重さ `weight` を、欄から定義に。** 構成の時も、式そのもので、`weight_eq` は `rfl`。定義にしても、型は通る（`log_N_mem` が重さを取る所も）。`weight_eq` は、同じ名前の補題に。

**3. 対数 `logX`・`logX₁`・`logB` を、欄から定義に**（`def logX := log natX` など。`abbrev x := exp D.logX` は残せるので、`HasLogBound` の instance が、そのまま指数として読める利点は保たれる）。`exp_logX` などの等式（使う所は 7 か所）は、同じ名前の補題に。条件の欄（`100 * log logB ≤ logX` など）は、`linarith` の原子が変わらないように、いまの形のまま読める補題を置く。**全体のビルドで、使い手が通ることは、まだ確かめていない**：実装で確かめる。欄は 45 → 37。

**4. `extends` で、段に分ける。** 型は通る（試しで約 1.4 秒）。`D.m`・`D.E` のような引き方は、そのまま。いまの形との行き来は `{ D with }` だけで、両向き `rfl`。構成は `IsAdmissibleData.toData` の一か所、欄の順に頼った分解は 0 か所なので、使い手の直しは、ほぼ無い見込み。
- **段の順は、選ぶ順（何が何に依るか）で**：存在の証明の順 x → m・r・s → Φ_b → x₁ → b → p₀・p₁・π_M → N・π_N に沿う。条件の欄は、その条件に出る数が、全部そろう段に置く（例：`q₁ x₁ ∣ b` は、b の段）。段の切り方（いくつにするか、名前）は、A の案で。名前は、段の中身の数学から（`Scales`、`Tower` のような語でよいが、何を持つ段かが分かるように）。
- 塔の指数 `towerExp` は、欄のまま（m の式にすると、`P.Φ s` の上のものを運ぶ cast が要る）。
- 段に分けた後、**出口の定理が、要る段だけを取る**形にできる所が在れば、挙げる（例：`MainProof/Endgame/OneSidedBound.lean` の定理は、素数の欄や r を使うか）。直すかどうかは、挙げてもらってから決める。
- 文書は、段が決まったら、2 章のデータの定義を、その段に合わせる（文書役が直す）。

### A の、文書 #55 の第 2 段・第 3 段への返事（第 4 段は、利用者と相談中）（2026-12-07 23:4x、文書役）

根拠は `study/private/par/for-main/REVIEW_A55_stages_20261207.md`（調べの作業が、A の案を、要旨と本文から再現して、grh-view で通した。確かめの Lean は scratchpad/reviewA55/Stages.lean）。

| 段 | 判定 | 直す点 |
|---|---|---|
| 第 2 段（重さを定義に） | 直して通す。**進めてよい** | `placeWeight` を、一般の層に置く（`CyclotomicTower.Parameters.placeWeight`。`logLevelMin` の隣）。同じ式が、ほかに三か所在るので、揃える：`IsAdmissibleData.log_N_mem` の `let κ`、存在の証明の `let κ`、`toData` |
| 第 3 段（対数を定義に） | 直して通す。**進めてよい** | 欄の接尾 `_of_natScales`・`_of_places` は「仮定から」と読める。主張を言う名前に。11 個の補題は、従来の名前・型のままで引ける（確かめた） |
| 第 4 段（extends の段） | **返事は、もう少し待つ**（段の数と名前を、利用者と相談している） | 見立ては、記録に在る：順と、条件の置き場所は、よい。x だけの段（欄が一つで、条件が無い）をやめて五段にする案、`PrincipalLevel` は既存の `principalLevel`（部分群。266 か所）と紛れるので `LevelPrimes` に、の二点を諮っている。A に尋ねたいこと：**x だけの段を置く理由**（`HasLogBound` を、x の段で取る計画が在る、など）が在れば、報告に。x の大きさの条件は (S1)・(S2) として、b との比で書いて在るので、`exp_logX` や「x が大きい」を使う補題は、x₁・b の段を取ることになる |

### A の、文書 #55 の第 4 段（extends の段）への返事（2026-12-07 23:5x、文書役。利用者の了承）

根拠は `study/private/par/for-main/REVIEW_A55_stages_20261207.md`（1 節に、段ごとの欄の表：A の案と、直した案）。**直して通す。進めてよい。**

- **五段にする**（x だけの段 `PrimeSumScale` は置かない。欄が自然数一つで、条件が無い。x は、`TowerRanks` に入れる）。A に、x の段を置く理由（`HasLogBound` を x の段で取る計画、など）が在れば、実装の前に報告に書いてほしい。在れば、考え直す。
- **段と名前**：`TowerRanks`（x、m、r、s。条件：m・r の範囲と冪、s ≤ 32 log x）→ `SparsePlaces`（Φ_b。類が −1、疎）→ `WeightScales`（x₁、b。(S1)〜(S5)、q₁x₁ ∣ b、towerDeg ≤ #Φ_b · log b）→ `LevelPrimes`（p₀、p₁、π_M。**`PrincipalLevel` は、既存の `principalLevel`（合同部分群。266 か所）と紛れるので、この名前に**）→ `AdmissibleData`（N、π_N）。
- **決まるもの・補題は、いちばん早い段の名前空間に置く**（`E`・`Φ`・`q₁`・`f`・`aPlaces`・`k`・`t`・`gap` などは `TowerRanks`、`a`・`weight`・`liftWeight`・`errorUnit` などは `WeightScales`、`M`・`jetSize` は `LevelPrimes`）。`D.E` のような引き方は変わらない。全名で書いた所（約 35 か所・20 ファイル）は、名前が変わる：直す。主張の変わった宣言の一覧に、名前の対応（旧 → 新）を載せる（文書の `\lean{AdmissibleData.E}` などを、こちらで直す）。
- 注意：`exp_logX`（exp D.logX = D.natX）は、x > 0 が要り、それは (S1)・(S2) からしか出ないので、`WeightScales` の段の補題になる。`Data/Sizes/Ranks.lean` の `ten_thousand_le_m` なども、同じ理由で `WeightScales` を取る。
- **段だけを取る形にできる所**の一覧に、`Data/Sizes` の分が無い（Endgame の 2 件だけだった）：足す。段だけを取る定理を書くには、`HasLogBound` の類の引数を、段に変える必要が在る：それをやるか・やらないかの見立ても、報告に（今回の範囲の外でよい）。
- 文書は、段が検査済みに入ったら、2 章のデータの定義を、この五段に合わせる（r と、疎であることの条件も、2 章に入れる）。

### E の、文書 #1（素数の四つの種類の述語）への返事（2026-12-08 0:0x、文書役。返事が遅れた：先の 11 件の時に、こちらが #1 を入れ忘れた）

根拠は `study/private/par/for-main/REVIEW_E1_primekinds_20261207.md`（調べの作業が、grh-view で確かめた。四つの定義と、述語で書いた分割、排他の補題、一般の損の四つの等式と、そこから出る D の等式三つは、証明まで。確かめの Lean は scratchpad/reviewE1/PrimeKindsReview.lean）。**直して通す。進めてよい。**

- **よい点**：四つの述語は、D を取らない。引数も、種類ごとに要るものだけ。持ち方は、帰納型でなく、述語でよい（例外の損と、例外の加群は、`p ∈ small` の証明を要る：述語なら、四つの分岐に証明が付き、文書の表の四行と、段の定理の四つに、そのまま対応する）。
- **直す点**
  1. 損の四つの等式を、**D を取らない一般の形**（`primeLossByKind_of_is…Prime`）で持つ。D の `allowedLoss_eq_of_*` は、その当てはめに。案は、D の側だけを書き直している。
  2. `localSourceModuleAt` が、同じ場合分けを、もう一度書いている。その等式の仮定も、`exceptionalSourceLatticeAt` の仮定も、述語に。
  3. 段の定理は、**要る条件だけ**を取る：レベルの段（`exists_ramifiedSourceCoordinates_at_levelPrime`、`levelPrimeLoss_mul_log_le_of_atLevel`）は `p = D.N` しか使っていない。ふつう・残りの段は、仮定を使っていないので、#2 で、仮定なしの一つにまとめる。#22 の「残り」の段 `gaugeLe_expandedChain_of_notMem_smallNonsplit` は、述語の二つの成分を両方使うので、案のままでよい。
  4. 名前の案：`IsNonexceptionalSmallPrime`、`IsLevelPrime`、`IsNeitherSmallNorLevel`（「ふつうの」「残りの」が、何を指すかが、名前で分かる形）。和の補題の中の有限集合三つ（`exceptionalSmallPrimes` など）は、述語と二通りの書き方になるので、述語で直に絞る形にして、やめる。
- 任意：`localSourceModuleAt` の `exceptional : Prop` を `ℕ → Prop` に揃えると、二つの選び方に、同じ述語を、同じ形で渡せる。排他の補題は、最後の定理に使わないので、置かない（置くなら `src/Unused/`）。
- D の #35（下界の側の六つの種類）との流儀：揃う（どちらも、種類を `Finset ℕ` への所属で書く）。違うのは性質で、**上界の側の四つは分割、下界の側の六つは重なってよい集合**。

### C の署名の案（文書 #28・#6）への返事（2026-12-08 1:1x、文書役）

根拠は `study/private/par/for-main/REVIEW_C_doc_signatures_20261208.md`（調べの作業が、grh-view で確かめた。#28 は、実数の計算の部分（最後の段、一素数の和、b ≥ 1000 での旧い誤差との比べ）を証明まで。#6 は、二つの定義と、`.jetMap` の等式、大きさの定理の新しい形を、型検査まで。確かめ用のファイルは scratchpad/reviewC2/）。**どちらも、直して通す。進めてよい。**

| # | 判定 | 直す点 |
|---|---|---|
| 28（ポアンカレ写像の、丸める前の誤差） | 直して通す | 誤差は、依頼の形 `3b⁻²⁰ + 2(b⁻⁴ + 3b⁻²⁰)` のまま、定理 B の入口まで、丸めずに届く（よい）。(1) `hilbertSchmidtNorm_adjoint_comp_sq_le`（SecondMoment.lean:189 の近く。いまは (1+b⁻⁶)² D_X）も、案の表に入れて、(1+3b⁻²⁰)² D_X に（b⁻⁶ に丸め直すと、二次モーメントの側に、丸めが残る）。(2) `nearIsometryError` を開いて使っている三か所（`spanningError_le`・`spanningTranslateFactor_le`・`poincareSpanningError_pos`）は、比べの補題を一つ置いて直す。(3) 任意：六つの主張に、字面で出る 3b⁻²⁰ に、名前を付ける |
| 6（テータ核の尺度） | 直して通す | (1) 同じ核 `thetaKernel _ (c * P.jetScale s)` を、案の外の九つのファイルも書いている（同じファイルの `smul_mem_raises_of_dvd`、NeighborLiftValuation、MarkedChainGauge、LevelPrime、OrdinaryPrimeChainGauge、ChainSize、AuxiliaryPathTransfer（`1 * jetScale`）ほか）：全部を付け替える（同じ核を、二通りに書かない）。(2) 名前：`thetaKernelAt` の「At」は、何も言っていない。置き場のファイルの名前と注釈に合わせて、`normalizedThetaKernel`／`normalizedSchurJet` の形に。(3) 生の `thetaKernel` の、尺度の引数の名前を `c` から `t` に |

**追加の依頼（文書 #56。C。急がない）。** 同じファイルの `sqrt_secondMoment_compl_besselS_le` も、2b⁻²⁰ を b⁻¹⁵ に丸めている。#28 と同じ趣旨で、丸めない形に（署名の案から）。

### 文書から見つけた Lean の直し・その 3（2026-12-08。第二部に、Lean の証明を読んで、証明の概略を書いた時に分かったもの）（文書役）

利用者の指示で、依頼にする。進め方は、その 1・その 2 と同じ：**先に署名の案（型検査まで）を報告に、文書役が見てから実装**。急がない（linter の波と印、#55、その 1・その 2 の実装の後）。番号は、候補の表の続き（#57〜）。レーンの割り当ては案（監視が、持ち場で配り直してよい）。場所は、印 snap-20261207-7 のもの。根拠（証明を読んだ記録）：`study/private/par/for-main/PART2_PROOFS_20261208_q1.md`〜`q4.md`、`PART1_PREREAD_20261208_p3.md`、`PART2_CLAIMS_ONLY_20261208.md`。

**ア．使われていない仮定を外す・弱める**（証明を読むと、本当には要らない。linter は、名前が一度でも出れば、使ったと見なす）

| # | 宣言 | 外す・弱めるもの | 案のレーン |
|---|---|---|---|
| 57 | `ProductFormula.TwistedLattice.nnnorm_padic_scaled_det_gram_le_minorNorm_mul` | γ ≠ 0、dim V = n + n′、V の有限次元性は、使っていない（一段上の `norm_padic_mul_det_gram_one_le_of_volume_mul_eq` でだけ使う） | F |
| 58 | 共体積の三つの補題（アダマール、和、σ を当てたグラム行列式。`NumberTheory/ProductFormula/…/Covolume` の辺り） | V の内積は、使っていない | F |
| 59 | `ProductFormula.nonneg_of_norm_le_of_sum_mul_log_le` | 仮定 (3)（すべての U ⊇ S について）は、N H の分子・分母から決まる一つの集合でだけ使う：弱められるか（使い手の側が、すべての U で出せるなら、そのままでもよい。見立てを）。変数名：上界の指数が `e`（同じフォルダで、`e` は族の指数）。`c` が節の `variable` から来ていて、宣言の頭から見えない（#51 と一緒に） | F |

**イ．丸め・回り道を外す**（決まり：丸めるのは、主不等式で一度だけ）

| # | 宣言 | 直すもの | 案のレーン |
|---|---|---|---|
| 60 | private の `AdmissibleData.projectedTranslateDeficit_le`（`MainProof/MainInequality/…/PoincareSpan`。定理 B のデータの形の、dim − n ≤ (4/b²)·dim の出どころ） | (1) **D を取らない形に**述べる（仮定：ε ≤ (8b²)⁻¹、余次元の割合 ≤ b⁻⁸、係数 ≤ 5 log(1 + 2b²)。結論は同じ）。公開に（文書の 16 章の補題 lem:B-deficit）。(2) 証明が、6/b⁴ を 9/b⁴ に上げてから (8b²)⁻¹ と比べている（回り道）。(3) 丸めが大きい（16ε ≤ 96 b⁻⁴ は、2/b² より、ずっと小さい）：丸めない形 (16 ε_sp + …)·dim で述べ、4/b² に丸めるのは、主不等式の側で。C の #26・#28・#56 と、同じ所 | A か C |
| 61 | `comparisonOperatorArchLogBound = 3 * carrierArchLogBound`（17 章。比較作用素の族の、無限素点の尺度 λ） | 実際に使うのは 11/4 まで。gl + car + gl/2 + frame の形のままで運ぶ | D |

**ウ．形を直す**

| # | 宣言 | 直すもの | 案のレーン |
|---|---|---|---|
| 62 | `isComparisonOperatorFamily_comparisonOperatorAt`（226 行） | 中の have（h_trace、h_period、h_integral_at、h_reference）を、段の補題に切る（遅い定理は、段の補題に分ける）。文書の 17 章は、七つの段で書いた | D |
| 63 | `comparisonOperator_pairing_of_period` と、比較作用素の族の欄 (1)（value t₀ ≠ 0） | hv(1) ≠ 0 を、L 値からでなく、単射性と、Lean の約束 x / 0 = 0 から出している。仮定 `‖c t‖² = C / value t` を `‖c t‖² * value t = C` の形に（約束に依らない形） | D |
| 64 | `ThetaLift.IsArrow.integral_mul_smul_formLift_swap` | 一段下の `integral_mul_formLift_swap` に、スカラーを掛けただけ。使う所は二つ（`Seesaw/ChainPeriods.lean`、`Weil/Periods/FirstLiftPeriod.lean`）：そこでスカラーを外に出して、この補題を外す | C |
| 65 | `UnitaryGroups.Grading.integral_algFormCoeff_inclX_eq_mul_inner`（シーソーの頂上の段。57 行） | 証明の大半が、並べ替えの行列の成分の確かめ。仮定を「すべての g で F g = η_t(diag(g, 1))」の形に取れるか（使う側の private の補題の形を見てから。見立てを） | C |
| 66 | private の `mainPairReciprocalAtVacuumPoint_untwisted_spec` と、公開の `…_of_ne_zero_vacuum` | 一つにまとめる | D |
| 67 | `nnnorm_padic_det_gram_le_minorNorm_mul`（`ProductFormula.lean:88` の近く） | 一行の包みの補題。要るか | F |
| 68 | `normalizedHeckeValueReciprocal` | 使い道で付いた名前。主張の数学から（名前の直しの時に） | D |

**エ．存在から選んでいて、式が無いもの**（決まり：存在定理から選ぶより、式で与える。**見立てから**：式で与えられるか、選ぶしかないか、を報告に。式にできないなら、その理由を、定義の注釈に）

| # | 定義 | いまの形 | 案のレーン |
|---|---|---|---|
| 69 | 結合調和多項式 `jointHarmonic`／`jointHarmonicAt`（`Weil/Lift.lean:282` の近く） | 条件 `IsJointHarmonic` を満たす元を、`Classical.epsilon` で選ぶ | C |
| 70 | 真空の尺度 `vacuumScale`（`VacuumData.lean` の辺り） | 性質 `IsVacuumScale` を満たす数を、`choose` で選ぶ | C か F |

**オ．Mathlib との対応（調べるだけ。直すかは、一件ずつ相談）**

| # | 宣言 | 調べること | 案のレーン |
|---|---|---|---|
| 71 | `log_product_formula`（有理数の積公式） | Mathlib に、近い形が在るか | F |

### C の署名の案（文書 #29。表現のユニタリ性）への返事（2026-12-08 2:0x、文書役）

根拠は `study/private/par/for-main/REVIEW_C29_unitary_20261208.md`（調べの作業が、grh-view で確かめた。述語から、Mathlib の三つの形（ノルムを保つ、`V →ₗᵢ[𝕜] V`、有限次元なら `G →* unitary (V →ₗ[𝕜] V)`）への橋を、証明まで。旧い仮定とは `Iff.rfl`。確かめ用のファイルは scratchpad/reviewC29/）。**直して通す。進めてよい**（名前空間だけ、利用者に確かめている。下）。

- **Mathlib に、同じ述語は無い**（手元の版。`RepresentationTheory` に、内積・unitary・等長の話は無く、`IsUnitary` という名前も無い）。自前の述語を立てても、Mathlib との重なりには当たらない。定義を、内積の形にしたのは、妥当（跡公式の側の空間は、有限次元を仮定していないので、`unitary` の形では書けない）。
- **直す点**
  1. 付け替えの一覧に、`mem_levelSpace_of_inner_eq_of_unitary_lift`（`FirstTriangleLift.lean:186` の近く。仮定二つ）が漏れている。足すと、21 宣言・23 か所。
  2. 自前に `NumberFields.IsUnitary ρ B`（`ClassSums.lean:617` の近く。形式つき）が在る。`ρ.IsUnitary ↔ NumberFields.IsUnitary ρ (innerₛₗ ℂ)`（調べの作業が証明した。scratchpad/reviewC29/C29Check.lean）を、述語の隣に置く。`open NumberFields` のファイルでは、仮定は必ず `ρ.IsUnitary` の形で書く（二つの `IsUnitary` が紛れないように）。
  3. `adjoint_rep_of_unitary` は、主張で名前を付け直す：`Representation.IsUnitary.adjoint_eq`。
- **利用者に確かめていること**：Mathlib の名前空間 `Representation.` に、新しい定義を足してよいか（`ρ.IsUnitary` と書ける利点が在る。将来、Mathlib が同じ名前を足した時は、そちらに合わせる）。返事が出るまで、付け替えの準備（一覧の直し、同値の補題）から進めてよい。


### 文献の注釈の直し（文書の文献を、外の書誌で確かめた結果。2026-12-08）

文書の文献は、Lean のファイルの頭の注釈から取る決まり。確かめたら、注釈の側に、題の誤りと、足りない所が在った。注釈だけの直しで、宣言は変わらない。急がない（ほかの直しのついでに）。

| # | ファイル | 直すこと |
|---|---|---|
| 72 | Foundations/LinearAlgebra/FewTranslates.lean | Wolsey の題を "An analysis of the greedy algorithm for the submodular set covering problem", Combinatorica 2 (1982) に。Welch に題を足す："Lower bounds on the maximum cross correlation of signals", IEEE Trans. Inform. Theory 20 (1974) 397–399。「Source:」の行を足す |
| 73 | MainProof/MainInequality/SeesawIdentity.lean | B. Wang "Global theta lifting and automorphic periods associated to nilpotent orbits"（Weil/Periods/Unfolding.lean の題に揃える）。Gomez–Zhu "Local theta lifting of generalized Whittaker models associated to nilpotent orbits"。Hsieh–Namikawa "Bessel periods and the non-vanishing of Yoshida lifts modulo a prime" |
| 74 | DenominatorBound.lean、PrimeTriangles/TrianglePrimes.lean | Dotto–Thorne の題が、二つのファイルで違う。"On the modularity of residually reducible Galois representations of rank 2" に揃える |
| 75 | Denominators/TraceRelations.lean | Sweeting の題："On the Bloch–Kato conjecture for some four-dimensional symplectic Galois representations" |
| 76 | 定理 B の二次モーメントの所、体積の逆数 F の出口の所 | 短い版 grh-compact の注釈にだけ在る文献（Petersson 1932、Prasanna 2006、Coates–Liang–Sujatha 2010、Y.-S. Lee 2024）を、整理した版の注釈に写す |
| 77 | AutomorphicTheory/ThetaFunction/CMConstants/AdmissibleDataExistence.lean と MainProof/Data/Existence.lean | 「Source:」が、undetermined と Known result で食い違う。揃える |
| 78 | Representations/DiscreteSeries/LaplaceMethod.lean | 「Source:」の行が無い。足す |

根拠の表：study/private/par/for-main/CITATIONS_CHECK_20261208.md。


### C の、その 3 の案（#65・#70）への返事（2026-12-08）

| # | 判定 | 直す点 |
|---|---|---|
| 65（頂上の制限の移送） | 直して通す | (1) 「全点の仮定を受ける一般の積分定理」は、新しく立てない。既存の `integral_algFormCoeff_blockEmb_eq_mul_inner`（BlockPeriods.lean:243）と同じ主張になる。それを主にする。(2) 立てるのは二つ：移送（inclX 上の等式 → 全点の等式）と、`Y.ratBessel = V.Γ`（`[V.IsStd]` は要らない）。いまの定理そのものは外す。(3) c⁻¹ を掛けてから戻す回り道も、一緒に外す。案の「一般の積分定理」が、既存の補題への付け替えの意味なら、そのままでよい |
| 70（`vacuumScale` を式で） | 通す（見立てとして） | (1) 定義の注釈が指す `isVacuumScale_weilFourierCoefficient` は、いま存在しない。補題として立てる（非零のフーリエ係数が、真空の尺度になる）。(2) 定義の注釈に、選ぶ所が三つ在ること（代表系、非零の点、非零の添字）と、下流は `IsVacuumScale` しか使わないことを書く。補題の置き場所（F か C か）は、監視が決める |

二つとも、見る版 grh-view で、証明まで通して確かめた（確かめ用のファイル：study/private/par/for-main/C65Check.lean、C70Check.lean。署名は、そこと、REVIEW_C_doc3_20261208.md に）。#60・#64・#69・#76 は、案が出たら見る。


### C の案（#60・#64・#69・#56）への返事（2026-12-08）

| # | 判定 | 直す点 |
|---|---|---|
| 60（不足次元の一般形） | 直して通す | (1) データ側の定理 (iii) の新しい署名と、主不等式の側（`star_inequality`）で比べを呼ぶ一行を、案に足す。(2) データ側で運ぶ量は、出どころの f/(p_N−1) と ⁵⁄₂(1+log(1/16ε))。b⁻⁸ と 5 log(1+2b²) への丸めは、比べの補題の中だけで使う。(3) 名前が、使い道（`…_of_codim_le`、`…_le_four_div_sq`）から付いている。主張の数学から付ける。丸めない一般形は三行なので、補題にせず、使う所に書く形でもよい |
| 64（転置の積分の尺度） | 通す | なし。使い手の二か所とも、補題なしで通ることを確かめた（各 9 行） |
| 69（結合調和多項式の積） | 直して通す | 定義に出した式が、存在の証明の多項式と同じであること、`IsMatch` の下で結合調和であることは、確かめた。(1) 名前 `jointHarmonicAt`・`jointHarmonicProduct` は、性質の名前。中身（層ごとの小行列式の積）から付ける（例：`matchedLayerMinorProd`）。高さ w も定義にする。(2) 階段の積・`productOfMinors` との関係を、案に書く（等しいか、±1 倍か）。等しければ、`DefiniteThetaLift` のスカラー u w が式で決まるので、そこまで進める。(3) 存在定理は、一行の系として残す |
| 56（残りの二次モーメントの平方根） | 通す | 署名はそのままでよい。ただし、2b⁻²⁰ も、出どころの量そのものではない：出どころは b⁻²⁰ + b^(−kf/2) で、kf ≥ 40 を使って丸めている。#28 の 3b⁻²⁰ と同じ段の丸めなので、#28 を直す時に、一緒に、出どころの形で運べるかを見る（出どころの形でも、証明は通る。確かめ用のファイルに在る） |

四つとも、見る版 grh-view で、証明まで通して確かめた（study/private/par/for-main/sigC4/ の C60・C56・C69・C64FirstLift・C64Chain の Check.lean。根拠は REVIEW_C_doc4_20261208.md）。


### F の、その 3（#57・#58・#59・#67・#71）への返事（2026-12-08）

| # | 判定 | 直す点 |
|---|---|---|
| 57・58 | 閉じる | 依頼の誤り。その仮定は、印 snap-20261207-7 にも、もともと無かった（文書役が、証明を読んだ時の「使わない」の覚え書きを、外す依頼に写し違えた）。手間を掛けた。任意：#57 の scaled のグラム補題から、V の内積も外せるはず（`TwistedLattice` は Module だけを取る。型では未確認） |
| 59 | 直して通す | `{c}` を宣言の頭へ、`e` → `β`、仮定 (3) の「すべての U ⊇ S」は保つ、でよい（一つの集合に弱めると、主張に H のノルムが出る。使い手も、全称で持っている）。節の `variable {c : ℝ}` を消すことを、差分に入れる |
| 67 | 通す | なし（一行の包みを外し、使い手の一か所で、座標の補題を直に呼ぶ） |
| 71 | 通す | 自前の補題は残す（いまの証明は、Mathlib の `Nat.prod_pow_prime_padicValNat` から 10 行で、もう Mathlib から導く形。`FinitePlace ℚ` の形に述べ直しても、素数と `padicNorm` へ戻す橋が残るだけ）。注釈の「Source: undetermined」を、Mathlib の一般形（`NumberField.prod_abs_eq_one`、`FinitePlace.prod_eq_inv_abs_norm`）への引用に替える |

確かめ：今回は、読んだだけ（手元の機械で「Too many open files in system」が出て、Lean が動かなかった）。F の申告（VM で exit=0）を採る。根拠は study/private/par/for-main/REVIEW_F_doc3_20261208.md。


### 文書から見つけた Lean の直し・その 4（単因子の定理。2026-12-08）

15 章の単因子の定理の証明を、出口 `elementary_divisors`（ElementaryDivisorTheorem.lean:136）から三段下まで読んで、見つけたもの。持ち主は、A(b) の範囲のレーン（D の見込み）。根拠は study/private/par/for-main/CH15_INVFACTOR_MAP_DRAFT.md。

| # | 直すこと | なぜ |
|---|---|---|
| 79 | 丸めが二度在る：出口で c_div + 2Nc₀ ≤ 3c_div、使う側で 3c_div ≤ 12A_𝔩/(mp)。出口の定理は、丸めない量 c_div + 2Nc₀ のまま述べ、比べは、主不等式の側で一度だけ | 不等式は丸めない（code-quality.md）。定数 12 = 3·2·2 の出どころが、式で見える |
| 80 | 同じ定理が二通りに述べてある：`elementary_divisors` と `elementary_divisors_edgeHeckeOperator`。差は、添字の付け替え・移し・丸めだけ。一つを主にし、もう一方は、使い手で直に当てはめるか、短い系に | 同じ対象を二通りで書かない |
| 81 | `exists_edgeConditionData` の仮定 `IsEdgePairing b b'` のうち、使うのは `adjoint` だけ。仮定を、使う性質だけに弱める | 余計な仮定を持たない |

署名の案を、先に出してほしい（#79 は、データ側の定理の新しい署名と、主不等式の側で比べを呼ぶ一行も）。


### D の、その 3 の案（#61・#66・#68）への返事（2026-12-08）

| # | 判定 | 直す点 |
|---|---|---|
| 61（比較作用素の四項） | 直して通す | 方向はよい（四項 gl_j + car + gl_j/2 + frame を段ごとに残し、11/4 は主不等式の `normalizedVolumeLogCost_le` で一度だけ）。(1) 四項の値と、11/4 との比べは、一般の層（D なし）に置き、OperatorHeight.lean:327 の結論を、その値で書く。D の版は、当てはめの略記だけに。(2) 主張の変わる宣言の一覧を、先に出す（`chainReciprocalArchLogBound`、二つの積の補題、Rallis の出口、`chainReciprocalLogBound_add_sum_le_of_level_and_weights`、`liftDeterminantRatioLogError`、定理 C の結論など、十前後の見込み）。(3) 一様の値（一般の版と D の版）は、使い手が無くなったら外す。#30（定理 C を共体積の形に）と同時に入れると、手間が少ない |
| 66（真空点の主な対の逆数） | 通す | なし。任意：名前の `spec` を外し、`…_one_ne_zero` と `norm_map_…_one_le` の二つに分ける |
| 68（`normalizedHeckeValueReciprocal` の名前） | 直して通す | 別の形を勧める：**積だけを定義**にし（ヘッケ値の逆数の積）、`(normQ ^ e)⁻¹ * (…) ^ 2` は、主張の中に式で書く（もとの定義と rfl で一致することは確かめた）。名前が短くなり、補題の名前（案のままだと 55 字）も読める。案のままにする時は：(1) 定義の名前を含む補題二つ（`…_mul_exchangeProd`、`norm_padic_…_le`）の改名を足す。(2) `modulusNormPow` より、コードの欄 `ϑ.normQ` に合わせて `normQPow` |

三つとも、見る版 grh-view で確かめた（study/private/par/for-main/sigD3/ の Check61・Check66・Check68。#61 は、一般の形と D の版の、値と比べの補題を証明まで。段ごとの値での比較作用素族の定理（226 行）と、主不等式で 3T を 11/4·T に替える所は、D の申告のまま）。根拠は REVIEW_D_doc3_20261208.md。


### D の案（#62・#63）と、#61 の一覧への返事（2026-12-08）

| # | 判定 | 直す点 |
|---|---|---|
| 62（比較作用素族の定理を、段の補題に） | 直して通す | (1) 三つの補題は、**公開**にする（文書の証明の概略の段 3・4・5 と、一対一に当たる。文書から引く）。(2) 一つ目は、c を外して、「核の類和 ＝ 第三交換の左辺」の等式にする（証明まで通した。sigD4/Check62.lean）。(3) 計測すると、ファイル全体の時間は、切る前後でほぼ同じ（約 25 秒）。重いのは、族の組み立ての `refine` で、そこは切れていない。速さが目的なら、そこを見る（読みやすさのためだけなら、このままでよい） |
| 63（基準点の非零性） | 直して通す | (1) 非零性は、D なしの一般の形に：`Exchange.lValueProd_ne_zero_of_hasWeight`、`twistedThreePairHeckeProduct_ne_zero`（証明まで通した。sigD4/Check63.lean、Check63L.lean）。D の版は、当てはめの一行に。(2) C の一般の二宣言は、新しいものと並べずに、置き換える。同じ波で入れる。任意：根元の交換の補題（C の持ち場）は、まだ商の形で、D が `eq_div_iff` で積に直している。根元から積の形にできるかを、C と |
| 61 の一覧 | 直して通す | 丸めは、途中に戻っていない。11/4 へまとめるのは、`normalizedVolumeLogCost_le` の一か所だけ。よい。一覧に足すもの：(a) private の `comparisonOperator_rounding_le` が消えるので、中の大きさの比べ二つ（S_j ≤ car、frame ≤ car/4）を、公開の補題として置く（主不等式が使う）。(b) `IsComparisonOperatorFamily.mono_logBound` は、使い手が 0 になる。外す。(c) 一般の `ThetaLift.comparisonOperatorArchLogBound` を、表の行に。(d) 定数関数の系として残した、一様の積の二補題も、使い手が無くなったら外し、`_stageSum` の名前は、元の名前に戻す。(e) 「Unused に在る、ラリスの存在の出口の主張を、段別に直す」の行は、取り下げる（src/Unused/ の中は、直さない決まり）。一様の系が要るなら、Unused の側へ移す |

根拠は study/private/par/for-main/REVIEW_D_doc4_20261208.md。その 4（#79〜#81）は、D の持ち場でない、と分かった（文書役の見込み違い）。監視が配り直す。


### C の、その 4 の案（#79〜#81。単因子の定理）への返事（2026-12-08）

| # | 判定 | 直す点 |
|---|---|---|
| 79（丸めない出口） | 直して通す | 出口と橋の結論を c_div + 2Nc₀ + θm にし、`hm`・`hk`・`h_budget` を外すのは、よい。(1) **12 を含む量（旧 `exceptionalPrimeLoss`、`Finset.markedColengthLoss`）が、名前の付いた途中の量として残っている。** 丸めない量から、主不等式が使う形（5fa/p + 17fa/p）までを、一つの補題の calc で行く（比べは一度だけ）。量が大きくて一度に入らなければ、二つの波に分けてよいが、その時は、残る丸めを、札に書く。(2) Nc₀ ≤ c_div は、巡回 T を作らずに、数の補題として渡す（`IsLargeDegree` を、T を取らない形に直すことが要るかは、未確認。C の見立てで）。(3) `markedElementaryDivisorLoss` は、D を取らない一般の定義と、出口のファイルの略記に分ける。和の中身は印に依らないので、`#Λ * (…)` と書く。(4) 出口の結論も、同じ定義で書き、引数の順を `divisorConstant` に揃える。(5) 主張の変わる宣言の一覧を、先に出す（約 12 件の見込み。REVIEW_C_doc5_20261208.md に挙げた） |
| 80（二通りを一つに） | 通す | なし（一般の `elementary_divisors` を主にし、`_edgeHeckeOperator` は外して、`f ∘ regroup J` で一度移す）。名前空間 `FrobeniusCycle`（由来で付いた名前）は、今回は直さない、でよい（src の 30 ファイル 329 か所。別の波で、名前だけを直す） |
| 81（仮定を弱める） | 通す | `IsEdgeAdjointWeight b` でよい。docstring から、b' の文を外す |

出口と #81 は、見る版 grh-view で証明まで通した。#79 の比べは、数の仮定 Nc₀ ≤ c_div のもとで、証明まで（study/private/par/for-main/sigC5/ の C79Exit・C81Edge・C79Const）。主不等式の側のつなぎは、読んだだけ。


### B の案「周期評価の丸めを一度にする署名」（13:55 の札）への返事（2026-12-08）

返事が遅れた。文書役の見落とし。

**判定：直して通す。** 案（分岐の係数 F と √B を丸めずに C = F·√B と置き、(hN·F√B)² ≤ (H·B·F)²·B = exp(2(3bB log bB + x⁹⁹b² + log F) + x⁹⁹b²) ≤ e^{x²⁰²b²} と、比べを三度から一度に）は、よい。見る版 grh-view（ec6b68504）で、案の形に書き換えた写しが、証明まで通った（study/private/par/for-main/sigB1/LastPathBoundsB1.lean。B が「返事の後に作る」としていた対数の比べも、`D.le_of_hasLogBound` の一行で通る）。直す点：

1. private の abbrev `lastPathBranchingNormFactorAtOne` を、public の `lastPathPeriodNormBound` の中で使う形は、module の体系では通らなかった。public にする。
2. 一般の補題 `hookNumber_mul_periodFactor_sq_le` の仮定 `h_factor` は要らない（外して通った）。名前の `periodFactor` は、使い道から付いた名前。主張の数学から付け直す。
3. 置き換えた後、古い三つ（`hookNumber_mul_periodBound_sq_le_exp` と、private の二つ）は、消す所まで。
4. 非負性の証明は `dsimp; positivity` では通らない。確かめ用のファイルの形で。

**残る点（別の札で、案を出してほしい。急がない）：** 残る一度の丸め（≤ e^{x²⁰²b²}）は、出口 `auxiliaryPeriodNormFactor_le_exp`（下界の側）に在り、主不等式の側ではない。b_aux = x⁹⁹ + x²⁰²b² は、主不等式の側（LogCostBounds）で、もう一度 ≤ 2x₁²b² と丸められる。決まり（丸めるのは主不等式の側で一度だけ）に合わせるには、丸めない量のまま b_aux まで運び、比べを一つにする。b_aux は、定理 C の主張と、文書の多くの所に出るので、主張の変わる宣言の一覧から。


### 文書から見つけた Lean の直し・その 5（文書を snap-20261208-1 に合わせる途中で。2026-12-08）

文書を新しい印に合わせる時、前の版と新しい版を読み比べて見つけたもの。利用者の了承済み。根拠の表：study/private/par/for-main/ALIGN_20261208_finish.md の (5)（括弧の中の番号は、その表の番号）。持ち主は、監視が、ファイルから決めて配る。

**すぐ直すもの（直す形が決まっている）**

| # | 直すこと | 場所 | 決まり |
|---|---|---|---|
| 82（1） | 一様の比較作用素の指数 `ThetaLift.chainReciprocalArchLogBound` と、書き換えの補題 `chainReciprocalArchLogBound_mul_sub_eq` の使い手が、Unused の一般の出口だけ。Unused へ移すか、外す（#61 の返事の (3)） | AutomorphicTheory/ThetaLift/Chains/VolumeReciprocal.lean:161、KeyTheorems/ChainVolume/ChainVolumeLogBounds.lean:31 | 証明に使わない宣言の置き場所 |
| 83（2） | `mul_totalRemainder_le_of_short_target_family_stageSum` の `_stageSum` を、元の名前に戻す（#61 の返事の (d)） | MainProof/MainInequality/TotalRemainderOfShortFamily.lean:341 | 名前 |
| 84（17） | #63 の残り：族の一般の定理は積の形だが、データの側は、商の形から `eq_div_iff` で作っている。根元の交換の補題を、積の形に | ComparisonOperatorFamily.lean:674 | 同じ対象を二通りで書かない |
| 85（9） | #79 の第二波の念押し：例外の素数の損で、丸めた橋 `markedOperatorColength_of_conjugateDisjointImage`（c_div + 2Nc₀ ≤ 3c_div）と、丸めない `isOntoUpToColength_scaledSplitHeckeAtLevel_of_mark` が並んでいる。`Finset.markedElementaryDivisorLoss` は使い手が無い。補題の名前 `three_mul_card_mul_inverse_powers_le` も、丸めた 3 を指したまま | ColengthAtExceptionalPrime.lean:138、MarkOperator.lean:241・276、MeanDepthBound.lean:38 | 不等式は丸めない、二通り |
| 86（6） | 主不等式の側の丸めの補題が、三つのファイルに分かれている（11/4 は LogCostBounds、4/b² は MainInequality の `h_few`、u は TotalRemainderOfShortFamily の `primeLossLogBound_le_errorUnit`）。一つのファイル（LogCostBounds）に集める | 同左 | 丸めるのは、主不等式で一度だけ（場所も一か所に） |
| 87（7） | 損の和を u と比べる所で、5fa/m ≤ 5fa と緩めて、57fa にしている。丸めない係数のまま、u と比べる（余裕は在る） | TotalRemainderOfShortFamily.lean:65 | 不等式は丸めない |
| 88（8） | 定理 B の周りに残る丸め：fac_mom = (1 + 4b⁻⁴)/(1 − b⁻⁴)（(1 + b⁻⁴)² を丸めた）、`sum_hilbertSchmidtNorm_sq_le` の (1 + 3b⁻²⁰)² ≤ 4、`spanningError_le` の三段（err_iso ≤ b⁻⁶ + 4b⁻⁴ ≤ 6b⁻⁴）、名前の無い 3b⁻²⁰（kf ≥ 40 で揃えた数。出どころは b⁻²⁰ + b^(−kf/2)）。出どころの形で運び、比べは主不等式の側へ。主張の変わる宣言の一覧から | KeyTheorems/PoincareMap/FixerBounds.lean:236、NearIsometry.lean:170、SecondMoment.lean:45 | 不等式は丸めない |
| 89（3） | 同じ条件が、構造体の欄と、それを述べ直した補題の両方に在る：`log_N_mem_levelWindow`／`log_N_mem`、`towerDeg_le_card_bPlaces_mul_log_natB`／`towerDeg_le_card_bPlaces_mul`、`weight_eq`（rfl）。欄を、`logB`・段 4 の `M` で述べられる形にして、補題を外す（段の順の制約で出来ないものは、その旨を） | MainProof/Data/Defs.lean:353 ほか | 同じ対象を二通りで書かない |
| 90（4） | 重さが二通り：`weight := placeWeight …` と `offWeight := a / natX₁`。一つの式に | WeightScales | 同じ対象を二通りで書かない |
| 91（15） | 同じ対象の二通り：(i) `heckeReciprocalProd` と、`normalizedLiftVolumeReciprocal` の中の `let heckeReciprocal`。(ii) `scaledBlockPeriodCoefficient` と、補題の結論に直に書いた式。(iii) `translatedProjectedMap` と、`exists_few_translates_finrank_map_ge` の結論に直に書いた写像。定義の方で書く | VolumeReciprocal.lean:72、FinalRestriction.lean、TheoremB.lean | 同じ対象を二通りで書かない |
| 92（16） | 同じ 5 行の証明が二か所（#64 の後の、`formLiftWithLevelIndex` のスカラーの移動）。一行の補題に | ChainPeriods.lean:114、FirstLiftPeriod.lean | 重複 |
| 93（11） | private になったが、文書が証明の段として引く宣言：`span_integral_at_primes_with_short_projected_normSq_le`（定理 A(a) の段）、`normDet_sq_eq_baseFactor_mul_prod_of_rallis`（(H1) の要）、`neg_add_chainVolumeFiniteBound_eq`、`ramifiedLocalSourceModuleAt_eq_upIntegral`。公開に戻す | Spanning.lean:95 ほか | 文書が引く宣言は公開 |
| 94（23） | `h_res`（`c • restrictToY ψ = B ψ(diag)`）を、データの定理の中で出している。`restrictToY` の側の補題に | SeesawIdentity | 小さい |

**署名の案を、先に出してほしいもの（直し方が一つに決まらない）**

| # | 何を考えるか | 場所 |
|---|---|---|
| 95（5） | 段 1（`TowerRanks`）に `0 < natX` が無く、`exp_logX` が段 3 からしか成り立たない。k の引き算が正確であること（`r_add_one`）も、段 5 の補題。段 1 に x ≥ 1 を置けば、段 1 で言える | TowerRanks、AdmissibleData.r_add_one |
| 96（13） | E_pair（`mainPairInverseRatioLogError`）が、無限素点の分と有限素点の分にまたがる。#49 の後は、分けて使っている。二つの定義に分けるか、比べの側で開くか | CriticalPairs.lean:298 |
| 97（20） | 「良いひねり」が、二つの述語の組で書いて在る。一つの述語に | GoodTwists |
| 98（14） | 段の貼り合わせの指数 gl_j が、七つの数を入れた長い当てはめ。数を束ねた定義に（文書の定義に、式で書けるように） | ComparisonOperatorFamily.lean:259 |
| 99（12） | 打ち消しの回り道：系は、共体積の形の結論から h_product を作り直して、打ち消しの補題に入れる。打ち消しの補題の、z の二つの仮定は le_rfl で埋めている。格子の定理の入口を、無限・有限の二つの欄で受ける形にし、z の欄を外せるか | TotalRemainderOfShortFamily.lean、ShortFamilyBound.lean:76 |
| 100（21） | #Φ_a を掛けない、素点ごとの形 m(s_∞(a) − s_main) − a log p_N ≤ 32a log b の宣言が無い。局所の形を宣言に | CompositeLiftBounds.lean:86 |

今回は出さないもの：数・使い道で付いた名前（表の 10。名前の直しの回で、まとめて）、積公式と Mathlib（表の 19。#71 で、自前の補題を残すと決めた）、150 行の証明（表の 24。速さの一覧の側）。

### そのほか

- 次の印は、メインか人が求めた時に付けてほしい。
