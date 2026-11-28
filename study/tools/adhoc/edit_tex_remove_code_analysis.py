"""mainineq-grh.tex と outline-jet.tex から、Lean のコードの分析の部分を外す（2026-11-28、一回だけ実行）。
外した部分は make_code_analysis_md.py で study/notes/code-analysis.md に移してある（HTML の節「文書から移したコードの分析」）。
数学として必要な内容は短い文章で残す。"""
import re

HTML = r"HTML の節「文書から移したコードの分析」（\src{study/report/<版>/index.html}）"


def cut(s, start, end, new):
    a = s.index(start)
    b = s.index(end, a)
    return s[:a] + new + s[b:]


p = "study/notes/mainineq-grh.tex"
s = open(p, encoding="utf-8").read()
# この文書について：案内を足す
s = s.replace("定理 A・B・C の証明の中身は読んでいない。\n",
              "定理 A・B・C の証明の中身は読んでいない。Lean のコード全体の分析（依存の閉包、フォルダごとの集計、宣言の分布）は、" + HTML + "にまとめた。\n", 1)
# 1. 余体積の宣言の分布：節ごと外す
s = cut(s, r"\section{余体積に関わる宣言の分布と依存}", r"\section{下界の要}", "")
# 2. 性格の表から宣言の数を外す
s = s.replace("ハダマールで機械的に（31 宣言）", "ハダマールで機械的に").replace("積公式（88 宣言）＋体積の比の高さ", "積公式＋体積の比の高さ")
s = s.replace("形式が短いこと（A(a)、New 4,054）", "形式が短いこと（A(a)）").replace("ひねりとの体積の比（New 6,954）", "ひねりとの体積の比")
# 3. 依存の閉包の二つの小節 → 数学の要約
s = cut(s, r"\subsection{依存の閉包で見る：数論の宣言はどちらに現れるか}", r"\section{上界の中身：長さはどこから来るか}",
        r"""\subsection{数論の道具はどちらで使うか}

依存の閉包を両版で比べると（集計は """ + HTML + r"""）：
\begin{itemize}[leftmargin=*]
\item ガロア表現・$p$ 進ホッジ理論・比較定理・エタールコホモロジー・志村多様体の整モデル・合同（Selmer 群）は、grh では\textbf{下界（定理 C）でだけ}使う。
\item 上界（A・B）も純粋にアルキメデス的ではなく、CM 理論（CM 格子のテータ関数、形式群、等分点の値の整数性）と、素点・局所体・付値という古典的な算術を使う。上界にだけ現れる部分の中心は、ヴェイユ表現・テータ持ち上げ・シーソー、ポアンカレ級数・ベッセル関数・二次モーメントで、具体的な関数の積分の評価と実群の表現論。
\item compact では、定理 B の中の次元の等式（目標の次元 ＝ 定値空間 $W_j$ の良い形式の次元。ヘッケ作用素のトレースが二つのユニタリ群の良い形式の上で等しいことの $T = 1$ の場合）の示し方が違う。grh は、良い形式への射影をラベルの冪等元に分け、試験関数が一つの分解する素点でカスプ的であることを示して簡単な跡公式を当てる。compact は、ラベルの剛性（ヘッケ固有系ごとに、選んだ素点で現れる原始的なラベルは高々一つ）を、保型形式に付くガロア表現の局所大域整合性から示して使う。\interp B で使うのは「目標の次元 $\le$ 主レベルの形式の次元」の向きだけで、数学として数論幾何が要るのは C の方。
\end{itemize}

""")
# 4. 上界が Lib から使うもの → 一文
s = cut(s, r"\subsection{上界が Lib から使うもの}", r"\section{下界の中身：主項はどこから来るか}",
        r"""\subsection{上界が使う既知の理論}

上界が使う既知の理論（Lib）は、主に、ヴェイユ表現（構成と模型、双対対、テータ持ち上げ、ベッセル周期）、アデールのユニタリ群の保型形式（ポアンカレ級数、トレースの比較）、$U(p,q)$ の離散系列（ベッセル関数、ハール測度、局所テータ対応）、$\mathrm{GL}(n)$ の多項式表現、CM 楕円曲線のテータ関数と形式群、素点と局所体、有限体の上の $\mathrm{GL}_n$ の表現、局所密度とジーゲルの質量公式（フォルダごとの数は """ + HTML + r"""）。

""")
# 5. 四つの材料の表：閉包の列を外す
a = s.index(r"\paragraph{四つの材料。}"); b = s.index(r"\end{center}", a) + len(r"\end{center}")
s = s[:a] + r"""\paragraph{四つの材料。}定理 C は \lean{covolume_add_index_nonneg} に次の四つを入れる：(1) 族を基底に補う\textbf{補助の形式}（grh \lean{exists_span_isAuxiliaryForm_eq_top}、compact \lean{crude_rows}）、(2) \textbf{素数ごとのひねり}（grh \lean{exists_isRegularFamily}、compact \lean{exists_isFitFamily}）、(3) \textbf{持ち上げの単射性}（grh \lean{injective_lift_targetLattice}）、(4) \textbf{体積の比の高さ}（grh \lean{heightLe_chainDeterminant_one_div}、compact \lean{heightLe_volume_ratio_sq}。主項はここから）。""" + s[b:]
# 6. 部品の対応：表を数学の箇条書きに
a = s.index(r"\subsection{部品の対応（数論幾何でない部分）}"); b = s.index(r"\subsection{良いひねりと数論幾何}")
s = s[:a] + r"""\subsection{部品（数論幾何でない部分）}

どの部品も、テータ対応の明示的な恒等式で、ひねりを変えたときの変化をヘッケ L 値に押し込める種類の議論（両版のフォルダとの対応は """ + HTML + r"""）。
\begin{enumerate}[leftmargin=*]
\item \textbf{鎖を分ける}：持ち上げと降下の三角形、正方形の可換性（上がって下がる $=$ 下がって上がる、L 値の因子を除く）、交換恒等式（補空間の階数のテータ積分が定数倍で一致し、定数は L 値。Siegel--Weil 型）、有限環の上の線形代数。
\item \textbf{一本の持ち上げ}：比較作用素 $U_\vartheta = \mathrm{glue}_\vartheta \mathrm{glue}_\vartheta^*$（ひねりによらないテータ級数を三回の交換で貼る）。$Q$ の外で整、$\vartheta = 1$ で短い、偽の持ち上げに直交。積が張ること（最大値の点の周りの解析）、偽の持ち上げの周期が消えること（降下の塔）。
\item \textbf{ヘッケ値の比}：ランク 1 の持ち上げのノルム $=$ L 値（Rallis）、$s_\infty$ と試験形式の付値。
\item \textbf{補助の形式}：二つのユニタリ群の格子の中の経路。曲がり一回 $=$ 正方形一つ（L 値の比を一つ払う）、$m^2$ 回で最初の経路から最後の経路へ。本数 $\le 4d/b^2$ なのでコストは誤差。
\item \textbf{まとめ}：積公式。
\end{enumerate}

""" + s[b:]
# 7. Lib のフォルダの中身・どこから届くか → 数学の要約
s = cut(s, r"\paragraph{Lib のフォルダの中身。}", r"\subsection{上界と下界の対比}",
        r"""\paragraph{数論幾何の塔。}使う既知の理論は、ガロア表現（定値ユニタリ群の保型形式にガロア表現を付ける、局所大域整合性）、志村多様体（整モデル、Eichler--Shimura、固有系でコホモロジーからガロア表現を切り出す）、スキームのコホモロジー（エタール、底変換）、$p$ 進比較定理、$p$ 進ホッジ理論（周期環、クリスタリン表現、Kisin 加群）。\interp これらは一つの塔で、志村多様体のコホモロジーから固有形式のガロア表現を切り出し、それが $\ell$ でクリスタリンであることを示すための土台。ガロアコホモロジーは類体論の側にある。

\paragraph{どこで使うか。}grh では、これらの理論は良いひねりの存在を示すためにだけ使う（良いひねりの存在を除くと、一般的な補題しか届かない）。compact では、ラベルの剛性（B と C のトレースの比較）にも使う。類体論（素点、ヘッケ指標）と有限体の上の $\mathrm{GL}_n$ の表現（ラベル）は、両版とも良いひねりの外でも使う（集計は """ + HTML + r"""）。

""")
# 8. 合流点 → 要約
s = cut(s, r"\subsection{調べ方：二つの導出の合流点}", r"\subsection{下界の主要な組の比：四つの因子}",
        r"""\subsection{二つの導出の合流点}

上界で main が出る補題（補題~\ref{lem:archsize}、補題~\ref{lem:collision}）と、下界で main が出る補題（補題~\ref{lem:mainpair}）の依存を比べると、両版とも、二つの導出は次の三つの部品で合流する（調べ方と表は """ + HTML + r"""）：
\begin{enumerate}[leftmargin=*]
\item jet のアルキメデス的な大きさの評価（コーシー型。grh \lean{sqrt_weylNormSq_schurJet_le_of_isVacuumCombination}）。
\item 標準データのテータ持ち上げは付値を上げる（grh \lean{omega_mem_raises_of_schurJet_le}）。
\item 分解しない素数でのテータ積の正規形（フロベニウス合同。grh \lean{exists_hasNormalForm}）。
\end{enumerate}
つまり両側とも、\textbf{$K$ による CM を持つ楕円曲線のテータ関数の積のテイラー係数（jet）}の、大きさと整除性を数えている。

""")
# 9. jet の道具の共有 → 要約
s = cut(s, r"\subsection{jet を調べる道具は共有されている}", r"\subsection{jet に結びつける手続きは違う}",
        r"""\subsection{jet を調べる道具は共有されている}

正規形、真空の整数性、CM 体と素点、jet のアルキメデス的な評価は、上界と下界で同じものを使う。分かれるのは整除性の評価の向きだけで、上界は「少なくともこれだけ割り切れる」（下からの評価）、下界は「これ以上は割り切れない」（鋭さ）を使う（両版の集計は """ + HTML + r"""）。

""")
# 10. 手続きのフォルダの表と「共通の部分」の文を外す
a = s.index(r"\subsection{jet に結びつける手続きは違う}"); a = s.index(r"\begin{center}", a); b = s.index(r"\begin{remark}[まとめ]", a)
s = s[:a] + r"""（それぞれの側だけで使う部分の集計は """ + HTML + r"""。）

""" + s[b:]
open(p, "w", encoding="utf-8").write(s)

p = "study/notes/outline-jet.tex"
s = open(p, encoding="utf-8").read()
s = cut(s, r"\section*{付録　Lean での場所（両版）}", r"\end{document}", "")
s = s.replace("Lean のコードは引かない。", "Lean のコードは引かない。各部の主張の Lean での場所（両版）は、" + HTML + "にある。", 1)
open(p, "w", encoding="utf-8").write(s)
print("done")
