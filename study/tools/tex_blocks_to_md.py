"""TeX の文書の一部（行の範囲）を Markdown に変換する。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/tex_blocks_to_md.py <file.tex> <開始行>-<終了行> [...]
study/notes の文書から、Lean のコードの分析の部分を HTML 用の Markdown（study/notes/code-analysis.md）に移すために作った。
対応するもの：\\section・\\subsection（見出し）、\\paragraph、tabular（\\toprule・\\midrule・\\multicolumn）、itemize・enumerate、
Verbatim（コードの塊）、quote、\\lean・\\src・\\leanh・\\srch（`…`）、\\textbf（**…**）、\\textit、\\interp、$…$（そのまま）、
\\\\（改行）、\\newline（<br>）、~ と \\ref（落とす）。完全な変換ではない（文書で使っている範囲だけ）。
"""
import re
import sys


def inline(s):
    s = re.sub(r"\\(lean|src|leanh|srch)\{([^{}]*)\}", r"`\2`", s)
    s = re.sub(r"\\textbf\{((?:[^{}]|\{[^{}]*\})*)\}", r"**\1**", s)
    s = re.sub(r"\\textit\{([^{}]*)\}", r"*\1*", s)
    s = s.replace("\\interp", "解釈（推測を含む）：")
    s = re.sub(r"節「\\nameref\{[^}]*\}」", "（文書の節）", s)
    s = re.sub(r"(補題|定理|定義|注意|系)~\\ref\{[^}]*\}", r"\1（文書）", s)
    s = re.sub(r"~?\\ref\{[^}]*\}", "", s)
    s = s.replace("\\newline", "<br>").replace("\\small", "").replace("\\footnotesize", "")
    s = s.replace("---", "—").replace("--", "–")
    s = s.replace("\\%", "%").replace("~", " ")
    return s.strip()


def convert(lines):
    out = []
    i = 0
    stack = []
    while i < len(lines):
        ln = lines[i].rstrip("\n")
        t = ln.strip()
        if t.startswith("\\begin{tabular}"):
            rows = []
            i += 1
            while not lines[i].strip().startswith("\\end{tabular}"):
                rows.append(lines[i].strip())
                i += 1
            body = " ".join(r for r in rows if r not in ("\\toprule", "\\midrule", "\\bottomrule"))
            cells = [r.strip() for r in body.split("\\\\") if r.strip()]
            table = []
            for r in cells:
                r = r.replace("\\toprule", "").replace("\\midrule", "").replace("\\bottomrule", "").strip()
                m = re.match(r"\\multicolumn\{(\d+)\}\{[^}]*\}\{(.*)\}$", r)
                if m and "&" not in r:
                    table.append([inline(m.group(2))])
                    continue
                parts = re.split(r"(?<!\\)&", r)
                row = []
                for p in parts:
                    mm = re.match(r"\s*\\multicolumn\{(\d+)\}\{[^}]*\}\{(.*)\}\s*$", p)
                    if mm:
                        row += [inline(mm.group(2))] + [""] * (int(mm.group(1)) - 1)
                    else:
                        row.append(inline(p))
                table.append(row)
            ncol = max(len(r) for r in table)
            out.append("")
            for k, r in enumerate(table):
                r = r + [""] * (ncol - len(r))
                out.append("| " + " | ".join(c.replace("|", "｜") for c in r) + " |")
                if k == 0:
                    out.append("|" + "---|" * ncol)
            out.append("")
        elif t.startswith("\\begin{Verbatim}"):
            out.append("```")
            i += 1
            while not lines[i].strip().startswith("\\end{Verbatim}"):
                out.append(lines[i].rstrip("\n"))
                i += 1
            out.append("```")
        elif re.match(r"\\begin\{(itemize|enumerate)\}", t):
            stack.append("1." if "enumerate" in t else "-")
        elif re.match(r"\\end\{(itemize|enumerate)\}", t):
            stack.pop()
            out.append("")
        elif t.startswith("\\item"):
            out.append("  " * (len(stack) - 1) + stack[-1] + " " + inline(t[len("\\item"):]))
        elif t.startswith("\\section"):
            out.append("### " + inline(re.sub(r"\\section\*?\{(.*)\}.*", r"\1", t)))
        elif t.startswith("\\subsection"):
            out.append("#### " + inline(re.sub(r"\\subsection\*?\{(.*)\}.*", r"\1", t)))
        elif t.startswith("\\paragraph"):
            m = re.match(r"\\paragraph\{(.*?)\}(.*)", t)
            out.append("**" + inline(m.group(1)) + "**" + (" " + inline(m.group(2)) if m.group(2) else ""))
        elif t in ("\\begin{center}", "\\end{center}", "\\begin{quote}\\small", "\\end{quote}", "\\begin{quote}"):
            pass
        elif t.startswith("\\begin{remark}") or t.startswith("\\end{remark}"):
            if t.startswith("\\begin{remark}"):
                m = re.match(r"\\begin\{remark\}\[(.*)\]", t)
                out.append("**注意" + ("（" + inline(m.group(1)) + "）" if m else "") + "**")
        elif t.endswith("\\\\") and stack == []:
            out.append("> " + inline(t[:-2]))
        else:
            if stack and out and t and not t.startswith("\\"):
                out[-1] += " " + inline(t)
            else:
                out.append(inline(t))
        i += 1
    return "\n".join(out)


def main():
    lines = open(sys.argv[1], encoding="utf-8").readlines()
    for rg in sys.argv[2:]:
        a, b = map(int, rg.split("-"))
        print(convert(lines[a - 1:b]))
        print()


if __name__ == "__main__":
    main()
