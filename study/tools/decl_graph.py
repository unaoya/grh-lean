"""一つの宣言の証明の依存（New の部分）を、宣言ごとの図と表にする。読むだけ。

使い方：python3 -I study/tools/decl_graph.py <版> <宣言> <出力名> [--title 題] [--min-lines N]
  --min-lines N：図では N 行未満の定理を省き、それを通る依存はつなぎ直す（表には全部載せる）。
  --stop 名前：その宣言は箱として扱い、中には入らない（図では丸）。例：多変数の正規形で、一変数の正規形を箱にする。
  --hide モジュールの接頭辞：そのモジュールの宣言を図から省く（データの設定など。表には載せる）。
  --theorems-only：図には定理だけを描く（定義・構造体は省き、それを通る依存はつなぎ直す）。
  study/data/<版>/<出力名>.md に書く（標準出力にも出す）。
- New の部分は New の中の辺だけでたどる（Lib → New の辺は見かけだけ）。Lib は箱として、直接使う Lib の宣言を
  フォルダごとに数え、New の宣言の多くから使われるものを挙げる。
- 図：推移的な辺を省き、モジュールの中の節（`/-! ## …` の見出し）ごとに枠でまとめる。二重枠が根。
- 表：宣言、場所、種類、行数、docstring の最初の文。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, md_table  # noqa: E402
from jet_estimates_graph import reduce_edges  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def src_lines(ed, module, cache={}):
    key = (ed, module)
    if key not in cache:
        path = os.path.join(ROOT, ed, "src", *module.split(".")) + ".lean"
        cache[key] = open(path, encoding="utf-8").read().splitlines() if os.path.exists(path) else []
    return cache[key]


def section_of(ed, module, line):
    """宣言の行より前の、最後の `## ` 見出し（ファイル冒頭のモジュールの注釈の中の見出しは数えない）。無ければ「準備」。"""
    lines = src_lines(ed, module)
    start = 0
    for i, ln in enumerate(lines):  # 最初の /-! … -/ （モジュールの注釈）を飛ばす
        if ln.lstrip().startswith("/-!"):
            for j in range(i, len(lines)):
                if "-/" in lines[j]:
                    start = j + 1
                    break
            break
    sec = "準備"
    for i in range(start, min(line, len(lines))):
        m = re.match(r"\s*(?:/-!\s*)?##\s+(.*?)\s*(?:-/)?$", lines[i])
        if m and not lines[i].lstrip().startswith("###"):
            sec = m.group(1)
    return sec


def first_sentence(ed, module, line):
    """宣言表の行（docstring の始まり）から docstring の最初の文。"""
    lines = src_lines(ed, module)
    k = line - 1
    if k >= len(lines) or not lines[k].lstrip().startswith("/--"):
        return ""
    txt = []
    for ln in lines[k:k + 30]:
        txt.append(ln.strip())
        if "-/" in ln:
            break
    s = " ".join(txt).replace("/--", "").replace("-/", "").strip()
    m = re.match(r"(.+?\.)(\s|$)", s)
    s = m.group(1) if m else s
    return s[:240].replace("|", "｜")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    ed, root_name, outname = args[:3]
    title = sys.argv[sys.argv.index("--title") + 1] if "--title" in sys.argv else root_name
    buf = []

    def print(*a):  # noqa: A001
        builtins.print(*a)
        buf.append(" ".join(str(x) for x in a))
    g = Graph(ed, drop_shared_proofs=True)
    r = g.resolve(root_name)
    C = g.closure([r])
    stops = [g.resolve(sys.argv[i + 1]) for i, a in enumerate(sys.argv) if a == "--stop"]
    N = g.closure([r], ban={n for n in C if not g.is_new(n)}, stop=set(stops))
    lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
    print(f"## {ed}：{title}\n")
    print(f"根 `{r}`（{g.module(r)}:{g.decls[r]['line']}）。閉包：New の宣言 {len(N)}（定理 {sum(g.decls[n]['kind'] == 'thm' for n in N)}、"
          f"行数の合計 {sum(lines(n) for n in N)}）、Lib の宣言 {sum(1 for n in g.closure([r], stop=set(stops)) if not g.is_new(n))}、"
          f"New のモジュール：" + "、".join(f"`{m.removeprefix('New.')}`" for m in sorted({g.module(n) for n in N})) + "。\n")
    print("（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。"
          + ("箱として扱い中に入らない宣言：" + "、".join(f"`{x}`" for x in stops) + "。" if stops else "") + "）\n")
    # 図
    minl = int(sys.argv[sys.argv.index("--min-lines") + 1]) if "--min-lines" in sys.argv else 0
    hides = [sys.argv[i + 1] for i, a in enumerate(sys.argv) if a == "--hide"]
    only_thm = "--theorems-only" in sys.argv
    shown = {n for n in N if n == r or n in stops or
             ((g.decls[n]["kind"] != "thm" and not only_thm or g.decls[n]["kind"] == "thm" and lines(n) >= minl)
              and not g.module(n).startswith(tuple(hides)))}
    nodes = sorted(shown)

    def visible_succ(x):  # 省いた宣言を通り抜けて、見える宣言まで
        out, seen, st = set(), set(), list(g.succ[x] & N)
        while st:
            y = st.pop()
            if y in seen or y == x:
                continue
            seen.add(y)
            if y in shown:
                out.add(y)
            else:
                st.extend(g.succ[y] & N)
        return out
    succ = {x: visible_succ(x) for x in nodes}
    red = reduce_edges(nodes, succ)
    ids = {n: f"d{i}" for i, n in enumerate(nodes)}
    groups = collections.defaultdict(list)
    for n in nodes:
        sec = section_of(ed, g.module(n), int(g.decls[n]["line"] or 0))
        groups[(g.module(n), sec)].append(n)
    short = lambda n: n.removeprefix("New.").removeprefix("CMLattice.").removeprefix("Parameters.")
    print("```mermaid\nflowchart TD")
    for k, ((m, sec), ms) in enumerate(sorted(groups.items(), key=lambda kv: (kv[0][0], int(g.decls[kv[1][0]]["line"] or 0)))):
        ms = [n for n in ms if n in shown]
        if not ms:
            continue
        label = m.split(".")[-1] + (f"：{sec}" if sec else "")
        print(f'  subgraph s{k}["{label.replace(chr(34), "")}"]')
        for n in ms:
            if n in stops:
                print(f'    {ids[n]}(["箱：{short(n)}"])')
            else:
                print(f'    {ids[n]}[["{short(n)}"]]' if n == r else f'    {ids[n]}["{short(n)}"]')
        print("  end")
    for x in nodes:
        for y in sorted(red[x]):
            print(f"  {ids[x]} --> {ids[y]}")
    print("```\n")
    print("図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根" + ("、丸は箱" if stops else "") + "。"
          + (f"{minl} 行未満の定理" + ("、定義と構造体" if only_thm else "") + ("と、モジュール " + "・".join(f"`{h}`" for h in hides) + " の宣言" if hides else "")
             + f"（合わせて {len(N) - len(shown)} 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。" if minl or hides else "") + "\n")
    # 表
    rows = []
    for n in sorted(nodes, key=lambda n: (g.module(n), int(g.decls[n]["line"] or 0))):
        rows.append([f"`{short(n)}`", f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}", g.decls[n]["kind"], lines(n),
                     first_sentence(ed, g.module(n), int(g.decls[n]["line"] or 0))])
    print(md_table(["宣言", "場所", "種類", "行数", "docstring の最初の文"], rows) + "\n")
    # Lib の入り口
    use = collections.Counter()
    for x in N:
        for y in g.succ[x]:
            if not g.is_new(y):
                use[y] += 1
    print(f"Lib の入り口：New の宣言が直接使う Lib の宣言 {len(use)}。フォルダごと：" +
          "、".join(f"`{f}`（{c}）" for f, c in g.count_by(set(use), level=3).most_common(10)) + "\n")
    top = [(y, c) for y, c in use.most_common() if g.decls[y]["kind"] == "thm" and g.decls[y].get("instance") != "1"
           and not y.split(".")[-1].startswith("inst")][:15]
    print(md_table(["よく使う Lib の定理", "場所", "使う New の宣言の数"],
                   [[f"`{short(y)}`", f"{g.module(y)}:{g.decls[y]['line']}", c] for y, c in top]) + "\n")
    out = os.path.join(ROOT, "study", "data", ed, outname + ".md")
    open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
