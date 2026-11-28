"""`New` の依存グラフの構造の整理。読むだけ。

使い方：python3 -I study/tools/graph_new.py <接頭辞> <出力の Markdown>
例：python3 -I study/tools/graph_new.py study/data/grh-compact/decls study/data/grh-compact/new-graph.md

グラフ：ノードは、自動で作られた宣言を親に寄せた宣言（summarize_decls.py と同じ寄せ方）。
辺 u → v は「u の型か値が v を使う」。New.grh の閉包だけを見る。

出す見方：
1. 強連結成分（輪）の有無。
2. フォルダの間の辺の数（New のフォルダどうし、New → Lib）。フォルダの間の輪。
3. 層：葉からの高さ（最長の道）。New の宣言の高さの分布。
4. 支配木：仮想の根（New.grh を指す）から、ある宣言を通らずには届かない宣言の集まり。
   v が w を支配する ＝ 根から w への道は、どれも v を通る。支配する New の宣言の数が多いものが、議論の「関所」。
5. ハブ：New の中で多く使われる宣言（語彙）、多くを使う宣言。
6. New から直接使われる Lib の宣言（出口）の数。
"""
import collections
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from summarize_decls import ROOTS, read_tsv, fold_parents, role  # noqa: E402


def load(pre):
    decls = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    deps = {r["name"]: r["type_deps"].split() + r["value_deps"].split() for r in read_tsv(pre + ".deps.tsv")}

    parent = fold_parents(decls)
    for n in [n for n, q in parent.items() if q is None]:
        del decls[n]
    succ = collections.defaultdict(set)
    for n, ds in deps.items():
        pn = parent.get(n)
        if pn is None:
            continue
        for m in ds:
            if parent.get(m) and parent[m] != pn:
                succ[pn].add(parent[m])
    nodes = {parent[n] for n in decls}
    return decls, nodes, succ


def reachable(succ, roots):
    seen, stack = set(roots), list(roots)
    while stack:
        n = stack.pop()
        for m in succ[n]:
            if m not in seen:
                seen.add(m)
                stack.append(m)
    return seen


def tarjan(nodes, succ):
    index, low, onstack, stack, comps = {}, {}, set(), [], []
    counter = 0
    for s in nodes:
        if s in index:
            continue
        work = [(s, iter(succ[s]))]
        index[s] = low[s] = counter
        counter += 1
        stack.append(s)
        onstack.add(s)
        while work:
            v, it = work[-1]
            advanced = False
            for w in it:
                if w not in nodes:
                    continue
                if w not in index:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    onstack.add(w)
                    work.append((w, iter(succ[w])))
                    advanced = True
                    break
                if w in onstack:
                    low[v] = min(low[v], index[w])
            if advanced:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    onstack.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                comps.append(comp)
    return comps


def dominators(root, succ, nodes):
    """Cooper–Harvey–Kennedy の反復法。succ は root から届く範囲だけを見る。"""
    order, seen = [], {root}
    stack = [(root, iter(sorted(succ[root])))]
    while stack:
        v, it = stack[-1]
        for w in it:
            if w in nodes and w not in seen:
                seen.add(w)
                stack.append((w, iter(sorted(succ[w]))))
                break
        else:
            stack.pop()
            order.append(v)
    rpo = list(reversed(order))
    num = {v: i for i, v in enumerate(rpo)}
    pred = collections.defaultdict(list)
    for v in rpo:
        for w in succ[v]:
            if w in num:
                pred[w].append(v)
    idom = {root: root}

    def intersect(a, b):
        while a != b:
            while num[a] > num[b]:
                a = idom[a]
            while num[b] > num[a]:
                b = idom[b]
        return a

    changed = True
    while changed:
        changed = False
        for v in rpo[1:]:
            ps = [p for p in pred[v] if p in idom]
            new = ps[0]
            for p in ps[1:]:
                new = intersect(p, new)
            if idom.get(v) != new:
                idom[v] = new
                changed = True
    return idom


def folder(module, depth=2):
    parts = module.split(".")
    return ".".join(parts[:depth]) if len(parts) > depth else module


def main(pre, out):
    decls, nodes, succ = load(pre)
    ROOT = "<root>"
    succ[ROOT] = set(ROOTS)
    closure = reachable(succ, [ROOT])
    closure.discard(ROOT)
    mod = {n: decls[n]["module"] for n in closure}
    is_new = {n: mod[n].startswith("New") or mod[n] in ("Main", "Statements") for n in closure}
    new_nodes = {n for n in closure if is_new[n]}
    lines = []
    w = lines.append
    w(f"# New の依存グラフの構造：`{pre}`\n")
    w("生成：`study/tools/graph_new.py`。ノードは自動生成の宣言を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ。機械の集計。\n")
    edges_new = sum(1 for n in new_nodes for m in succ[n] if m in new_nodes)
    edges_lib = sum(1 for n in new_nodes for m in succ[n] if m in closure and not is_new[m])
    w(f"- 閉包のノード：{len(closure)}。うち New（と Main・Statements）：{len(new_nodes)}")
    w(f"- New → New の辺：{edges_new}。New → Lib の辺：{edges_lib}")

    # 1. 強連結成分
    comps = tarjan(closure, succ)
    big = [c for c in comps if len(c) > 1]
    w(f"- 輪（2 つ以上のノードの強連結成分）：{len(big)}")
    for c in sorted(big, key=len, reverse=True)[:10]:
        w(f"    - {len(c)} ノード：" + "、".join(f"`{x}`" for x in sorted(c)[:6]) + (" …" if len(c) > 6 else ""))
    w("")

    # 宣言の高さ（輪は畳む）を先に計算する
    comp_id = {}
    for i, c in enumerate(comps):
        for x in c:
            comp_id[x] = i
    dsucc = collections.defaultdict(set)
    for n in closure:
        for m in succ[n]:
            if m in closure and comp_id[m] != comp_id[n]:
                dsucc[comp_id[n]].add(comp_id[m])
    hgt = {}
    for i in range(len(comps)):  # Tarjan の出力は逆位相順（使われる側が先）
        hgt[i] = 1 + max((hgt[j] for j in dsucc[i]), default=-1)

    # 2. フォルダの間
    w("## 1. New のフォルダの間の辺\n")
    w("行が使う側、列が使われる側。数は宣言の間の辺の本数。対角（同じフォルダの中）は除く。"
      "フォルダは、宣言の高さ（2 節）の中央値の大きい順（上ほど議論の上の段）。"
      "対角より左下の数は「上の段が下の段を使う」順向きの辺、右上の数は逆向きの辺。\n")
    fe = collections.Counter()
    for n in new_nodes:
        for m in succ[n]:
            if m in new_nodes:
                a, b = folder(mod[n]), folder(mod[m])
                if a != b:
                    fe[(a, b)] += 1
    folders = sorted({folder(mod[n]) for n in new_nodes},
                     key=lambda f: -sum(1 for n in new_nodes if folder(mod[n]) == f))
    short = {f: (f if f in ("New.Main", "Main") else f.replace("New.", "")) for f in folders}
    med = {}
    for f in folders:
        hs = sorted(hgt[comp_id[n]] for n in new_nodes if folder(mod[n]) == f)
        med[f] = hs[len(hs) // 2]
    folders.sort(key=lambda f: -med[f])
    fwd = sum(k for (a, b), k in fe.items() if folders.index(a) < folders.index(b))
    back = sum(k for (a, b), k in fe.items() if folders.index(a) > folders.index(b))
    w(f"順向きの辺 {fwd}、逆向きの辺 {back}（{back / (fwd + back):.1%}）。\n")
    w("| フォルダ | 宣言 | 高さの中央値 |")
    w("|---|---:|---:|")
    for f in folders:
        w(f"| {short[f]} | {sum(1 for n in new_nodes if folder(mod[n]) == f)} | {med[f]} |")
    w("")
    w("| 使う側 \\ 使われる側 | " + " | ".join(short[f] for f in folders) + " |")
    w("|---|" + "---:|" * len(folders))
    for a in folders:
        w(f"| **{short[a]}** | " + " | ".join(str(fe[(a, b)]) if fe[(a, b)] else "" for b in folders) + " |")
    w("")
    # フォルダの間の輪
    fsucc = collections.defaultdict(set)
    for (a, b) in fe:
        fsucc[a].add(b)
    fcomps = [c for c in tarjan(set(folders), fsucc) if len(c) > 1]
    w(f"フォルダの間の輪（強連結成分）：{len(fcomps)}")
    for c in fcomps:
        w("- " + "、".join(short[f] for f in sorted(c)))
    w("")
    # 輪を畳んだ順序（使う側が上）
    comp_of = {}
    for i, c in enumerate(tarjan(set(folders), fsucc)):
        for f in c:
            comp_of[f] = i
    csucc = collections.defaultdict(set)
    for (a, b) in fe:
        if comp_of[a] != comp_of[b]:
            csucc[comp_of[a]].add(comp_of[b])
    height = {}

    def h(c):
        if c not in height:
            height[c] = 1 + max((h(d) for d in csucc[c]), default=-1)
        return height[c]
    groups = collections.defaultdict(list)
    for f in folders:
        groups[h(comp_of[f])].append(short[f])
    w("フォルダの層（輪は一つに畳む。高さ＝使われる側へ下る最長の段数。0 が一番下）：\n")
    w("| 高さ | フォルダ |")
    w("|---:|---|")
    for k in sorted(groups, reverse=True):
        w(f"| {k} | " + "、".join(sorted(groups[k])) + " |")
    w("")

    # 3. 層（宣言の高さ）
    w("## 2. 層：葉からの高さ\n")
    w("高さ＝その宣言から依存をたどって葉（本体の外だけを使う宣言）まで下る最長の段数。Lib も含めて数える。\n")
    hist = collections.Counter(hgt[comp_id[n]] for n in new_nodes)
    w("| 高さ | New の宣言 |")
    w("|---:|---:|")
    for k in sorted(hist):
        w(f"| {k} | {hist[k]} |")
    w("")
    w("高さの上位（New）：\n")
    for n in sorted(new_nodes, key=lambda x: -hgt[comp_id[x]])[:15]:
        w(f"- {hgt[comp_id[n]]}：`{n}`（{mod[n]}）")
    w("")

    # 4. 支配木
    idom = dominators(ROOT, succ, closure | {ROOT})
    children = collections.defaultdict(list)
    for v, d in idom.items():
        if v != ROOT:
            children[d].append(v)
    # 支配する New の宣言の数
    size = {}
    order = []
    stack = [ROOT]
    while stack:
        v = stack.pop()
        order.append(v)
        stack.extend(children[v])
    for v in reversed(order):
        size[v] = (1 if v in new_nodes else 0) + sum(size[c] for c in children[v])

    # New の宣言だけに射影した支配木（New でない祖先を飛ばす）
    def new_parent(v):
        p = idom[v]
        while p != ROOT and p not in new_nodes:
            p = idom[p]
        return p
    nchildren = collections.defaultdict(list)
    for v in new_nodes:
        nchildren[new_parent(v)].append(v)
    w("## 3. 支配木（議論の関所）\n")
    w("v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数（v を含む）。"
      "支配される宣言は、v の証明のためだけにある。New の宣言だけを残して描き、支配する数が 15 以上のものを出す。\n")
    w("```")
    def show(v, depth):
        kids = sorted(nchildren[v], key=lambda x: -size[x])
        for c in kids:
            if size[c] < 15:
                continue
            w("  " * depth + f"{c}  [{size[c]}]  ({mod[c].replace('New.', '')})")
            show(c, depth + 1)
    show(ROOT, 0)
    w("```\n")
    top_level = sorted(nchildren[ROOT], key=lambda x: -size[x])
    small = [c for c in top_level if size[c] < 15]
    w(f"根の直下で、支配する数が 15 未満のもの：{len(small)}（合計 {sum(size[c] for c in small)} 宣言）。"
      "これらは複数の関所から共有されている宣言。\n")
    shared = len([v for v in new_nodes if new_parent(v) == ROOT])
    w(f"New の宣言のうち、New のどの宣言にも支配されない（根の直下の）もの：{shared}\n")

    # 主定理の枝ごとの中身：star_inequality の直下の枝を、どのフォルダの宣言が作っているか
    hub = next((h for h in ("star_inequality", "New.star_inequality") if h in closure), "star_inequality")
    if hub in nchildren or any(new_parent(v) == hub for v in new_nodes):
        def dominated_new(v):
            out, stack = [], [v]
            while stack:
                x = stack.pop()
                if x in new_nodes:
                    out.append(x)
                stack.extend(nchildren[x])
            return out
        kids = sorted(nchildren[hub], key=lambda x: -size[x])
        own_total = size[hub]
        big_kids = [c for c in kids if size[c] >= 10]
        in_branches = sum(size[c] for c in big_kids)
        w(f"### `{hub}` の枝の中身\n")
        w(f"`{hub}` が支配する New の宣言 {own_total}（自身を含む）のうち、宣言 10 以上の枝 {len(big_kids)} 本に属するもの {in_branches}、"
          f"それ以外（小さい枝と、`{hub}` が直接支配する共有の宣言）{own_total - 1 - in_branches}。"
          "共有の宣言は、二つ以上の枝から使われるので、どの枝にも支配されない。\n")
        w("| 枝 | 宣言 | 主なフォルダ（宣言の数） |")
        w("|---|---:|---|")
        for c in kids:
            if size[c] < 10:
                continue
            fc = collections.Counter(short[folder(mod[x])] for x in dominated_new(c))
            w(f"| `{c}` | {size[c]} | " + "、".join(f"{f} {k}" for f, k in fc.most_common(5)) + " |")
        sh = [v for v in new_nodes if new_parent(v) == hub]
        fc = collections.Counter(short[folder(mod[x])] for x in sh)
        w(f"| （共有） | {len(sh)} | " + "、".join(f"{f} {k}" for f, k in fc.most_common(6)) + " |")
        w("")

    # 5. ハブ
    indeg = collections.Counter()
    for n in new_nodes:
        for m in succ[n]:
            if m in new_nodes:
                indeg[m] += 1
    w("## 4. ハブ\n")
    w("New の中で多く使われる宣言（New の何個の宣言から直接使われるか）：\n")
    w("| 宣言 | 種類 | 使う New の宣言 | モジュール |")
    w("|---|---|---:|---|")
    for n, k in indeg.most_common(30):
        w(f"| `{n}` | {decls[n]['kind']} | {k} | {mod[n]} |")
    w("")
    w("多くの New の宣言を直接使う宣言（証明の組み立て役）：\n")
    w("| 宣言 | 使う New の宣言 | 使う Lib の宣言 | モジュール |")
    w("|---|---:|---:|---|")
    outn = {n: sum(1 for m in succ[n] if m in new_nodes) for n in new_nodes}
    for n in sorted(new_nodes, key=lambda x: -outn[x])[:20]:
        libk = sum(1 for m in succ[n] if m in closure and not is_new[m])
        w(f"| `{n}` | {outn[n]} | {libk} | {mod[n]} |")
    w("")

    # 6. Lib の出口
    exits = collections.Counter()
    for n in new_nodes:
        for m in succ[n]:
            if m in closure and not is_new[m]:
                exits[m] += 1
    w("## 5. New から直接使われる Lib の宣言（出口）\n")
    lf = collections.Counter(folder(mod[m]) for m in exits)
    w(f"出口の宣言：{len(exits)}（Lib の閉包 {sum(1 for n in closure if not is_new[n])} のうち）\n")
    w("| Lib のフォルダ | 出口の宣言 |")
    w("|---|---:|")
    for f, k in lf.most_common():
        w(f"| `{f}` | {k} |")
    w("")
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    # 支配木を TSV でも残す
    with open(pre + ".domtree.tsv", "w", encoding="utf-8") as f:
        f.write("name\tmodule\tidom\tnew_idom\tdominated_new\theight\n")
        for v in sorted(closure):
            f.write(f"{v}\t{mod[v]}\t{idom.get(v, '')}\t{new_parent(v) if v in idom else ''}\t{size.get(v, 0)}\t{hgt[comp_id[v]]}\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
