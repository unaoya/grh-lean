#!/usr/bin/env python3
"""フォルダの組み替えの案を、依存のデータで確かめる。

案は JSON で渡す：{"order": [まとまりの名前を、下から上の順に], "rules": [[正規表現, まとまり], …]}。
規則は、モジュール名（先頭の "New." を除いたもの）に上から順に当て、最初に合ったものを採る。

宣言の単位の上書き（ファイルを分ける案）は、--split で TSV を渡す（何度でも渡せる。後のものが勝つ）。
TSV は見出しの行を持ち、次の列を使う（ほかの列は読まない）：
  宣言名              New. の有無は問わない。自動生成の補題は親に寄せた名前
  行き先のまとまり    order のどれか
  行き先のファイル名の案  分けた後のファイル（空なら今のファイルのまま）。輪の検査に使う
  今のファイル        （任意）書いてあれば、データのモジュールと合うかを確かめる
ファイル名は New. の後のモジュール名か、"/" 区切りのパス（.lean は有っても無くてもよい）。
上書きの無い宣言は、規則でまとまりを決め、ファイルは今のモジュールのまま。

出すもの：まとまりごとの宣言の数と、「下のまとまりが、上のまとまりを使っている」所（逆向きの辺）。
逆向きの辺が無ければ、その順で、まとまりの間に輪ができない。
--split を渡したときは、加えて、分けた後のファイルの間の輪（宣言の辺でつないだもの）を出す。
--decls で、逆向きの辺を宣言の単位で一本ずつ出す。

  PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json
  PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json \\
      --split study/notes/layout-split.tsv --group Exchange=JetEstimates --decls
--group 新=旧 は、案に無いまとまり「新」を「旧」のすぐ上に足す（表で新しいまとまりを使うとき）。
--drop-shared-proofs は、Lean が使い回す補助の証明 `P._proof_N` だけを通る見かけの辺を除いて数える。
使われる側のモジュールが使う側から import で届かない辺（後のファイルで作られた `f.eq_1` などを親 f に
寄せたためのもの。材料は data/<版>/decls.modules.tsv）は、いつも数えずに別に出す。
"""
import argparse
import collections
import csv
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402


def short(n):
    return n.removeprefix("New.")


def read_split(g, path, idx):
    """上書きの表を読む。{宣言: (まとまり, ファイル)}。名前が解決できない行や、まとまりの名前の誤りは止める。"""
    out, errors = {}, []
    with open(path, encoding="utf-8", newline="") as f:
        for i, r in enumerate(csv.DictReader(f, delimiter="\t"), start=2):
            name = (r.get("宣言名") or "").strip()
            if not name:
                continue
            n = next((c for c in (name, "New." + name) if c in g.nodes), None)
            if n is None:
                errors.append("%s:%d 宣言 %s がデータに無い" % (path, i, name))
                continue
            k = (r.get("行き先のまとまり") or "").strip()
            if k not in idx:
                errors.append("%s:%d まとまり %r が order に無い（新しいまとまりなら --group で足す）" % (path, i, k))
                continue
            cur = (r.get("今のファイル") or "").strip()
            mod = short(g.module(n) or "")
            if cur and cur.replace("/", ".").removesuffix(".lean") != mod:
                errors.append("%s:%d %s の今のファイルは %s（表では %s）" % (path, i, name, mod, cur))
            f = (r.get("行き先のファイル名の案") or "").strip().removesuffix(".lean").replace("/", ".")
            out[n] = (k, f or mod)
    if errors:
        sys.exit("\n".join(errors))
    return out


def importer(g):
    """import の閉包で、辺 u → v が本物かを見る関数。v のモジュールが u のモジュールから import で届かないなら、
    その辺は見かけ（Lean が後のファイルで作った補題、例えば `f.eq_1` を、親 f に寄せたためにできたもの）。"""
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                        "data", g.edition, "decls.modules.tsv")
    if not os.path.exists(path):
        return lambda u, v: True
    imp = {}
    for line in open(path, encoding="utf-8"):
        m, _, rest = line.rstrip("\n").partition("\t")
        imp[m] = rest.split()
    memo = {}

    def reach(m):
        if m not in memo:
            s, st = {m}, [m]
            while st:
                for y in imp.get(st.pop(), ()):
                    if y not in s:
                        s.add(y)
                        st.append(y)
            memo[m] = s
        return memo[m]

    return lambda u, v: (g.module(v) or "") in reach(g.module(u) or "")


def cycles(nodes, succ):
    """強連結成分のうち、二つ以上を含むもの（Tarjan、再帰なし）。"""
    index, low, on, st, res, c = {}, {}, set(), [], [], [0]
    for s in sorted(nodes):
        if s in index:
            continue
        work = [(s, iter(sorted(succ.get(s, ()))))]
        index[s] = low[s] = c[0]
        c[0] += 1
        st.append(s)
        on.add(s)
        while work:
            v, it = work[-1]
            w = next(it, None)
            if w is not None:
                if w not in index:
                    index[w] = low[w] = c[0]
                    c[0] += 1
                    st.append(w)
                    on.add(w)
                    work.append((w, iter(sorted(succ.get(w, ())))))
                elif w in on:
                    low[v] = min(low[v], index[w])
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = st.pop()
                    on.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                if len(comp) > 1:
                    res.append(sorted(comp))
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("edition")
    ap.add_argument("plan")
    ap.add_argument("--split", action="append", default=[], help="宣言の単位の上書きの TSV")
    ap.add_argument("--decls", action="store_true", help="逆向きの辺を宣言の単位で出す")
    ap.add_argument("--drop-shared-proofs", action="store_true",
                    help="ほかの宣言が作った補助の証明（P._proof_N）だけを通る辺を除く（depgraph.Graph の同名の引数）")
    ap.add_argument("--group", action="append", default=[], metavar="新しいまとまり=直前のまとまり",
                    help="案に無いまとまりを、指定したまとまりのすぐ上に足す（上書きの表で使う）")
    a = ap.parse_args()

    g = Graph(a.edition, drop_shared_proofs=a.drop_shared_proofs)
    plan = json.load(open(a.plan, encoding="utf-8"))
    order, rules = list(plan["order"]), [(re.compile(r), k) for r, k in plan["rules"]]
    for spec in a.group:
        new, _, after = spec.partition("=")
        if after not in order or new in order:
            sys.exit("--group %s：直前のまとまり %r が無いか、%r がもうある" % (spec, after, new))
        order.insert(order.index(after) + 1, new)
    idx = {k: i for i, k in enumerate(order)}

    def group(n):
        m = g.module(n) or ""
        if not m.startswith("New"):
            return None
        for r, k in rules:
            if r.search(m[4:]):
                return k
        return None

    G = {n: group(n) for n in g.nodes}
    F = {n: short(g.module(n) or "") for n in g.nodes}
    over = {}
    for p in a.split:
        over.update(read_split(g, p, idx))
    for n, (k, f) in over.items():
        G[n], F[n] = k, f
    if over:
        moved = sum(1 for n, (k, f) in over.items() if k != group(n) or f != short(g.module(n) or ""))
        print("上書き：%d 宣言（うち、まとまりかファイルが変わるもの %d）" % (len(over), moved))
        mixed = collections.defaultdict(set)
        for n in g.nodes:
            if G[n]:
                mixed[F[n]].add(G[n])
        for f, ks in sorted(mixed.items()):
            if len(ks) > 1:
                print("  注意：ファイル %s に、まとまりが混ざっている：%s" % (f, "、".join(sorted(ks, key=idx.get))))

    cnt = collections.Counter(v for v in G.values() if v)
    print("まとまりごとの宣言の数（自動生成の補題は親に寄せてある）")
    for k in order:
        print("  %-18s %5d" % (k, cnt[k]))
    real = importer(g)
    bad = collections.defaultdict(lambda: collections.defaultdict(set))
    rows, fake = [], []
    for u in g.nodes:
        a_ = G[u]
        if not a_:
            continue
        for v in g.succ[u]:
            b = G[v]
            if b and idx[b] > idx[a_]:
                if not real(u, v):
                    fake.append((short(u), F[u], short(v), F[v]))
                    continue
                bad[(a_, b)][F[u]].add((F[v], v))
                rows.append((idx[a_], idx[b], F[u], short(u), F[v], short(v), g.edge_kind(u, v)))
    total = sum(len(s) for d in bad.values() for s in d.values())
    print("\n逆向きの辺（下のまとまりが、上のまとまりの宣言を使う）：合わせて %d（宣言の対では %d）" % (total, len(rows)))
    for (a_, b), d in sorted(bad.items(), key=lambda x: (idx[x[0][0]], idx[x[0][1]])):
        print("%s → %s：%d" % (a_, b, sum(len(s) for s in d.values())))
        for f, s in sorted(d.items(), key=lambda x: (-len(x[1]), x[0])):
            tg = collections.Counter(t for t, _ in s)
            print("    %-48s %3d  → %s" % (f, len(s), "、".join("%s(%d)" % kv for kv in tg.most_common(3))))
    if fake:
        print("\n数えなかった見かけの辺（使われる側のモジュールが、使う側から import で届かない）：%d" % len(fake))
        for e in sorted(fake):
            print("    %s（%s）→ %s（%s）" % e)
    if a.decls and rows:
        print("\n宣言の単位（使う側のファイル、使う宣言 → 使われる側のファイル、使われる宣言、辺の種類）")
        for r in sorted(rows):
            print("  %s → %s：%s  %s  →  %s  %s  （%s）" % (order[r[0]], order[r[1]], *r[2:]))

    if over:
        succ = collections.defaultdict(set)
        for u in g.nodes:
            if not G[u]:
                continue
            for v in g.succ[u]:
                if G[v] and F[u] != F[v] and real(u, v):
                    succ[F[u]].add(F[v])
        files = {F[n] for n in g.nodes if G[n]}
        cyc = cycles(files, succ)
        print("\n分けた後のファイルの間の輪：%d" % len(cyc))
        for comp in cyc:
            print("  " + "、".join(comp))
            cs = set(comp)
            ex = sorted((F[u], short(u), F[v], short(v)) for u in g.nodes if G[u] and F[u] in cs
                        for v in g.succ[u] if G[v] and F[v] in cs and F[v] != F[u] and real(u, v))
            for e in ex[:12]:
                print("      %s：%s → %s：%s" % e)


if __name__ == "__main__":
    main()
