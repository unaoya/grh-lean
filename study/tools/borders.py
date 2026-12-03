"""部分の境目の定理と、その合流点。土台の候補、置き場所の候補、データによらない宣言、フォルダの輪。読むだけ。

使い方：python3 -I study/tools/borders.py
  study/data/grh/borders.json に書く（build_html_combined.py が読む）。標準出力には要約を出す。

対象は grh の、主不等式 New.star_inequality の閉包の New の宣言。部分は key_map.PARTS6（フォルダによる六つの部分）。

1. 境目の定理：ある部分の定理で、ほかの部分の宣言から直接使われるもの。
   - 合流点：その定理を使う道が全部通る、一番近い New の宣言（支配木 decls.domtree.tsv の new_idom）。
     宣言ごとに一つ決まるので、宣言のグループ分けに頼らずに「どこで合流するか」が言える。
   - 合流点が、定理の置いてある部分にあるか、使う側の一つの部分にあるか、根の側（組み立て）まで上がるか、で分ける。
2. 候補（機械的に拾ったもの。数学の内容は見ていない）
   - 土台の候補：自分の部分の外の、二つ以上の部分から使われ、合流点が組み立て（主不等式の側）まで上がる定理・定義。
   - 置き場所の候補：使う宣言が全部、置いてある部分とは別の一つの部分にあるもの。
3. データによらない宣言：New の宣言のうち、主張（型）にも中身にも、パラメータ CyclotomicTower.Parameters もデータ New.Data も
   （推移的にではなく、直接にも、型の閉包にも）現れないもの。「New にあるが、一般論として書かれている」ものの目安。
4. フォルダの輪：New のフォルダ（三段目まで。例 New.UpperBound.Objects）の間の、定理への依存のグラフ。
   強連結成分（輪）と、理想の並び（土台 → jet の評価 → 上界 → 下界 → 張る理論 → 数論幾何 → 主不等式）に逆らう辺。
5. 動かせるか：理想の並びに逆らう辺の一本一本について、使われる側の宣言を見る。
   - その宣言の閉包が、使う側より上の段にほとんど届かない（2 個以下）→ 置き場所だけの問題。宣言を下に移せば辺が消える。
   - 届く → 上の段の中身に本当に依存している。まとまりごと動かすか、依存そのものを見直す。
   あわせて、まとまり（BLOCKS）ごとに、ファイル単位で、外への依存と外からの利用を出す。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import collections
import csv
import json
import os
import sys

ED = sys.argv[1] if len(sys.argv) > 1 else "grh"  # 版（既定は grh）

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402
from key_map import PARTS6  # noqa: E402

STUDY = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    g = Graph(ED, drop_shared_proofs=True)
    C = g.closure([g.resolve("New.star_inequality")])
    users = g.users()
    dom = {r["name"]: r["new_idom"] for r in csv.DictReader(open(os.path.join(STUDY, "data", ED, "decls.domtree.tsv"), encoding="utf-8"), delimiter="\t")}
    label = {pid: lab for pid, lab, _, _ in PARTS6}

    def part(x):
        if x not in g.nodes:
            return None
        m = g.module(x)
        for pid, _, pre, _ in PARTS6:
            if m.startswith(tuple(pre)):
                return pid
        return None
    new = [x for x in C if g.is_new(x) and part(x)]
    P = collections.defaultdict(list)
    for x in new:
        P[part(x)].append(x)

    def uc(x):
        return {u for u in users.get(x, ()) if u in C and part(u)}
    short = lambda x: x.removeprefix("New.")
    kind = lambda x: g.decls[x]["kind"]
    # --- 1. 境目の定理と合流点 ---
    parts_out, found, misplaced = [], [], []
    for pid, lab, _, _ in PARTS6:
        inter = [x for x in P[pid] if kind(x) == "thm" and any(part(u) != pid for u in uc(x))]
        merge = collections.Counter()
        for x in inter:
            mp = part(dom.get(x, ""))
            merge["同じ部分" if mp == pid else (label.get(mp, "外") if mp else "外")] += 1
        top = sorted(inter, key=lambda x: -len(uc(x)))[:8]
        parts_out.append({
            "id": pid, "label": lab, "n_thm": sum(1 for x in P[pid] if kind(x) == "thm"), "n_border": len(inter),
            "one_user": sum(1 for x in inter if len(uc(x)) == 1),
            "one_part": sum(1 for x in inter if len({part(u) for u in uc(x)} - {pid}) == 1),
            "merge": merge.most_common(),
            "top": [{"decl": short(x), "module": g.module(x), "n": len(uc(x)),
                     "parts": sorted(label[p] for p in {part(u) for u in uc(x)}), "merge": short(dom.get(x, "")).split(".")[-1]} for x in top]})
        # --- 2. 候補 ---
        for x in P[pid]:
            U = uc(x)
            if not U:
                continue
            ps = {part(u) for u in U}
            others = ps - {pid}
            if len(others) >= 2 and part(dom.get(x, "")) == "frame" and pid != "frame":
                found.append((len(U), x, sorted(others)))
            if pid not in ps and len(ps) == 1:
                misplaced.append((len(U), x, next(iter(ps))))
    found.sort(reverse=True)
    misplaced.sort(reverse=True)

    def by_module(items, idx_part=None):
        c = collections.Counter(".".join(g.module(x).split(".")[1:4]) for _, x, *_ in items)
        return c.most_common(15)
    mis_pairs = collections.Counter((part(x), to) for _, x, to in misplaced)
    # --- 3. データによらない宣言 ---
    P_, D_ = g.resolve("CyclotomicTower.Parameters"), g.resolve("New.Data")
    dep_on = set()
    # 型か中身が（推移的に）Parameters か Data に届く宣言
    stack = [P_, D_]
    while stack:
        y = stack.pop()
        for u in users.get(y, ()):
            if u not in dep_on:
                dep_on.add(u)
                stack.append(u)
    free = [x for x in new if x not in dep_on and x not in (P_, D_)]
    free_by = collections.Counter(".".join(g.module(x).split(".")[1:3]) for x in free)
    tot_by = collections.Counter(".".join(g.module(x).split(".")[1:3]) for x in new)
    free_part = collections.Counter(part(x) for x in free)
    # --- 4. フォルダの輪 ---
    fol = lambda x: ".".join(g.module(x).split(".")[:3])
    F = sorted({fol(x) for x in new})
    E = collections.Counter()
    for x in new:
        for y in g.succ[x]:
            if y in C and g.is_new(y) and part(y) and kind(y) == "thm" and fol(x) != fol(y):
                E[(fol(x), fol(y))] += 1
    succ = collections.defaultdict(set)
    for (a, b) in E:
        succ[a].add(b)
    # 強連結成分（Tarjan）
    idx, low, st, on, comps, n = {}, {}, [], set(), [], [0]

    def scc(v):
        idx[v] = low[v] = n[0]
        n[0] += 1
        st.append(v)
        on.add(v)
        for w in succ[v]:
            if w not in idx:
                scc(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            comps.append(comp)
    sys.setrecursionlimit(10000)
    for v in F:
        if v not in idx:
            scc(v)
    big = sorted((c for c in comps if len(c) > 1), key=len, reverse=True)
    # 理想の並び：土台（データ、格子と高さ）→ jet の評価 → 上界 → 下界 → 張る理論 → 数論幾何 → 組み立ての上の段（主不等式）
    BASE = ("New.Reduction.Data", "New.Reduction.Lattices")

    def rank(f):
        if f in BASE:
            return 0
        if f.startswith("New.Derivatives"):
            return 1
        if f.startswith("New.UpperBound"):
            return 2
        if f.startswith(("New.Determinant", "New.OneLift")):
            return 3
        if f.startswith(("New.Spanning", "New.Appendix")):
            return 4
        if f.startswith("New.Congruences"):
            return 5
        return 6
    back = sorted(((n_, a, b) for (a, b), n_ in E.items() if rank(a) < rank(b)), reverse=True)
    # 定義も含めた辺で、理想の並びに逆らうもの
    EA = collections.Counter()
    for x in new:
        for y in g.succ[x]:
            if y in C and g.is_new(y) and part(y) and fol(x) != fol(y):
                EA[(fol(x), fol(y))] += 1
    back_all = sorted(((n_, a, b) for (a, b), n_ in EA.items() if rank(a) < rank(b)), reverse=True)
    # --- 5. 動かせるか ---
    pairs = collections.defaultdict(list)
    for x in new:
        for y in g.succ[x]:
            if y in C and g.is_new(y) and part(y) and fol(x) != fol(y) and rank(fol(x)) < rank(fol(y)):
                pairs[(fol(x), fol(y))].append((x, y))
    reach_cache = {}

    def reach_up(y, r):
        key = (y, r)
        if key not in reach_cache:
            cl = g.closure([y])
            reach_cache[key] = collections.Counter(fol(z) for z in cl if z != y and g.is_new(z) and part(z) and rank(fol(z)) > r)
        return reach_cache[key]
    move = []
    n_place = n_real = 0
    for (a, b), ps in sorted(pairs.items(), key=lambda kv: -len(kv[1])):
        used = collections.Counter(y for _, y in ps)
        items = []
        for y, n_ in used.most_common():
            up = reach_up(y, rank(a))
            tot = sum(up.values())
            cls = "置き場所だけ" if tot <= 2 else "上の段に依存"
            if cls == "置き場所だけ":
                n_place += n_
            else:
                n_real += n_
            items.append({"decl": short(y), "kind": kind(y), "n": n_, "class": cls, "reach": tot,
                          "reach_top": [[k.removeprefix("New."), v] for k, v in up.most_common(2)]})
        usr = collections.Counter(mod_ for mod_ in (g.module(x).removeprefix("New.") for x, _ in ps))
        move.append({"from": a, "to": b, "n": len(ps), "used": items, "user_files": usr.most_common(3)})
    BLOCKS = [("New.Derivatives.Field", "体と素点"), ("New.Spanning.Multiplicities", "重複度"), ("New.Reduction.PrimeSums", "素数の和"),
              ("New.UpperBound.Objects", "対象の定義")]
    BASE_OK = ("New.Reduction.Data", "New.Reduction.Lattices", "New.Derivatives.Field")
    blocks = []
    for pre, lab_ in BLOCKS:
        files = []
        for m in sorted({g.module(x) for x in new if g.module(x).startswith(pre)}):
            xs = [x for x in new if g.module(x) == m]
            dep = collections.Counter()
            for x in xs:
                for y in g.succ[x]:
                    if y in C and g.is_new(y) and part(y) and not g.module(y).startswith(pre) and not g.module(y).startswith(BASE_OK):
                        dep[".".join(g.module(y).split(".")[1:3])] += 1
            ub = collections.Counter()
            for x in xs:
                for u in users.get(x, ()):
                    if u in C and g.is_new(u) and part(u) and not g.module(u).startswith(pre):
                        ub[g.module(u).split(".")[1]] += 1
            files.append({"file": m.removeprefix("New."), "n": len(xs), "deps": dep.most_common(4), "users": ub.most_common(6)})
        blocks.append({"prefix": pre, "label": lab_, "n": sum(f["n"] for f in files), "files": files})
    out = {
        "parts": parts_out,
        "foundation": {"n": len(found), "by_module": by_module(found),
                       "top": [{"decl": short(x), "kind": kind(x), "module": g.module(x), "n": n_, "parts": [label[p] for p in ps]} for n_, x, ps in found[:25]]},
        "misplaced": {"n": len(misplaced), "pairs": [[label[a], label[b], n_] for (a, b), n_ in mis_pairs.most_common()],
                      "by_module": by_module(misplaced),
                      "top": [{"decl": short(x), "kind": kind(x), "module": g.module(x), "n": n_, "to": label[to]} for n_, x, to in misplaced[:25]]},
        "free": {"n": len(free), "n_new": len(new), "by_part": [[label[p], free_part[p], len(P[p])] for p, _, _, _ in PARTS6],
                 "by_folder": [[f, n_, tot_by[f]] for f, n_ in free_by.most_common(20)]},
        "move": {"pairs": move, "n_place": n_place, "n_real": n_real}, "blocks": blocks,
        "folders": {"n": len(F), "n_edges": len(E), "sccs": [sorted(c) for c in big],
                    "back": [{"from": a, "to": b, "n": n_} for n_, a, b in back[:20]], "n_back": len(back),
                    "back_total": sum(n_ for n_, _, _ in back), "total": sum(E.values()),
                    "back_all": [{"from": a, "to": b, "n": n_} for n_, a, b in back_all[:25]], "n_back_all": len(back_all),
                    "back_all_total": sum(n_ for n_, _, _ in back_all), "total_all": sum(EA.values())},
    }
    path = os.path.join(STUDY, "data", ED, "borders.json")
    json.dump(out, open(path, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print("wrote", path)
    for p in parts_out:
        print(f'{p["label"]}：定理 {p["n_thm"]}、境目 {p["n_border"]}（使う宣言 1 個 {p["one_user"]}）、合流点 {p["merge"]}')
    print("土台の候補", len(found), out["foundation"]["by_module"][:8])
    print("置き場所の候補", len(misplaced), out["misplaced"]["pairs"][:10])
    print("  モジュール", out["misplaced"]["by_module"][:8])
    print("データによらない宣言", len(free), "/", len(new), out["free"]["by_part"])
    print("  フォルダ", out["free"]["by_folder"][:12])
    print("フォルダ", len(F), "辺", len(E), "輪", [len(c) for c in big], "逆向きの辺", len(back), "重み", out["folders"]["back_total"], "/", out["folders"]["total"])
    print("定義も含めると：逆向きの辺", len(back_all), "重み", out["folders"]["back_all_total"], "/", out["folders"]["total_all"])
    for b in out["folders"]["back_all"][:14]:
        print("    ", b["n"], b["from"], "→", b["to"])
    print("動かせるか：置き場所だけ", n_place, "本、上の段に依存", n_real, "本")
    for b in out["folders"]["back"][:0]:
        print("  ", b["n"], b["from"], "→", b["to"])


if __name__ == "__main__":
    main()
