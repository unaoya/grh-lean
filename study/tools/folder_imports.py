#!/usr/bin/env python3
"""フォルダの間の import の向きを調べ、「下から上へ」の順番の案と、その順番に逆らう import の一覧を出す。

  folder_imports.py <src のフォルダ> [--prefix Lib] [--order A,B,C,…] [--out 逆向きの一覧.tsv] [--check]
  folder_imports.py <src のフォルダ> [--prefix Lib] --pairs 全部の組の一覧.tsv   （順番を決めずに、数えるだけ）

- フォルダは、モジュール名の二つ目の成分（Lib.General.… なら General）。--prefix で一つ目の成分を選ぶ。
  --depth 2 で、二段めまで（Lib.General.Algebra.… なら General.Algebra）を一つのフォルダと見る。
  --pairs と --check を一緒に使うと、輪が一つでもあれば終了コード 1。
  --within：一段めのフォルダ（主題）ごとに、その中の二段めのフォルダだけで見た輪を出す（--pairs、--depth 2 と一緒に）。
  --remap <TSV>：計画を、動かす前に試す。TSV は「今のモジュール名<TAB>移した後のモジュール名」を一行に一つ
  （ファイルを丸ごと移す・フォルダの名前を変える・まとめる、を書ける。ファイルを分ける計画は、これでは試せない）。
- 辺：ファイルの `import`（`public import` も）が、別のフォルダのモジュールを読んでいれば、一本。
- 順番の案：逆向き（下のフォルダが上のフォルダを読む）の import の本数の合計が最小になる並べ方を、
  全部の並べ方の中から選ぶ（フォルダが 20 個くらいまで）。同じ最小値の並べ方が複数あるときは、その一つ。
- --order で順番を与えると、案を作らずに、その順番で数える（下から上へ、コンマ区切り。全部のフォルダを書く）。
- --out：逆向きの import を一行ずつ（下のフォルダ、上のフォルダ、読んでいるファイル、読まれているモジュール）。
- --check：逆向きの import が一本でもあれば、終了コード 1（検査に使う。--order と一緒に）。
- フォルダが主題で分けてある時は、一列の順番は分け方に合わないことが多い。その時は --pairs で、組ごとの本数と
  逆の向きの本数を見て、土台のフォルダが上を読む線と、片方の向きが細い組だけを相手にする。
読むのはソースだけ（ビルドは要らない）。
"""
import argparse, collections, os, re, sys


REMAP = {}   # --remap：モジュール名 → 移した後のモジュール名（計画を、動かす前に試す）


def edges(src, prefix, depth=1):
    E = collections.defaultdict(list)  # (a, b) -> [(file module, imported module)]
    folders = set()
    for d, _, xs in os.walk(os.path.join(src, prefix)):
        for x in xs:
            if not x.endswith(".lean"):
                continue
            p = os.path.join(d, x)
            m = os.path.relpath(p, src)[:-5].replace("/", ".")
            m = REMAP.get(m, m)
            parts = m.split(".")
            if len(parts) < 3:
                continue
            a = ".".join(parts[1:1 + depth]) if len(parts) > 1 + depth else parts[1] + ".(直下)"
            if depth == 1: a = parts[1]
            folders.add(a)
            for i in re.findall(r"^(?:public )?(?:meta )?import (%s\.[\w.]+)" % re.escape(prefix), open(p).read(), re.M):
                i = REMAP.get(i, i)
                ip = i.split(".")
                if len(ip) < 3: continue
                b = ip[1] if depth == 1 else (".".join(ip[1:1 + depth]) if len(ip) > 1 + depth else ip[1] + ".(直下)")
                if b != a:
                    E[(a, b)].append((m, i)); folders.add(b)
    return E, sorted(folders)


def sccs(E):
    """輪になっているフォルダの集まり（強連結成分のうち、二つ以上のもの）。"""
    nodes = {x for e in E for x in e}; adj = collections.defaultdict(set); radj = collections.defaultdict(set)
    for x, y in E: adj[x].add(y); radj[y].add(x)
    order, seen = [], set()
    for s0 in nodes:
        if s0 in seen: continue
        st = [(s0, iter(adj[s0]))]; seen.add(s0)
        while st:
            u, it = st[-1]
            for v in it:
                if v not in seen: seen.add(v); st.append((v, iter(adj[v]))); break
            else: order.append(u); st.pop()
    comp = {}
    for s0 in reversed(order):
        if s0 in comp: continue
        st = [s0]; comp[s0] = s0
        while st:
            u = st.pop()
            for v in radj[u]:
                if v not in comp: comp[v] = s0; st.append(v)
    g = collections.defaultdict(list)
    for u, c in comp.items(): g[c].append(u)
    return [sorted(x) for x in g.values() if len(x) > 1]


def best_order(E, F):
    n = len(F); idx = {f: i for i, f in enumerate(F)}
    w = [[0] * n for _ in range(n)]  # w[u][v] = u が v を読む本数
    for (a, b), l in E.items():
        w[idx[a]][idx[b]] = len(l)
    N = 1 << n
    # add[v][S] = S の中のフォルダ（下）が v（上）を読む本数の合計
    add = [[0] * N for _ in range(n)]
    for S in range(1, N):
        low = (S & -S).bit_length() - 1; rest = S & (S - 1)
        for v in range(n):
            add[v][S] = add[v][rest] + w[low][v]
    INF = 10 ** 9; f = [INF] * N; prev = [-1] * N; f[0] = 0
    for S in range(N):
        if f[S] == INF: continue
        for v in range(n):
            if S >> v & 1: continue
            c = f[S] + add[v][S]; T = S | 1 << v
            if c < f[T]: f[T] = c; prev[T] = v
    order = []; S = N - 1
    while S:
        v = prev[S]; order.append(F[v]); S ^= 1 << v
    return order[::-1]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("src"); ap.add_argument("--prefix", default="Lib"); ap.add_argument("--order", default="")
    ap.add_argument("--out", default=""); ap.add_argument("--check", action="store_true")
    ap.add_argument("--pairs", default=""); ap.add_argument("--depth", type=int, default=1)
    ap.add_argument("--remap", default=""); ap.add_argument("--within", action="store_true")
    a = ap.parse_args()
    if a.remap:
        for line in open(a.remap):
            c = line.rstrip("\n").split("\t")
            if len(c) >= 2 and c[0] and not c[0].startswith("#") and c[0] != "old_module": REMAP[c[0]] = c[1]
    E, F = edges(a.src, a.prefix, a.depth)
    if a.pairs:  # 順番を決めずに、フォルダの組ごとの import を全部書く
        with open(a.pairs, "w") as fh:
            fh.write("importing_folder\timported_folder\tcount\treverse_count\timporting_file\timported_module\n")
            for (x, y), l in sorted(E.items(), key=lambda t: (len(t[1]), t[0])):
                for m, i in sorted(l): fh.write(f"{x}\t{y}\t{len(l)}\t{len(E.get((y, x), []))}\t{m}\t{i}\n")
        mutual = sorted(((x, y) for (x, y) in E if x < y and (y, x) in E))
        print(f"フォルダ {len(F)}、フォルダ間の辺 {len(E)}、互いに読み合う組 {len(mutual)}")
        cyc = sccs(E)
        print(f"輪になっているフォルダの集まり（大きさ）: {sorted((len(c) for c in cyc), reverse=True)}")
        if a.within:  # 一段めのフォルダ（主題）ごとに、その中だけで見た輪
            for t in sorted({f.split(".")[0] for f in F}):
                sub = {k: v for k, v in E.items() if k[0].split(".")[0] == t and k[1].split(".")[0] == t}
                c = sccs(sub)
                print(f"  {t}: 二段めのフォルダ {len([f for f in F if f.split('.')[0] == t])}、主題の中の輪 "
                      + ("なし" if not c else "; ".join(",".join(x.split(".", 1)[1] for x in g) for g in c)))
        for x, y in sorted(mutual, key=lambda t: (min(len(E[t]), len(E[(t[1], t[0])])), t)):
            print(f"  {x} ⇄ {y}: {len(E[(x, y)])} と {len(E[(y, x)])}")
        if a.check and cyc: sys.exit(1)
        return
    if a.order:
        order = a.order.split(",")
        miss = set(F) - set(order)
        if miss: sys.exit(f"--order に無いフォルダ: {sorted(miss)}")
    else:
        if len(F) > 22: sys.exit("フォルダが多すぎる（22 個まで）。--order で順番を与える。")
        order = best_order(E, F)
    pos = {f: i for i, f in enumerate(order)}
    back = {k: l for k, l in E.items() if pos[k[0]] < pos[k[1]]}
    total = sum(len(l) for l in back.values())
    print("順番（下 → 上）: " + ",".join(order))
    print(f"フォルダ {len(F)}、フォルダ間の辺 {len(E)}、逆向きの辺 {len(back)}（import {total} 本）")
    for (x, y), l in sorted(back.items(), key=lambda t: (len(t[1]), t[0])):
        print(f"  {x} → {y}: {len(l)} 本（正の向き {y} → {x}: {len(E.get((y, x), []))} 本）")
    if a.out:
        with open(a.out, "w") as fh:
            fh.write("lower_folder\tupper_folder\timporting_file\timported_module\n")
            for (x, y), l in sorted(back.items(), key=lambda t: (len(t[1]), t[0])):
                for m, i in sorted(l): fh.write(f"{x}\t{y}\t{m}\t{i}\n")
    if a.check and total: sys.exit(1)


if __name__ == "__main__":
    main()
