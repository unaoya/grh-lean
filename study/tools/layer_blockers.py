#!/usr/bin/env python3
"""層の向きと、ファイルの移動を止めている相手（詰まりの元）を、宣言ごとの依存で数える（配置の整理の監視の道具）。

入力：
  <表の接頭辞>   dump_decls.lean の出力の接頭辞（<接頭辞>.decls.tsv・.deps.tsv・.modules.tsv）。
                 作り方（ビルド済みの版のフォルダで。ソースは読むだけ）：
                   ( cd src && find Foundations NumberTheory Representations AutomorphicTheory GaloisRepresentations \
                       KeyTheorems MainProof New -name '*.lean' | sed 's/\\.lean$//; s#/#.#g' | sort ) > <出力>/module-list.txt
                   lake env lean --run ../study/tools/dump_decls.lean <出力>/module-list.txt <出力>/decls
                 （lean_tables.sh でもよい。その時の接頭辞は <出力>/decls）
  --dest <表.tsv> 行き先の表（タブ区切り。1 列めがいまのモジュール、2 列めが行き先のモジュール、3 列めが種類。1 行めは見出し）。
                 行き先の頭が層の名前でない行（「（消す…）」など）は、移す対象に数えない。

使い方：
  layer_blockers.py direction <表の接頭辞> <出力のフォルダ>
      (a) 層の向きの検査。層のフォルダの各モジュールについて、その層より上の層（と New）の宣言を使っている所を出す。
          direction.tsv（モジュール、層、使っている宣言、使われる宣言、相手のモジュール、相手の層）、
          direction-imports.tsv（同じことを import の行で）、direction-summary.txt（層の組ごとの数と、上位の相手）。
  layer_blockers.py blockers <表の接頭辞> <出力のフォルダ> --dest <表.tsv> [--resolved 種類:モジュール …] [--top N]
      (b)(c) New の各ファイルの一般の部分について、行き先の層より上に在る相手を出し、相手ごとに、それを外すと新たに動かせる
          ファイルの数を数える。いま動かせるファイルの一覧も出す。
          units.tsv      ファイルごと：行き先、層、D 版の数、一般の数、状態、直の詰まりの元
          blockers.tsv   相手ごと：種類、相手のモジュール、いまの層、使い手の求める層（使い手の行き先の最小）、直に効く数、
                         連鎖を入れた数、新たに分けられる混ざったファイルの数、相手の使い手の総数、使われている宣言、
                         相手自身の詰まり（mixed・pending は相手の一般の部分の詰まりの元。misplaced は、使われている宣言が直に使う、
                         求める層より上の定数と、同じファイルのほかの宣言＝切り出す時に一緒に下ろすもの）
          movable.tsv    いま動かせるファイル：行き先、層、import でも動かせるか、上を読む import
          unlisted.tsv   行き先の表に無い New のファイル（宣言の数、一般の部分の層の下限と、その理由の定数）
          order.tsv      すすめる順の案（貪欲：手を付けられる相手＝misplaced・D・higher・unlisted と、一般の部分にほかの詰まりの無い
                         混ざったファイル、のうち、外すと動かせるファイルの最も増えるものを毎回選ぶ。同点は、置ける単位の増え、使い手の数）
          waves.tsv      回ごとの見込み：根の相手（misplaced・higher・D・unlisted）を先に全部外し、そのあと、一般の部分に
                         ほかの詰まりの無い混ざったファイルを回ごとに全部分けた時の、動かせるファイルの数
          blockers-summary.txt  数のまとめ
  layer_blockers.py all <表の接頭辞> <出力のフォルダ> --dest <表.tsv>   上の二つを両方。

数え方：
- 宣言の D 版／一般：持ち主の宣言（自動生成の宣言は、名前の内部の成分を除いた持ち主）の型が --const（既定 New.Data）を使うなら D 版。
  自動生成の宣言（f.eq_1、S.mk.injEq、f.congr_simp など）は、使う側のモジュールで作られることがあるので、持ち主のモジュールに数える。
- 「使う」は、型か値に直に現れる定数（import の行ではない）。同じファイルの中の依存は数えない（一緒に動く）。ただし、一般の宣言が
  同じファイルの D 版を使う所は、詰まりの元（種類 D）に数える。
- New は、どの層よりも上に数える（--roots で変えられる）。
  ただし、層の向きの検査では、MainProof（当てはめの層）が New を使う所は、違反に数えない（共有のファイルと出口は、主題を読む決まり）。
- 一般の部分の相手 u の種類（直の詰まりの元）：
    misplaced  u が層のフォルダに在り、その層が、使う側の行き先の層より上（置き違いの定義の候補）。外す＝そのモジュールの使われている宣言を下ろす
    D          u が D 版（どこに在っても）。外す＝u の一般の版を作る
    higher     u が New のファイル Y の一般の宣言で、Y の行き先の層が、使う側の行き先より上。外す＝u を Y の行き先より下へ出す
    mixed      u が、D 版も持つ New のファイル Y の一般の宣言で、Y の一般の部分がまだ置けない。外す＝Y を分ける
    pending    u が、一般だけの New のファイル Y の宣言で、Y がまだ動けない。外す＝Y が先に動く（Y 自身の詰まりを外す）
    unlisted   u が、行き先の表に無い New のファイルの宣言
- ファイル F が動かせる：F が D 版を持たず、行き先が層で、直の詰まりの元が無い（New の相手は、相手が動かせて、その行き先が F の行き先以下）。
  最小の不動点で求める（ファイルの import は輪を作らないので、一意）。混ざったファイルは「分ける」を外した時に、一般の部分が置けるかを見る。
- 直に効く数：直の詰まりの元が、その相手一つだけの、動かせないファイルの数。連鎖を入れた数：その相手を外した時の、動かせるファイルの増え
  （不動点で、それが動くと次が動く分を含む）。mixed・pending の相手は「その一般の部分が置けた」と見なして数える（相手自身の詰まりは
  別の列）。だから、この二つは「その相手が片付いた時に得るもの」で、片付ける手間は「相手自身の詰まり」の列で見る。
- 無いと動かない数（needed_by）：ほかの詰まりを全部外し（混ざったファイルは全部分ける）、その相手だけを残した時に、動かないファイルの数。
  一つのファイルが詰まりを二つ以上持つと、連鎖を入れた数は小さく出る。これは、その相手が、何ファイルの動きの前提かを数える。表はこの順。
  needed_by_mixed は、同じ数え方で、一般の部分が置けなくなる混ざったファイルの数。
- --resolved 種類:モジュール（例 misplaced:GaloisRepresentations.Selmer.X、mixed:New.Setting.Data）：外したと見なしてから数える（作業の後を見る）。
- import の検査（movable.tsv）：動かせるファイルの import のうち、層のフォルダで行き先より上のもの、New で一緒に動かせないもの、
  宣言の無い New のファイルを、別の列に出す（宣言では動かせるが、import では上を読む＝import を狭めれば動かせる）。
読むだけの道具。ソースも成果物も書き換えない。
"""
import argparse, collections, csv, os, re, sys

csv.field_size_limit(10 ** 9)
LAYERS = ["Foundations", "NumberTheory", "Representations", "AutomorphicTheory",
          "GaloisRepresentations", "KeyTheorems", "MainProof"]
LR = {n: i + 1 for i, n in enumerate(LAYERS)}
TOP = len(LAYERS)   # MainProof。当てはめの層は、New の主題を読んでよい（New が残っている間）
INTERNAL = re.compile(r'^(_|match_\d|proof_\d|eq_\d|eq_def|sizeOf_spec|mk\.inj|inj|injEq|noConfusion|rec|recOn|casesOn|'
                      r'below|brecOn|ibelow|binductionOn|congr_simp|_unfold|splitter)')
KINDS_JA = {'misplaced': '置き違いの定義（層のフォルダ）', 'D': 'D を取る宣言', 'higher': '行き先が上の New の一般の宣言',
            'mixed': '混ざったファイルの一般の部分', 'pending': 'まだ動いていない New の一般のファイル',
            'unlisted': '行き先の表に無い New のファイル'}


def lname(i):
    return LAYERS[i - 1] if 1 <= i <= len(LAYERS) else ('New' if i > len(LAYERS) else '-')


class Tables:
    def __init__(self, prefix, roots, const):
        self.roots = set(roots)
        self.const = const
        self.mod, self.internal, self.kind, self.inst, self.line = {}, {}, {}, {}, {}
        for r in csv.DictReader(open(prefix + '.decls.tsv', encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
            n = r['name']
            self.mod[n] = r['module']; self.internal[n] = r['internal'] == '1'
            self.kind[n] = r['kind']; self.inst[n] = r['instance'] == '1'; self.line[n] = r['line']
        self.deps = {}
        for r in csv.reader(open(prefix + '.deps.tsv', encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
            if r[0] == 'name':
                continue
            self.deps[r[0]] = (r[1].split() if len(r) > 1 else [], r[2].split() if len(r) > 2 else [])
        self.imports = {}
        for r in csv.reader(open(prefix + '.modules.tsv', encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
            self.imports[r[0]] = r[1].split() if len(r) > 1 else []
        for n in list(self.mod):
            last = n.rsplit('.', 1)
            if len(last) == 2 and re.match(r'^(eq_\d+|eq_def|_unfold)$', last[1]) and last[0] in self.mod:
                self.mod[n] = self.mod[last[0]]
        self.own = {n: self._owner(n) for n in self.mod}
        # 自動生成の宣言（mk.injEq・congr_simp など）は、使う側のモジュールで作られることがある。持ち主のモジュールに数える
        for n, o in self.own.items():
            if o != n and not n.startswith('_private.') and o in self.mod:
                self.mod[n] = self.mod[o]
        takes = {n: const in self.deps.get(n, ([], []))[0] for n in self.mod}
        self.isD = {n: takes.get(self.own[n], takes[n]) or n == const or self.own[n] == const for n in self.mod}
        self.decls_of = collections.defaultdict(set)
        for n in self.mod:
            self.decls_of[self.mod[n]].add(self.own[n])

    def _owner(self, n):
        m = self.mod.get(n, '')
        s = n
        pp = '_private.' + m + '.0.'
        if s.startswith(pp):
            s = s[len(pp):]
        parts = s.split('.')
        while len(parts) > 1 and INTERNAL.match(parts[-1]):
            parts.pop()
        o = '.'.join(parts)
        if o in self.mod:
            return o
        return pp + o if pp + o in self.mod else n

    def layer(self, m):
        r = m.split('.')[0]
        if r in LR:
            return LR[r]
        if r in self.roots:
            return len(LAYERS) + 1
        return 0

    def uses(self, n):
        t, v = self.deps.get(n, ([], []))
        return set(t) | set(v)

    def show(self, n):
        o = self.own.get(n, n)
        return re.sub(r'^_private\.[^ ]*?\.0\.', '', o)


# ---------------------------------------------------------------- (a) 層の向き
def direction(T, out):
    rows = set()
    for n, m in T.mod.items():
        L = T.layer(m)
        if not 1 <= L <= len(LAYERS):
            continue
        for u in T.uses(n):
            mu = T.mod.get(u)
            if mu is None or mu == m:
                continue
            Lu = T.layer(mu)
            if Lu > L and not (L == TOP and Lu > TOP):   # MainProof が New を読むのは、決まりのとおり
                rows.add((m, lname(L), T.show(n), T.show(u), mu, lname(Lu)))
    rows = sorted(rows)
    with open(os.path.join(out, 'direction.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['module', 'layer', 'decl', 'uses', 'target_module', 'target_layer'])
        w.writerows(rows)
    irows = []
    for m, imps in T.imports.items():
        L = T.layer(m)
        if not 1 <= L <= len(LAYERS):
            continue
        for i in imps:
            Li = T.layer(i)
            if Li > L and not (L == TOP and Li > TOP):
                irows.append((m, lname(L), i, lname(Li)))
    irows.sort()
    with open(os.path.join(out, 'direction-imports.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['module', 'layer', 'imports', 'target_layer'])
        w.writerows(irows)
    pair_mods = collections.defaultdict(set); pair_rows = collections.Counter()
    tgt_users = collections.defaultdict(set); tmod_users = collections.defaultdict(set)
    for m, L, d, u, mu, Lu in rows:
        pair_mods[(L, Lu)].add(m); pair_rows[(L, Lu)] += 1
        tgt_users[(u, mu, Lu)].add(m); tmod_users[(mu, Lu)].add(m)
    ipair = collections.Counter((L, Li) for m, L, i, Li in irows)
    with open(os.path.join(out, 'direction-summary.txt'), 'w', encoding='utf-8') as f:
        f.write(f'宣言で上を使う：組 {len(rows)}、モジュール {len(set(r[0] for r in rows))}\n')
        f.write(f'import で上を読む：行 {len(irows)}、モジュール {len(set(r[0] for r in irows))}\n\n')
        f.write('層の組（使う側 → 相手）\tモジュール\t宣言の組\timport の行\n')
        for k in sorted(set(pair_mods) | set(ipair), key=lambda k: (LR.get(k[0], 99), LR.get(k[1], 99))):
            f.write(f'{k[0]} → {k[1]}\t{len(pair_mods.get(k, ()))}\t{pair_rows.get(k, 0)}\t{ipair.get(k, 0)}\n')
        f.write('\n相手のモジュール（使う側のモジュールの数の多い順、上位 40）\n')
        for (mu, Lu), ms in sorted(tmod_users.items(), key=lambda kv: -len(kv[1]))[:40]:
            f.write(f'{len(ms)}\t{mu}\t{Lu}\n')
        f.write('\n相手の宣言（使う側のモジュールの数の多い順、上位 40）\n')
        for (u, mu, Lu), ms in sorted(tgt_users.items(), key=lambda kv: -len(kv[1]))[:40]:
            f.write(f'{len(ms)}\t{u}\t{mu}\t{Lu}\n')
    print(f'direction: 宣言 {len(rows)} 組 / import {len(irows)} 行 → {out}')


# ---------------------------------------------------------------- (b)(c) 詰まりの元
def read_dest(path):
    dest = {}
    with open(path, encoding='utf-8') as f:
        rows = list(csv.reader(f, delimiter='\t', quoting=csv.QUOTE_NONE))
    for r in rows[1:]:
        if len(r) >= 2:
            dest[r[0]] = (r[1], r[2] if len(r) > 2 else '')
    return dest


class Model:
    def __init__(self, T, dest):
        self.T = T
        self.dest = dest
        isnew = lambda m: m.split('.')[0] in T.roots
        mods = sorted(set(m for m in T.imports if isnew(m)) | set(m for m in T.decls_of if isnew(m)))
        self.mods = mods
        self.D = {m: {o for o in T.decls_of.get(m, ()) if T.isD.get(o)} for m in mods}
        self.G = {m: {o for o in T.decls_of.get(m, ()) if not T.isD.get(o)} for m in mods}
        self.dl = {}
        for m in mods:
            d = dest.get(m)
            if d is None:
                self.dl[m] = None          # 表に無い
            else:
                L = LR.get(d[0].split('.')[0].strip(), 0)
                self.dl[m] = L if L else 0  # 0：移す対象でない（消す・消える）
        # 一般の部分の使う相手（持ち主ごとでなく、自動生成の宣言を含む全部の宣言から）
        self.gdeps = collections.defaultdict(set)
        for n, m in T.mod.items():
            if m not in self.dl or T.isD.get(n):
                continue
            for u in T.uses(n):
                mu = T.mod.get(u)
                if mu is None:
                    continue
                if mu == m and not T.isD.get(u):
                    continue
                self.gdeps[m].add((T.own.get(u, u), mu))
        self.units = [m for m in mods if self.G[m] and self.dl[m]]          # 一般の部分があり、行き先が層
        self.countable = [m for m in self.units if not self.D[m]]          # 一般だけのファイル

    def classify(self, m, u, mu):
        """u（モジュール mu）を、m の一般の部分が使う時の、直の詰まりの元の鍵。None なら層の上では問題なし（New の相手は別に）。"""
        T = self.T
        Lm = self.dl[m]
        if T.isD.get(u):
            return ('D', mu)
        if mu not in self.dl:
            return None if T.layer(mu) <= Lm else ('misplaced', mu)
        dY = self.dl[mu]
        if dY is None:
            return ('unlisted', mu)
        if dY == 0:
            return ('unlisted', mu)
        if dY > Lm:
            return ('higher', mu)
        return ('new', mu)

    def solve(self, S, force=frozenset(), block=frozenset()):
        """S：外したと見なす鍵の集合。force：一般の部分が（自身の詰まりによらず）置けたと見なす New のモジュール。
        戻り値：(動かせるファイル, 一般の部分が置ける単位, 単位ごとの直の詰まりの元)。force のモジュールは、動かせるファイルに数えない。"""
        if not hasattr(self, '_cls'):
            self._cls = {m: [(u, mu, self.classify(m, u, mu)) for (u, mu) in self.gdeps[m]] for m in self.units}
        cls = self._cls
        avail = set(force)
        changed = True
        while changed:
            changed = False
            for m in self.units:
                if m in avail or m in block:
                    continue
                if self.D[m] and ('mixed', m) not in S:
                    continue
                ok = True
                for u, mu, k in cls[m]:
                    if k is None:
                        continue
                    if k[0] == 'new':
                        if mu not in avail:
                            ok = False; break
                    elif k not in S:
                        ok = False; break
                if ok:
                    avail.add(m); changed = True
        blk = {}
        for m in self.units:
            if m in avail:
                continue
            b = collections.defaultdict(set)
            for u, mu, k in cls[m]:
                if k is None:
                    continue
                if k[0] == 'new':
                    if mu not in avail:
                        k = ('mixed' if self.D[mu] else 'pending', mu)
                    else:
                        continue
                elif k in S:
                    continue
                b[k].add(u)
            blk[m] = dict(b)
        movable = {m for m in avail if not self.D[m] and m not in force}
        return movable, avail, blk


def lane_fn():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    try:
        from data_files_by_lane import lane
        return lane
    except Exception:
        return lambda m: '-'


def lower_bound(T, M, m):
    """m の一般の部分が、層のフォルダについて求める層（New の一般の宣言を通って推移的に）と、その理由の定数。"""
    memo = {}
    sys.setrecursionlimit(100000)

    def creq(n, stack):
        if n in memo:
            return memo[n]
        if n in stack:
            return (0, '')
        stack.add(n)
        best = (0, '')
        for u in T.uses(n):
            mu = T.mod.get(u)
            if mu is None or u == n:
                continue
            if mu in M.dl:
                if T.isD.get(u):
                    continue
                r = creq(u, stack)
            else:
                r = (T.layer(mu), T.show(u) + '@' + mu)
            if r[0] > best[0]:
                best = r
        stack.discard(n)
        memo[n] = best
        return best
    best = (0, '')
    for n, mm in T.mod.items():
        if mm == m and not T.isD.get(n):
            r = creq(n, set())
            if r[0] > best[0]:
                best = r
    return best


def blockers(T, out, dest_path, resolved, top):
    dest = read_dest(dest_path)
    M = Model(T, dest)
    lane = lane_fn()
    S0 = set(tuple(x.split(':', 1)) for x in resolved)
    mov0, av0, blk0 = M.solve(S0)
    # 候補の鍵
    keys = set()
    for m, b in blk0.items():
        keys |= set(b)
        if M.D[m]:
            keys.add(('mixed', m))
    users = collections.defaultdict(set); used = collections.defaultdict(set)
    for m, b in blk0.items():
        for k, us in b.items():
            users[k].add(m); used[k] |= us
    def forced(k):
        return (S0, frozenset([k[1]])) if k[0] in ('mixed', 'pending') else (S0 | {k}, frozenset())
    own_blk = {}
    for k in keys:
        if k[0] in ('mixed', 'pending'):
            own_blk[k] = sorted(blk0.get(k[1], {}))
        elif k[0] == 'misplaced':
            # 使われている宣言を、使い手の求める層へ下ろせるか：その宣言が直に使う、層のフォルダの定数の層の最大
            need = min((M.dl[m] for m in users[k]), default=0)
            hi = []
            for u in used[k]:
                for v in T.uses(u):
                    mv = T.mod.get(v)
                    if mv and mv != k[1] and mv not in M.dl and T.layer(mv) > need:
                        hi.append(f'{T.show(v)}@{mv}')
                    elif mv == k[1] and T.own.get(v, v) not in used[k] and T.own.get(v, v) != T.own.get(u, u):
                        hi.append(f'{T.show(v)}(同じファイル)')
            own_blk[k] = sorted(set(hi))
        else:
            own_blk[k] = []
    # これが無いと動かないファイル：ほかの詰まりを全部外し（混ざったファイルは全部分ける）、これだけ残した時に動かないもの
    allkeys = {k for k in keys if k[0] not in ('mixed', 'pending')} | {('mixed', m) for m in M.units if M.D[m]}
    movall, avall, _ = M.solve(S0 | allkeys)
    res = []
    for k in keys:
        if k[0] in ('mixed', 'pending'):
            mv, avn, _ = M.solve(S0 | (allkeys - {k}), block=frozenset([k[1]]))
        else:
            mv, avn, _ = M.solve(S0 | (allkeys - {k}))
        needed = len((movall - mv) - {k[1]})
        needed_parts = len([m for m in (avall - avn) - {k[1]} if M.D[m]])
        SS, F = forced(k)
        mov, av, _ = M.solve(SS, F)
        direct = sum(1 for m in M.countable if m not in mov0 and m != k[1] and set(blk0.get(m, {})) == {k})
        split = len([m for m in av - av0 - F if M.D[m]])
        need = min((M.dl[m] for m in users[k]), default=0)
        res.append(dict(key=k, direct=direct, chain=len(mov - mov0), split=split, users=len(users[k]), needed=needed, needed_parts=needed_parts,
                        need=need, used=used[k], own=own_blk[k]))
    res.sort(key=lambda r: (-r['needed'], -r['needed_parts'], -r['chain'], -r['direct'], -r['users'], r['key']))
    with open(os.path.join(out, 'blockers.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['kind', 'kind_ja', 'target', 'target_layer', 'target_dest', 'needed_layer', 'direct', 'chain',
                    'new_splittable', 'needed_by', 'needed_by_mixed', 'users', 'lane', 'used_decls', 'own_blockers'])
        for r in res:
            k = r['key']
            tl = lname(T.layer(k[1]))
            td = dest.get(k[1], ('', ''))[0] if k[1] in M.dl else ''
            w.writerow([k[0], KINDS_JA.get(k[0], k[0]), k[1], tl, td, lname(r['need']), r['direct'], r['chain'],
                        r['split'], r['needed'], r['needed_parts'], r['users'], lane(k[1]), ' '.join(sorted(T.show(u) for u in r['used'])),
                        ' '.join(x if isinstance(x, str) else f'{x[0]}:{x[1]}' for x in r['own'])])
    with open(os.path.join(out, 'units.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['module', 'dest', 'dest_layer', 'D', 'general', 'state', 'lane', 'blockers'])
        for m in M.mods:
            d = dest.get(m, ('（表に無い）', ''))[0]
            if M.dl[m] is None:
                st = '表に無い'
            elif not M.G[m]:
                st = '宣言なし' if not M.D[m] else '一般なし'
            elif not M.dl[m]:
                st = '移す対象でない'
            elif m in mov0:
                st = '動かせる'
            elif M.D[m] and not blk0.get(m):
                st = '分ければ置ける'
            elif M.D[m]:
                st = '混ざった・詰まり'
            else:
                st = '詰まり'
            b = blk0.get(m, {})
            w.writerow([m, d, lname(M.dl[m]) if M.dl[m] else '-', len(M.D[m]), len(M.G[m]), st, lane(m),
                        ' '.join(f'{k[0]}:{k[1]}' for k in sorted(b))])
    # import の検査
    with open(os.path.join(out, 'movable.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['module', 'dest', 'dest_layer', 'import_ok', 'imports_above', 'imports_new_not_moving', 'imports_empty_new', 'lane'])
        n_ok = 0
        for m in sorted(mov0, key=lambda m: (M.dl[m], dest[m][0])):
            above, newbad, empty = [], [], []
            for i in T.imports.get(m, []):
                if i in M.dl:
                    if not T.decls_of.get(i):
                        empty.append(i)
                    elif not (i in mov0 and M.dl[i] <= M.dl[m]):
                        newbad.append(i)
                elif T.layer(i) > M.dl[m]:
                    above.append(i)
            ok = not (above or newbad or empty)
            n_ok += ok
            w.writerow([m, dest[m][0], lname(M.dl[m]), 'yes' if ok else 'no', ' '.join(above), ' '.join(newbad),
                        ' '.join(empty), lane(m)])
    # 表に無いファイル
    unl = [m for m in M.mods if M.dl[m] is None]
    with open(os.path.join(out, 'unlisted.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['module', 'D', 'general', 'general_lower_bound', 'via', 'lane'])
        for m in unl:
            lb = lower_bound(T, M, m) if M.G[m] else (0, '')
            w.writerow([m, len(M.D[m]), len(M.G[m]), lname(lb[0]) if lb[0] else '-', lb[1], lane(m)])
    gone = sorted(m for m in dest if m.split('.')[0] in T.roots and m not in M.dl)
    # すすめる順（貪欲）
    S = set(S0); cur, curav, curblk = mov0, av0, blk0
    order = []
    while True:
        cand = set()
        for m, b in curblk.items():
            cand |= set(b)
            if M.D[m]:
                cand.add(('mixed', m))
        cand -= S
        # 手を付けられるもの：混ざったファイルは、一般の部分にほかの詰まりが無い時だけ。pending は自ずと動く
        cand = {k for k in cand if k[0] not in ('pending',) and not (k[0] == 'mixed' and curblk.get(k[1]))}
        if not cand:
            break
        best = None
        for k in cand:
            mov, av, _ = M.solve(S | {k})
            u = sum(1 for m, b in curblk.items() if k in b)
            sc = (len(mov - cur), len(av - curav), u)
            if best is None or sc > best[0]:
                best = (sc, k, mov, av)
        sc, k, mov, av = best
        if sc == (0, 0, 0):
            break
        S.add(k)
        order.append((len(order) + 1, k, sc[0], len(mov), sc[1] - sc[0], sc[2]))
        cur, curav = mov, av
        _, _, curblk = M.solve(S)
        if len(order) >= 400:
            break
    with open(os.path.join(out, 'order.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['round', 'kind', 'target', 'gain_files', 'movable_total', 'gain_split', 'users_now', 'lane'])
        for r in order:
            w.writerow([r[0], r[1][0], r[1][1], r[2], r[3], r[4], r[5], lane(r[1][1])])
    # 回ごとの見込み：根の相手（misplaced・higher・D・unlisted）を先に全部外し、そのあと、一般の部分にほかの詰まりの無い
    # 混ざったファイルを、回ごとに全部分ける
    rootkeys = [r['key'] for r in res if r['key'][0] not in ('mixed', 'pending') and r['users']]
    wrows = []
    S = set(S0); cur, curav, curblk = M.solve(S)
    wrows.append((0, 'いま動かせる', '', '', len(cur), len([m for m in curav if M.D[m]])))
    S |= set(rootkeys); cur, curav, curblk = M.solve(S)
    for k in rootkeys:
        wrows.append(('R', k[0], k[1], lane(k[1]), len(cur), len([m for m in curav if M.D[m]])))
    i = 0
    while True:
        sp = sorted(m for m in M.units if M.D[m] and m not in curav and not curblk.get(m))
        if not sp:
            break
        i += 1
        S |= {('mixed', m) for m in sp}
        cur, curav, curblk = M.solve(S)
        for m in sp:
            wrows.append((i, 'mixed', m, lane(m), len(cur), len([x for x in curav if M.D[x]])))
    with open(os.path.join(out, 'waves.tsv'), 'w', encoding='utf-8') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['wave', 'kind', 'target', 'lane', 'movable_after_wave', 'mixed_placed_after_wave'])
        w.writerows(wrows)
    left = sorted(m for m in M.countable if m not in cur)
    with open(os.path.join(out, 'blockers-summary.txt'), 'w', encoding='utf-8') as f:
        cnt = collections.Counter()
        for m in M.mods:
            if M.dl[m] is None:
                cnt['表に無い'] += 1
            elif not M.G[m]:
                cnt['一般の宣言なし（宣言なしを含む）'] += 1
            elif not M.dl[m]:
                cnt['移す対象でない'] += 1
            elif m in mov0:
                cnt['動かせる'] += 1
            elif M.D[m] and not blk0.get(m):
                cnt['混ざった・分ければ置ける'] += 1
            elif M.D[m]:
                cnt['混ざった・一般の部分が詰まり'] += 1
            else:
                cnt['一般だけ・詰まり'] += 1
        f.write(f'New のモジュール {len(M.mods)}、行き先の表の行 {len(dest)}、表に在って版に無い {len(gone)}\n')
        for k, v in cnt.most_common():
            f.write(f'{k}\t{v}\n')
        f.write(f'動かせる {len(mov0)} のうち import でも動かせる {n_ok}\n')
        f.write('\n動かせるファイル（行き先の層ごと）\n')
        for k, v in sorted(collections.Counter(lname(M.dl[m]) for m in mov0).items(), key=lambda kv: LR[kv[0]]):
            f.write(f'{k}\t{v}\n')
        f.write('\n詰まりの元の種類ごとの数（相手の数、使い手の延べ）\n')
        kc = collections.Counter(); ku = collections.Counter()
        for r in res:
            if r['users']:
                kc[r['key'][0]] += 1; ku[r['key'][0]] += r['users']
        for k in kc:
            f.write(f'{KINDS_JA[k]}\t{kc[k]}\t{ku[k]}\n')
        f.write('\n表に在って版に無い New のモジュール\n')
        for m in gone:
            f.write(m + '\n')
        f.write('\n表に無い New のモジュール\n')
        for m in unl:
            f.write(m + '\n')
        f.write(f'\n詰まりの元（上位 {top}）\n')
        for r in res[:top]:
            f.write(f"{r['key'][0]}\t{r['key'][1]}\t直 {r['direct']}\t連鎖 {r['chain']}\t無いと動かない {r['needed']}（混ざった {r['needed_parts']}）\t使い手 {r['users']}\n")
        f.write('\n回ごとの見込み（R：根の相手を全部外す。1, 2, …：分けられる混ざったファイルを全部分ける）\n')
        seen = {}
        for r in wrows:
            seen.setdefault(r[0], [0, r[4], r[5]]); seen[r[0]][0] += 1; seen[r[0]][1] = r[4]; seen[r[0]][2] = r[5]
        for k, (n, mv, mp) in seen.items():
            f.write(f'{k}\t手 {n if k != 0 else "-"}\t動かせる {mv}\t一般の部分が置けた混ざったファイル {mp}\n')
        f.write(f'残る一般だけのファイル {len(left)}：{" ".join(left)}\n')
        f.write(f'\nすすめる順（貪欲。{len(order)} 回で動かせるファイル {cur and len(cur)}）\n')
        for r in order[:40]:
            f.write(f'{r[0]}\t{r[1][0]}:{r[1][1]}\t+{r[2]}\t計 {r[3]}\n')
    print(open(os.path.join(out, 'blockers-summary.txt'), encoding='utf-8').read().split('\n表に在って')[0])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('cmd', choices=['direction', 'blockers', 'all'])
    ap.add_argument('tables'); ap.add_argument('out')
    ap.add_argument('--dest')
    ap.add_argument('--roots', nargs='+', default=['New'])
    ap.add_argument('--const', default='New.Data')
    ap.add_argument('--resolved', nargs='*', default=[])
    ap.add_argument('--top', type=int, default=20)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    T = Tables(a.tables, a.roots, a.const)
    if a.cmd in ('direction', 'all'):
        direction(T, a.out)
    if a.cmd in ('blockers', 'all'):
        if not a.dest:
            ap.error('blockers には --dest が要る')
        blockers(T, a.out, a.dest, a.resolved, a.top)


if __name__ == '__main__':
    main()
