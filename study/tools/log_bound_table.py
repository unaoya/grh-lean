#!/usr/bin/env python3
"""大きさの比べ（le_of_hasLogBound の仲間）の表を読み、指数の比べ l < l' の「余裕」を出す。読むだけ。

  log_bound_table.py <log_bound_uses.lean の出力.tsv> [--out 表.tsv]

- 指数の式（max、+、-、*、/、if true = true then a else b、D.logX、D.logX₁、D.logB、Real.log D.logB、
  Real.log D.logX₁、P.constantBound）を読んで、目盛りの不等式（scale_inequalities）が全部等号になる点で値を出す：
  C = P.constantBound = 64、log log b = 10^12 C、log x = 100 log log b、log x₁ = 10^6 log x、log b = 10^6 log x₁、
  log log x₁ = log log b / 6。この点は、許される範囲の「角」で、余裕がいちばん小さくなる向きの目安（厳密な最小ではない）。
- 出す列：宣言、モジュール、補題、不等式、l（左の上の指数）の値、l'（右の下の指数）の値、差 l' − l、
  l・l'・差の段（0：定数、L：log log b の段、X：log x の段、X1：log x₁ の段、B：log b の段）、
  差を、その段の単位（L、log x、log x₁、log b）で割った数。
  差の段が、余裕の大きさ：0 なら定数倍、L なら log b の冪、X なら x の冪、X1 なら x₁ の冪、B なら b の冪の余裕。
  差の段が小さいものから並べる。差の段が l・l' の段より下のものが、ぎりぎりの比べ。
- 式が読めなかった行は、種類を「読めない」として出す。
"""
import argparse, csv, re, sys

C = 64.0
L = 1e12 * C
PT = {"D.logX": 100 * L, "D.logX₁": 1e8 * L, "D.logB": 1e14 * L, "P.constantBound": C}
# 対数の目盛りに instance の無い量（P.q₀ など）が式に出る行は、読めない、とする
LOGS = {"D.logB": L, "D.logX₁": L / 6, "D.logX": 0.0}
TOK = re.compile(r"\s*(?:(\d+\.\d+|\d+(?:e\d+)?)|(Real\.log|max|if|then|else|true|false)\b|([A-Za-z_][\w.₁']*)|(.))")


def tokens(s):
    out = []
    for m in TOK.finditer(s):
        if m.group(1): out.append(("num", float(m.group(1))))
        elif m.group(2): out.append((m.group(2), None))
        elif m.group(3): out.append(("id", m.group(3)))
        elif m.group(4) and m.group(4).strip(): out.append((m.group(4), None))
    return out


class P:
    def __init__(s, t): s.t, s.i = t, 0
    def peek(s): return s.t[s.i][0] if s.i < len(s.t) else None
    def eat(s, k=None):
        tok = s.t[s.i]
        if k and tok[0] != k: raise ValueError(f"{k} expected, got {tok}")
        s.i += 1; return tok
    def expr(s):
        v = s.mul()
        while s.peek() in ("+", "-"):
            op = s.eat()[0]; w = s.mul(); v = v + w if op == "+" else v - w
        return v
    def mul(s):
        v = s.unary()
        while s.peek() in ("*", "/"):
            op = s.eat()[0]; w = s.unary(); v = v * w if op == "*" else v / w
        return v
    def unary(s):
        if s.peek() == "-": s.eat(); return -s.unary()
        return s.atom()
    def atom(s):
        k = s.peek()
        if k == "num": return s.eat()[1]
        if k == "↑": s.eat(); return s.atom()
        if k == "(": s.eat(); v = s.expr(); s.eat(")"); return v
        if k == "max": s.eat(); a = s.atom(); b = s.atom(); return max(a, b)
        if k == "Real.log":
            s.eat(); name = s.eat("id")[1]
            if name not in LOGS: raise ValueError("log of " + name)
            return LOGS[name]
        if k == "if":
            s.eat(); a = s.eat()[0]; s.eat("="); b = s.eat()[0]; s.eat("then")
            x = s.expr(); s.eat("else"); y = s.expr()
            return x if a == b else y
        if k == "id":
            name = s.eat()[1]
            if name not in PT: raise ValueError("unknown " + name)
            return PT[name]
        raise ValueError(f"unexpected {s.t[s.i] if s.i < len(s.t) else 'end'}")


def value(s):
    p = P(tokens(s)); v = p.expr()
    if p.i != len(p.t): raise ValueError("trailing " + str(p.t[p.i]))
    return v


def tier(v):
    a = abs(v)
    return "0" if a < L / 100 else "L" if a < 50 * L else "X" if a < 5e7 * L else "X1" if a < 5e13 * L else "B"


def split_lt(s):
    d = 0
    for i, ch in enumerate(s):
        if ch == "(": d += 1
        elif ch == ")": d -= 1
        elif ch == "<" and d == 0: return s[:i], s[i + 1:]
    raise ValueError("no <")


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("tsv"); ap.add_argument("--out"); a = ap.parse_args()
    rows = list(csv.reader(open(a.tsv, encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE))[1:]
    out = open(a.out, "w", encoding="utf-8") if a.out else sys.stdout
    w = csv.writer(out, delimiter="\t", lineterminator="\n", quoting=csv.QUOTE_NONE, escapechar="\\")
    w.writerow(["宣言", "モジュール", "補題", "不等式", "l", "l'", "差", "l の段", "l' の段", "差の段", "差÷段の単位"])
    res = []
    for r in rows:
        try:
            lhs, rhs = split_lt(r[4]); l, l2 = value(lhs), value(rhs)
            d = l2 - l
            t1, t2, td = tier(l), tier(l2), tier(d)
            unit = {"0": 1.0, "L": L, "X": 100 * L, "X1": 1e8 * L, "B": 1e14 * L}[td]
            res.append((("0", "L", "X", "X1", "B").index(td), d, r[:4] + [f"{l:.4g}", f"{l2:.4g}", f"{d:.4g}", t1, t2, td, f"{d / unit:.4g}"]))
        except Exception as e:
            res.append((9, 0.0, r[:4] + ["", "", "", "", "", "読めない", str(e)[:60]]))
    for _, _, x in sorted(res, key=lambda z: (z[0], z[1])): w.writerow(x)


if __name__ == "__main__":
    main()
