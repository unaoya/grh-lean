#!/usr/bin/env python3
"""data_files_order.py の表を、レーンの持ち場ごとにまとめて、並べて比べる（監視の道具）。

使い方：data_files_by_lane.py <表.tsv> [<表.tsv> …]   （古い順に渡す）
持ち場の分け方は、2026-12-04 の割り振り（study/private/par/lanes/now-X.md）。
"""
import collections, csv, sys


def lane(m):
    if m.startswith('MainProof.Data'):
        return '共有'   # 12-06：共有の略記と事実（当てはめの層）。持ち主は lanes/RULES.md の「常の項目」
    # F（12-05）：主不等式の後の部分
    if m == 'New.OneSidedBound' or m.startswith(('New.NumberTheory.DataExistence', 'NumberTheory.ClassField.Analytic.PrimeNumberTheorem')) or m in (
            'NumberTheory.ClassField.NumberTheory.Zeros.PrimeNumberTheorem', 'NumberTheory.ClassField.NumberTheory.Zeros.PrimeError',
            'NumberTheory.ClassField.Analytic.EntireLFunction'):
        return 'F'
    if m.startswith(('New.NumberTheory.Marked', 'New.YoungDiagram')):
        return 'F'   # 12-05 22:35 に、D（Marked）と E（YoungDiagram）から。F の手が空いたので
    if m in ('New.LowerBound.ComparisonOperators.ThetaKernelIsolation', 'New.LowerBound.ComparisonOperators.ProductsSpan'):
        return 'A'   # 12-06 14:20 に、C から（人が決めた。核の分離の丸めと、担体の形式・核の近似）
    if m.startswith(('New.BesselPoincare', 'New.AutomorphicForm.Levels')):
        return 'F'   # 12-06 14:20 に、E から（人が決めた。E の持ち場の量がいちばん多いため）
    if m.startswith('New.ThetaLift.UpperRow'):
        return 'E'   # 12-06 09:00 に、C から（途中の 18 件。使い手が上界の側）
    if m.startswith('New.NumberTheory.Levels'):
        return 'A'   # 12-06 04:50 に、D から（D は出口に集中）
    if m.startswith('New.LowerBound.GridPaths') or m in ('New.LowerBound.ChainDeterminants.TriangleLifts', 'New.LowerBound.ChainDeterminants.ChainGramForms',
             'New.LowerBound.ChainDeterminants.FirstTriangleLift'):
        return 'F'   # 12-06 16:55 に、B から（人が決めた。B は生成の本体に集中）。その前は   # 12-06 04:50 に、D から
    if m.startswith('New.NumberTheory'):
        return 'A'
    if m.startswith(('New.UpperBound.Seesaw', 'New.UpperBound.Size')) or m in (
            'New.UpperBound.ChainCoefficientBounds', 'New.UpperBound.TheoremASpanning',
            'New.UpperBound.ProjectedPoincareNorm', 'New.UpperBound.ProjectedPoincare'):
        return 'A'
    if m.startswith('New.UpperBound'):
        return 'E'
    if m.startswith(('New.LowerBound.AuxiliaryForm', 'New.LowerBound.GridPaths', 'New.LowerBound.Chain.',
                     'New.LowerBound.CarrierForms', 'New.LowerBound.ComparisonGeometry')) or m == 'New.LowerBound.Chain':
        return 'B'   # CarrierForms・ComparisonGeometry は 12-04 20:55 に D から
    if m.startswith('New.LowerBound.ComparisonOperators'):
        return 'C'   # 12-05 04:20 に D から
    if m.startswith('New.LowerBound.HeckeValues'):
        return 'A'   # 12-04 20:55 に D から
    if m.startswith('New.LowerBound'):
        return 'D'
    if m.startswith('New.ThetaLift'):
        return 'C'
    if m.startswith(('New.YoungDiagram', 'New.AutomorphicForm', 'New.BesselPoincare', 'New.JetEstimates', 'AutomorphicTheory')):
        return 'E'
    if m.startswith(('New.Setting', 'New.MainInequality')):
        return '対象外'
    return 'そのほか'


def summ(p):
    f = collections.Counter(); n = collections.Counter()
    for r in list(csv.reader(open(p, encoding='utf-8'), delimiter='\t'))[1:]:
        k = int(r[2]) + int(r[3])
        if k > 0:
            f[lane(r[1])] += 1; n[lane(r[1])] += k
    return f, n


def main():
    ts = [summ(p) for p in sys.argv[1:]]
    keys = sorted(set(k for f, _ in ts for k in f))
    for k in keys:
        print(f"{k}\tファイル {' → '.join(str(f[k]) for f, _ in ts)}\t宣言 {' → '.join(str(n[k]) for _, n in ts)}")
    print(f"合計\tファイル {' → '.join(str(sum(f.values())) for f, _ in ts)}\t宣言 {' → '.join(str(sum(n.values())) for _, n in ts)}")


if __name__ == '__main__':
    main()
