#!/usr/bin/env python3
"""レーンへの指示のファイル（LANE.md）を書き直す。監視のチャットの道具。

使い方：
  lane_instruct.py <レーンの作業フォルダ> <いまの指示.md> [--rules 決まり.md] [--archive 保管のフォルダ] [--report REPORT_X.md]

すること：レーンのフォルダの LANE.md を、「いまの指示」（渡したファイルの中身。全体を置き換える）と「決まり」
（--rules のファイル。既定は study/private/par/lanes/RULES.md）から作り直す。前の LANE.md は、保管のフォルダ
（既定は study/private/par/lanes/archive/<フォルダ名>/）に、時刻つきの名前で移す。冒頭に、日付と、基準のコミット
（そのフォルダの検査済みの印 verified。無ければ HEAD）を入れる。レーンの .git/info/exclude に LANE.md を足す
（git に入れない。指示は、レーンの枝に混ぜない）。
"""
import argparse
import datetime
import os
import shutil
import subprocess
import sys


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('lane_dir')
    ap.add_argument('instruction')
    ap.add_argument('--rules')
    ap.add_argument('--archive')
    ap.add_argument('--report')
    ap.add_argument('--queue', help='その先の仕事の一覧（LANE_QUEUE.md に置く。渡さなければ、前の一覧を消す）')
    a = ap.parse_args()
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    lane = os.path.abspath(a.lane_dir)
    name = os.path.basename(lane)
    rules = a.rules or os.path.join(root, 'study/private/par/lanes/RULES.md')
    arch = a.archive or os.path.join(root, 'study/private/par/lanes/archive', name)
    now = datetime.datetime.now()
    r = subprocess.run(['git', '-C', lane, 'rev-parse', '--short=8', 'verified'], capture_output=True, text=True)
    if r.returncode:
        r = subprocess.run(['git', '-C', lane, 'rev-parse', '--short=8', 'HEAD'], capture_output=True, text=True)
    base = r.stdout.strip()
    body = open(a.instruction, encoding='utf-8').read().strip()
    if len(body) > 6000:
        print(f'注意：いまの指示が {len(body)} 字ある（目安は 3,000 字。先の仕事は、--queue で LANE_QUEUE.md に分ける）', file=sys.stderr)
    report = a.report or 'REPORT_<レーン>.md'
    text = (f'# レーンへの指示（{name}）\n\n'
            f'読むだけのファイル。監視が書き直す。レーンのゴールは、いつも「LANE.md の『いまの指示』に従って作業を続けてください。指示は定期的に確認してください。」'
            f'確かめ方は、`LANE_RULES.md` の「指示の確かめ方」。\n\n'
            f'## いまの指示\n\n（指示の版：{now:%Y-%m-%d %H:%M}。基準の検査済みのコミット：`{base}`。報告は `{report}` に。）\n\n'
            f'{body}\n\n## 決まり\n\n決まりは、同じフォルダの `LANE_RULES.md` に在る（めったに変わらない。変わった時は、上の「前の指示からの変更」に書く。'
            f'最初に一度、全部読む。その後は、変わったと書いてある時だけ読み直す）。\n')
    rtext = '# レーンに共通の決まり\n\n読むだけのファイル。監視が書く。\n\n' + open(rules, encoding='utf-8').read().strip() + '\n'
    rdst = os.path.join(lane, 'LANE_RULES.md')
    if not os.path.exists(rdst) or open(rdst, encoding='utf-8').read() != rtext:
        open(rdst + '.tmp', 'w', encoding='utf-8').write(rtext)
        os.replace(rdst + '.tmp', rdst)
        print(f'{rdst} を書き直した')
    dst = os.path.join(lane, 'LANE.md')
    if os.path.exists(dst):
        os.makedirs(arch, exist_ok=True)
        shutil.move(dst, os.path.join(arch, f'LANE-{now:%Y%m%d-%H%M%S}.md'))
    tmp = dst + '.tmp'
    open(tmp, 'w', encoding='utf-8').write(text)
    os.replace(tmp, dst)
    qdst = os.path.join(lane, 'LANE_QUEUE.md')
    if os.path.exists(qdst):
        os.makedirs(arch, exist_ok=True)
        shutil.move(qdst, os.path.join(arch, f'LANE_QUEUE-{now:%Y%m%d-%H%M%S}.md'))
    if a.queue:
        qbody = open(a.queue, encoding='utf-8').read().strip()
        qtext = (f'# その先の仕事の一覧（{name}）\n\n読むだけのファイル。監視が書き直す（版：{now:%Y-%m-%d %H:%M}）。'
                 f'`LANE.md` の「いまの指示」の仕事が済んだら、ここに並んでいる仕事を、**上から順に**進める。'
                 f'一つ済むごとに、報告（頭書きに、その仕事の番号）をコミットして同期し、止まらずに次へ。'
                 f'全部済んだら、`../study/tools/lane_wait.sh` で次の指示を待つ。'
                 f'済んだ仕事が残っていたら（報告で `done` にしたもの）、飛ばす。\n\n{qbody}\n')
        open(qdst + '.tmp', 'w', encoding='utf-8').write(qtext)
        os.replace(qdst + '.tmp', qdst)
        print(f'{qdst} を書き直した（{len(qbody)} 字）')
    ex = os.path.join(lane, '.git', 'info', 'exclude')
    if os.path.isdir(os.path.dirname(ex)):
        cur = open(ex).read() if os.path.exists(ex) else ''
        for nm in ('LANE.md', 'LANE_QUEUE.md', 'LANE_RULES.md'):
            if nm not in cur.split():
                open(ex, 'a').write(nm + '\n')
    print(f'{dst} を書き直した（いまの指示 {len(body)} 字、基準 {base}）')


if __name__ == '__main__':
    main()
