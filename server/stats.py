"""What players do, per level: from the events the game sends (game.js, track) and the bridge appends
to EVENTS (server/bridge.py). On the server:

    python3 ~/lean/probability-game/server/stats.py ~/lean/events.jsonl [--since 2026-12-06] [--world Bernoulli] [--errors 3]

For each level of each world (in the order of the game):
  players   how many players opened it (a player: one visit of a world's page, as the id is made anew
            with each page)
  board     how many of them solved its board, solved  how many solved it all (with the proof)
  min       the time a player spent at it (median, minutes; counted while they tap or type)
  min✓      the same for those who solved it, until they solved it
  lines✗    the lines Lean did not take (median per player who wrote a line; and in all)
  wrong     wrong answers of a quiz or a table (in all), tips  taps on Tips (in all)
and with --errors n the n most frequent messages for lines Lean did not take.
"""
import argparse, json, statistics, sys, time
from collections import Counter, defaultdict

ORDER = ['Circuits', 'ENNReal', 'Discrete', 'Unit-Interval', 'Bernoulli', 'Several-Trials', 'Counting', 'Binomial', 'Sequences', 'Multi-Stage-Experiments', 'Hypergeometric']


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('file')
    ap.add_argument('--since', help='only events from this day on (YYYY-MM-DD)')
    ap.add_argument('--world', help='only this world (the last part of its address)')
    ap.add_argument('--errors', type=int, default=0, help='the most frequent messages of Lean per level')
    a = ap.parse_args()
    t0 = time.mktime(time.strptime(a.since, '%Y-%m-%d')) if a.since else 0

    # per (world, level): per player what they did
    lv = defaultdict(lambda: defaultdict(lambda: {'secs': 0, 'secs_solved': None, 'board': False, 'solved': False,
                                                  'bad': 0, 'lines': 0, 'wrong': 0, 'tips': 0, 'done_before': False}))
    msgs = defaultdict(Counter)
    players = set()
    for raw in open(a.file, encoding='utf-8'):
        try:
            e = json.loads(raw)
        except ValueError:
            continue
        if e.get('t', 0) < t0 or (a.world and e.get('world') != a.world):
            continue
        key = (e['world'], e['level'])
        p = lv[key][e['id']]
        players.add(e['id'])
        ev = e['ev']
        if ev == 'open' and e.get('done') and not (p['solved'] or p['lines'] or p['secs']):
            p['done_before'] = True  # (solved before the statistics began: no times for it)
        elif ev == 'time':
            p['secs'] += e.get('secs', 0)
        elif ev == 'board':
            p['board'] = True
        elif ev == 'solved':
            p['solved'] = True
            # (the time until solved: what was sent so far, and the part of the visit not yet sent,
            # unknown here; so the time of the visit in which it was solved counts in full)
            p['secs_solved'] = p['secs']
        elif ev == 'line':
            p['lines'] += 1
            if not e.get('ok'):
                p['bad'] += 1
                msgs[key][' '.join(e.get('msg', '').split())[:100]] += 1
        elif ev == 'wrong':
            p['wrong'] += 1
        elif ev == 'tips':
            p['tips'] += 1
    # the time of the visit in which a level was solved comes with the next `time` event: add it
    # (all the time at a level of a player who solved it, when it was solved in their last visit)
    for per in lv.values():
        for p in per.values():
            if p['solved'] and p['secs_solved'] is not None and p['secs_solved'] < p['secs']:
                p['secs_solved'] = p['secs']

    def med(xs):
        xs = [x for x in xs if x is not None]
        return statistics.median(xs) if xs else None

    def mins(s):
        return '—' if s is None else f'{s / 60:.1f}'

    print(f'{len(players)} players' + (f' since {a.since}' if a.since else ''))
    worlds = sorted({w for w, _ in lv}, key=lambda w: (ORDER.index(w) if w in ORDER else len(ORDER), w))
    for w in worlds:
        print(f'\n{w}')
        print(f"{'level':>5} {'players':>7} {'board':>6} {'solved':>6} {'min':>5} {'min✓':>5} {'lines✗':>9} {'wrong':>5} {'tips':>4}")
        for k in sorted(l for ww, l in lv if ww == w):
            per = {i: p for i, p in lv[(w, k)].items() if not p['done_before']}
            if not per:
                continue
            n = len(per)
            board = sum(p['board'] for p in per.values())
            solved = sum(p['solved'] for p in per.values())
            t = med([p['secs'] for p in per.values() if p['secs']])
            ts = med([p['secs_solved'] for p in per.values() if p['solved']])
            writers = [p['bad'] for p in per.values() if p['lines']]
            bad = med(writers)
            print(f"{k:>5} {n:>7} {board:>6} {solved:>6} {mins(t):>5} {mins(ts):>5} "
                  f"{'—' if bad is None else f'{bad:g}':>4} ({sum(writers):>3}) {sum(p['wrong'] for p in per.values()):>5} {sum(p['tips'] for p in per.values()):>4}")
            for m, c in msgs[(w, k)].most_common(a.errors):
                print(f'{"":>14}{c:>4}× {m}')


if __name__ == '__main__':
    sys.exit(main())
