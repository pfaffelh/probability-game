#!/usr/bin/env python3
"""LEVELS.md as a picture: the levels as boxes (a column per world, in the order of the game; the
levels of a world from top to bottom), the dependencies as arrows A → B: a solution of B uses a
theorem that A proves or gives (solid, in the colour of A's world), or only a tactic that A brings
(grey, dashed). Read from the lines *Depends on.* of LEVELS.md.

    python3 tests/levels_graph.py            → LEVELS-graph.svg

In a browser: hovering over a level leaves only its arrows (in and out) strong; hovering over an
arrow names what it carries. For a PDF or PNG: print the SVG from the browser (one page of its size).
"""
import html, re
from pathlib import Path

here = Path(__file__).resolve().parent.parent
L = (here / 'LEVELS.md').read_text(encoding='utf-8')
js = (here / 'ProbGame/game.js').read_text(encoding='utf-8')
TACTICS = set(re.findall(r"\{ name: '([^']+)', kind: 'tactic'", js)) | {
    'rfl', 'rw', 'simp', 'exact', 'apply', 'cases', 'constructor', 'decide', '<;>', "induction'", 'ring',
    'field_simp', 'push_cast', 'simp_rw', 'congr', 'funext', 'revert', 'intro'}
ORDER = ['Bool', 'ℝ≥0∞', 'Discrete', '[0, 1]', 'Bernoulli', 'Several Trials', 'Counting', 'Binomial', 'Sequences', 'Multi-Stage', 'Hypergeometric']
COL = {'Bool': '#4e79a7', 'ℝ≥0∞': '#f28e2b', 'Discrete': '#59a14f', '[0, 1]': '#b07aa1', 'Bernoulli': '#e15759',
       'Several Trials': '#76b7b2', 'Counting': '#d4a72c', 'Binomial': '#9c755f', 'Multi-Stage': '#ff9da7', 'Hypergeometric': '#6bbd5b', 'Sequences': '#8c8c8c'}

# the levels and their dependencies
heads = list(re.finditer(r'^### (.+?) (\d+)\. (.*)$', L, re.M))
levels = []
for i, h in enumerate(heads):
    body = L[h.end(): heads[i + 1].start() if i + 1 < len(heads) else len(L)]
    dep = re.search(r'^- \*\*Depends on\.\*\* (.*)$', body, re.M)
    levels.append(dict(world=h.group(1), n=int(h.group(2)), title=re.sub(r'[`*]', '', h.group(3)).strip(),
                       deps=dep.group(1).rstrip('.') if dep else ''))
key = lambda w, n: f'{w} {n}'
world_of = {key(l['world'], l['n']): l['world'] for l in levels}
edges = []  # (from, to, theorems, tactics)
for l in levels:
    if l['deps'].startswith('Nothing'):
        continue
    for part in l['deps'].split('; '):
        m = re.match(r'(.+?) (\d+) \((.*)\)$', part.strip())
        if not m:
            raise SystemExit(f"{key(l['world'], l['n'])}: cannot read the dependency {part!r}")
        items = re.findall(r'`([^`]+)`', m.group(3))
        edges.append((key(m.group(1), int(m.group(2))), key(l['world'], l['n']),
                      [x for x in items if x not in TACTICS], [x for x in items if x in TACTICS]))

# the picture
NW, NH, GX, GY, TOP, LEFT = 250, 46, 120, 66, 170, 50
pos = {}
for c, w in enumerate(ORDER):
    for l in levels:
        if l['world'] == w:
            pos[key(w, l['n'])] = (LEFT + c * (NW + GX), TOP + (l['n'] - 1) * GY)
rows = max(l['n'] for l in levels)
W = 2 * LEFT + len(ORDER) * NW + (len(ORDER) - 1) * GX
H = TOP + rows * GY + 60
e = lambda t: html.escape(t, quote=True)
cols = list(COL.values())


def path(s, d):
    (x1, y1), (x2, y2) = pos[s], pos[d]
    if x1 == x2:  # within a world: an arc on the right
        a, b = (x1 + NW, y1 + NH / 2), (x2 + NW, y2 + NH / 2)
        k = 30 + 9 * abs(y2 - y1) / GY
        return f'M{a[0]},{a[1]} C{a[0] + k},{a[1]} {b[0] + k},{b[1]} {b[0]},{b[1]}'
    a, b = (x1 + NW, y1 + NH / 2), (x2, y2 + NH / 2)
    k = max(60, (b[0] - a[0]) * 0.45)
    return f'M{a[0]},{a[1]} C{a[0] + k},{a[1]} {b[0] - k},{b[1]} {b[0]},{b[1]}'


n_th, n_tac = sum(1 for x in edges if x[2]), sum(1 for x in edges if not x[2])
o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif">',
     '<style>.e{transition:opacity .15s} svg.focus .e{opacity:.06} svg.focus .e.on{opacity:1} svg.focus .n{opacity:.35} svg.focus .n.on{opacity:1} .n{cursor:pointer}</style>',
     f'<rect width="{W}" height="{H}" fill="white"/>',
     f'<text x="{LEFT}" y="52" font-size="34" font-weight="bold">The levels of the Probability Game and their dependencies</text>',
     f'<text x="{LEFT}" y="86" font-size="18" fill="#444">An arrow A → B: a solution of B uses a theorem that A proves or gives (solid, in the colour of A\'s world), '
     f'or only a tactic that A brings (grey, dashed). {len(levels)} levels, {n_th} + {n_tac} arrows, from LEVELS.md.</text>',
     f'<text x="{LEFT}" y="112" font-size="18" fill="#444">In a browser: hover over a level to see only its arrows; hover over an arrow for what it carries.</text>',
     '<defs>' + ''.join(f'<marker id="a{i}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0L10,5L0,10z" fill="{c}"/></marker>'
                        for i, c in enumerate(cols + ['#999'])) + '</defs>']
for tactic_only in (True, False):
    for s, d, ths, tacs in edges:
        if (not ths) != tactic_only:
            continue
        if ths:
            c = COL[world_of[s]]
            st = f'stroke="{c}" stroke-opacity="0.75" stroke-width="1.6" marker-end="url(#a{cols.index(c)})"'
        else:
            st = f'stroke="#999" stroke-opacity="0.45" stroke-width="1" stroke-dasharray="5 4" marker-end="url(#a{len(cols)})"'
        o.append(f'<path class="e" data-s="{e(s)}" data-d="{e(d)}" d="{path(s, d)}" fill="none" {st}><title>{e(s)} → {e(d)}: {e(", ".join(ths + tacs))}</title></path>')
for c, w in enumerate(ORDER):
    x = LEFT + c * (NW + GX)
    n = sum(1 for l in levels if l['world'] == w)
    o.append(f'<text x="{x + NW / 2}" y="{TOP - 28}" font-size="24" font-weight="bold" text-anchor="middle" fill="{COL[w]}">{e(w)} ({n})</text>')
for l in levels:
    k = key(l['world'], l['n'])
    x, y = pos[k]
    c = COL[l['world']]
    t = l['title'] if len(l['title']) <= 34 else l['title'][:33] + '…'
    o.append(f'<g class="n" data-k="{e(k)}"><title>{e(k)}. {e(l["title"])}</title>'
             f'<rect x="{x}" y="{y}" width="{NW}" height="{NH}" rx="9" fill="white"/>'
             f'<rect x="{x}" y="{y}" width="{NW}" height="{NH}" rx="9" fill="{c}" fill-opacity="0.22" stroke="{c}" stroke-width="2"/>'
             f'<text x="{x + 10}" y="{y + 19}" font-size="14" font-weight="bold">{e(k)}</text>'
             f'<text x="{x + 10}" y="{y + 37}" font-size="13" fill="#333">{e(t)}</text></g>')
o.append('''<script><![CDATA[
const svg = document.documentElement.tagName === 'svg' ? document.documentElement : document.querySelector('svg')
for (const g of svg.querySelectorAll('.n')) {
  g.addEventListener('mouseenter', () => {
    const k = g.dataset.k; svg.classList.add('focus'); g.classList.add('on')
    for (const p of svg.querySelectorAll('.e')) if (p.dataset.s === k || p.dataset.d === k) {
      p.classList.add('on'); for (const m of svg.querySelectorAll('.n')) if (m.dataset.k === p.dataset.s || m.dataset.k === p.dataset.d) m.classList.add('on')
    }
  })
  g.addEventListener('mouseleave', () => { svg.classList.remove('focus'); for (const x of svg.querySelectorAll('.on')) x.classList.remove('on') })
}
]]></script>''')
o.append('</svg>')
(here / 'LEVELS-graph.svg').write_text('\n'.join(o), encoding='utf-8')
print(f'LEVELS-graph.svg: {len(levels)} levels, {n_th} arrows with a theorem, {n_tac} with a tactic only, {W} × {H} px')
