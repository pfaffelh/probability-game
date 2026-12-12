#!/usr/bin/env python3
"""Writes LEVELS.md from the levels themselves: every level of the game, world by world in game order,
with its statement, what it brings, which earlier levels its solutions build on (*Depends on.*), and
which later levels use what it brings (*Needed by.*). `tests/levels_graph.py` draws LEVELS-graph.svg
from it. The *Why.* lines (written by hand) of the old LEVELS.md are kept for the levels whose world and
title are unchanged.
    python3 tests/levels_md.py && python3 tests/levels_graph.py
"""
import datetime, json, re, subprocess, sys
from pathlib import Path

here = Path(__file__).resolve().parent.parent
data = json.loads(subprocess.run([sys.executable, '-I', str(here / 'tests/levels.py')], capture_output=True, text=True, check=True).stdout)
HEAD = re.compile(r'^(::::+)(circuit|leanonly|quiz) ')
def attr(line, k):
    m = re.search(r'\(' + k + r' := "((?:[^"\\]|\\.)*)"\)', line)
    return re.sub(r'\\(.)', r'\1', m.group(1)) if m else ''
names = lambda s: [x.strip() for x in s.split(',') if x.strip()]

# the levels in game order (the worlds as ProbGame.lean includes them)
order = re.findall(r'\{include 1 ProbGame\.Worlds\.«([^»]+)»\}', (here / 'ProbGame.lean').read_text())
levels = []
for w in order:
    src = (here / f'ProbGame/Worlds/{w}.lean').read_text()
    world = re.search(r'#doc \(Manual\) "(.*)" =>', src).group(1).replace('\\\\', '').replace('\\', '')
    lines = src.split('\n')
    heads = [i for i, l in enumerate(lines) if HEAD.match(l)]
    parsed = data[f'ProbGame.Worlds.{w}']
    assert len(heads) == len(parsed), w
    for n, (i, lv) in enumerate(zip(heads, parsed), 1):
        line = lines[i]
        block = '\n'.join(lines[i:heads[n] if n < len(heads) else len(lines)])
        en = re.search(r':::en\n(.*?)\n:::', block, re.S)
        title = re.match(r'\*(.+?)\*', en.group(1).strip()) if en else None
        # (a level without a title in its text: its first sentence)
        title = title.group(1).rstrip('.') if title else (re.split(r'(?<=[.:?!])\s', en.group(1).strip())[0].rstrip('.:') if en else '')
        sols = lv.get('solutions') or ([lv['solution']] if lv.get('solution') else [])
        text = '\n'.join(x for s in sols for x in s)
        kind = HEAD.match(line).group(2)
        if kind == 'quiz':
            used = [x for x in re.findall(r"[A-Za-z_][\w.']*|<;>", attr(line, 'tactic'))]
        else:
            word = lambda x: x in text if not re.match(r'[\w]', x) else re.search(r"(?<![\w.'])" + re.escape(x) + r"(?![\w'])", text)
            used = [x for x in names(attr(line, 'uses')) if not x.startswith('-') and word(x)]
        levels.append(dict(world=world, n=n, title=title, kind=kind, board=attr(line, 'board'), proof=lv.get('proof') or '',
                           lemma=names(attr(line, 'lemma')), new=names(attr(line, 'new')), used=used,
                           tactic=attr(line, 'tactic'), statements=lv.get('statements') or []))

# where each item comes from: the first level that proves it (lemma) or brings it (new)
src = {}
for k, l in enumerate(levels):
    for x in l['lemma'] + l['new']:
        src.setdefault(x, k)
lab = lambda k: f"{levels[k]['world']} {levels[k]['n']}"

# the hand-written Why lines of the old file
old = (here / 'LEVELS.md').read_text() if (here / 'LEVELS.md').exists() else ''
why = {}
for m in re.finditer(r'^### (.+?) \d+\. (.*)\n(.*?)(?=^### |^## |\Z)', old, re.M | re.S):
    y = re.search(r'^- \*\*Why\.\*\* (.*)$', m.group(3), re.M)
    if y: why[(m.group(1), re.sub(r'[`*]', '', m.group(2)).strip().rstrip('.'))] = y.group(1)

out_by = {}
for k, l in enumerate(levels):
    deps = {}
    for x in l['used']:
        s = src.get(x)
        if s is not None and s < k:
            deps.setdefault(s, []).append(x)
    l['deps'] = deps
    for s, xs in deps.items():
        for x in xs:
            out_by.setdefault((s, x), []).append(k)

kinds = {'circuit': 'board + Lean', 'quiz': 'quiz'}
body, unused = [], []
for w in dict.fromkeys(l['world'] for l in levels):
    lv = [(k, l) for k, l in enumerate(levels) if l['world'] == w]
    body.append(f"\n## {list(dict.fromkeys(l['world'] for l in levels)).index(w) + 1}. {w} ({len(lv)} levels)\n")
    for k, l in lv:
        body.append(f"### {w} {l['n']}. {l['title']}\n")
        kind = kinds.get(l['kind']) or ('fill board + Lean' if l['board'] else 'Lean only')
        what = f"Statement: `{l['proof']}`." if l['proof'] else (f"Tactic `{l['tactic']}` on {len(l['statements'])} statements." if l['kind'] == 'quiz' else '')
        proves = f" Proves {', '.join(f'`{x}`' for x in l['lemma'])}." if l['lemma'] else ''
        new = [x for x in l['new'] if src.get(x) == k]
        brings = f" New: {', '.join(f'`{x}`' for x in new)}." if new else ''
        body.append(f"- **Content.** {kind}. {what}{proves}{brings}".rstrip())
        deps = '; '.join(f"{lab(s)} ({', '.join(f'`{x}`' for x in sorted(set(xs)))})" for s, xs in sorted(l['deps'].items()))
        body.append(f"- **Depends on.** {deps or 'Nothing'}.")
        brought = [x for x in l['lemma'] + l['new'] if src.get(x) == k]
        need = []
        for x in brought:
            ks = out_by.get((k, x), [])
            need.append(f"`{x}`: " + (', '.join(lab(j) for j in ks) if ks else 'nothing'))
        if brought:
            body.append(f"- **Needed by.** {'; '.join(need)}.")
            if not any(out_by.get((k, x)) for x in brought):
                unused.append(f"- {w} {l['n']}, *{l['title']}*: " + ', '.join(f'`{x}`' for x in brought))
        if (w, l['title']) in why:
            body.append(f"- **Why.** {why[(w, l['title'])]}")
        body.append('')

worlds = list(dict.fromkeys(l['world'] for l in levels))
method = re.search(r'^## How the dependencies were computed\n.*?(?=^## )', old, re.M | re.S)
method = re.sub(r'^- \*\*Map\*\*.*\n', '', method.group(0), flags=re.M) if method else ''
text = f"""# The levels: content and dependencies (state of {datetime.date.today()})

Every level of the game, world by world in game order: {len(levels)} levels in {len(worlds)} worlds. For each level: what it asks and brings, which earlier levels its solutions build on, and which later levels build on it. Written by `tests/levels_md.py` (the *Why.* lines by hand, kept where world and title are unchanged); the picture, LEVELS-graph.svg, by `tests/levels_graph.py`. See WORLDS.md for the worlds themselves.

{method}## Levels that nothing later depends on

Levels that bring a lemma or a new item, none of which any later level uses ({len(unused)}); bosses among them are the end of their world.

{chr(10).join(unused)}
{chr(10).join(body)}"""
(here / 'LEVELS.md').write_text(text)
print(f'{len(levels)} levels, {len(worlds)} worlds')
