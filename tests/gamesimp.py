"""The game's simp for the tests, as game.js sends it to Lean: `simp` is `simp only` with the rules of
SIMP_ALWAYS, SIMP_ITEMS and SIMP_WORLD (simpRulesOf), `constructor` and `push_cast` get their own
forms (simpToLean), and some worlds normalise after each line (NORM_WORLDS, Proof.toLean). The lists
are read from ProbGame/game.js: the tests keep no copy of them. Worlds are named as modules
(`ProbGame.Worlds.03-Discrete`).

Used by check-proofs.sh (all rules: the inventory of a level is the playthrough's business) and by
tests/alt.py (the rules of the level's inventory)."""
import re
from pathlib import Path

here = Path(__file__).resolve().parent.parent
js = (here / 'ProbGame' / 'game.js').read_text()


def strlist(name):
    """const NAME = ['a', 'b', …]"""
    return re.findall(r"'([^']+)'", re.search(r'const ' + name + r' = \[(.*?)\]', js, re.S).group(1))


def table(name):
    """const NAME = { 'world': ['a', …], … } (on one line)"""
    m = re.search(r'const ' + name + r' = \{(.*?)\}\n', js, re.S)
    return {w: re.findall(r"'([^']+)'", rs) for w, rs in re.findall(r"'([^']+)': \[([^\]]*)\]", m.group(1))} if m else {}


SIMP_ALWAYS, SIMP_ITEMS = strlist('SIMP_ALWAYS'), strlist('SIMP_ITEMS')
SIMP_WORLD, SIMP_WITHOUT = table('SIMP_WORLD'), table('SIMP_WITHOUT')
# const NORM_WORLDS = new Map([['world', 'tactic'], …])
_norm = re.search(r'const NORM_WORLDS = new Map\(\[(.*?)\]\)\n', js, re.S)
NORM = dict(re.findall(r"\['([^']+)', '([^']*)'\]", _norm.group(1))) if _norm else {}


def rules(world, new=(), inventory=None):
    """the rules of simp in a level of `world` (game.js simpRulesOf): not those `new` in the level, not
    those the world keeps out; of the items only those in `inventory` (None: all of them)"""
    has = (lambda n: True) if inventory is None else (lambda n: n in inventory)
    out = [n for n in SIMP_ALWAYS + [x for x in SIMP_ITEMS if has(x)] if n not in new and n not in SIMP_WITHOUT.get(world, [])]
    return out + [n for n in SIMP_WORLD.get(world, []) if n.startswith('↓') or has(n)]


def _part(p, rs):
    p = re.sub(r'^(\s*)simp(?:\s*\[(.*)\])?(\s+at\s.*?)?\s*$',
               lambda m: f"{m.group(1)}simp only [{', '.join(rs + ([m.group(2)] if m.group(2) else []) + ['Nat.reduceAdd', 'Nat.reduceBEq'])}]{m.group(3) or ''} ", p)
    p = re.sub(r'^(\s*)constructor\s*$', r'\1(first | apply And.intro | apply Iff.intro) ', p)
    return re.sub(r'^(\s*)push_cast\s*$', r'\1push_cast [eq_self_iff_true] ', p)


def to_lean(line, rs, world=None):
    """a line of a proof as Lean gets it (game.js simpToLean; with `world`, also what the world does
    after each line, Proof.toLean)"""
    l = '<;>'.join(_part(p, rs) for p in line.split('<;>'))
    if world not in NORM or not l.strip():
        return l
    m = re.match(r'^(\s*(?:·\s*)?)(.*)$', l)
    return f'{m.group(1)}({m.group(2)}) <;> {NORM[world]}'
