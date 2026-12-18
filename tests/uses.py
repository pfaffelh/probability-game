"""Writes `(uses := "…")` into every level that has a `:::solution`: the theorems (rules and lemmas of
the inventory in game.js) that the level shows, and the tactics of its solutions. The game shows only
these theorems in the level (and allows only them), and in a world only the tactics that its levels use
(all levels of the world together, quizzes too) and the ones always kept (rfl, exact, rw, cases, ring,
once earned). See INVENTORY.md.

The theorems shown (since 2026-12-07, the user: the inventory should also hold statements that sound
right, so that the player picks what is needed):
1. those that a solution of the level uses (all its `:::solution` blocks);
2. their natural partners (PAIRS: `Ber_true` with `Ber_false`, …), when earned;
3. up to EXTRA more from the inventory, when earned, in this order:
   a. shown in the level before (in this world) and of a family the solutions use (no big jumps);
   b. proved in the two levels before (in this world): what was just proved sounds right;
   c. of a family the solutions use (FAMILIES: `dirac_…`, `map_…`, the rules of `+`, …), the latest first;
   d. shown in the level before (in this world);
4. by hand: `+name` in `uses` (kept, like `-name`, which takes a theorem or tactic away).
5. in the worlds of KEEP_PROVED: every lemma the player proved in a level before in this world, so that the
   inventory of the world does not shrink (the user, 2026-12-16, for Bool).
A level whose `uses` was set by hand keeps it: mark it with `(uses := "!…")`.
    python3 tests/uses.py            (all worlds, in the order of ProbGame.lean)"""
import re, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
js = (root / 'ProbGame/game.js').read_text()
tactics = set(re.findall(r"\{ name: '([^']+)', kind: 'tactic'", js)) | set(re.findall(r'\{ name: "([^"]+)", kind: \'tactic\'', js))
theorems = set(re.findall(r"\{ name: '([^']+)', kind: '(?:rule|lemma)'", js)) | set(re.findall(r'\{ name: "([^"]+)", kind: \'(?:rule|lemma)\'', js))
EXTRA = 4
# Worlds in which what the player proved stays in the inventory for all later levels of the world
KEEP_PROVED = {'01-Bool'}
# Not shown as extras in a world (the user, 2026-12-11: the theorems on iidSequence are no help in Hypergeometric)
sigs = dict(re.findall(r"\{ name: '([^']+)', kind: '(?:rule|lemma)', sig: '((?:[^'\\]|\\.)*)'", js))
_seq = {t for t, g in sigs.items() if 'iidSequence' in g}
# (and in Uniform no lists either: Binomial's lists, counts of true and List rules do not come up there, the user)
_lists = {t for t in re.findall(r"\{ name: '([^']+)'", js) if re.search(r'\blists\b|\bList\b|List\.|\.count (true|false)|::', sigs.get(t, '')) or re.match(r'(List\.|count_(?:add|true|false)|sum_lists|card_lists|mass_of_count|mass_cons)', t)}
# (nor Bool: coins, Ber, true/false and bif belong to the worlds before, the user)
_bool = {t for t in re.findall(r"\{ name: '([^']+)'", js) if re.search(r'\bBool\b|\btrue\b|\bfalse\b|\bbif\b|\bBer\b', sigs.get(t, '')) or re.match(r'(Bool\.|Ber)', t)}
NOT_EXTRA = {'09-Uniform': _seq | _lists | _bool, '10-Hypergeometric': _seq}
# The natural partners of a theorem: shown with it (when earned)
PAIRS = [('Ber_true', 'Ber_false'), ('Ber_apply_true', 'Ber_apply_false'), ('dirac_true', 'dirac_false'),
         ('Bool.cond_true', 'Bool.cond_false'), ('Bool.not_true', 'Bool.not_false'), ('beq_true', 'beq_false'),
         ('Bool.true_beq', 'Bool.false_beq'), ('Bool.true_and', 'Bool.false_and'), ('Bool.true_or', 'Bool.false_or'),
         ('Bool.toNat_true', 'Bool.toNat_false'), ('Bool.and_not_self', 'Bool.or_not_self'),
         ('bind_dirac', 'dirac_bind'), ('map_bind', 'bind_map'),
         ('zero_add', 'add_zero'), ('mul_one', 'one_mul'), ('mul_zero', 'zero_mul'), ('add_mul', 'mul_add'),
         ('add_comm', 'add_assoc'), ('add_assoc', 'add_right_comm'), ('mul_comm', 'mul_assoc'),
         ('add_top', 'top_add'), ('tsub_self', 'tsub_zero'), ('ENNReal.add_sub_cancel_left', 'ENNReal.add_sub_cancel_right'),
         ('pow_zero', 'pow_succ'), ('shift_succ', 'shift_zero'), ('binomial_zero', 'binomial_succ'),
         ('binomial_succ_zero', 'binomial_succ_succ'), ('binomial_all_false', 'binomial_diag'), ('iidSequence_zero', 'iidSequence_succ'),
         ('count_true_cons', 'count_false_cons'), ('List.length_nil', 'List.count_nil'),
         ('hypergeometric_zero', 'hypergeometric_succ'), ('hypergeometric_false', 'hypergeometric_true'), ('hypergeometric_one_one', 'hypergeometric_one_zero'),
         ('frac_zero', 'frac_true'), ('Ber_zero', 'Ber_one'), ('mass_total', 'Ber_total'),
         ('Nat.choose_self', 'Nat.choose_zero_right'), ('Nat.cast_add', 'Nat.cast_one')]
partners = {}
for a, b in PAIRS: partners.setdefault(a, []).append(b); partners.setdefault(b, []).append(a)
# The families: statements about the same thing (the first pattern that matches)
FAMILIES = [('Bool.cond', r'^Bool\.cond_'), ('Bool.not', r'^Bool\.(not_|.*_not_self$)'), ('Bool.andor', r'^Bool\.\w*(and|or)'),
            ('beq', r'beq'), ('toNat', r'toNat'), ('sub', r'sub|^ENNReal\.sub'), ('top', r'top|finite|_le_one|le_one_'),
            ('pow', r'^pow_|_pow$'), ('Nat', r'^Nat\.'), ('List', r'^List\.|_cons$|count'),
            ('mul', r'^(mul_|one_mul|zero_mul|add_mul)'), ('add', r'^(add_|zero_add)'),
            ('game', r'^([a-zA-Z]+)_')]
def family(t):
    for k, p in FAMILIES:
        m = re.search(p, t)
        if m: return k + ':' + m.group(1) if k == 'game' else k
    return None

def names(s): return [x.strip() for x in s.split(',') if x.strip()]
def attr(h, k):
    m = re.search(r'\(%s := "([^"]*)"\)' % k, h)
    return m.group(1) if m else None

# The levels, in the order of the game (ProbGame.lean)
order = re.findall(r'\{include 1 ProbGame\.Worlds\.«([^»]+)»\}', (root / 'ProbGame.lean').read_text())
files = {w: root / f'ProbGame/Worlds/{w}.lean' for w in order}
texts = {w: files[w].read_text().split('\n') for w in order}
levels = []
for w in order:
    lines = texts[w]; i = 0
    while i < len(lines):
        m = re.match(r'^(::::+)(circuit|leanonly|quiz) ', lines[i])
        if m:
            end = next(j for j in range(i + 1, len(lines)) if lines[j] == m.group(1))
            h = lines[i]; kind = m.group(2)
            if kind == 'circuit':
                group = 'bool' if not attr(h, 'coins') else ('chance.' + attr(h, 'route') if attr(h, 'route') else 'chance')
            else:
                group = attr(h, 'group') or ('chance' if kind == 'leanonly' else 'bool')
            body = lines[i + 1:end]; sol = []
            for j, b in enumerate(body):
                if b == ':::solution':
                    k = j + 2
                    while body[k] != '```': sol.append(body[k]); k += 1
            levels.append(dict(world=w, line=i, kind=kind, group=group, new=names(attr(h, 'new') or ''),
                               lemma=names(attr(h, 'lemma') or ''), sol='\n'.join(sol), has_sol=':::solution' in body,
                               old=names(attr(h, 'uses') or ''), hand=(attr(h, 'uses') or '').startswith('!')))
            i = end
        i += 1

def in_group(lg, mg): return lg == mg or mg.startswith(lg + '.') or (lg == 'bool' and mg.startswith('chance'))

changed = {}
stats = []
prev_shown = {}  # world → what the level before showed
recent_lemmas = {}  # world → the lemmas of the levels before, latest last
for n, L in enumerate(levels):
    w = L['world']
    # what was earned before this level (with the place where it came: later is more recent), and what is new here
    earned = {}
    for k, l in enumerate(levels[:n]):
        if in_group(l['group'], L['group']):
            for x in l['new'] + l['lemma']: earned[x] = k
    for x in L['new']: earned[x] = n
    if L['kind'] != 'quiz' and L['has_sol'] and not L['hand']:
        text = L['sol']
        used = []
        for t in re.findall(r"[A-Za-z_][\w.']*", text):
            if t in theorems and t not in used: used.append(t)
        shown = list(used)
        for t in used:
            for u in partners.get(t, []):
                if u in earned and u not in shown: shown.append(u)
        taken = [x[1:] for x in L['old'] if x.startswith('-') and x != '-']
        hand = [x[1:] for x in L['old'] if x.startswith('+')]
        fams = {family(t) for t in shown} - {None}
        cand = [t for t in earned if t in theorems and t not in shown and t not in taken and t not in hand and t not in NOT_EXTRA.get(w, set())]
        before = prev_shown.get(w, set())
        lemmas2 = recent_lemmas.get(w, [])[-2:]
        lemmas2 = [x for l in lemmas2 for x in l]
        def rank(t):
            fam = family(t) in fams
            if t in before and fam: r = 0
            elif t in lemmas2: r = 1
            elif fam: r = 2
            elif t in before: r = 3
            else: return None
            return (r, -earned[t])
        extra = sorted((t for t in cand if rank(t) is not None), key=rank)[:EXTRA]
        shown += extra
        if w in KEEP_PROVED:
            for l in levels[:n]:
                if l['world'] == w:
                    shown += [x for x in l['lemma'] if x in theorems and x not in shown and x not in taken]
        tacs = [t for t in sorted(tactics) if (t in text if t == '<;>' else re.search(r"(?<![\w.'])" + re.escape(t) + r"(?![\w.'])", text))]
        out = shown + tacs + ['-' + x for x in taken] + ['+' + x for x in hand]
        prev_shown[w] = set(shown) | set(hand)
        stats.append((w, n, len(used), len(shown) - len(used), extra))
        lines = texts[w]; h = lines[L['line']]
        new = re.sub(r' \(uses := "[^"]*"\)', '', h) + (f' (uses := "{", ".join(out)}")' if out else ' (uses := "-")')
        if new != h: lines[L['line']] = new; changed[w] = changed.get(w, 0) + 1
    if L['lemma']: recent_lemmas.setdefault(w, []).append(L['lemma'])
import sys
if '-v' in sys.argv:
    for w, n, u, e, x in stats: print(f'{w:22} {n:4} uses {u:2} +{e} {", ".join(x)}')
for w, c in changed.items():
    files[w].write_text('\n'.join(texts[w])); print(w, c)

# (all texts of the game at the end of the lexicon, to search in)
import tips_lexicon
tips_lexicon.main()
