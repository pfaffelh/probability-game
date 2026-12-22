import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Binomial" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
`binomial p n` is defined recursively: `binomial p 0 = dirac 0` (certainly no success in zero
trials), and `binomial p (n + 1)` is the distribution of the sum of `Ber p` (where `false` ↦ `0` and
`true` ↦ `1`) and `binomial p n`.

First mid-boss: the sum of independent binomials is binomial (`binomial_add`). Second mid-boss: `binomial p n` counts the
`true` in a list of $`n` trials (`binomial_eq_count`). Third mid-boss: the mass of such a list depends
only on how many `true` and `false` it has (`iidSequence_Ber_apply`). Then the boss, the binomial formula, by counting: all lists with
$`k` times `true` have the same mass, and there are $`\binom{n}{k}` of them. In Lean:
:::

:::de
`binomial p n` ist rekursiv definiert: `binomial p 0 = dirac 0` (sicher kein Erfolg in null
Versuchen), und `binomial p (n + 1)` ist die Verteilung der Summe von `Ber p` (mit `false` ↦ `0` und
`true` ↦ `1`) und `binomial p n`.

Erster Zwischenboss: Die Summe unabhängiger Binomialverteilungen ist binomial (`binomial_add`). Zweiter
Zwischenboss: `binomial p n` zählt die `true` in einer Liste von $`n` Versuchen (`binomial_eq_count`).
Dritter Zwischenboss: Die Masse einer solchen Liste hängt nur davon ab, wie viele `true` und `false` sie
hat (`iidSequence_Ber_apply`). Dann der Endgegner, die
Binomialformel, durch Abzählen: Alle Listen mit $`k`-mal `true` haben dieselbe Masse, und es gibt
$`\binom{n}{k}` davon. In Lean:
:::

```
def binomial (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do_draw
    let X ← Ber p
    let Y ← binomial p n
    dirac (X.toNat + Y)

def iidSequence (n : ℕ) (P : Measure α) : Measure (List α) :=
  sequence (List.replicate n P)

theorem binomial_add (p : I) (n m : ℕ) :
    (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))
      = binomial p (n + m)

theorem binomial_eq_count (p : I) (n : ℕ) :
    binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)

theorem iidSequence_Ber_apply (p : I) (l : List Bool) :
    iidSequence l.length (Ber p) {l}
      = ↑p ^ l.count true * ↑(σ p) ^ l.count false

theorem binomial_formula (p : I) (k m : ℕ) :
    binomial p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k)
```
::::


:::::leanonly (proof := "(p : I) : binomial p 0 = dirac 0") (lemma := "binomial_zero") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "statement")
:::en
The first two levels only deal with the definition. Note that the binomial distribution is defined
inductively!
:::

:::de
Die ersten beiden Level befassen sich nur mit der Definition. Beachte: Die Binomialverteilung ist
induktiv definiert!
:::
::::

:::en
*No trial.*
:::

:::de
*Kein Versuch.*
:::

:::solution
```
rfl
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binomial p (n + 1) = (do_draw let X ← Ber p; let Y ← binomial p n; dirac ⟦X.toNat + Y ‖ X.toNat + Y, X + Y.toNat, X + Y⟧)") (lemma := "binomial_succ") (group := "chance.count") (uses := "binomial_zero, rfl")
::::hint (anchor := "none")
::::

:::en
*One trial more.*
:::

:::de
*Ein Versuch mehr.*
:::

:::solution
```
rfl
```
:::
:::::

:::::leanonly (proof := "(p : I) : binomial p 1 = (Ber p).map Bool.toNat") (lemma := "binomial_one") (group := "chance.count") (uses := "binomial_succ, binomial_zero, dirac_bind, add_zero, bind_dirac_eq_map, bind_dirac, zero_add, add_apply, add_symm_eq_one, bind_bind, bind_map, rw, simp, simp_rw")
::::hint (anchor := "statement")
:::en
The goal of the next levels is to show the convolution property of the binomial distribution:
`binomial p (n + m) = (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))`.
:::

:::de
Das Ziel der nächsten Level ist die Faltungseigenschaft der Binomialverteilung:
`binomial p (n + m) = (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))`.
:::
::::

::::hint (anchor := "statement")
:::en
`binomial p 1` counts the `true` of one trial: the move `toNat` from *Bernoulli*.
:::

:::de
`binomial p 1` zählt die `true` eines Versuchs: der Zug `toNat` aus *Bernoulli*.
:::
::::

:::en
*One trial, counted.*
:::

:::de
*Ein Versuch, gezählt.*
:::

:::solution
```
rw [binomial_succ, binomial_zero]
simp_rw [dirac_bind, add_zero]
rw [bind_dirac_eq_map]
```
:::
:::solution
```
rw [binomial_succ, binomial_zero, ← bind_dirac_eq_map]
simp_rw [dirac_bind, add_zero]
```
:::
:::solution
```
rw [binomial_succ, binomial_zero, ← bind_dirac_eq_map]
simp [add_zero]
```
:::
:::::

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p p") (target := "nat 0:(1-p)^2 1:2p(1-p) 2:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_draw let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binomial p 2") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "binomial_succ, binomial_zero, bind_bind, dirac_bind, add_zero, binomial_one, bind_map, bind_dirac_eq_map, bind_dirac, zero_add, map_bind, add_apply, add_symm_eq_one, map_add, map_smul, rw, simp, simp_rw")
:::hint (anchor := "old:toNat")
:::
:::hint (anchor := "old:plus")
:::
:::hint (anchor := "none")
:::

:::en
*The number of `true`.* Draw $`n` trials and count how often `true` comes up: that is the
*binomial distribution* $`B(n, p)`, with $`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`. Here $`n = 2`.
Later in this world, $`B(2, p)` comes already built.
:::

:::de
*Die Anzahl `true`.* Zieh $`n` Versuche und zähle, wie oft `true` kommt: Das ist die
*Binomialverteilung* $`B(n, p)`, mit $`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`. Hier ist $`n = 2`.
Später in dieser Welt kommt $`B(2, p)` schon gebaut.
:::

:::solution
```
rw [binomial_succ, binomial_succ, binomial_zero]
simp_rw [bind_bind, dirac_bind, add_zero]
```
:::
:::solution
```
rw [binomial_succ, binomial_succ, binomial_zero]
simp_rw [bind_bind]
simp
```
:::
:::solution
```
rw [binomial_succ, binomial_succ, binomial_zero]
simp [bind_bind]
```
:::
:::solution
```
simp [binomial_succ, binomial_zero, bind_bind]
```
:::
:::solution
```
rw [binomial_succ, binomial_one]
simp_rw [bind_map]
```
:::
:::solution
```
rw [binomial_succ, binomial_succ, binomial_zero]
simp_rw [dirac_bind, add_zero]
rw [bind_dirac_eq_map]
simp_rw [bind_map]
```
:::
::::

:::::circuit (height := "540") (route := "count") (inputs := "x y z w") (gates := "plus") (coins := "p p p p") (target := "nat 0:(1-p)^4 1:4p(1-p)^3 2:6p^2(1-p)^2 3:4p^3(1-p) 4:p^4") (start := "a=toNat@62,150; b=toNat@176,150; c=plus@119,255; d=toNat@304,150; e=toNat@418,150; f=plus@361,255; x>a.0; y>b.0; a>c.0; b>c.1; z>d.0; w>e.0; d>f.0; e>f.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n m : ℕ) : (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m)") (lemma := "binomial_add") (new := "induction', add_right_comm") (play := "g=plus; c>g.0; f>g.1; g>out") (uses := "binomial_zero, dirac_bind, zero_add, bind_dirac, add_right_comm, binomial_succ, bind_bind, add_assoc, add_comm, bind_dirac_eq_map, bind_map, map_bind, map_map, add_zero, binomial_one, map_add, map_smul, add_apply, induction', rw, simp, simp_rw")
::::hint (anchor := "item:induction'")
:::en
`induction' n with n ih` splits the goal: first for `0`, then for `n + 1`, with the hypothesis `ih` for `n`.
:::

:::de
`induction' n with n ih` teilt das Ziel: zuerst für `0`, dann für `n + 1`, mit der Annahme `ih` für `n`.
:::
::::
::::hint (anchor := "item:binomial_succ")
:::en
A rule can be given its arguments: `rw [binomial_succ p n]` rewrites only `binomial p (n + 1)`. Without them, `rw [binomial_succ]` rewrites the first `binomial p (_ + 1)` it finds.
:::

:::de
Einer Regel kann man ihre Argumente mitgeben: `rw [binomial_succ p n]` schreibt nur `binomial p (n + 1)` um. Ohne sie schreibt `rw [binomial_succ]` das erste `binomial p (_ + 1)` um, das es findet.
:::
::::
:::hint (anchor := "none")
:::

:::en
*Mid-boss: $`B(2, p) * B(2, p) = B(4, p)`.* Two independent binomials, both already built: add them. The sum
of independent random numbers has the *convolution* $`*` of their distributions as its distribution.
:::

:::de
*Zwischenboss: $`B(2, p) * B(2, p) = B(4, p)`.* Zwei unabhängige Binomialverteilungen, beide schon gebaut: Addiere
sie. Die Summe unabhängiger Zufallszahlen hat die *Faltung* $`*` ihrer Verteilungen als Verteilung.
:::

:::solution
```
induction' n with n ih
rw [binomial_zero]
simp_rw [dirac_bind, zero_add]
rw [bind_dirac]
rw [add_right_comm, binomial_succ p n, binomial_succ p (n + m), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binomial_zero]
simp
rw [add_right_comm, binomial_succ, binomial_succ, ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binomial_zero]
simp
rw [add_right_comm, binomial_succ, binomial_succ, ← ih]
simp [bind_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binomial_zero]
simp_rw [dirac_bind, zero_add, bind_dirac]
rw [add_assoc n 1 m, add_comm 1 m, ← add_assoc, binomial_succ]
rw [binomial_succ, ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binomial_zero]
simp_rw [dirac_bind, zero_add]
rw [bind_dirac]
rw [add_right_comm, binomial_succ, binomial_succ, ← ih]
simp_rw [bind_dirac_eq_map, bind_bind, bind_map, map_bind, map_map, ← add_assoc]
```
:::
:::::

:::::leanonly (proof := "(p : I) : iidSequence 1 (Ber p) = (do_draw let y ← Ber p; dirac [y])") (new := "iidSequence_zero, iidSequence_succ") (group := "chance.count") (uses := "iidSequence_succ, iidSequence_zero, dirac_bind, bind_dirac, bind_bind, bind_map, bind_dirac_eq_map, binomial_add, rw, simp, simp_rw")
::::hint (anchor := "lean")
:::en
In the next few levels, we will show that `binomial p n` arises via the number of `true` in a sequence
of independent `Ber p` trials. The goal reads
`binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)`, i.e. the right hand side is the
`count` of `true` in that sequence.
:::

:::de
In den nächsten Leveln zeigen wir, dass `binomial p n` die Anzahl der `true` in einer Folge unabhängiger
Versuche `Ber p` ist. Das Ziel lautet
`binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)`: Die rechte Seite ist die Anzahl
(`count`) der `true` in dieser Folge.
:::
::::

::::hint (anchor := "word:[y]")
:::en
A list is an inductive type: for a fixed type `α`, the empty list (`nil`, written `[]`) is a list,
and if `l : List α` is a list and `a : α`, then `cons a l`, written `a :: l`, is a list. Every list
is built this way, which allows for induction on lists! `[y]` is short for `y :: []`, and
`[a, b, c]` for `a :: b :: c :: []`.

```
inductive List (α : Type) where
  | nil : List α                        -- []
  | cons (a : α) (l : List α) : List α  -- a :: l
```
:::

:::de
Eine Liste ist ein induktiver Typ: Für einen festen Typ `α` ist die leere Liste (`nil`, geschrieben
`[]`) eine Liste, und ist `l : List α` eine Liste und `a : α`, dann ist `cons a l`, geschrieben
`a :: l`, eine Liste. Jede Liste ist so gebaut, und das erlaubt Induktion über Listen! `[y]` ist
kurz für `y :: []`, und `[a, b, c]` für `a :: b :: c :: []`.

```
inductive List (α : Type) where
  | nil : List α                        -- []
  | cons (a : α) (l : List α) : List α  -- a :: l
```
:::
::::

::::hint (anchor := "statement")
:::en
`iidSequence n P` draws $`n` times from `P`, independently, and gives the
results as a list: a distribution on lists (iid: *independent and identically distributed*). Two rules
say what it is: `iidSequence_zero`, no draw is the empty list `[]`; `iidSequence_succ`, one draw `y` in front, then the
list `l` of the other $`n`, together `y :: l`.
:::

:::de
`iidSequence n P` zieht $`n`-mal aus `P`, unabhängig, und gibt die
Ergebnisse als Liste: eine Verteilung auf Listen (iid: *independent and identically distributed*,
unabhängig und identisch verteilt). Zwei Regeln sagen, was das ist: `iidSequence_zero`, kein Ziehen ist die
leere Liste `[]`; `iidSequence_succ`, ein Ziehen `y` vorne, dann die Liste `l` der anderen $`n`, zusammen
`y :: l`.
:::
::::

:::en
*One trial, as a list.*
:::

:::de
*Ein Versuch, als Liste.*
:::

:::solution
```
rw [iidSequence_succ, iidSequence_zero]
simp_rw [dirac_bind]
```
:::
:::solution
```
rw [iidSequence_succ, iidSequence_zero]
simp
```
:::
:::solution
```
rw [iidSequence_succ]
simp_rw [iidSequence_zero, dirac_bind]
```
:::
:::solution
```
simp [iidSequence_succ, iidSequence_zero]
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)") (lemma := "binomial_eq_count") (new := "count_true_cons, List.count_nil") (group := "chance.count") (uses := "iidSequence_zero, map_dirac, binomial_zero, binomial_succ, iidSequence_succ, map_bind, bind_map, count_true_cons, bind_dirac_eq_map, map_map, List.count_nil, bind_bind, dirac_bind, bind_dirac, binomial_add, binomial_one, map_add, map_smul, induction', rfl, rw, simp, simp_rw")
::::hint (anchor := "statement")
:::en
`binomial p n` was defined by recursion, one trial and then the rest. It is what one thinks: draw $`n` trials and count the `true`.
:::

:::de
`binomial p n` war durch Rekursion definiert, ein Versuch und dann der Rest. Es ist, was man denkt: Zieh $`n` Versuche und zähl die `true`.
:::
::::

:::en
*Mid-boss: binomial counts.*
:::

:::de
*Zwischenboss: binomial zählt.*
:::

:::solution
```
induction' n with n ih
rw [iidSequence_zero, map_dirac, binomial_zero]
rfl
rw [binomial_succ, iidSequence_succ, ih]
simp_rw [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [iidSequence_zero, map_dirac, binomial_zero]
rfl
rw [binomial_succ, iidSequence_succ, ih, map_bind]
simp_rw [bind_dirac_eq_map, map_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [iidSequence_zero, map_dirac, binomial_zero]
rfl
rw [binomial_succ, iidSequence_succ, ih]
simp [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [iidSequence_zero, map_dirac, binomial_zero, List.count_nil]
rw [binomial_succ, iidSequence_succ, ih]
simp_rw [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [iidSequence_zero, map_dirac, binomial_zero]
rfl
rw [binomial_succ, iidSequence_succ, ih]
simp_rw [← bind_dirac_eq_map, bind_bind, dirac_bind, count_true_cons]
```
:::
:::::

:::::leanonly (proof := "(p : I) (y : Bool) (l : List Bool) : Ber p {y} * (↑p ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false") (lemma := "mass_cons") (new := "count_false_cons") (group := "chance.count") (uses := "count_true_cons, count_false_cons, Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Ber_true, Bool.not_true, List.count_nil, binomial_eq_count, binomial_add, Ber_bind_apply, <;>, cases, ring, rw, simp")
::::hint (anchor := "lean")
:::en
The next levels prove the binomial formula by counting. The mass of $`k` times `true` is the sum of
the masses of the lists with $`k` times `true`; each of them has the mass $`p^k (1 - p)^m`, and there
are $`\binom{k + m}{k}` of them.
:::

:::de
Die nächsten Level beweisen die Binomialformel durch Abzählen. Die Masse von $`k`-mal `true` ist die
Summe der Massen der Listen mit $`k`-mal `true`; jede davon hat die Masse $`p^k (1 - p)^m`, und es
gibt $`\binom{k + m}{k}` davon.
:::
::::
::::hint (anchor := "statement")
:::en
One more trial `y` in front of the list `l`: its mass `Ber p {y}` is one factor more, $`p` or $`1 - p`.
:::

:::de
Ein Versuch `y` mehr vor der Liste `l`: Seine Masse `Ber p {y}` ist ein Faktor mehr, $`p` oder $`1 - p`.
:::
::::

:::en
*One more in front.*
:::

:::de
*Einer mehr vorne.*
:::

:::solution
```
rw [count_true_cons, count_false_cons]
cases y
rw [Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
ring
rw [Ber_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
ring
```
:::
:::solution
```
rw [count_true_cons, count_false_cons]
cases y
simp
ring
simp
ring
```
:::
:::solution
```
rw [count_true_cons, count_false_cons]
cases y <;> simp <;> ring
```
:::
:::solution
```
cases y
rw [count_true_cons, count_false_cons, Ber_false, Bool.toNat_false]
rw [Bool.not_false, Bool.toNat_true]
ring
rw [count_true_cons, count_false_cons, Ber_true, Bool.toNat_true]
rw [Bool.not_true, Bool.toNat_false]
ring
```
:::
:::::

:::::leanonly (proof := "(l : List Bool) : l.count true + l.count false = l.length") (lemma := "count_add") (new := "List.length_nil, List.length_cons") (group := "chance.count") (uses := "count_true_cons, count_false_cons, List.length_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Bool.not_true, zero_add, add_comm, add_assoc, add_right_comm, add_zero, List.count_nil, binomial_eq_count, mass_cons, List.length_nil, cases, induction', rfl, ring, rw, simp")

:::en
*True or false.*
:::

:::de
*Wahr oder falsch.*
:::

:::solution
```
induction' l with y l ih
rfl
rw [count_true_cons, count_false_cons, List.length_cons, ← ih]
cases y
rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true]
ring
rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false]
ring
```
:::
:::solution
```
induction' l with y l ih
rfl
rw [count_true_cons, count_false_cons, List.length_cons, ← ih]
cases y
simp
ring
simp
ring
```
:::
:::solution
```
induction' l with y l ih
rfl
rw [count_true_cons, count_false_cons, List.length_cons, ← ih]
cases y
rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1, add_assoc]
rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1, add_right_comm]
```
:::
:::::

::::leanonly (proof := "(l : List Bool) : l.count false = l.length - l.count true") (lemma := "count_false_eq") (new := "Nat.add_sub_cancel_left") (group := "chance.count") (uses := "count_add, Nat.add_sub_cancel_left, List.length_nil, List.length_cons, count_false_cons, mass_cons, rw")
:::en
*The rest is `false`.*
:::

:::de
*Der Rest ist `false`.*
:::

:::solution
```
rw [← count_add l, Nat.add_sub_cancel_left]
```
:::
:::solution
```
rw [← count_add, Nat.add_sub_cancel_left]
```
:::
::::

:::::leanonly (proof := "(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false") (lemma := "iidSequence_Ber_apply") (new := "iidSequence_zero_apply_nil, pow_zero, iidSequence_succ_apply_cons") (group := "chance.count") (uses := "List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.length_cons, iidSequence_succ_apply_cons, mass_cons, pow_zero, mul_one, count_true_cons, count_false_cons, iidSequence_zero, dirac_self, Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Ber_true, Bool.not_true, one_mul, iidSequence_succ, count_add, count_false_eq, binomial_eq_count, Ber_bind_apply, <;>, cases, induction', ring, rw, simp")
::::hint (anchor := "item:induction'")
:::en
Induction over the list: `induction' l with y l ih` splits the goal, first for the empty list `[]`, then for `y :: l`, one trial `y` in front of `l`, with the hypothesis `ih` for `l`.
:::

:::de
Induktion über die Liste: `induction' l with y l ih` teilt das Ziel, zuerst für die leere Liste `[]`, dann für `y :: l`, einen Versuch `y` vor `l`, mit der Annahme `ih` für `l`.
:::
::::
:::en
*Mid-boss: the mass of a list.*
:::

:::de
*Zwischenboss: die Masse einer Liste.*
:::

:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil]
rw [List.count_nil]
ring
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil]
rw [List.count_nil, pow_zero, pow_zero, mul_one]
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil]
rw [List.count_nil]
simp [pow_zero]
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil]
rw [List.count_nil]
ring
rw [List.length_cons, iidSequence_succ_apply_cons, ih, count_true_cons]
rw [count_false_cons]
cases y <;> simp <;> ring
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero, List.count_nil, List.count_nil]
simp [pow_zero]
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero, dirac_self, List.count_nil]
rw [List.count_nil]
ring
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil]
rw [List.count_nil]
ring
rw [List.length_cons, iidSequence_succ_apply_cons, ih, count_true_cons, count_false_cons]
cases y
rw [Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
ring
rw [Ber_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
ring
```
:::
:::::

:::::leanonly (proof := ": lists 2 1 = ⟦{[true, false], [false, true]} ‖ {[true, false], [false, true]}, {[true, false]}, {[true, true]}, {[true, false], [false, true], [true, true]}⟧") (group := "chance.count") (uses := "iidSequence_Ber_apply, count_false_eq, iidSequence_zero_apply_nil, pow_zero, decide, rfl")
::::hint (anchor := "lean")
:::en
We are on the final stretch to prove the formula for the binomial distribution. However, we still need the lists of length $`n` which have exactly $`k` times `true`. We abbreviate them by `lists n k`, defined recursively as a finite set (called a `Finset` in Lean) as follows:
```
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 =>
      (lists n k).image (true :: ·) ∪
      (lists n (k + 1)).image (false :: ·)
```
Note the keyword `Finset` here, which is nothing but a finite set. We will come back to `Finset`s later, when we discuss uniform distributions.
:::

:::de
Wir sind auf der Zielgeraden zum Beweis der Formel für die Binomialverteilung. Dafür brauchen wir noch die Listen der Länge $`n`, die genau $`k`-mal `true` enthalten. Wir kürzen sie mit `lists n k` ab, rekursiv definiert als endliche Menge (in Lean `Finset` genannt), wie folgt:
```
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 =>
      (lists n k).image (true :: ·) ∪
      (lists n (k + 1)).image (false :: ·)
```
Beachte hier das Schlüsselwort `Finset`, das nichts anderes als eine endliche Menge ist. Auf `Finset`s kommen wir später zurück, bei den Gleichverteilungen.
:::
::::

:::en
*Which lists?*
:::

:::de
*Welche Listen?*
:::

:::solution
```
rfl
```
:::
:::solution
```
decide
```
:::
:::::

:::::leanonly (proof := "(n k : ℕ) : (lists n k).card = n.choose k") (lemma := "card_lists") (new := "card_lists_zero_zero, card_lists_zero_succ, card_lists_succ_zero, card_lists_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ'") (group := "chance.count") (uses := "card_lists_zero_zero, Nat.choose_zero_right, card_lists_zero_succ, Nat.choose_zero_succ, card_lists_succ_zero, card_lists_succ_succ, Nat.choose_succ_succ', iidSequence_Ber_apply, count_false_eq, iidSequence_zero_apply_nil, pow_zero, cases, induction', rw")
::::hint (anchor := "item:induction'")
:::en
When proving a statement `P n k` by `induction' n with n ih generalizing k`, this means that we are
using induction on the statement `∀ k, P n k`, i.e. we assume that the statement holds for all `k` in
the induction hypothesis, but also have to show it for all `k` simultaneously in the proof.
:::

:::de
Beweist man eine Aussage `P n k` mit `induction' n with n ih generalizing k`, dann macht man Induktion
über die Aussage `∀ k, P n k`: Man nimmt in der Induktionsannahme an, dass die Aussage für alle `k`
gilt, muss sie im Beweis aber auch für alle `k` zugleich zeigen.
:::
::::
::::hint (anchor := "statement")
:::en
$`\binom{n}{k}` lists of $`n` trials have $`k` times `true`: choose the $`k` places of the
`true`.
:::

:::de
$`\binom{n}{k}` Listen von $`n` Versuchen haben $`k`-mal `true`: Wähle die $`k` Stellen
der `true`.
:::
::::

:::en
*Counting.*
:::

:::de
*Abzählen.*
:::

:::solution
```
induction' n with n ih generalizing k
induction' k with k ih2
rw [card_lists_zero_zero, Nat.choose_zero_right]
rw [card_lists_zero_succ, Nat.choose_zero_succ]
induction' k with k ih2
rw [card_lists_succ_zero, ih, Nat.choose_zero_right]
rw [Nat.choose_zero_right]
rw [card_lists_succ_succ, ih, ih, Nat.choose_succ_succ']
```
:::
:::solution
```
induction' n with n ih generalizing k
induction' k with k ih2
rw [card_lists_zero_zero, Nat.choose_zero_right]
rw [card_lists_zero_succ, Nat.choose_zero_succ]
induction' k with k ih2
rw [card_lists_succ_zero, ih 0, Nat.choose_zero_right]
rw [Nat.choose_zero_right]
rw [card_lists_succ_succ, ih k, ih (k + 1), Nat.choose_succ_succ']
```
:::
:::solution
```
induction' n with n ih generalizing k
cases k
rw [card_lists_zero_zero, Nat.choose_zero_right]
rw [card_lists_zero_succ, Nat.choose_zero_succ]
cases k
rw [card_lists_succ_zero, ih, Nat.choose_zero_right]
rw [Nat.choose_zero_right]
rw [card_lists_succ_succ, ih, ih, Nat.choose_succ_succ']
```
:::
:::::

::::leanonly (proof := "(p : I) (k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : iidSequence (k + m) (Ber p) {l} = ↑p ^ k * ↑(σ p) ^ m") (lemma := "mass_of_count") (group := "chance.count") (uses := "iidSequence_Ber_apply, count_false_eq, Nat.add_sub_cancel_left, iidSequence_zero_apply_nil, card_lists, iidSequence_succ_apply_cons, List.length_nil, rw")
:::en
*All the same.*
:::

:::de
*Alle gleich.*
:::

:::solution
```
rw [← h1, iidSequence_Ber_apply, count_false_eq, h2, h1]
rw [Nat.add_sub_cancel_left]
```
:::
:::solution
```
rw [← h1, iidSequence_Ber_apply, count_false_eq, h2, h1]
rw [Nat.add_sub_cancel_left]
```
:::
::::


:::::leanonly (proof := "(p : I) (n k : ℕ) : (iidSequence (n + 1) (Ber p)).map (fun l => l.count true) {k + 1} = ↑p * (iidSequence n (Ber p)).map (fun l => l.count true) {k} + ↑(σ p) * (iidSequence n (Ber p)).map (fun l => l.count true) {k + 1}") (lemma := "iidSequence_map_count_succ_succ") (new := "map_one_add_apply_succ") (group := "chance.count") (uses := "iidSequence_succ, map_bind, Ber_bind_apply, map_dirac, count_true_cons, Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac_eq_map, map_one_add_apply_succ, map_map, binomial_eq_count, binomial_succ, bind_dirac, map_id, iidSequence_zero, bind_map, count_false_cons, add_zero, binomial_zero, dirac_bind, iidSequence_zero_apply_nil, iidSequence_succ_apply_cons, iidSequence_Ber_apply, count_false_eq, rw, simp_rw")
:::en
*One trial more.*
:::

:::de
*Ein Versuch mehr.*
:::

:::solution
```
rw [iidSequence_succ, map_bind, Ber_bind_apply]
simp_rw [map_bind, map_dirac, count_true_cons, Bool.toNat_true]
simp_rw [Bool.toNat_false, zero_add, bind_dirac_eq_map]
rw [map_one_add_apply_succ]
```
:::
:::solution
```
rw [iidSequence_succ, map_bind, Ber_bind_apply]
simp_rw [bind_dirac_eq_map, map_map, count_true_cons, Bool.toNat_true]
simp_rw [Bool.toNat_false, zero_add]
rw [map_one_add_apply_succ]
```
:::
:::solution
```
rw [iidSequence_succ]
simp_rw [bind_dirac_eq_map, map_bind, map_map, count_true_cons]
rw [Ber_bind_apply, Bool.toNat_true, Bool.toNat_false]
simp_rw [zero_add]
rw [map_one_add_apply_succ]
```
:::
:::solution
```
rw [← binomial_eq_count, ← binomial_eq_count, binomial_succ, Ber_bind_apply]
simp_rw [Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac, bind_dirac_eq_map]
rw [map_one_add_apply_succ, map_id]
```
:::
:::::

:::::leanonly (proof := "(p : I) (n k : ℕ) : (iidSequence n (Ber p)).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, iidSequence n (Ber p) {l}") (lemma := "iidSequence_map_count_apply") (new := "sum_lists_zero_zero, sum_lists_zero_succ, sum_lists_succ_zero, sum_lists_succ_succ, Finset.mul_sum, dirac_zero_succ, iidSequence_map_count_succ_zero") (group := "chance.count") (uses := "sum_lists_zero_zero, iidSequence_zero_apply_nil, iidSequence_zero, map_dirac, List.count_nil, dirac_self, sum_lists_zero_succ, dirac_zero_succ, sum_lists_succ_zero, iidSequence_map_count_succ_zero, Finset.mul_sum, iidSequence_succ_apply_cons, Ber_false, sum_lists_succ_succ, iidSequence_map_count_succ_succ, Ber_true, iidSequence_succ, List.length_nil, map_one_add_apply_succ, count_false_eq, count_false_cons, count_true_cons, cases, induction', rw, simp_rw, -iidSequence_Ber_apply")
:::en
*Adding up.*
:::

:::de
*Aufsummieren.*
:::

:::solution
```
induction' n with n ih generalizing k
induction' k with k ih2
rw [sum_lists_zero_zero, iidSequence_zero_apply_nil, iidSequence_zero]
rw [map_dirac, List.count_nil, dirac_self]
rw [sum_lists_zero_succ, iidSequence_zero, map_dirac, List.count_nil]
rw [dirac_zero_succ]
induction' k with k ih2
rw [sum_lists_succ_zero, iidSequence_map_count_succ_zero, ih]
rw [Finset.mul_sum]
simp_rw [iidSequence_succ_apply_cons, Ber_false]
rw [sum_lists_succ_succ, iidSequence_map_count_succ_succ, ih, ih]
rw [Finset.mul_sum, Finset.mul_sum]
simp_rw [iidSequence_succ_apply_cons, Ber_true, Ber_false]
```
:::
:::solution
```
induction' n with n ih generalizing k
induction' k with k ih2
rw [sum_lists_zero_zero, iidSequence_zero_apply_nil, iidSequence_zero]
rw [map_dirac, List.count_nil, dirac_self]
rw [sum_lists_zero_succ, iidSequence_zero, map_dirac, List.count_nil]
rw [dirac_zero_succ]
induction' k with k ih2
rw [sum_lists_succ_zero, iidSequence_map_count_succ_zero, ih]
rw [Finset.mul_sum]
simp_rw [iidSequence_succ_apply_cons, Ber_false]
rw [sum_lists_succ_succ, iidSequence_map_count_succ_succ, ih k]
rw [ih (k + 1), Finset.mul_sum, Finset.mul_sum]
simp_rw [iidSequence_succ_apply_cons, Ber_true, Ber_false]
```
:::
:::solution
```
induction' n with n ih generalizing k
cases k
rw [sum_lists_zero_zero, iidSequence_zero_apply_nil, iidSequence_zero]
rw [map_dirac, List.count_nil, dirac_self]
rw [sum_lists_zero_succ, iidSequence_zero, map_dirac, List.count_nil]
rw [dirac_zero_succ]
cases k
rw [sum_lists_succ_zero, iidSequence_map_count_succ_zero, ih]
rw [Finset.mul_sum]
simp_rw [iidSequence_succ_apply_cons, Ber_false]
rw [sum_lists_succ_succ, iidSequence_map_count_succ_succ, ih, ih]
rw [Finset.mul_sum, Finset.mul_sum]
simp_rw [iidSequence_succ_apply_cons, Ber_true, Ber_false]
```
:::
:::::

:::::leanonly (proof := "(p : I) (k m : ℕ) : binomial p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)") (lemma := "binomial_formula") (new := "sum_lists") (group := "chance.count") (uses := "binomial_eq_count, iidSequence_map_count_apply, sum_lists, mass_of_count, card_lists, sum_lists_zero_zero, sum_lists_zero_succ, sum_lists_succ_zero, sum_lists_succ_succ, ring, rw")
::::hint (anchor := "solved")
:::en
*Congratulations!* You have seen what `binomial p n` is: $`n` independent Bernoulli trials, and the
number of `true` among them. And you computed its masses by counting: every list with $`k` times
`true` has the same mass, and there are $`\binom{k + m}{k}` of them. Every step was checked by Lean.

Two worlds are still ahead. *Uniform*: every outcome of a finite set equally likely, and probabilities
as counts. *Hypergeometric*: drawing from an urn without putting back, up to the formula of the
hypergeometric distribution.
:::

:::de
*Glückwunsch!* Du hast gesehen, was `binomial p n` ist: $`n` unabhängige Bernoulli-Versuche,
und die Anzahl der `true` darunter. Und du hast seine Massen durch Abzählen berechnet: Jede Liste mit
$`k`-mal `true` hat dieselbe Masse, und es gibt $`\binom{k + m}{k}` davon. Jeden Schritt hat Lean
geprüft.

Zwei Welten liegen noch vor dir. *Gleichverteilung*: Jeder Ausgang einer endlichen Menge ist gleich
wahrscheinlich, und Wahrscheinlichkeiten werden zu Anzahlen. *Hypergeometrisch*: Ziehen aus einer Urne
ohne Zurücklegen, bis zur Formel der hypergeometrischen Verteilung.
:::
::::
::::hint (anchor := "statement")
:::en
$`k` times `true` and $`m` times `false` in $`k + m` trials has the mass $`p^k (1 - p)^m \binom{k + m}{k}`. (Written with $`k + m` trials, there is no $`n - k`.)
:::

:::de
$`k`-mal `true` und $`m`-mal `false` in $`k + m` Versuchen hat die Masse $`p^k (1 - p)^m \binom{k + m}{k}`. (Mit $`k + m` Versuchen geschrieben, gibt es kein $`n - k`.)
:::
::::

:::en
*Boss: the binomial formula.*
:::

:::de
*Endgegner: die Binomialformel.*
:::

:::solution
```
rw [binomial_eq_count, iidSequence_map_count_apply]
rw [sum_lists (mass_of_count p k m), card_lists]
ring
```
:::
:::solution
```
rw [binomial_eq_count, iidSequence_map_count_apply]
rw [sum_lists (mass_of_count p k m)]
rw [card_lists]
ring
```
:::
:::::
