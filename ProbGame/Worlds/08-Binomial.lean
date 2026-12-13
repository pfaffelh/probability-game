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
`binomial p n`: the number of `true` in $`n` trials `Ber p`, built one trial after the other. First
mid-boss: the sum of independent binomials is binomial (`binomial_add`). Then the $`n` trials as a list:
its mass depends only on how many `true` and `false` it has. Second mid-boss: `binomial p n` counts the
`true` in it (`binomial_eq_count`). Then the boss, the binomial formula, by counting: all lists with
$`k` times `true` have the same mass, and there are $`\binom{n}{k}` of them. In Lean:
:::

:::de
`binomial p n`: die Anzahl der `true` in $`n` Versuchen `Ber p`, Versuch für Versuch gebaut. Erster
Zwischenboss: Die Summe unabhängiger Binomialverteilungen ist binomial (`binomial_add`). Dann die $`n`
Versuche als Liste: Ihre Masse hängt nur davon ab, wie viele `true` und `false` sie hat. Zweiter
Zwischenboss: `binomial p n` zählt die `true` darin (`binomial_eq_count`). Dann der Boss, die
Binomialformel, durch Abzählen: Alle Listen mit $`k`-mal `true` haben dieselbe Masse, und es gibt
$`\binom{n}{k}` davon. In Lean:
:::

```
def binomial (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do
    let X ← Ber p
    let Y ← binomial p n
    dirac (X.toNat + Y)

def iidSequence (n : ℕ) (P : Measure α) : Measure (List α) :=
  sequence (List.replicate n P)

theorem binomial_add (p : I) (n m : ℕ) :
    (do let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m)

theorem binomial_eq_count (p : I) (n : ℕ) :
    binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)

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

:::::leanonly (proof := "(p : I) (n : ℕ) : binomial p (n + 1) = (draw let X ← Ber p; let Y ← binomial p n; dirac ⟦X.toNat + Y ‖ X.toNat + Y, X + Y.toNat, X + Y⟧)") (lemma := "binomial_succ") (group := "chance.count") (uses := "binomial_zero, rfl")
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
`binomial p (n + m) = (draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))`.
:::

:::de
Das Ziel der nächsten Level ist die Faltungseigenschaft der Binomialverteilung:
`binomial p (n + m) = (draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))`.
:::
::::

:::en
*One trial, counted.* `binomial p 1` counts the `true` of one trial: the move `toNat` from *Bernoulli*.
:::

:::de
*Ein Versuch, gezählt.* `binomial p 1` zählt die `true` eines Versuchs: der Zug `toNat` aus *Bernoulli*.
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

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p p") (target := "nat 0:(1-p)^2 1:2p(1-p) 2:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (draw let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binomial p 2") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "binomial_succ, binomial_zero, bind_bind, dirac_bind, add_zero, binomial_one, bind_map, bind_dirac_eq_map, bind_dirac, zero_add, map_bind, add_apply, add_symm_eq_one, map_add, map_smul, rw, simp, simp_rw")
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

:::proofen
`binomial p 2`, written out by its two rules, is a `draw` block in a `draw` block. Your laws `bind_bind`
and `dirac_bind` from *Discrete*, and `add_zero`, clean it up (under bound names: `simp_rw`). Or one
step only, and then `binomial_one`: a move inside the block, which `bind_map` takes out.
:::

:::proofde
`binomial p 2`, mit seinen zwei Regeln ausgeschrieben, ist ein `draw`-Block in einem `draw`-Block. Deine
Gesetze `bind_bind` und `dirac_bind` aus *Discrete*, und `add_zero`, räumen ihn auf (unter
gebundenen Namen: `simp_rw`). Oder nur ein Schritt, und dann `binomial_one`: ein Zug im Block, den
`bind_map` herausholt.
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

:::::circuit (height := "540") (route := "count") (inputs := "x y z w") (gates := "plus") (coins := "p p p p") (target := "nat 0:(1-p)^4 1:4p(1-p)^3 2:6p^2(1-p)^2 3:4p^3(1-p) 4:p^4") (start := "a=toNat@62,150; b=toNat@176,150; c=plus@119,255; d=toNat@304,150; e=toNat@418,150; f=plus@361,255; x>a.0; y>b.0; a>c.0; b>c.1; z>d.0; w>e.0; d>f.0; e>f.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n m : ℕ) : (draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m)") (lemma := "binomial_add") (new := "induction', add_right_comm") (play := "g=plus; c>g.0; f>g.1; g>out") (uses := "binomial_zero, dirac_bind, zero_add, bind_dirac, add_right_comm, binomial_succ, bind_bind, add_assoc, add_comm, add_zero, binomial_one, add_apply, add_symm_eq_one, bind_map, induction', rw, simp, simp_rw")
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
Rules can be given their arguments: `binomial_succ p n` is the rule for this `n` only.
:::

:::de
Regeln kann man ihre Argumente mitgeben: `binomial_succ p n` ist die Regel nur für dieses `n`.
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

:::proofen
*For all $`n` and $`m`.* On the board it was $`B(2, p) * B(2, p) = B(4, p)`; here it is for all $`n` and $`m`: the
sum of independent binomials is binomial. That needs induction: `induction' n with n ih` splits the goal,
first for `0`, then for `n + 1`, with the hypothesis `ih` for `n`. In the step, `add_right_comm` turns
`n + 1 + m` into `n + m + 1`; then `binomial_succ` draws the new trial first, on both sides. Rules can be
given their arguments: `binomial_succ p n` is the rule for this `n` only. Your result becomes the lemma
`binomial_add`.
:::

:::proofde
*Für alle $`n` und $`m`.* Auf dem Spielfeld war es $`B(2, p) * B(2, p) = B(4, p)`; hier gilt es für alle $`n`
und $`m`: Die Summe unabhängiger Binomialverteilungen ist binomial. Das braucht Induktion: `induction' n with
n ih` teilt das Ziel, zuerst für `0`, dann für `n + 1`, mit der Annahme `ih` für `n`. Im Schritt macht
`add_right_comm` aus `n + 1 + m` die Form `n + m + 1`; dann zieht `binomial_succ` auf beiden Seiten den neuen
Versuch zuerst. Regeln kann man ihre Argumente mitgeben: `binomial_succ p n` ist die Regel nur für dieses `n`.
Dein Ergebnis wird das Lemma `binomial_add`.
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
rw [add_assoc n 1 m, add_comm 1 m, ← add_assoc, binomial_succ, binomial_succ, ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::::

:::::leanonly (proof := "(p : I) : iidSequence 1 (Ber p) = (draw let y ← Ber p; dirac [y])") (new := "iidSequence_zero, iidSequence_succ") (group := "chance.count") (uses := "iidSequence_succ, iidSequence_zero, dirac_bind, bind_dirac, bind_bind, bind_map, binomial_add, binomial_one, rw, simp, simp_rw")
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

:::en
*One trial, as a list.* `iidSequence n P` draws $`n` times from `P`, independently, and gives the
results as a list: a distribution on lists (iid: *independent and identically distributed*). Two rules
say what it is: `iidSequence_zero`, no draw is the empty list `[]`; `iidSequence_succ`, one draw `y` in front, then the
list `l` of the other $`n`, together `y :: l`.
:::

:::de
*Ein Versuch, als Liste.* `iidSequence n P` zieht $`n`-mal aus `P`, unabhängig, und gibt die
Ergebnisse als Liste: eine Verteilung auf Listen (iid: *independent and identically distributed*,
unabhängig und identisch verteilt). Zwei Regeln sagen, was das ist: `iidSequence_zero`, kein Ziehen ist die
leere Liste `[]`; `iidSequence_succ`, ein Ziehen `y` vorne, dann die Liste `l` der anderen $`n`, zusammen
`y :: l`.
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

:::::leanonly (proof := "(p : I) (n : ℕ) : binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)") (lemma := "binomial_eq_count") (new := "count_true_cons, List.count_nil") (group := "chance.count") (uses := "iidSequence_zero, map_dirac, binomial_zero, binomial_succ, iidSequence_succ, map_bind, bind_map, count_true_cons, List.count_nil, bind_dirac_eq_map, bind_bind, dirac_bind, bind_dirac, binomial_add, binomial_one, map_add, map_smul, induction', rfl, rw, simp, simp_rw")
:::en
*Mid-boss: binomial counts.* `binomial p n` was defined by recursion, one trial and then the rest. It is what one thinks: draw $`n` trials and count the `true`.
:::

:::de
*Zwischenboss: binomial zählt.* `binomial p n` war durch Rekursion definiert, ein Versuch und dann der Rest. Es ist, was man denkt: Zieh $`n` Versuche und zähl die `true`.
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
:::en
*One more in front.* One more trial `y` in front of the list `l`: its mass `Ber p {y}` is one factor more, $`p` or $`1 - p`.
:::

:::de
*Einer mehr vorne.* Ein Versuch `y` mehr vor der Liste `l`: Seine Masse `Ber p {y}` ist ein Faktor mehr, $`p` oder $`1 - p`.
:::

:::proofen
First both counts by their rules. Then `y` is `true` or `false`; the powers are for `ring`. Your
result becomes the lemma `mass_cons`.
:::

:::proofde
Zuerst beide Anzahlen mit ihren Regeln. Dann ist `y` `true` oder `false`; die Potenzen sind für
`ring`. Dein Ergebnis wird das Lemma `mass_cons`.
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
rw [count_true_cons, count_false_cons, Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
ring
rw [count_true_cons, count_false_cons, Ber_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
ring
```
:::
:::::

:::::leanonly (proof := "(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false") (lemma := "iidSequence_Ber_apply") (new := "iidSequence_zero_apply_nil, List.length_nil, pow_zero, iidSequence_succ_apply_cons, List.length_cons") (group := "chance.count") (uses := "List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.length_cons, iidSequence_succ_apply_cons, mass_cons, pow_zero, mul_one, count_true_cons, count_false_cons, iidSequence_zero, one_mul, iidSequence_succ, binomial_eq_count, mass_pow, zero_mul, mul_zero, <;>, cases, induction', ring, rw, simp")
::::hint (anchor := "item:induction'")
:::en
Induction over the list: `induction' l with y l ih` splits the goal, first for the empty list `[]`, then for `y :: l`, one trial `y` in front of `l`, with the hypothesis `ih` for `l`.
:::

:::de
Induktion über die Liste: `induction' l with y l ih` teilt das Ziel, zuerst für die leere Liste `[]`, dann für `y :: l`, einen Versuch `y` vor `l`, mit der Annahme `ih` für `l`.
:::
::::
:::en
*The mass of a list.*
:::

:::de
*Die Masse einer Liste.*
:::

:::proofen
Induction over the list: `induction' l with y l ih` splits the goal, first for the empty list `[]`,
then for a list `y :: l`, one trial `y` in front of `l`, with the hypothesis `ih` for `l`. In the step,
`iidSequence_succ_apply_cons` takes the trial in front apart, and `mass_cons` puts its factor in.
:::

:::proofde
Induktion über die Liste: `induction' l with y l ih` teilt das Ziel, zuerst für die leere Liste `[]`,
dann für eine Liste `y :: l`, einen Versuch `y` vor `l`, mit der Annahme `ih` für `l`. Im Schritt
nimmt `iidSequence_succ_apply_cons` den Versuch vorne heraus, und `mass_cons` setzt seinen Faktor ein.
:::

:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.count_nil]
ring
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.count_nil, pow_zero, pow_zero, mul_one]
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.count_nil]
simp [pow_zero]
rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.count_nil]
ring
rw [List.length_cons, iidSequence_succ_apply_cons, ih, count_true_cons, count_false_cons]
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
:::::

:::::leanonly (proof := "(l : List Bool) : l.count true + l.count false = l.length") (lemma := "count_add") (group := "chance.count") (uses := "count_true_cons, count_false_cons, List.length_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Bool.not_true, List.length_nil, iidSequence_succ_apply_cons, mass_cons, List.count_nil, cases, induction', rfl, ring, rw, simp")

:::en
*True or false.* Each trial is `true` or `false`: together they make the whole list.
:::

:::de
*Wahr oder falsch.* Jeder Versuch ist `true` oder `false`: Zusammen ergeben sie die ganze Liste.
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
:::::

::::leanonly (proof := "(l : List Bool) : l.count false = l.length - l.count true") (lemma := "count_false_eq") (new := "Nat.add_sub_cancel_left") (group := "chance.count") (uses := "count_add, Nat.add_sub_cancel_left, List.length_nil, iidSequence_succ_apply_cons, List.length_cons, count_false_cons, rw")
:::en
*The rest is `false`.*
:::

:::de
*Der Rest ist `false`.*
:::

:::proofen
`← count_add l` writes `l.length` as `l.count true + l.count false`; then `Nat.add_sub_cancel_left`
takes away again what was added.
:::

:::proofde
`← count_add l` schreibt `l.length` als `l.count true + l.count false`; dann nimmt
`Nat.add_sub_cancel_left` wieder weg, was dazukam.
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

:::::leanonly (proof := ": lists 2 1 = ⟦{[true, false], [false, true]} ‖ {[true, false], [false, true]}, {[true, false]}, {[true, true]}, {[true, false], [false, true], [true, true]}⟧") (group := "chance.count") (uses := "count_false_eq, count_add, Nat.add_sub_cancel_left, List.length_nil, decide, rfl")
::::hint (anchor := "lean")
:::en
The definition, by the first trial: `true` in front of a list with one `true` less, or `false` in front of one with as many.
```
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 => (lists n k).image (true :: ·) ∪ (lists n (k + 1)).image (false :: ·)
```
:::

:::de
Die Definition, nach dem ersten Versuch: `true` vor einer Liste mit einem `true` weniger, oder `false` vor einer mit gleich vielen.
```
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 => (lists n k).image (true :: ·) ∪ (lists n (k + 1)).image (false :: ·)
```
:::
::::
:::en
*Which lists?* `lists n k` are the lists of $`n` trials with $`k` times `true`. Which are the lists of
two trials with one `true`?
:::

:::de
*Welche Listen?* `lists n k` sind die Listen von $`n` Versuchen mit $`k`-mal `true`. Welche sind die
Listen von zwei Versuchen mit einem `true`?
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

:::::leanonly (proof := "(n k : ℕ) : (lists n k).card = n.choose k") (lemma := "card_lists") (new := "card_lists_zero_zero, card_lists_zero_succ, card_lists_succ_zero, card_lists_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ'") (group := "chance.count") (uses := "card_lists_zero_zero, Nat.choose_zero_right, card_lists_zero_succ, Nat.choose_zero_succ, card_lists_succ_zero, card_lists_succ_succ, Nat.choose_succ_succ', count_false_eq, count_add, Nat.add_sub_cancel_left, List.length_nil, induction', rw")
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
:::en
*Counting.* $`\binom{n}{k}` lists of $`n` trials have $`k` times `true`: choose the $`k` places of the
`true`.
:::

:::de
*Abzählen.* $`\binom{n}{k}` Listen von $`n` Versuchen haben $`k`-mal `true`: Wähle die $`k` Stellen
der `true`.
:::

:::proofen
The lists are built as `binomial` is: one trial in front, `true` or `false`. The rules `card_lists_…`
count them that way, and `Nat.choose_succ_succ'` is Pascal's triangle. Induction over `n`, for all
`k` at once: `induction' n with n ih generalizing k`. Then for `k` the two cases `0` and `k + 1`:
`induction' k with k ih2`.
:::

:::proofde
Die Listen sind gebaut wie `binomial`: ein Versuch vorne, `true` oder `false`. Die Regeln
`card_lists_…` zählen sie so, und `Nat.choose_succ_succ'` ist das Pascalsche Dreieck. Induktion
über `n`, für alle `k` zugleich: `induction' n with n ih generalizing k`. Dann für `k` die zwei Fälle
`0` und `k + 1`: `induction' k with k ih2`.
:::
:::solution
```
induction' n with n ih generalizing k
induction' k with k ih2
rw [card_lists_zero_zero, Nat.choose_zero_right]
rw [card_lists_zero_succ, Nat.choose_zero_succ]
induction' k with k ih2
rw [card_lists_succ_zero, ih, Nat.choose_zero_right, Nat.choose_zero_right]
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
rw [card_lists_succ_zero, ih 0, Nat.choose_zero_right, Nat.choose_zero_right]
rw [card_lists_succ_succ, ih k, ih (k + 1), Nat.choose_succ_succ']
```
:::
:::::

::::leanonly (proof := "(p : I) (k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : iidSequence (k + m) (Ber p) {l} = ↑p ^ k * ↑(σ p) ^ m") (lemma := "mass_of_count") (group := "chance.count") (uses := "iidSequence_Ber_apply, count_false_eq, Nat.add_sub_cancel_left, count_add, List.length_nil, card_lists, iidSequence_zero_apply_nil, rw")
:::en
*All the same.* Every list with $`k` times `true` and $`m` times `false` has the same mass.
:::

:::de
*Alle gleich.* Jede Liste mit $`k`-mal `true` und $`m`-mal `false` hat dieselbe Masse.
:::

:::proofen
`← h1` makes the mass the one of `iidSequence_Ber_apply`; then `count_false_eq`, and `h1`, `h2` say how many.
:::

:::proofde
`← h1` macht die Masse zu der aus `iidSequence_Ber_apply`; dann `count_false_eq`, und `h1`, `h2` sagen, wie viele.
:::
:::solution
```
rw [← h1, iidSequence_Ber_apply, count_false_eq, h2, h1, Nat.add_sub_cancel_left]
```
:::
:::solution
```
rw [← h1, iidSequence_Ber_apply, count_false_eq, h2, h1]
rw [Nat.add_sub_cancel_left]
```
:::
::::


:::::leanonly (proof := "(p : I) (k m : ℕ) : binomial p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)") (lemma := "binomial_formula") (new := "iidSequence_map_count_apply, sum_lists") (group := "chance.count") (uses := "binomial_eq_count, iidSequence_map_count_apply, sum_lists, mass_of_count, card_lists, count_false_eq, count_add, List.length_nil, card_lists_zero_zero, ring, rw")
::::hint (anchor := "solved")
:::en
*The end, for now.* You have seen what `binomial p n` is: $`n` independent Bernoulli trials, and the
number of `true` among them. And you computed its masses by counting: every list with $`k` times
`true` has the same mass, and there are $`\binom{k + m}{k}` of them. Every step was checked by Lean.
Thank you for playing!
:::

:::de
*Das Ende, fürs Erste.* Du hast gesehen, was `binomial p n` ist: $`n` unabhängige Bernoulli-Versuche,
und die Anzahl der `true` darunter. Und du hast seine Massen durch Abzählen berechnet: Jede Liste mit
$`k`-mal `true` hat dieselbe Masse, und es gibt $`\binom{k + m}{k}` davon. Jeden Schritt hat Lean
geprüft. Danke fürs Spielen!
:::
::::
:::en
*Boss: the binomial formula.* $`k` times `true` and $`m` times `false` in $`k + m` trials has the mass $`p^k (1 - p)^m \binom{k + m}{k}`. (Written with $`k + m` trials, there is no $`n - k`.)
:::

:::de
*Endgegner: die Binomialformel.* $`k`-mal `true` und $`m`-mal `false` in $`k + m` Versuchen hat die Masse $`p^k (1 - p)^m \binom{k + m}{k}`. (Mit $`k + m` Versuchen geschrieben, gibt es kein $`n - k`.)
:::
:::proofen
By counting. `binomial_eq_count` makes `binomial` the count of `true` in the sequence; `iidSequence_map_count_apply`
makes its mass at $`k` the sum over the lists with $`k` times `true`. All its terms are equal:
`sum_lists (mass_of_count p k m)` makes the sum their number times $`p^k (1 - p)^m`, and
`card_lists` counts them.
:::

:::proofde
Durch Abzählen. `binomial_eq_count` macht `binomial` zur Anzahl der `true` in der Folge;
`iidSequence_map_count_apply` macht seine Masse bei $`k` zur Summe über die Listen mit $`k`-mal `true`. Alle
Summanden sind gleich: `sum_lists (mass_of_count p k m)` macht die Summe zu ihrer Anzahl mal
$`p^k (1 - p)^m`, und `card_lists` zählt sie.
:::
:::solution
```
rw [binomial_eq_count, iidSequence_map_count_apply, sum_lists (mass_of_count p k m), card_lists]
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
