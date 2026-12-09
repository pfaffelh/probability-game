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
`binom p n`: the number of `true` in $`n` trials `Ber p`, built one trial after the other. Then the
$`n` trials as a list: its mass depends only on how many `true` and `false` it has, and `binom p n`
counts the `true` in it. Then the masses of `binom`: Pascal's triangle for masses, and at the end the
binomial formula. In Lean:
:::

:::de
`binom p n`: die Anzahl der `true` in $`n` Versuchen `Ber p`, Versuch für Versuch gebaut. Dann die
$`n` Versuche als Liste: Ihre Masse hängt nur davon ab, wie viele `true` und `false` sie hat, und
`binom p n` zählt die `true` darin. Dann die Massen von `binom`: das Pascalsche Dreieck für Massen,
und am Ende die Binomialformel. In Lean:
:::

```
def binom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do
    let X ← Ber p
    let Y ← binom p n
    dirac (X.toNat + Y)

def iidSequence (n : ℕ) (P : Measure α) : Measure (List α) :=
  sequence (List.replicate n P)

theorem binom_formula (p : I) (k m : ℕ) :
    binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k)
```
::::


:::::leanonly (proof := "(p : I) : binom p 0 = dirac 0") (lemma := "binom_zero") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "none")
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

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p (n + 1) = (do_rand let X ← Ber p; let Y ← binom p n; dirac ⟦X.toNat + Y ‖ X.toNat + Y, Y, X.toNat⟧)") (lemma := "binom_succ") (group := "chance.count") (uses := "binom_zero, rfl")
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

::::leanonly (proof := "(p : I) : binom p 1 = (Ber p).map Bool.toNat") (lemma := "binom_one") (group := "chance.count") (uses := "binom_succ, binom_zero, dirac_bind, add_zero, bind_dirac_eq_map, bind_dirac, zero_add, add_apply, add_symm_eq_one, bind_bind, bind_map, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*One trial, counted.* `binom p 1` counts the `true` of one trial: the move `toNat` from *Bernoulli*.
:::

:::de
*Ein Versuch, gezählt.* `binom p 1` zählt die `true` eines Versuchs: der Zug `toNat` aus *Bernoulli*.
:::

:::solution
```
rw [binom_succ, binom_zero]
simp_rw [dirac_bind, add_zero]
rw [bind_dirac_eq_map]
```
:::
:::solution
```
rw [binom_succ, binom_zero, ← bind_dirac_eq_map]
simp_rw [dirac_bind, add_zero]
```
:::
:::solution
```
rw [binom_succ, binom_zero, ← bind_dirac_eq_map]
simp [add_zero]
```
:::
::::

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p p") (target := "nat 0:(1-p)^2 1:2p(1-p) 2:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binom p 2") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "binom_succ, binom_zero, bind_bind, dirac_bind, add_zero, binom_one, bind_map, bind_dirac_eq_map, bind_dirac, zero_add, map_bind, add_apply, add_symm_eq_one, map_add, map_smul, rw, simp, simp_rw")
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
`binom p 2`, written out by its two rules, is a `do_rand` block in a `do_rand` block. Your laws `bind_bind`
and `dirac_bind` from *Discrete*, and `add_zero`, clean it up (under bound names: `simp_rw`). Or one
step only, and then `binom_one`: a move inside the block, which `bind_map` takes out.
:::

:::proofde
`binom p 2`, mit seinen zwei Regeln ausgeschrieben, ist ein `do_rand`-Block in einem `do_rand`-Block. Deine
Gesetze `bind_bind` und `dirac_bind` aus *Discrete*, und `add_zero`, räumen ihn auf (unter
gebundenen Namen: `simp_rw`). Oder nur ein Schritt, und dann `binom_one`: ein Zug im Block, den
`bind_map` herausholt.
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [bind_bind, dirac_bind, add_zero]
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [bind_bind]
simp
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp [bind_bind]
```
:::
:::solution
```
simp [binom_succ, binom_zero, bind_bind]
```
:::
:::solution
```
rw [binom_succ, binom_one]
simp_rw [bind_map]
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [dirac_bind, add_zero]
rw [bind_dirac_eq_map]
simp_rw [bind_map]
```
:::
::::

::::leanonly (proof := "(p : I) (n : ℕ) : (do_rand let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1)") (lemma := "binom_succ'") (new := "induction'") (group := "chance.count") (uses := "binom_zero, binom_succ, dirac_bind, zero_add, add_zero, bind_bind, add_assoc, bind_dirac, add_comm, binom_one, add_apply, add_symm_eq_one, bind_map, induction', rw, simp, simp_rw")
:::en
*The new trial last.*
:::

:::de
*Der neue Versuch zuletzt.*
:::

:::proofen
`binom_succ` draws the new trial first; here it comes last, for every `n`: that needs induction.
`induction' n with n ih` splits the goal: first for `0`, then for `n + 1`, with the hypothesis `ih`
for `n`. Rules can be given their arguments: `binom_succ p n` is the rule for this `n` only. In the
step the order counts: first `binom_succ p n` on the left, while `binom p (n + 1)` is there once; then
`binom_succ p (n + 1)` on the right, and the `binom p (n + 1)` it brings goes with `← ih`. The lemma is
called `binom_succ'`.
:::

:::proofde
`binom_succ` zieht den neuen Versuch zuerst; hier kommt er zuletzt, für jedes `n`: Das braucht
Induktion. `induction' n with n ih` teilt das Ziel: zuerst für `0`, dann für `n + 1`, mit der Annahme
`ih` für `n`. Regeln kann man ihre Argumente mitgeben: `binom_succ p n` ist die Regel nur für dieses
`n`. Im Schritt zählt die Reihenfolge: zuerst `binom_succ p n` links, solange `binom p (n + 1)` nur
einmal dasteht; dann `binom_succ p (n + 1)` rechts, und das `binom p (n + 1)`, das es mitbringt, geht
mit `← ih`. Das Lemma heißt `binom_succ'`.
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp_rw [dirac_bind, zero_add, add_zero]
rw [binom_succ p n, binom_succ p (n + 1), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp
rw [binom_succ p n, binom_succ p (n + 1), ← ih]
simp [bind_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp_rw [dirac_bind, zero_add, add_zero]
rw [binom_succ, binom_succ, ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
::::

::::circuit (height := "540") (route := "count") (inputs := "x y z w") (gates := "plus") (coins := "p p p p") (target := "nat 0:(1-p)^4 1:4p(1-p)^3 2:6p^2(1-p)^2 3:4p^3(1-p) 4:p^4") (start := "a=toNat@62,150; b=toNat@176,150; c=plus@119,255; d=toNat@304,150; e=toNat@418,150; f=plus@361,255; x>a.0; y>b.0; a>c.0; b>c.1; z>d.0; w>e.0; d>f.0; e>f.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n m : ℕ) : (do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m)") (lemma := "binom_add") (play := "g=plus; c>g.0; f>g.1; g>out") (uses := "binom_zero, dirac_bind, add_zero, bind_dirac, binom_succ', add_assoc, bind_bind, zero_add, add_comm, binom_succ, binom_one, add_apply, add_symm_eq_one, bind_map, induction', rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*$`B(2, p) * B(2, p) = B(4, p)`.* Two independent binomials, both already built: add them. The sum
of independent random numbers has the *convolution* $`*` of their distributions as its distribution.
:::

:::de
*$`B(2, p) * B(2, p) = B(4, p)`.* Zwei unabhängige Binomialverteilungen, beide schon gebaut: Addiere
sie. Die Summe unabhängiger Zufallszahlen hat die *Faltung* $`*` ihrer Verteilungen als Verteilung.
:::

:::proofen
*For all $`n` and $`m`.* On the board it was $`B(2, p) * B(2, p) = B(4, p)`; here it is for all $`n` and $`m`: the
sum of independent binomials is binomial. Your result becomes the lemma `binom_add`.
:::

:::proofde
*Für alle $`n` und $`m`.* Auf dem Spielfeld war es $`B(2, p) * B(2, p) = B(4, p)`; hier gilt es für alle $`n`
und $`m`: Die Summe unabhängiger Binomialverteilungen ist binomial. Dein Ergebnis wird das Lemma `binom_add`.
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp_rw [dirac_bind, add_zero, bind_dirac]
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← add_assoc, ← binom_succ', ← binom_succ', ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp [bind_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero]
simp_rw [dirac_bind, zero_add, bind_dirac]
rw [add_assoc n 1 m, add_comm 1 m, ← add_assoc, binom_succ, binom_succ, ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
::::

:::::leanonly (proof := "(p : I) : iidSequence 1 (Ber p) = (do_rand let y ← Ber p; dirac [y])") (new := "seq_zero, seq_succ") (group := "chance.count") (uses := "seq_succ, seq_zero, dirac_bind, bind_dirac, bind_bind, bind_map, binom_add, binom_succ', rw, simp, simp_rw")
::::hint (anchor := "item:simp_rw")
:::en
`dirac_bind` stands under the bound name `y`, where `rw` does not reach; `simp_rw` does.
:::

:::de
`dirac_bind` steht unter dem gebundenen Namen `y`, wo `rw` nicht hinkommt; `simp_rw` schon.
:::
::::

:::en
*One trial, as a list.* `iidSequence n P` draws $`n` times from `P`, independently, and gives the
results as a list: a distribution on lists (iid: *independent and identically distributed*). Two rules
say what it is: `seq_zero`, no draw is the empty list `[]`; `seq_succ`, one draw `y` in front, then the
list `l` of the other $`n`, together `y :: l`.
:::

:::de
*Ein Versuch, als Liste.* `iidSequence n P` zieht $`n`-mal aus `P`, unabhängig, und gibt die
Ergebnisse als Liste: eine Verteilung auf Listen (iid: *independent and identically distributed*,
unabhängig und identisch verteilt). Zwei Regeln sagen, was das ist: `seq_zero`, kein Ziehen ist die
leere Liste `[]`; `seq_succ`, ein Ziehen `y` vorne, dann die Liste `l` der anderen $`n`, zusammen
`y :: l`.
:::

:::solution
```
rw [seq_succ, seq_zero]
simp_rw [dirac_bind]
```
:::
:::solution
```
rw [seq_succ, seq_zero]
simp
```
:::
:::solution
```
rw [seq_succ]
simp_rw [seq_zero, dirac_bind]
```
:::
:::solution
```
simp [seq_succ, seq_zero]
```
:::
:::::

::::leanonly (proof := "(p : I) : iidSequence 2 (Ber p) {[true, false]} = ⟦↑p * ↑(σ p) ‖ ↑p * ↑p, ↑p + ↑(σ p), ↑p * ↑(σ p), ↑p⟧") (new := "seq_succ_apply, seq_zero_nil") (group := "chance.count") (uses := "seq_succ_apply, seq_zero_nil, mul_one, Ber_true, Ber_false, one_mul, seq_zero, seq_succ, binom_add, binom_succ', rw, simp")
:::en
*The mass of a sequence.*
:::

:::de
*Die Masse einer Folge.*
:::

:::solution
```
rw [seq_succ_apply, seq_succ_apply, seq_zero_nil, mul_one, Ber_true, Ber_false]
```
:::
:::solution
```
rw [seq_succ_apply, seq_succ_apply, seq_zero_nil]
simp [mul_one]
```
:::
:::solution
```
rw [seq_succ_apply, seq_succ_apply, seq_zero_nil, mul_one]
simp
```
:::
:::solution
```
simp [seq_succ_apply, seq_zero_nil, mul_one]
```
:::
::::

::::leanonly (proof := "(l : List Bool) : (true :: l).count true = 1 + l.count true ∧ (true :: l).count false = l.count false") (new := "count_true_cons, count_false_cons") (group := "chance.count") (uses := "count_true_cons, Bool.toNat_true, count_false_cons, Bool.not_true, Bool.toNat_false, zero_add, Bool.not_false, add_zero, binom_add, binom_succ', add_apply, add_symm_eq_one, constructor, rw, simp")
:::en
*Counting true and false.* `l.count true` is the number of `true` in the list `l`. One in front counts as its number, `toNat`; a `true` in front is no `false` more.
:::

:::de
*true und false zählen.* `l.count true` ist die Anzahl der `true` in der Liste `l`. Eins vorne zählt mit seiner Zahl, `toNat`; ein `true` vorne ist kein `false` mehr.
:::

:::solution
```
constructor
rw [count_true_cons, Bool.toNat_true]
rw [count_false_cons, Bool.not_true, Bool.toNat_false, zero_add]
```
:::
:::solution
```
constructor
simp [count_true_cons, Bool.toNat_true]
simp [count_false_cons, Bool.toNat_false]
```
:::
::::

::::leanonly (proof := "(p : I) : iidSequence ([] : List Bool).length (Ber p) {[]} = ↑p ^ ([] : List Bool).count true * ↑(σ p) ^ ([] : List Bool).count false") (new := "List.length_nil, List.count_nil, pow_zero") (group := "chance.count") (uses := "List.length_nil, seq_zero_nil, List.count_nil, pow_zero, mul_one, one_mul, count_true_cons, count_false_cons, binom_add, binom_succ', ring, rw, simp")
:::en
*The empty list.*
:::

:::de
*Die leere Liste.*
:::

:::solution
```
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil, pow_zero, pow_zero, mul_one]
```
:::
:::solution
```
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
ring
```
:::
:::solution
```
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
simp [pow_zero]
```
:::
:::solution
```
simp [List.length_nil, seq_zero_nil, List.count_nil, pow_zero]
```
:::
::::

::::leanonly (proof := "(p : I) (y : Bool) (l : List Bool) : Ber p {y} * (↑p ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false") (lemma := "mass_cons") (group := "chance.count") (uses := "count_true_cons, count_false_cons, Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Ber_true, Bool.not_true, List.length_nil, List.count_nil, binom_add, binom_succ', <;>, cases, ring, rw, simp")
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
::::

::::leanonly (proof := "(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false") (lemma := "seq_mass") (new := "List.length_cons") (group := "chance.count") (uses := "List.length_nil, seq_zero_nil, List.count_nil, List.length_cons, seq_succ_apply, mass_cons, pow_zero, mul_one, count_true_cons, count_false_cons, seq_zero, one_mul, seq_succ, binom_add, mass_pow, zero_mul, mul_zero, <;>, cases, induction', ring, rw, simp")
:::en
*The mass of a list.*
:::

:::de
*Die Masse einer Liste.*
:::

:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
ring
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil, pow_zero, pow_zero, mul_one]
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
simp
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
ring
rw [List.length_cons, seq_succ_apply, ih, count_true_cons, count_false_cons]
cases y <;> simp <;> ring
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero, List.count_nil, List.count_nil]
simp
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p n = (iidSequence n (Ber p)).map (fun l => l.count true)") (lemma := "binom_eq_count") (group := "chance.count") (uses := "seq_zero, map_dirac, binom_zero, binom_succ, seq_succ, map_bind, bind_map, count_true_cons, List.count_nil, bind_dirac_eq_map, bind_bind, dirac_bind, count_false_cons, List.length_nil, bind_dirac, List.length_cons, mass_cons, seq_succ_apply, seq_zero_nil, induction', rfl, rw, simp, simp_rw")
:::en
*binom counts.* `binom p n` was defined by recursion, one trial and then the rest. It is what one thinks: draw $`n` trials and count the `true`.
:::

:::de
*binom zählt.* `binom p n` war durch Rekursion definiert, ein Versuch und dann der Rest. Es ist, was man denkt: Zieh $`n` Versuche und zähl die `true`.
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero]
rfl
rw [binom_succ, seq_succ, ih]
simp_rw [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero]
rfl
rw [binom_succ, seq_succ, ih]
simp [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero, List.count_nil]
rw [binom_succ, seq_succ, ih]
simp_rw [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero]
rfl
rw [binom_succ, seq_succ, ih]
simp_rw [← bind_dirac_eq_map, bind_bind, dirac_bind, count_true_cons]
```
:::
:::::

:::::leanonly (proof := "(p : I) (k : ℕ) : binom p 0 {0} = ⟦1 ‖ 1, 0, ↑p⟧ ∧ binom p 0 {k + 1} = ⟦0 ‖ 0, 1, ↑p⟧") (new := "dirac_zero_succ") (group := "chance.count") (uses := "binom_zero, dirac_self, dirac_zero_succ, binom_succ, dirac_bind, binom_eq_count, seq_mass, binom_add, constructor, rfl, rw, simp")
::::hint (anchor := "gap")
:::en
With no trial: how often `true`?
:::

:::de
Ohne Versuch: wie oft `true`?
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
constructor
rw [binom_zero, dirac_self]
rw [binom_zero, dirac_zero_succ]
```
:::
:::solution
```
rw [binom_zero]
constructor
rw [dirac_self]
rw [dirac_zero_succ]
```
:::
:::solution
```
constructor
simp [binom_zero]
simp [binom_zero, dirac_zero_succ]
```
:::
:::solution
```
rw [binom_zero, dirac_self, dirac_zero_succ]
constructor
rfl
rfl
```
:::
:::::

::::leanonly (proof := "(P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {k + 1} + (do_rand let Y ← P; dirac (1 + Y)) {0} = P {k}") (new := "shift_succ, shift_zero") (group := "chance.count") (uses := "shift_succ, shift_zero, add_zero, zero_add, binom_eq_count, seq_mass, add_apply, add_symm_eq_one, rw, simp")
:::en
*One more.*
:::

:::de
*Eins mehr.*
:::

:::solution
```
rw [shift_succ, shift_zero, add_zero]
```
:::
:::solution
```
rw [shift_succ, shift_zero]
simp
```
:::
:::solution
```
simp [shift_succ, shift_zero]
```
:::
:::solution
```
rw [shift_zero, add_zero, shift_succ]
```
:::
::::

::::leanonly (proof := "(p : I) (n : ℕ) : binom p (n + 1) {0} = ↑(σ p) * binom p n {0}") (lemma := "binom_succ_zero") (group := "chance.count") (uses := "binom_succ, mul_zero, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac, shift_zero, binom_zero, zero_mul, add_zero, dirac_bind, shift_succ, add_apply, add_symm_eq_one, binom_eq_count, seq_mass, rw, simp, simp_rw")
:::en
*No true in one trial more.* No `true` in $`n + 1` trials: the first is `false`, and none in the other $`n`.
:::

:::de
*Kein true in einem Versuch mehr.* Kein `true` in $`n + 1` Versuchen: Der erste ist `false`, und in den anderen $`n` keins.
:::

:::proofen
`binom_succ` writes the first trial out. The rest is computing, and the rules for it carry the mark
*simp*.
:::

:::proofde
`binom_succ` schreibt den ersten Versuch aus. Der Rest ist Rechnen, und die Regeln dafür tragen die
Marke *simp*.
:::
:::solution
```
rw [binom_succ]
simp [mul_zero]
```
:::
:::solution
```
simp [binom_succ, mul_zero]
```
:::
:::solution
```
rw [binom_succ, Ber_bind_apply]
simp [mul_zero]
```
:::
:::solution
```
rw [binom_succ, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false]
simp_rw [zero_add]
rw [bind_dirac, shift_zero, mul_zero, zero_add]
```
:::
::::

::::leanonly (proof := "(p : I) (n k : ℕ) : binom p (n + 1) {k + 1} = ↑p * binom p n {k} + ↑(σ p) * binom p n {k + 1}") (lemma := "binom_succ_succ") (group := "chance.count") (uses := "binom_succ, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, shift_succ, zero_add, bind_dirac, binom_zero, shift_zero, add_zero, dirac_bind, add_apply, add_symm_eq_one, binom_succ_zero, binom_eq_count, rw, simp, simp_rw")
:::en
*Pascal for masses.* $`k + 1` times `true` in $`n + 1` trials: the first is `true` and $`k` of the others are, or the first is `false` and $`k + 1` of the others are. Pascal's triangle, with masses.
:::

:::de
*Pascal für Massen.* $`k + 1`-mal `true` in $`n + 1` Versuchen: Der erste ist `true` und $`k` der anderen sind es, oder der erste ist `false` und $`k + 1` der anderen sind es. Das Pascalsche Dreieck, mit Massen.
:::

:::proofen
As in the level before, now with `shift_succ`, which `simp` also knows. What you prove is unlocked as
`binom_succ_succ`.
:::

:::proofde
Wie im Level davor, jetzt mit `shift_succ`, das `simp` auch kennt. Was du beweist, wird als
`binom_succ_succ` freigeschaltet.
:::
:::solution
```
rw [binom_succ]
simp
```
:::
:::solution
```
simp [binom_succ]
```
:::
:::solution
```
rw [binom_succ, Ber_bind_apply]
simp
```
:::
:::solution
```
rw [binom_succ, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, shift_succ]
simp_rw [zero_add]
rw [bind_dirac]
```
:::
::::

::::circuit (height := "600") (route := "count") (inputs := "x y z") (gates := "and, or, not") (coins := "p p p") (target := "bool true:(1-p)^3 false:1-(1-p)^3") (context := "Lean/Rules.lean") (proof := "(p : I) (n : ℕ) : binom p n {0} = ↑(σ p) ^ n") (lemma := "binom_all_false") (new := "pow_succ, pow_succ', mul_assoc") (play := "a=or; b=or; c=not; x>a.0; y>a.1; a>b.0; z>b.1; b>c.0; c>out") (uses := "binom_zero, dirac_self, pow_zero, binom_succ_zero, pow_succ, mul_comm, pow_succ', binom_succ, binom_succ_succ, mul_assoc, dirac_bind, dirac_zero_succ, binom_add, binom_succ', induction', ring, rw, simp")
:::en
*All false.* $`n` trials, all `false`: mass $`(1 - p)^n`.

On the board, three trials: build `true` exactly when all three are `false`.
:::

:::de
*Alle false.* $`n` Versuche, alle `false`: Masse $`(1 - p)^n`.

Auf dem Spielfeld drei Versuche: Bau `true` genau dann, wenn alle drei `false` sind.
:::

:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_zero, ih, pow_succ, mul_comm]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_zero, ih, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_zero, ih]
ring
```
:::
:::solution
```
induction' n with n ih
simp [binom_zero, pow_zero]
rw [binom_succ_zero, ih, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ]
simp
rw [ih, pow_succ']
```
:::
::::

:::::leanonly (proof := "(p : I) (n k : ℕ) : binom p n {n + k + 1} = 0") (lemma := "binom_above") (new := "add_right_comm") (group := "chance.count") (uses := "zero_add, binom_zero, dirac_zero_succ, binom_succ_succ, add_right_comm, add_assoc, mul_zero, add_zero, add_comm, binom_succ, binom_succ_zero, zero_mul, mul_assoc, binom_add, binom_succ', dirac_bind, induction', rw, simp")
::::hint (anchor := "item:add_right_comm")
:::en
To use `ih`, first bring the index into its form `n + k + 1`: `add_right_comm n 1 k` turns `n + 1 + k` into it.
:::

:::de
Um `ih` zu benutzen, bring den Index zuerst in seine Form `n + k + 1`: `add_right_comm n 1 k` macht sie aus `n + 1 + k`.
:::
::::

::::hint (anchor := "after:induction'")
:::en
Without `generalizing k`, `ih` holds only for this one `k`, and the step needs it for `k + 1` too.
:::

:::de
Ohne `generalizing k` gilt `ih` nur für dieses eine `k`, und der Schritt braucht es auch für `k + 1`.
:::
::::

:::en
*Never more true than trials.*
:::

:::de
*Nie mehr true als Versuche.*
:::

:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]
```
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih]
simp
```
:::
:::solution
```
induction' n with n ih generalizing k
simp [binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih]
simp
```
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_assoc n 1 k, add_comm 1 k, ← add_assoc n k 1, ih, add_assoc n k 1, ih]
simp
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p n {n} = ↑p ^ n") (lemma := "binom_diag") (group := "chance.count") (uses := "binom_zero, dirac_self, pow_zero, binom_succ_succ, binom_above, mul_zero, add_zero, pow_succ, mul_comm, pow_succ', binom_succ, binom_succ_zero, zero_mul, zero_add, mul_assoc, add_right_comm, dirac_zero_succ, binom_add, binom_succ', induction', ring, rw, simp")
::::hint (anchor := "item:binom_above")
:::en
`binom_above` needs the index in the form `n + k + 1`; here `n + 1` is `n + 0 + 1`, so write `binom_above p n 0`.
:::

:::de
`binom_above` braucht den Index in der Form `n + k + 1`; hier ist `n + 1` gleich `n + 0 + 1`, also schreib `binom_above p n 0`.
:::
::::

:::en
*All true.*
:::

:::de
*Alle true.*
:::

:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ, mul_comm]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0]
ring
```
:::
:::solution
```
induction' n with n ih
simp [binom_zero]
rw [binom_succ_succ, ih, binom_above p n 0]
simp
ring
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ]
simp
rw [ih, binom_above p n 0]
simp
ring
```
:::
:::::

:::::leanonly (proof := "(n k : ℕ) : (n.choose 0 : ℝ≥0∞) = 1 ∧ (n.choose n : ℝ≥0∞) = 1 ∧ ((n + 1).choose (k + 1) : ℝ≥0∞) = (n.choose ⟦k ‖ k, k + 1, k + 2⟧ : ℝ≥0∞) + (n.choose (k + 1) : ℝ≥0∞)") (new := "Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.choose_succ_succ', Nat.cast_add") (group := "chance.count") (uses := "Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, Nat.choose_succ_succ', Nat.cast_add, binom_diag, binom_above, add_right_comm, pow_succ, constructor, push_cast, rfl, rw")
::::hint (anchor := "item:push_cast")
:::en
`push_cast` moves the arrow `↑` inward, as `Nat.cast_add` does.
:::

:::de
`push_cast` schiebt den Pfeil `↑` nach innen, wie `Nat.cast_add`.
:::
::::

::::hint (anchor := "gap")
:::en
One of the $`n + 1` is the first. It is chosen, or it is not: how many are then still to choose among the other $`n`?
:::

:::de
Eines der $`n + 1` ist das erste. Es wird gewählt oder nicht: Wie viele sind dann noch unter den anderen $`n` zu wählen?
:::
::::

:::en
*Pascal's triangle.* At its edges stands $`1`; inside, each number is the sum of the two above it.
:::

:::de
*Das Pascalsche Dreieck.* An seinen Rändern steht $`1`; innen ist jede Zahl die Summe der beiden
darüber.
:::

:::solution
```
constructor
rw [Nat.choose_zero_right, Nat.cast_one]
constructor
rw [Nat.choose_self, Nat.cast_one]
rw [Nat.choose_succ_succ', Nat.cast_add]
```
:::
:::solution
```
rw [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.choose_succ_succ', Nat.cast_add]
constructor
rfl
constructor
rfl
rfl
```
:::
:::solution
```
constructor
rw [Nat.choose_zero_right, Nat.cast_one]
constructor
rw [Nat.choose_self, Nat.cast_one]
rw [Nat.choose_succ_succ']
push_cast
```
:::
:::::

:::::leanonly (proof := "(p : I) (k m : ℕ) : binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)") (lemma := "binom_formula") (group := "chance.count") (uses := "add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, zero_add, binom_all_false, one_mul, Nat.choose_zero_right, add_assoc, binom_succ_succ, add_right_comm, Nat.choose_succ_succ', Nat.cast_add, binom_succ_zero, pow_succ, add_comm, binom_above, pow_succ', mul_assoc, binom_add, induction', push_cast, ring, rw, simp")
::::hint (anchor := "solved")
:::en
*The end, for now.* You have seen what `binom p n` is: $`n` independent Bernoulli trials, and the
number of `true` among them. And you computed its masses: Pascal's triangle for masses and the
binomial formula. Every step was checked by Lean. Thank you for playing!
:::

:::de
*Das Ende, fürs Erste.* Du hast gesehen, was `binom p n` ist: $`n` unabhängige Bernoulli-Versuche,
und die Anzahl der `true` darunter. Und du hast seine Massen berechnet: das Pascalsche Dreieck für
Massen und die Binomialformel. Jeden Schritt hat Lean geprüft. Danke fürs Spielen!
:::
::::
:::en
*Boss: the binomial formula.* $`k` times `true` and $`m` times `false` in $`k + m` trials has the mass $`p^k (1 - p)^m \binom{k + m}{k}`. (Written with $`k + m` trials, there is no $`n - k`.)
:::

:::de
*Endgegner: die Binomialformel.* $`k`-mal `true` und $`m`-mal `false` in $`k + m` Versuchen hat die Masse $`p^k (1 - p)^m \binom{k + m}{k}`. (Mit $`k + m` Versuchen geschrieben, gibt es kein $`n - k`.)
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
induction' k with k ih2
rw [zero_add, binom_all_false, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag]
simp
induction' k with k ih2
rw [zero_add, binom_all_false]
simp
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag]
simp
induction' k with k ih2
rw [zero_add, binom_all_false]
simp
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ']
push_cast
ring
```
:::
:::solution
```
induction' k with k ih generalizing m
rw [zero_add, binom_all_false]
simp
induction' m with m ih2
rw [add_zero, binom_diag]
simp
rw [← add_assoc, binom_succ_succ, ih2, add_right_comm k 1 m, add_assoc k m 1, ih (m + 1), Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag]
simp
induction' k with k ih2
rw [← add_assoc, binom_succ_zero, ih 0]
simp
ring
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
:::::
