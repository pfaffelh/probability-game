import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Hypergeometric" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
An urn with $`t` `true` and $`f` `false` balls, drawn one after the other without putting them back.
`urnSeq t f n` is the list of $`n` draws; `hyper t f n` the number of `true` among them, counted draw by draw. In Lean:
:::

:::de
Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln, eine nach der anderen gezogen, ohne Zurücklegen.
`urnSeq t f n` ist die Liste der $`n` Züge; `hyper t f n` die Anzahl der `true` darunter, Zug für Zug gezählt. In Lean:
:::

```
def frac (t f : ℕ) : I := ⟨t / (t + f), …⟩    -- the chance of a `true` ball

def urnSeq : ℕ → ℕ → ℕ → Measure (List Bool)
  | _, _, 0 => dirac []
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      let l ← bif X then urnSeq (t - 1) f n else urnSeq t (f - 1) n
      dirac (X :: l)

def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      bif X then (do_rand let Y ← hyper (t - 1) f n; dirac (1 + Y))
        else hyper t (f - 1) n

theorem hyper_eq_count (t f n : ℕ) :
    hyper t f n = (urnSeq t f n).map (fun l => l.count true)

theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} * (t + f).choose (k + m) = t.choose k * f.choose m
```
::::

:::en
An urn with `true` and `false` balls; balls are drawn one after the other, without putting them back, as a list (`urnSeq`). The hypergeometric distribution `hyper`, built draw by draw, counts the `true` in it (first mid-boss). The way to its formula: number the balls; the mass of a list, times the number of all ordered draws, is the number of ways to draw it (`ways`). This depends only on how many `true` and `false` the list has (second mid-boss). Then, as in *Binomial*, a sum over the lists. In Lean only.
:::

:::de
Eine Urne mit `true`- und `false`-Kugeln; Kugeln werden eine nach der anderen gezogen, ohne sie zurückzulegen, als Liste (`urnSeq`). Die hypergeometrische Verteilung `hyper`, Zug für Zug gebaut, zählt die `true` darin (erster Zwischenboss). Der Weg zu ihrer Formel: Nummeriere die Kugeln; die Masse einer Liste, mal die Anzahl aller geordneten Züge, ist die Anzahl der Arten, sie zu ziehen (`ways`). Die hängt nur davon ab, wie viele `true` und `false` die Liste hat (zweiter Zwischenboss). Dann, wie in *Binomial*, eine Summe über die Listen. Nur in Lean.
:::

::::leanonly (proof := "(t f : ℕ) : urnSeq t f 0 = dirac []") (lemma := "urn_zero") (group := "chance.count.hyper") (uses := "rfl")
:::en
*No draw.* `urnSeq t f n` draws $`n` balls from the urn, one after the other, without putting a ball back, and gives the list of what came. With no draw: the empty list, surely.
:::

:::de
*Kein Zug.* `urnSeq t f n` zieht $`n` Kugeln aus der Urne, eine nach der anderen, ohne eine Kugel zurückzulegen, und gibt die Liste dessen, was kam. Ohne Zug: sicher die leere Liste.
:::

:::proofen
The first case of the definition.
:::

:::proofde
Der erste Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) : urnSeq t f (n + 1) = (do_rand let X ← Ber (frac t f); let l ← (bif X then urnSeq ⟦t - 1 ‖ t, t - 1, t + 1⟧ ⟦f ‖ f - 1, f, f + 1⟧ n else urnSeq t (f - 1) n); dirac (X :: l))") (lemma := "urn_succ") (group := "chance.count.hyper") (uses := "urn_zero, rfl")
:::en
*One ball after the other.* The first ball is `true` with chance `frac t f`, $`t / (t + f)`. From which urn come the other $`n` balls then: how many `true`, how many `false`? (After a `false` ball: one `false` ball less.)
:::

:::de
*Eine Kugel nach der anderen.* Die erste Kugel ist `true` mit Chance `frac t f`, $`t / (t + f)`. Aus welcher Urne kommen dann die anderen $`n` Kugeln: wie viele `true`-, wie viele `false`-Kugeln? (Nach einer `false`-Kugel: eine `false`-Kugel weniger.)
:::

:::proofen
The second case of the definition.
:::

:::proofde
Der zweite Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(t f : ℕ) : hyper t f 0 = dirac 0") (lemma := "hyper_zero") (group := "chance.count.hyper") (uses := "urn_succ, urn_zero, rfl")
:::en
*Count the `true`.* `hyper t f n`, the *hypergeometric distribution*, is the number of `true` balls in $`n` draws. As `binom` in *Binomial*, it is built one draw after the other, counting on the way:

```
def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      bif X then (do_rand let Y ← hyper (t - 1) f n; dirac (1 + Y))
        else hyper t (f - 1) n
```

With no draw: none.
:::

:::de
*Zähl die `true`.* `hyper t f n`, die *hypergeometrische Verteilung*, ist die Anzahl der `true`-Kugeln in $`n` Zügen. Wie `binom` in *Binomial* ist sie Zug für Zug gebaut und zählt unterwegs:

```
def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      bif X then (do_rand let Y ← hyper (t - 1) f n; dirac (1 + Y))
        else hyper t (f - 1) n
```

Ohne Zug: keine.
:::

:::proofen
The first case of the definition.
:::

:::proofde
Der erste Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) : hyper t f (n + 1) = (do_rand let X ← Ber (frac t f); bif X then (do_rand let Y ← hyper (t - 1) f n; dirac (⟦1 + Y ‖ Y, 1 + Y, 1⟧)) else hyper t (f - 1) n)") (lemma := "hyper_succ") (group := "chance.count.hyper") (uses := "hyper_zero, urn_succ, urn_zero, rfl")
:::en
*Counted on the way.* After a `true` ball, what is counted?
:::

:::de
*Unterwegs gezählt.* Was wird nach einer `true`-Kugel gezählt?
:::

:::proofen
The second case of the definition.
:::

:::proofde
Der zweite Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(P : Measure (List Bool)) : (do_rand let l ← P; dirac (false :: l)).map (fun l => l.count true) = P.map (fun l => l.count true)") (lemma := "count_cons_false") (group := "chance.count.hyper") (uses := "map_bind, map_dirac, count_true_cons, Bool.toNat_false, zero_add, bind_dirac_eq_map, map_map, bind_map, count_false_cons, Bool.toNat_true, add_zero, hyper_succ, hyper_zero, seq_count_apply, mass_of_count, rw, simp_rw")
:::en
*A `false` in front.* Put `false` in front of each list of `P`, and count the `true`: the same count as without it.
:::

:::de
*Ein `false` vorne.* Setz `false` vor jede Liste von `P` und zähl die `true`: dieselbe Anzahl wie ohne.
:::

:::proofen
`map_bind` takes the count into the `do_rand` block, to the `dirac`; under it, `simp_rw`. Or first `bind_dirac_eq_map`: then two `map`s, one after the other.
:::

:::proofde
`map_bind` bringt das Zählen in den `do_rand`-Block, bis zum `dirac`; darunter `simp_rw`. Oder erst `bind_dirac_eq_map`: dann zwei `map` nacheinander.
:::
:::solution
```
rw [map_bind]
simp_rw [map_dirac, count_true_cons, Bool.toNat_false, zero_add]
rw [bind_dirac_eq_map]
```
:::
:::solution
```
rw [bind_dirac_eq_map, map_map]
simp_rw [count_true_cons, Bool.toNat_false, zero_add]
```
:::
::::

::::leanonly (proof := "(P : Measure (List Bool)) : (do_rand let l ← P; dirac (true :: l)).map (fun l => l.count true) = (do_rand let Y ← P.map (fun l => l.count true); dirac (1 + Y))") (lemma := "count_cons_true") (group := "chance.count.hyper") (uses := "map_bind, bind_map, map_dirac, count_true_cons, Bool.toNat_true, bind_dirac_eq_map, map_map, count_false_cons, Bool.toNat_false, seq_count_apply, mass_of_count, count_cons_false, hyper_succ, rw, simp_rw")
:::en
*A `true` in front.* Put `true` in front: the count is one more.
:::

:::de
*Ein `true` vorne.* Setz `true` davor: Die Anzahl ist eins mehr.
:::

:::proofen
`map_bind` on the left, `bind_map` on the right; then under the `do_rand`, `simp_rw`.
:::

:::proofde
`map_bind` links, `bind_map` rechts; dann unter dem `do_rand` `simp_rw`.
:::
:::solution
```
rw [map_bind, bind_map]
simp_rw [map_dirac, count_true_cons, Bool.toNat_true]
```
:::
:::solution
```
rw [bind_dirac_eq_map, bind_dirac_eq_map, map_map, map_map]
simp_rw [count_true_cons, Bool.toNat_true]
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) : hyper t f n = (urnSeq t f n).map (fun l => l.count true)") (lemma := "hyper_eq_count") (new := "bind_bool_congr") (group := "chance.count.hyper") (uses := "hyper_zero, urn_zero, map_dirac, List.count_nil, hyper_succ, urn_succ, map_bind, bind_bool_congr, Bool.cond_true, count_cons_true, Bool.cond_false, count_cons_false, List.length_nil, bind_map, seq_count_apply, mass_of_count, count_false_cons, count_true_cons, apply, induction', rw")
:::en
*Mid-boss: hyper counts.* `hyper t f n` was built draw by draw. It is what one thinks: draw the $`n` balls as a list, and count the `true` in it.
:::

:::de
*Zwischenboss: hyper zählt.* `hyper t f n` war Zug für Zug gebaut. Es ist, was man denkt: Zieh die $`n` Kugeln als Liste und zähl die `true` darin.
:::

:::proofen
Induction over `n`, for all `t` and `f` (`generalizing t f`): after the first draw the urn is another one. In the step both sides are `do_rand` blocks after the same trial (after `map_bind` on the right): `apply bind_bool_congr` splits them into the case `true` and the case `false`. Then `ih` and your last two lemmas.
:::

:::proofde
Induktion über `n`, für alle `t` und `f` (`generalizing t f`): Nach dem ersten Zug ist die Urne eine andere. Im Schritt sind beide Seiten `do_rand`-Blöcke nach demselben Versuch (nach `map_bind` rechts): `apply bind_bool_congr` teilt sie in den Fall `true` und den Fall `false`. Dann `ih` und deine letzten zwei Lemmas.
:::
:::solution
```
induction' n with n ih generalizing t f
rw [hyper_zero, urn_zero, map_dirac, List.count_nil]
rw [hyper_succ, urn_succ, map_bind]
apply bind_bool_congr
rw [Bool.cond_true, Bool.cond_true, ih, count_cons_true]
rw [Bool.cond_false, Bool.cond_false, ih, count_cons_false]
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (l : List Bool) : urnSeq t f (n + 1) {true :: l} = ⟦↑(frac t f) ‖ ↑(frac t f), ↑(σ (frac t f)), ↑(frac (t - 1) f)⟧ * urnSeq (t - 1) f n {l} ∧ urnSeq t f (n + 1) {false :: l} = ↑(σ (frac t f)) * urnSeq t (f - 1) n {l}") (lemma := "urn_cons_true, urn_cons_false") (new := "urn_succ_apply") (group := "chance.count.hyper") (uses := "urn_succ_apply, Ber_true, Bool.cond_true, Ber_false, Bool.cond_false, urn_succ, urn_zero, hyper_eq_count, count_cons_true, <;>, constructor, rw, simp")
:::en
*The first ball, and the rest.* The mass of a list of draws: the chance of its first ball, times the mass of the rest, drawn from the smaller urn.
:::

:::de
*Die erste Kugel, und der Rest.* Die Masse einer Liste von Zügen: die Chance ihrer ersten Kugel, mal die Masse des Rests, gezogen aus der kleineren Urne.
:::

:::proofen
`urn_succ_apply` splits off the first draw: `urnSeq t f (n + 1) {y :: l} = Ber (frac t f) {y} * (bif y then urnSeq (t - 1) f n else urnSeq t (f - 1) n) {l}`.
:::

:::proofde
`urn_succ_apply` spaltet den ersten Zug ab: `urnSeq t f (n + 1) {y :: l} = Ber (frac t f) {y} * (bif y then urnSeq (t - 1) f n else urnSeq t (f - 1) n) {l}`.
:::
:::solution
```
constructor
rw [urn_succ_apply, Ber_true, Bool.cond_true]
rw [urn_succ_apply, Ber_false, Bool.cond_false]
```
:::
:::solution
```
constructor <;> simp [urn_succ_apply]
```
:::
::::

::::leanonly (proof := ": (5 : ℕ).descFactorial 3 = ⟦60 ‖ 60, 125, 10, 120⟧") (group := "chance.count.hyper") (uses := "urn_cons_true, urn_cons_false, hyper_eq_count, urn_succ_apply, rfl")
:::en
*Drawing in order.* Number the balls. In how many ways can you draw $`3` of $`5` balls one after the other, in order? `n.descFactorial k` is $`n (n - 1) \cdots (n - k + 1)`, $`k` factors.
:::

:::de
*Der Reihe nach ziehen.* Nummeriere die Kugeln. Auf wie viele Arten kannst du $`3` von $`5` Kugeln nacheinander ziehen, der Reihe nach? `n.descFactorial k` ist $`n (n - 1) \cdots (n - k + 1)`, $`k` Faktoren.
:::

:::proofen
Lean computes it.
:::

:::proofde
Lean rechnet es aus.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(t f : ℕ) : ways t f [] = 1") (lemma := "ways_nil") (new := "ways_def, Nat.descFactorial_zero, Nat.cast_one") (group := "chance.count.hyper") (uses := "ways_def, List.length_nil, urn_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, mul_one, List.count_nil, one_mul, urn_succ_apply, urn_cons_true, urn_cons_false, hyper_eq_count, rw, simp")
:::en
*Ways to draw a list.* All ordered draws of $`n` balls are equally likely, and there are `(t + f).descFactorial n` of them. So the mass of a list `l`, times this number, counts the ordered draws that give `l`: the ways to draw `l`.

```
def ways (t f : ℕ) (l : List Bool) : ℝ≥0∞ :=
  urnSeq t f l.length {l} * (t + f).descFactorial l.length
```

To draw nothing, there is one way.
:::

:::de
*Arten, eine Liste zu ziehen.* Alle geordneten Züge von $`n` Kugeln sind gleich wahrscheinlich, und es gibt `(t + f).descFactorial n` davon. Also zählt die Masse einer Liste `l`, mal diese Anzahl, die geordneten Züge, die `l` ergeben: die Arten, `l` zu ziehen.

```
def ways (t f : ℕ) (l : List Bool) : ℝ≥0∞ :=
  urnSeq t f l.length {l} * (t + f).descFactorial l.length
```

Nichts zu ziehen geht auf eine Art.
:::

:::proofen
`ways_def` writes `ways` out; `Nat.descFactorial_zero : n.descFactorial 0 = 1` (no factor).
:::

:::proofde
`ways_def` schreibt `ways` aus; `Nat.descFactorial_zero : n.descFactorial 0 = 1` (kein Faktor).
:::
:::solution
```
rw [ways_def, List.length_nil, urn_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, mul_one]
```
:::
:::solution
```
rw [ways_def]
simp [List.length_nil, urn_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one]
```
:::
::::

::::leanonly (proof := "(f : ℕ) (l : List Bool) : ways 0 f (true :: l) = 0") (lemma := "ways_true_none") (new := "frac_zero") (group := "chance.count.hyper") (uses := "ways_def, List.length_cons, urn_cons_true, frac_zero, mass_zero, zero_mul, mul_zero, urn_succ_apply, urn_cons_false, hyper_eq_count, urn_zero, rw, simp")
:::en
*No `true` ball left.* Without `true` balls in the urn, there is no way to draw one first.
:::

:::de
*Keine `true`-Kugel mehr.* Ohne `true`-Kugeln in der Urne gibt es keine Art, zuerst eine zu ziehen.
:::

:::proofen
`frac_zero : frac 0 f = 0`.
:::

:::proofde
`frac_zero : frac 0 f = 0`.
:::
:::solution
```
rw [ways_def, List.length_cons, urn_cons_true, frac_zero, mass_zero, zero_mul, zero_mul]
```
:::
:::solution
```
rw [ways_def, List.length_cons, urn_cons_true, frac_zero]
simp [mass_zero]
```
:::
::::

::::leanonly (proof := "(t : ℕ) (l : List Bool) : ways t 0 (false :: l) = 0") (lemma := "ways_false_none") (new := "frac_true, symm_one, Nat.zero_descFactorial_succ, Nat.cast_zero") (group := "chance.count.hyper") (uses := "ways_def, add_zero, List.length_cons, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, urn_cons_false, frac_true, symm_one, mass_zero, zero_mul, zero_add, frac_zero, urn_succ_apply, urn_cons_true, hyper_eq_count, urn_zero, cases, rw")
:::en
*No `false` ball left.* Without `false` balls, no way to draw one first. Even in the empty urn: there `frac 0 0 = 0` makes the draw `false`, but there are no ordered draws at all.
:::

:::de
*Keine `false`-Kugel mehr.* Ohne `false`-Kugeln keine Art, zuerst eine zu ziehen. Auch bei der leeren Urne: Dort macht `frac 0 0 = 0` den Zug zu `false`, aber es gibt gar keine geordneten Züge.
:::

:::proofen
Two cases for `t` (`cases t`). The empty urn: `Nat.zero_descFactorial_succ : (0).descFactorial (k + 1) = 0`. Else `frac_true : frac (t + 1) 0 = 1` and `symm_one : σ 1 = 0`.
:::

:::proofde
Zwei Fälle für `t` (`cases t`). Die leere Urne: `Nat.zero_descFactorial_succ : (0).descFactorial (k + 1) = 0`. Sonst `frac_true : frac (t + 1) 0 = 1` und `symm_one : σ 1 = 0`.
:::
:::solution
```
cases t
rw [ways_def, add_zero, List.length_cons, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
rw [ways_def, List.length_cons, urn_cons_false, frac_true, symm_one, mass_zero, zero_mul, zero_mul]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) (l : List Bool) : ways (t + 1) f (true :: l) = ⟦((t + 1 : ℕ) : ℝ≥0∞) ‖ ((t + 1 : ℕ) : ℝ≥0∞), ((t + f + 1 : ℕ) : ℝ≥0∞), ((f + 1 : ℕ) : ℝ≥0∞)⟧ * ways t f l") (lemma := "ways_true") (new := "Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, frac_mul") (group := "chance.count.hyper") (uses := "ways_def, List.length_cons, urn_cons_true, Nat.add_sub_cancel, add_right_comm, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, frac_mul, add_assoc, frac_true, Nat.zero_descFactorial_succ, Nat.cast_zero, frac_zero, rw")
:::en
*One `true` ball more.* A `true` ball first, out of $`t + 1` `true` balls: which factor more?
:::

:::de
*Eine `true`-Kugel mehr.* Zuerst eine `true`-Kugel, aus $`t + 1` `true`-Kugeln: welcher Faktor mehr?
:::

:::proofen
One ball more to draw: `Nat.succ_descFactorial_succ : (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k`, after `t + 1 + f` is `t + f + 1` (`add_right_comm`). The chance of a `true` ball, times all balls, is the number of `true` balls: `frac_mul : ↑(frac (t + 1) f) * ↑(t + f + 1) = ↑(t + 1)`. `mul_mul_mul_comm : a * b * (c * d) = a * c * (b * d)` brings the two together; `Nat.add_sub_cancel : n + m - m = n`.
:::

:::proofde
Eine Kugel mehr zu ziehen: `Nat.succ_descFactorial_succ : (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k`, nachdem `t + 1 + f` zu `t + f + 1` wurde (`add_right_comm`). Die Chance einer `true`-Kugel, mal alle Kugeln, ist die Anzahl der `true`-Kugeln: `frac_mul : ↑(frac (t + 1) f) * ↑(t + f + 1) = ↑(t + 1)`. `mul_mul_mul_comm : a * b * (c * d) = a * c * (b * d)` bringt die beiden zusammen; `Nat.add_sub_cancel : n + m - m = n`.
:::
:::solution
```
rw [ways_def, ways_def, List.length_cons, urn_cons_true, Nat.add_sub_cancel, add_right_comm]
rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, frac_mul]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) (l : List Bool) : ways t (f + 1) (false :: l) = ((f + 1 : ℕ) : ℝ≥0∞) * ways t f l") (lemma := "ways_false") (new := "symm_frac_mul") (group := "chance.count.hyper") (uses := "ways_def, List.length_cons, urn_cons_false, Nat.add_sub_cancel, add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, symm_frac_mul, add_comm, add_right_comm, Nat.zero_descFactorial_succ, Nat.cast_zero, urn_cons_true, ways_true, rw")
:::en
*One `false` ball more.* The same for a `false` ball first: one factor $`f + 1` more.
:::

:::de
*Eine `false`-Kugel mehr.* Dasselbe für eine `false`-Kugel zuerst: ein Faktor $`f + 1` mehr.
:::

:::proofen
`t + (f + 1)` is `t + f + 1` by `← add_assoc`. `symm_frac_mul : ↑(σ (frac t (f + 1))) * ↑(t + f + 1) = ↑(f + 1)`.
:::

:::proofde
`t + (f + 1)` ist `t + f + 1` mit `← add_assoc`. `symm_frac_mul : ↑(σ (frac t (f + 1))) * ↑(t + f + 1) = ↑(f + 1)`.
:::
:::solution
```
rw [ways_def, ways_def, List.length_cons, urn_cons_false, Nat.add_sub_cancel, ← add_assoc]
rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, symm_frac_mul]
```
:::
::::

::::leanonly (proof := "(l : List Bool) (ih : ∀ t f : ℕ, ways t f l = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞)) (t f : ℕ) : ways t f (true :: l) = (t.descFactorial (l.count true + 1) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞)") (lemma := "ways_cons_true") (new := "mul_assoc") (group := "chance.count.hyper") (uses := "ways_true_none, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul, ways_true, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_assoc, mul_zero, mul_comm, mul_mul_mul_comm, ways_def, ways_false, ways_false_none, cases, rw")
:::en
*A `true` ball in front.* Say (`ih`) every urn gives the list `l` in $`t (t - 1) \cdots` times $`f (f - 1) \cdots` ways, one factor for each `true` and each `false` in `l`. Then `true :: l` too, with one factor more for the `true` balls.
:::

:::de
*Eine `true`-Kugel vorne.* Angenommen (`ih`), jede Urne ergibt die Liste `l` auf $`t (t - 1) \cdots` mal $`f (f - 1) \cdots` Arten, ein Faktor für jedes `true` und jedes `false` in `l`. Dann auch `true :: l`, mit einem Faktor mehr für die `true`-Kugeln.
:::

:::proofen
Two cases for `t` (`cases t`): no `true` ball, or one more. `mul_assoc : a * b * c = a * (b * c)`.
:::

:::proofde
Zwei Fälle für `t` (`cases t`): keine `true`-Kugel, oder eine mehr. `mul_assoc : a * b * c = a * (b * c)`.
:::
:::solution
```
cases t
rw [ways_true_none, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul]
rw [ways_true, ih, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_assoc]
```
:::
::::

::::leanonly (proof := "(l : List Bool) (ih : ∀ t f : ℕ, ways t f l = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞)) (t f : ℕ) : ways t f (false :: l) = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false + 1) : ℝ≥0∞)") (lemma := "ways_cons_false") (new := "mul_left_comm") (group := "chance.count.hyper") (uses := "ways_false_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, ways_false, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_left_comm, zero_mul, mul_assoc, mul_mul_mul_comm, ways_true, ways_true_none, cases, rw")
:::en
*A `false` ball in front.* The same with a `false` ball: one factor more for the `false` balls.
:::

:::de
*Eine `false`-Kugel vorne.* Dasselbe mit einer `false`-Kugel: ein Faktor mehr für die `false`-Kugeln.
:::

:::proofen
Two cases for `f`. `mul_left_comm : a * (b * c) = b * (a * c)`.
:::

:::proofde
Zwei Fälle für `f`. `mul_left_comm : a * (b * c) = b * (a * c)`.
:::
:::solution
```
cases f
rw [ways_false_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
rw [ways_false, ih, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_left_comm]
```
:::
::::

::::leanonly (proof := "(l : List Bool) (t f : ℕ) : ways t f l = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞)") (lemma := "ways_count") (group := "chance.count.hyper") (uses := "ways_nil, List.count_nil, Nat.descFactorial_zero, Nat.cast_one, mul_one, count_true_cons, count_false_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm, ways_cons_false, Bool.not_true, ways_cons_true, List.length_nil, one_mul, add_zero, add_assoc, mul_left_comm, mul_assoc, ways_false, Nat.succ_descFactorial_succ, apply, cases, exact, induction', rw")
:::en
*Mid-boss: the order does not matter.* The number of ways to draw a list depends only on how many `true` and `false` it has: $`t (t - 1) \cdots` for the `true` balls times $`f (f - 1) \cdots` for the `false` balls.
:::

:::de
*Zwischenboss: Die Reihenfolge ist egal.* Die Anzahl der Arten, eine Liste zu ziehen, hängt nur davon ab, wie viele `true` und `false` sie hat: $`t (t - 1) \cdots` für die `true`-Kugeln mal $`f (f - 1) \cdots` für die `false`-Kugeln.
:::

:::proofen
Induction over the list, for all `t` and `f` (`generalizing t f`). The step: the two levels before.
:::

:::proofde
Induktion über die Liste, für alle `t` und `f` (`generalizing t f`). Der Schritt: die zwei Level davor.
:::
:::solution
```
induction' l with y l ih generalizing t f
rw [ways_nil, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
cases y
rw [count_true_cons, count_false_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1]
exact ways_cons_false l ih t f
rw [count_true_cons, count_false_cons, Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1]
exact ways_cons_true l ih t f
```
:::
:::solution
```
induction' l with y l ih generalizing t f
rw [ways_nil, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
cases y
rw [count_true_cons, count_false_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1]
apply ways_cons_false
exact ih
rw [count_true_cons, count_false_cons, Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1]
apply ways_cons_true
exact ih
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : urnSeq t f (k + m) {l} * ((t + f).descFactorial (k + m) : ℝ≥0∞) = (t.descFactorial k : ℝ≥0∞) * (f.descFactorial m : ℝ≥0∞)") (lemma := "ways_of_count") (group := "chance.count.hyper") (uses := "ways_def, ways_count, count_false_eq, Nat.add_sub_cancel_left, ways_cons_false, ways_cons_true, ways_false, ways_nil, rw")
:::en
*All the same.* Every list with $`k` `true` and $`m` `false` balls has the same mass, times the ordered draws.
:::

:::de
*Alle gleich.* Jede Liste mit $`k` `true`- und $`m` `false`-Kugeln hat dieselbe Masse, mal die geordneten Züge.
:::

:::proofen
`← ways_def` folds the left side into `ways`, once its lengths are `l.length` (`← h1`).
:::

:::proofde
`← ways_def` faltet die linke Seite zu `ways` zusammen, sobald ihre Längen `l.length` sind (`← h1`).
:::
:::solution
```
rw [← h1, ← ways_def, ways_count, count_false_eq, h2, h1, Nat.add_sub_cancel_left]
```
:::
::::

::::leanonly (proof := "(t f n k : ℕ) (c : ℝ≥0∞) : (urnSeq t f n).map (fun l => l.count true) {k} * c = ∑ l ∈ lists n k, urnSeq t f n {l} * c") (new := "urn_count_apply, Finset.sum_mul") (group := "chance.count.hyper") (uses := "urn_count_apply, Finset.sum_mul, ways_count, count_false_eq, ways_of_count, hyper_eq_count, rw")
:::en
*A sum over the lists.* The count at $`k`: the sum of the masses of the lists of $`n` draws with $`k` times `true` (`lists n k`, as in *Binomial*). Times a number `c`: each term.
:::

:::de
*Eine Summe über die Listen.* Die Anzahl bei $`k`: die Summe der Massen der Listen von $`n` Zügen mit $`k`-mal `true` (`lists n k`, wie in *Binomial*). Mal einer Zahl `c`: jeder Summand.
:::

:::proofen
`urn_count_apply : (urnSeq t f n).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, urnSeq t f n {l}`; `Finset.sum_mul` takes `c` into the sum.
:::

:::proofde
`urn_count_apply : (urnSeq t f n).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, urnSeq t f n {l}`; `Finset.sum_mul` nimmt `c` in die Summe.
:::
:::solution
```
rw [urn_count_apply, Finset.sum_mul]
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} * ((t + f).choose (k + m) : ℝ≥0∞) = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞)") (lemma := "hyper_formula") (new := "hyper_choose") (group := "chance.count.hyper") (uses := "hyper_choose, hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists, ways_of_count, card_lists, ways_count, count_false_eq, count_cons_true, count_cons_false, apply, rw")
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls in $`k + m` draws: the mass, times $`\binom{t + f}{k + m}`, is $`\binom{t}{k} \binom{f}{m}`. (Multiplied out, it holds without dividing, even for an empty urn.)
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln in $`k + m` Zügen: Die Masse, mal $`\binom{t + f}{k + m}`, ist $`\binom{t}{k} \binom{f}{m}`. (Ausmultipliziert gilt sie ohne Teilen, auch für eine leere Urne.)
:::

:::proofen
`hyper_choose` goes from choices to ordered draws. Then, as in *Binomial*: `hyper` counts, and the sum over the lists, each with the same mass.
:::

:::proofde
`hyper_choose` geht von Auswahlen zu geordneten Zügen. Dann wie in *Binomial*: `hyper` zählt, und die Summe über die Listen, jede mit derselben Masse.
:::
:::solution
```
apply hyper_choose
rw [hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists (ways_of_count t f k m), card_lists]
```
:::
::::
