import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Conditioning" =>

%%%
htmlSplit := .never
%%%

:::en
*A draft.* What is left of a distribution when you know that an event `A` happened: the mass outside
`A` is gone, and the rest is divided by the mass of `A`. On a two-stage tree this is Bayes: from the
result of the second stage back to the first.
:::

:::de
*Ein Entwurf.* Was von einer Verteilung bleibt, wenn man weiß, dass ein Ereignis `A` eingetreten ist:
Die Masse außerhalb von `A` ist weg, und der Rest wird durch die Masse von `A` geteilt. An einem
zweistufigen Baum ist das Bayes: vom Ergebnis der zweiten Stufe zurück zur ersten.
:::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) (A : Bool → Bool) (a : Bool) : (cond μ A) a = (bif A a then μ a else 0) / (μ.map A) true") (lemma := "cond_apply") (uses := "rfl")
::::hint (anchor := "word:cond")
:::en
`cond μ A` is `μ` conditioned on the event `A`, a test `A : Bool → Bool`.
:::

:::de
`cond μ A` ist `μ` bedingt auf das Ereignis `A`, einen Test `A : Bool → Bool`.
:::
::::

:::en
*Knowing that `A` happened.* Keep the mass on `A`, and divide by the mass of `A`, so that the whole
mass is one again. The mass of `A` is the mass at `true` after the move `A`: `(μ.map A) true`.
:::

:::de
*Wissen, dass `A` eingetreten ist.* Behalte die Masse auf `A`, und teile durch die Masse von `A`, damit
die ganze Masse wieder eins ist. Die Masse von `A` ist die Masse bei `true` nach dem Zug `A`:
`(μ.map A) true`.
:::

:::proofen
This is the definition of `cond`. Your result becomes the lemma `cond_apply`.
:::

:::proofde
Das ist die Definition von `cond`. Dein Ergebnis wird das Lemma `cond_apply`.
:::
:::solution
```
rfl
```
:::
:::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) (A : Bool → Bool) (a : Bool) (h : A a = false) : (cond μ A) a = ⟦0 ‖ 0, μ a, 1⟧") (new := "ENNReal.zero_div") (uses := "cond_apply, Bool.cond_false, ENNReal.zero_div, Bool.cond_true, rw")
::::hint (anchor := "gap")
:::en
`a` is not in `A`. What is left of its mass?
:::

:::de
`a` liegt nicht in `A`. Was bleibt von seiner Masse?
:::
::::

:::en
*Outside the event.* What is not in `A` has no mass any more.
:::

:::de
*Außerhalb des Ereignisses.* Was nicht in `A` liegt, hat keine Masse mehr.
:::

:::proofen
`ENNReal.zero_div : 0 / a = 0`.
:::

:::proofde
`ENNReal.zero_div : 0 / a = 0`.
:::
:::solution
```
rw [cond_apply, h, Bool.cond_false, ENNReal.zero_div]
```
:::
:::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] : cond μ (fun _ => true) = μ") (new := "div_one") (uses := "cond_apply, map_true, Bool.cond_true, mass_total, div_one, Bool.cond_false, coin_total, ext, rw")
:::en
*Knowing nothing.* The event that always happens: conditioning on it changes nothing.
:::

:::de
*Nichts wissen.* Das Ereignis, das immer eintritt: Darauf zu bedingen ändert nichts.
:::

:::proofen
Compare the masses at every point (`ext a`). The mass of the event is the whole mass, `mass_total`,
and `div_one : a / 1 = a`.
:::

:::proofde
Vergleiche die Massen an jedem Punkt (`ext a`). Die Masse des Ereignisses ist die ganze Masse,
`mass_total`, und `div_one : a / 1 = a`.
:::
:::solution
```
ext a
rw [cond_apply, map_true, Bool.cond_true, Bool.cond_true, Bool.cond_true, mass_total, div_one]
```
:::
:::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (h : μ true ≠ 0) : (cond μ (fun x => x)) true = 1") (new := "ENNReal.div_self") (uses := "cond_apply, map_true, Bool.cond_true, Bool.cond_false, add_zero, ENNReal.div_self, mass_ne_top, zero_add, rw")
:::en
*Knowing it is `true`.* Conditioned on `true`, all the mass is at `true`.
:::

:::de
*Wissen, dass es `true` ist.* Bedingt auf `true` liegt die ganze Masse bei `true`.
:::

:::proofen
`ENNReal.div_self (h₀ : a ≠ 0) (h₁ : a ≠ ∞) : a / a = 1`; the first is the hypothesis `h`, the second
is `mass_ne_top`.
:::

:::proofde
`ENNReal.div_self (h₀ : a ≠ 0) (h₁ : a ≠ ∞) : a / a = 1`; das erste ist die Annahme `h`, das zweite
`mass_ne_top`.
:::
:::solution
```
rw [cond_apply, map_true, Bool.cond_true, Bool.cond_false, add_zero, ENNReal.div_self h mass_ne_top]
```
:::
:::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (h : μ true ≠ 0) : cond μ (fun x => x) = ⟦pure true ‖ pure true, pure false, μ⟧") (uses := "cond_apply, Bool.cond_false, ENNReal.zero_div, pure_false, Bool.cond_true, map_true, add_zero, ENNReal.div_self, mass_ne_top, pure_true, zero_add, cases, ext, rw")
::::hint (anchor := "gap")
:::en
After conditioning on `true`: where is the mass?
:::

:::de
Nach dem Bedingen auf `true`: Wo liegt die Masse?
:::
::::

:::en
*Surely true.* Conditioned on `true`, the distribution is surely `true`.
:::

:::de
*Sicher true.* Bedingt auf `true` ist die Verteilung sicher `true`.
:::

:::proofen
Every point (`ext a`), both cases: at `false` the level before the last, at `true` the last.
:::

:::proofde
Jeder Punkt (`ext a`), beide Fälle: bei `false` das vorletzte Level, bei `true` das letzte.
:::
:::solution
```
ext a
cases a
rw [cond_apply, Bool.cond_false, ENNReal.zero_div, pure_false, Bool.cond_true]
rw [cond_apply, map_true, Bool.cond_true, Bool.cond_false, add_zero, ENNReal.div_self h mass_ne_top, pure_true, Bool.cond_true]
```
:::
:::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) (A : Bool → Bool) (a : Bool) (h₀ : (μ.map A) true ≠ 0) (h₁ : (μ.map A) true ≠ ∞) : (cond μ A) a * (μ.map A) true = bif A a then μ a else 0") (new := "ENNReal.div_mul_cancel") (uses := "cond_apply, ENNReal.div_mul_cancel, rw")
:::en
*The product rule.* The mass of `a` and `A` together is the mass of `a` given `A`, times the mass of `A`:
$`P(\{a\} \cap A) = P(\{a\} \mid A) \, P(A)`.
:::

:::de
*Die Produktregel.* Die Masse von `a` und `A` zusammen ist die Masse von `a` gegeben `A`, mal die Masse
von `A`: $`P(\{a\} \cap A) = P(\{a\} \mid A) \, P(A)`.
:::

:::proofen
`ENNReal.div_mul_cancel (h₀ : a ≠ 0) (h₁ : a ≠ ∞) : b / a * a = b`.
:::

:::proofde
`ENNReal.div_mul_cancel (h₀ : a ≠ 0) (h₁ : a ≠ ∞) : b / a * a = b`.
:::
:::solution
```
rw [cond_apply, ENNReal.div_mul_cancel h₀ h₁]
```
:::
:::::

:::::leanonly (proof := "(p q r : I) : ((tree p q r).map (fun z : Bool × Bool => z.2)) true = (↑p * ↑q + ↑(σ p) * ↑r : ℝ≥0∞)") (lemma := "tree_snd") (new := "tree_def") (uses := "tree_def, map_bind, map_pure, bind_pure, bind_true, coin_true, coin_false, Bool.cond_true, Bool.cond_false, bind_map_left, pure_bind, coin_total, rw, simp_rw")
:::en
*The tree.* First `coin p`; after `true` the coin `q`, after `false` the coin `r`. `tree p q r` is the
distribution of both results, a pair. The second shows `true` in two ways.
:::

:::de
*Der Baum.* Zuerst `coin p`; nach `true` die Münze `q`, nach `false` die Münze `r`. `tree p q r` ist die
Verteilung beider Ergebnisse, ein Paar. Die zweite zeigt `true` auf zwei Wegen.
:::

:::proofen
`tree_def` writes the tree out as a `do` block. The move `fun z => z.2` keeps the second result; it
goes into the `do` block (`map_bind`, `map_pure`), and `bind_pure` takes away the last step. Then the
two ways (`bind_true`). Your result becomes the lemma `tree_snd`.
:::

:::proofde
`tree_def` schreibt den Baum als `do`-Block aus. Der Zug `fun z => z.2` behält das zweite Ergebnis; er
wandert in den `do`-Block (`map_bind`, `map_pure`), und `bind_pure` nimmt den letzten Schritt weg.
Dann die zwei Wege (`bind_true`). Dein Ergebnis wird das Lemma `tree_snd`.
:::
:::solution
```
rw [tree_def]
simp_rw [map_bind, map_pure, bind_pure]
rw [bind_true, coin_true, coin_false, Bool.cond_true, Bool.cond_false, coin_true, coin_true]
```
:::
:::::

::::leanonly (proof := "(p : I) : cond (tree p p p) (fun z => z.1 != z.2) (true, false) = cond (tree p p p) (fun z => z.1 != z.2) (false, true)") (new := "tree_tf, tree_ft") (uses := "cond_apply, tree_tf, tree_ft, mul_comm, rfl, rw")
:::en
*A fair coin from an unfair one.* Throw `coin p` twice (`tree p p p`), and keep only when the two
throws differ. Then `true, false` is as likely as `false, true`, whatever $`p` is: the first throw
is a fair coin (von Neumann).
:::

:::de
*Eine faire Münze aus einer unfairen.* Wirf `coin p` zweimal (`tree p p p`) und behalte nur, wenn die
beiden Würfe verschieden sind. Dann ist `true, false` so wahrscheinlich wie `false, true`, was auch
immer $`p` ist: Der erste Wurf ist eine faire Münze (von Neumann).
:::

:::proofen
The new rules `tree_tf : tree p q r (true, false) = ↑p * ↑(σ q)` and `tree_ft : tree p q r (false,
true) = ↑(σ p) * ↑r`. The tests `true != false` and `false != true` are both `true`: `rfl` sees it.
:::

:::proofde
Die neuen Regeln `tree_tf : tree p q r (true, false) = ↑p * ↑(σ q)` und `tree_ft : tree p q r (false,
true) = ↑(σ p) * ↑r`. Die Tests `true != false` und `false != true` sind beide `true`: `rfl` sieht es.
:::
:::solution
```
rw [cond_apply, cond_apply, tree_tf, tree_ft, mul_comm]
rfl
```
:::
::::

:::::leanonly (proof := "(p q r : I) : (cond (tree p q r) (fun z => z.2)) (true, true) = (↑p * ↑q / (↑p * ↑q + ↑(σ p) * ↑r) : ℝ≥0∞)") (new := "tree_tt") (uses := "cond_apply, tree_snd, tree_tt, rfl, rw")
:::en
*Boss: Bayes.* The second coin showed `true`. How likely is it now that the first showed `true` too?
:::

:::de
*Endgegner: Bayes.* Die zweite Münze zeigte `true`. Wie wahrscheinlich ist es jetzt, dass auch die
erste `true` zeigte?
:::

:::proofen
The new rule `tree_tt : tree p q r (true, true) = ↑p * ↑q`, the path true, true (in this draft a rule).
With your `tree_snd` and `cond_apply`, what is left holds by computing.
:::

:::proofde
Die neue Regel `tree_tt : tree p q r (true, true) = ↑p * ↑q`, der Pfad true, true (in diesem Entwurf
eine Regel). Mit deinem `tree_snd` und `cond_apply` gilt der Rest durch Rechnen.
:::
:::solution
```
rw [cond_apply, tree_snd, tree_tt]
rfl
```
:::
:::::
