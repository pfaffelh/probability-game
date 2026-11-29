import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Conditioning" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
What is left of a distribution when you know that an event `A` happened: the mass outside `A` is
gone, and the rest is divided by the mass of `A`. An event is a set of outcomes. On a two-stage tree
this is Bayes. In Lean:
:::

:::de
Was von einer Verteilung bleibt, wenn man weiß, dass ein Ereignis `A` eingetreten ist: Die Masse
außerhalb von `A` ist weg, und der Rest wird durch die Masse von `A` geteilt. Ein Ereignis ist eine
Menge von Ergebnissen. An einem zweistufigen Baum ist das Bayes. In Lean:
:::

```
def DiscreteMeasure.prob (μ : DiscreteMeasure α) (A : Set α) : ℝ≥0∞ :=
  ∑' a, if a ∈ A then μ a else 0

def cond (μ : DiscreteMeasure α) (A : Set α) : DiscreteMeasure α :=
  ⟨fun a => (if a ∈ A then μ a else 0) / μ.prob A⟩
```
::::

:::en
*A draft.* What is left of a distribution when you know that an event `A` happened: the mass outside
`A` is gone, and the rest is divided by the mass of `A`. An event is a set of outcomes, `A : Set α`;
its mass is `μ.prob A`. On a two-stage tree this is Bayes: from the result of the second stage back
to the first.
:::

:::de
*Ein Entwurf.* Was von einer Verteilung bleibt, wenn man weiß, dass ein Ereignis `A` eingetreten ist:
Die Masse außerhalb von `A` ist weg, und der Rest wird durch die Masse von `A` geteilt. Ein Ereignis
ist eine Menge von Ergebnissen, `A : Set α`; seine Masse ist `μ.prob A`. An einem zweistufigen Baum
ist das Bayes: vom Ergebnis der zweiten Stufe zurück zur ersten.
:::

::::::leanonly (proof := "{α : Type} (μ : DiscreteMeasure α) (A : Set α) (a : α) : cond μ A a = (if a ∈ A then μ a else 0) / μ.prob A") (lemma := "cond_apply") (new := "prob_def, Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true, reduceIte") (uses := "rfl")
:::::hint (anchor := "word:cond")
:::en
`cond μ A` is `μ` conditioned on the event `A`, a set of outcomes.
:::

:::de
`cond μ A` ist `μ` bedingt auf das Ereignis `A`, eine Menge von Ergebnissen.
:::
:::::

:::en
*Knowing that `A` happened.* Keep the mass on `A`, and divide by the mass of `A`, so that the whole
mass is one again. The mass of `A` is `μ.prob A`, the sum of the masses of its points
(`prob_def`).
:::

:::de
*Wissen, dass `A` eingetreten ist.* Behalte die Masse auf `A`, und teile durch die Masse von `A`, damit
die ganze Masse wieder eins ist. Die Masse von `A` ist `μ.prob A`, die Summe der Massen seiner Punkte
(`prob_def`).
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
::::::

:::::leanonly (proof := "{α : Type} (μ : DiscreteMeasure α) (A : Set α) (a : α) (h : a ∉ A) : cond μ A a = ⟦0 ‖ 0, μ a, 1⟧") (new := "ite_eq_left, ite_eq_right, ENNReal.zero_div") (uses := "cond_apply, ite_eq_right, ENNReal.zero_div, rw")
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
`if c then t else e` is `t` when `c` holds, `ite_eq_left (h : c)`, and `e` when not,
`ite_eq_right (h : ¬c)`. Here `h : a ∉ A`. Then `ENNReal.zero_div : 0 / a = 0`.
:::

:::proofde
`if c then t else e` ist `t`, wenn `c` gilt, `ite_eq_left (h : c)`, und `e`, wenn nicht,
`ite_eq_right (h : ¬c)`. Hier `h : a ∉ A`. Dann `ENNReal.zero_div : 0 / a = 0`.
:::
:::solution
```
rw [cond_apply, ite_eq_right h, ENNReal.zero_div]
```
:::
:::::

::::leanonly (proof := "{α : Type} (μ : DiscreteMeasure α) [Prob μ] : cond μ Set.univ = μ") (new := "prob_univ, Set.mem_univ, div_one") (uses := "cond_apply, ite_eq_left, Set.mem_univ, prob_univ, div_one, ext, rw")
:::en
*Knowing nothing.* The event that always happens, all outcomes, `Set.univ`: conditioning on it changes
nothing.
:::

:::de
*Nichts wissen.* Das Ereignis, das immer eintritt, alle Ergebnisse, `Set.univ`: Darauf zu bedingen
ändert nichts.
:::

:::proofen
Compare the masses at every point (`ext a`). `Set.mem_univ a : a ∈ Set.univ`, the mass of everything
is one (`prob_univ`), and `div_one : a / 1 = a`.
:::

:::proofde
Vergleiche die Massen an jedem Punkt (`ext a`). `Set.mem_univ a : a ∈ Set.univ`, die Masse von allem
ist eins (`prob_univ`), und `div_one : a / 1 = a`.
:::
:::solution
```
ext a
rw [cond_apply, ite_eq_left (Set.mem_univ a), prob_univ, div_one]
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] (μ : DiscreteMeasure α) (A : Set α) (h₀ : μ.prob A ≠ 0) (h₁ : μ.prob A ≠ ∞) : ∑ a, cond μ A a = 1") (new := "prob_fintype, ENNReal.sum_div, ENNReal.div_self") (uses := "cond_apply, ENNReal.sum_div, prob_fintype, ENNReal.div_self, rw, simp_rw")
:::en
*Again a distribution.* On a finite space `α`, conditioned on `A`, the masses add up to one again,
when the mass of `A` is neither `0` nor `∞`.
:::

:::de
*Wieder eine Verteilung.* Auf einem endlichen Raum `α`, bedingt auf `A`, ergeben die Massen zusammen
wieder eins, wenn die Masse von `A` weder `0` noch `∞` ist.
:::

:::proofen
`cond_apply` under the sum: `simp_rw`. The same denominator in every summand: `ENNReal.sum_div :
(∑ i, f i) / a = ∑ i, f i / a`, from right to left. What is left over is the mass of `A` on a finite
space, `prob_fintype : μ.prob A = ∑ a, if a ∈ A then μ a else 0`. Then `ENNReal.div_self (h₀ : a ≠ 0)
(h₁ : a ≠ ∞) : a / a = 1`.
:::

:::proofde
`cond_apply` unter der Summe: `simp_rw`. Derselbe Nenner in jedem Summanden: `ENNReal.sum_div :
(∑ i, f i) / a = ∑ i, f i / a`, von rechts nach links. Übrig bleibt die Masse von `A` auf einem
endlichen Raum, `prob_fintype : μ.prob A = ∑ a, if a ∈ A then μ a else 0`. Dann `ENNReal.div_self
(h₀ : a ≠ 0) (h₁ : a ≠ ∞) : a / a = 1`.
:::
:::solution
```
simp_rw [cond_apply]
rw [← ENNReal.sum_div, ← prob_fintype, ENNReal.div_self h₀ h₁]
```
:::
::::

::::leanonly (proof := "{α : Type} (μ : DiscreteMeasure α) (A : Set α) (a : α) (h : a ∈ A) (h₀ : μ.prob A ≠ 0) (h₁ : μ.prob A ≠ ∞) : cond μ A a * μ.prob A = μ a") (new := "ENNReal.div_mul_cancel") (uses := "cond_apply, ite_eq_left, ENNReal.div_mul_cancel, rw")
:::en
*The product rule.* For `a` in `A`: the mass of `a` is the mass of `a` given `A`, times the mass of
`A`: $`P(\{a\}) = P(\{a\} \mid A) \, P(A)`.
:::

:::de
*Die Produktregel.* Für `a` in `A`: Die Masse von `a` ist die Masse von `a` gegeben `A`, mal die Masse
von `A`: $`P(\{a\}) = P(\{a\} \mid A) \, P(A)`.
:::

:::proofen
`ENNReal.div_mul_cancel (h₀ : a ≠ 0) (h₁ : a ≠ ∞) : b / a * a = b`.
:::

:::proofde
`ENNReal.div_mul_cancel (h₀ : a ≠ 0) (h₁ : a ≠ ∞) : b / a * a = b`.
:::
:::solution
```
rw [cond_apply, ite_eq_left h, ENNReal.div_mul_cancel h₀ h₁]
```
:::
::::

::::leanonly (proof := "(p q r : I) : (tree p q r).prob {z | z.2 = true} = (↑p * ↑q + ↑(σ p) * ↑r : ℝ≥0∞)") (lemma := "tree_snd") (new := "tree_def, tree_tt, tree_tf, tree_ft, Fintype.sum_prod_type") (uses := "prob_fintype, Fintype.sum_prod_type, Fintype.sum_bool, tree_tt, tree_ft, rw, simp")
:::en
*The tree.* First `coin p`; after `true` the coin `q`, after `false` the coin `r`. `tree p q r` is the
distribution of both results, a pair in `Bool × Bool`. The event: the second shows `true`.
:::

:::de
*Der Baum.* Zuerst `coin p`; nach `true` die Münze `q`, nach `false` die Münze `r`. `tree p q r` ist die
Verteilung beider Ergebnisse, ein Paar in `Bool × Bool`. Das Ereignis: Die zweite zeigt `true`.
:::

:::proofen
`Bool × Bool` is finite: `prob_fintype`, and the sum over pairs is a sum over the first and one over
the second (`Fintype.sum_prod_type`), each over `Bool` (`Fintype.sum_bool`). Four summands; the rules
`tree_tt : tree p q r (true, true) = (↑p : ℝ≥0∞) * ↑q`, `tree_ft`, `tree_tf` give the paths, and `simp` decides
which pairs are in the event. Your result becomes the lemma `tree_snd`.
:::

:::proofde
`Bool × Bool` ist endlich: `prob_fintype`, und die Summe über Paare ist eine Summe über das erste und
eine über das zweite (`Fintype.sum_prod_type`), jede über `Bool` (`Fintype.sum_bool`). Vier Summanden;
die Regeln `tree_tt : tree p q r (true, true) = (↑p : ℝ≥0∞) * ↑q`, `tree_ft`, `tree_tf` geben die Pfade, und
`simp` entscheidet, welche Paare im Ereignis liegen. Dein Ergebnis wird das Lemma `tree_snd`.
:::
:::solution
```
rw [prob_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
simp [tree_tt, tree_ft]
```
:::
::::

::::leanonly (proof := "(p : I) : cond (tree p p p) {z | z.1 ≠ z.2} (true, false) = cond (tree p p p) {z | z.1 ≠ z.2} (false, true)") (uses := "cond_apply, tree_tf, tree_ft, mul_comm, rw, simp")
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
`tree_tf : tree p q r (true, false) = (↑p : ℝ≥0∞) * ↑(σ q)` and `tree_ft : tree p q r (false, true) = (↑(σ p) : ℝ≥0∞) *
↑r`; both pairs are in the event, and `simp` sees it.
:::

:::proofde
`tree_tf : tree p q r (true, false) = (↑p : ℝ≥0∞) * ↑(σ q)` und `tree_ft : tree p q r (false, true) = (↑(σ p) : ℝ≥0∞) *
↑r`; beide Paare liegen im Ereignis, und `simp` sieht es.
:::
:::solution
```
rw [cond_apply, cond_apply, tree_tf, tree_ft, mul_comm]
simp
```
:::
::::

::::leanonly (proof := "(p q r : I) : cond (tree p q r) {z | z.2 = true} (true, true) = (↑p * ↑q / (↑p * ↑q + ↑(σ p) * ↑r) : ℝ≥0∞)") (uses := "cond_apply, tree_snd, tree_tt, rw, simp")
:::en
*Boss: Bayes.* The second coin showed `true`. How likely is it now that the first showed `true` too?
:::

:::de
*Endgegner: Bayes.* Die zweite Münze zeigte `true`. Wie wahrscheinlich ist es jetzt, dass auch die
erste `true` zeigte?
:::

:::proofen
`cond_apply`, your `tree_snd`, and the path `tree_tt`; `simp` sees that `(true, true)` is in the event.
:::

:::proofde
`cond_apply`, dein `tree_snd` und der Pfad `tree_tt`; `simp` sieht, dass `(true, true)` im Ereignis
liegt.
:::
:::solution
```
rw [cond_apply, tree_snd, tree_tt]
simp
```
:::
::::
