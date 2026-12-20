module

public import NullPenrose.Degree.ConvexProjection
public import NullPenrose.Degree.NoRetraction
public import NullPenrose.Degree.Brouwer
public import NullPenrose.Degree.Schauder
public import NullPenrose.Degree.Essential
public import NullPenrose.Degree.Continuation

/-!
# Fixed-point theory for `thm:fit`

Mathlib has neither the Brouwer fixed-point theorem nor a topological degree. This subtree proves,
from Mathlib alone, the fixed-point results that the Leray–Schauder argument of Theorem 12
(`thm:fit`, Lemmas `lem:apriori` and `lem:degree`) uses:

* `NoRetraction`: no `C¹` retraction of the closed unit ball onto the sphere
  (`not_exists_C1_retraction`, volume-polynomial argument).
* `Brouwer`: `brouwer_closedBall`, and `brouwer_fixedPoint` for nonempty compact convex sets in
  finite-dimensional real normed spaces.
* `Schauder`: `schauder_fixedPoint` for continuous self-maps of closed convex sets with values in
  a compact set.
* `Essential`: Granas' essential maps; `isEssential_const`, topological transversality
  `IsEssential.of_homotopy`, and the index-one lemma `isEssential_of_unique_fixedPoint`.
* `Continuation`: `leraySchauder_continuation` (compact homotopy on a bounded open set,
  star-shaped about the unique fixed point `x₀` of `H 0`, with `D(Id - H 0)(x₀) = Id`),
  `leraySchauder_alternative`, `schaefer_fixedPoint`, and the witness
  `witnessMap_exists_fixedPoint`.

The integer-valued Brouwer and Leray–Schauder degrees, and with them continuation on open sets that
are not star-shaped about `x₀`, are not formalized.
-/
