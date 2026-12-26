/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Q11.Squares
import Q11.Bridge
import Q11.Gap

/-!
# Moscariello's Question 11, On sparse perfect powers (2021)

There are only finitely many squares not divisible by three which have
exactly four nonzero digits in base three. We also give the equivalent
finiteness result for their natural square roots, OEIS A336797.

The two arithmetic inputs used in the formal proof are supplied by the
pinned arithmetic library. Neither input is a hypothesis of the results.
-/

namespace Q11

/-- The positive roots in OEIS A336797 form a finite set. -/
theorem finite_roots :
    Set.Finite {Y : ℕ | ¬ 3 ∣ Y ∧ ((Nat.digits 3 (Y^2)).filter (· ≠ 0)).length = 4} :=
  finite_of bridge gap_window

/-- The answer to Question 11 is negative. -/
theorem moscariello_question_11 :
    Set.Finite {n : ℕ | IsSquare n ∧ ¬ 3 ∣ n ∧
      ((Nat.digits 3 n).filter (· ≠ 0)).length = 4} :=
  finite_squares_of_finite_roots finite_roots

end Q11

#check Q11.moscariello_question_11
#check Q11.finite_roots
#print axioms Theorems.abc
#print axioms Theorems.Bridge.exists_finite_subspaces
#print axioms Q11.known_examples
#print axioms Q11.quad_iff
#print axioms Q11.low_impossible
#print axioms Q11.high_approx
#print axioms Q11.relations
#print axioms Q11.gap_window
#print axioms Q11.bridge
/-- info: 'Q11.finite_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Q11.finite_roots
/-- info: 'Q11.moscariello_question_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Q11.moscariello_question_11
#print axioms Q11.finite_roots
#print axioms Q11.moscariello_question_11
