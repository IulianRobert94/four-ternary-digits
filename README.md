# Squares with four nonzero digits in an odd prime base

**Iulian Robert Andrei**  
Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

**There are only finitely many perfect squares not divisible by three that have exactly four nonzero ternary digits.** This gives a negative answer to [Alessio Moscariello's Question 11, p. 9](https://arxiv.org/pdf/2101.10415#page=9) and the finiteness question in [OEIS A336797](https://oeis.org/A336797).

[Read the paper](paper/four-digits.pdf) · [LaTeX source](paper/four-digits.tex) · [Final Lean theorem](Q11.lean) · [Build and axiom checks](verification/lean.txt) · [Bibliographic record](PRIORITY.md)

The ten known roots are 7, 14, 16, 17, 26, 35, 47, 68, 350 and 3788. The proof leaves open whether more roots exist. For example, 7² = 49 = (1211)₃. An enumeration alone cannot prove the finiteness assertion.

## Consequences

For every base g ≥ 2 and weight k ≥ 3, combine this result with [Corvaja and Zannier, Proposition 1.2](https://www.numdam.org/article/AIF_2013__63_2_715_0.pdf) and [Moscariello, Theorem 10](https://arxiv.org/pdf/2101.10415#page=8). The only pairs (g,k) for which finitely many squares indivisible by g have k nonzero base-g digits are **(2,4) and (3,4)**.

The paper also describes, up to finitely many exceptions, the roots for any odd prime base p when the units digit of the square is an ordinary square a² less than p and a > 0. In base five the only infinite family required is 2 + 2·5^t for t ≥ 2.

## Two proofs of the ternary assertion

| Result | Argument | Verification |
|---|---|---|
| Theorem 1 for base three | Rational abc, the Subspace Theorem and two short expansions | Full Lean 4.36 proof with no extra premises |
| Theorems 1 and 2, odd prime bases | Classical Subspace Theorem, asymmetric Padé approximation, and polynomial squares | Written proof, with a separate Lean 4.33.1 proof of the ternary polynomial obstruction |
| The all-base finiteness dichotomy | Theorem 1 with the two results cited above | Written corollary |

The written proof uses classical results and can be read independently of the arithmetic library used in the formal proof. The appendix explains the second argument. The classical strategy owes a particular debt to Corvaja and Zannier, especially Remark 1.4(i) and (iii).

### Formal statement

```lean
theorem moscariello_question_11 :
    Set.Finite {n : ℕ | IsSquare n ∧ ¬ 3 ∣ n ∧
      ((Nat.digits 3 n).filter (· ≠ 0)).length = 4}
```

[Problem.lean](Q11/Problem.lean) proves both directions between the digit condition on a root and a four-term equation. [Gap.lean](Q11/Gap.lean) bounds the three gaps. [Low.lean](Q11/Low.lean) handles larger smallest exponents by arithmetic modulo a power of three. [High.lean](Q11/High.lean) provides the approximation at the leading digit in the complementary range. [Bridge.lean](Q11/Bridge.lean) applies the Subspace Theorem, and [Relations.lean](Q11/Relations.lean) excludes a finite list of relations for sufficiently large exponents. [Finish.lean](Q11/Finish.lean) combines the ranges. [Squares.lean](Q11/Squares.lean) passes from roots to squares. The final [Q11.lean](Q11.lean) supplies the two inputs and checks the axioms.

The dependency [abc-lean, revision 6b1a33c1a329](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) supplies actual proofs of `Theorems.abc` and `Theorems.Bridge.exists_finite_subspaces`. Credit for those goes to Alpöge, an anonymous collaborator and Claude, with the Lean edition by Luke Sernau and Claude. [Sutherland's checks](https://math.mit.edu/~drew/abc-lean/) concern that upstream library. The local verification of the present application is separate.

### Reproduce

With Elan installed, run the following at the project root. The pinned arithmetic dependency is large. Allow ample disk space and time for a first build.

```sh
lake exe cache get
lake build
lake env lean Q11.lean
python3 -B verify.py
(cd parity && lake build && lake env lean verified/Labels.lean)
```

The cache command is optional. The root package pins Lean 4.36.0, Mathlib and the arithmetic library. The independent parity project needs only the standard library with its own pinned Lean version. The main build checks that the two final theorems use exactly `[propext, Classical.choice, Quot.sound]` and will fail on a different axiom list. The [Python checks](verification/finite-checks.txt) test sample Padé identities, the infinite-family formula on sample inputs, and a finite enumeration through highest position 40. They are outside the Lean proof.

OpenAI Codex was used as a tool for research, proof development, literature searches, formal verification and writing. The author is responsible for this manuscript. This work has not undergone external peer review.
