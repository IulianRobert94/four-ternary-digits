# Bibliographic and verification record

**Iulian Robert Andrei**, Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

The draft and local verification are dated 26 December 2026 in Bucharest. A local date records the work session. For public chronology use the first public release or repository history, when available. No DOI or archival identifier has been assigned here.

## Question and scope

[Moscariello, On sparse perfect powers](https://doi.org/10.2140/moscow.2021.10.261), Moscow Journal of Combinatorics and Number Theory 10 (2021), 261–270. The numbering used here is that of [arXiv:2101.10415, Theorem 10 and Question 11](https://arxiv.org/pdf/2101.10415#page=9). The problem asks whether there are infinitely many such squares. [OEIS A336797](https://oeis.org/A336797) poses the same question about their positive square roots. The published examples were already known.

## Relation to previous work

- [Corvaja and Zannier, 2013](https://doi.org/10.5802/aif.2774) prove the binary finiteness theorem. Their [Remark 1.4](https://www.numdam.org/article/AIF_2013__63_2_715_0.pdf#page=4) anticipates extensions with fixed coefficients and constant term 1, and comments on the obstacle in base three. The units digit 2 cannot occur for the squares here. Their method is central to the paper.
- [Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4) supplies the classical form of the Subspace Theorem used on paper.
- [Darsana, Nair and Rout, Theorem 1.1](https://arxiv.org/pdf/2610.08310#page=3) require a coprimality condition on the power exponent which fails for a square in an odd prime base.
- The [upstream Lean source](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) and [verification report](https://math.mit.edu/~drew/abc-lean/) provide the provenance of the external results used in the formal argument. Those results are credited separately.

## Search record and limits

On 26 December 2026 the review checked the source question, OEIS, the literature around the paper and its citations, arXiv, web and GitHub searches, and the Left to Solve catalogue. Search terms included `A336797`, `Moscariello Question 11`, `four nonzero ternary digits`, `four non-zero digits base 3 squares`, the known roots and the paper title. No earlier explicit proof of this exact finiteness statement was identified in the material inspected. This is a limited bibliographic observation. An earlier deduction from existing methods or an unindexed proof remains possible.

## Reproducibility

The main project checked both the literal statement about squares and its root version with the three standard axioms only. See [the recorded output](verification/lean.txt), the [polynomial lemma output](verification/parity.txt) and the [supplementary checks](verification/finite-checks.txt). The proof is of finiteness. It does not certify completeness of the ten-element list. No authorship is claimed for the upstream results or examples. OpenAI Codex assisted as a tool.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/four-ternary-digits/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/four-ternary-digits/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
