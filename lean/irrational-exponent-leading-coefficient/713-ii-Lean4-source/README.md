# Exact irrational Turán exponent, Erdős question 713(ii)

Private research draft, 20 December 2026. The four roots assert a negative answer to the rationality question under the positive-leading-coefficient assumption. The same single connected bipartite graph works at every sufficiently large order. It has a cycle and no four-cycle. The exponent and coefficient are

    a = 2 − k/(2k − 117 − √2/(10⁴ k)),     c = (a−1)^(a−1)/a^a

for each sufficiently large prime k congruent to 1 modulo 117. The proof uses an existential threshold and does not prescribe a small numerical graph. No claim is made that the graph equals one fixed earlier in a manuscript with other test budgets. The formal construction builds on the common-level models in the supplied v31 archive. It uses prime powers and the strong ordinary prime number theorem.

In `Reference.lean`, read the domains of the four identity functions. They state the negation of the full universal assertion, existence of a counterexample, the family with the formula, and an exact all-orders reformulation using only injective edge-preserving maps for containment. Comparing those domains with the four proof terms checks the statement separately from type-checking the proof itself. No file imports a conjecture as an assumption. No external human review is asserted.

For the source bundle use `bash reproduce.sh`, then `bash reference.sh reference.jsonl.zst`, `bash independent.sh` and `bash compare.sh`. These expect a fresh unpacking, Linux, Lean 4.36.0, Git, Python 3 and zstd. The supplied lock pins all Git revisions. The in-session build used source archives at those commits, mapped as local dependencies. For the stand-alone check bundle use `bash verify-offline.sh` with the official Lean release and zstd. Read README-zh.md for details.
