# An alternating series for OEIS A057081, with a shift

Lean 4 / Mathlib proof of two identities for [A057081](https://oeis.org/A057081),
a(n) = U_{2n}(sqrt(11)/2) = 1, 10, 89, 791, ... (a(n) = 9*a(n-1) - a(n-2)), with
s(k) = a(0) + ... + a(k-1):

    Sum_{n=1..N} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k))
        = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1)))      for all r, k, N >= 0

(`OeisA057081.finite_sum`), and for k >= 1 and r >= 0

    Sum_{n>=1} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k)) = 1/(a(r) + a(r+k))

(`OeisA057081.infinite_sum`; the limit of the partial sums, in the rational numbers).

The formula section of the entry has: "Conjecture: for k >= 1, Sum_{n >= 1} (-1)^(n+1)/(a(k*n) -
s(k)/a(k*n)) = 1/(1 + a(k)) where s(k) = a(0) + a(1) + ... + a(k-1). - Peter Bala, Jun 08 2025".
That is the case r = 0 of the second identity (a(0) = 1; the summand a/(a^2 - s) is
1/(a - s/a)).

The sequence is defined in `Challenge.lean` by the recurrence. `Verify.lean` also proves that it
is the sequence of the name line, a(n) = U_{2n}(sqrt(11)/2) with Mathlib's Chebyshev polynomials
(`Statements.A057081.NameLine`), and the conjecture in the printed form
(`Statements.A057081.Bala`).

## Files

- `Challenge.lean`: the definitions and the statements, with `sorry` in place of the proofs. Imports only Mathlib.
- `Solution.lean`: the same text with the proofs, which use `OeisA057081/Proof.lean`.
- `OeisA057081/Proof.lean`: the proof, ported to Lean's module system from `lean-verified/Proofs/A057081.lean` of
  [QuantQJ/oeis-proofs](https://github.com/QuantQJ/oeis-proofs/tree/68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a/lean-verified) with no change to statements or proofs
  (`PORTING.md`).
- `Statements.lean`: the claims as `Prop`s, importing only Mathlib, with no proofs.
- `Verify.lean`: proves the `Prop`s of `Statements.lean` from the proof and from `Solution.lean`, and prints the axioms.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata. `formalization.yaml` lists the
  differences between the Lean statements and the wording of the OEIS entry (`fidelity.divergences`).
- `verification/`: record of the local build and checks.

## Earlier Lean proof by another person for the same entry

The conjecture of Peter Bala **as printed in the entry** (the case r = 0 of the limit) was proved
in Lean earlier: [lefttosolve.com/p/oeis-a057081](https://lefttosolve.com/p/oeis-a057081),
credited there to treybeathard-jpg, 2026-11-28
([pull request 10467](https://github.com/lefttosolve2/open-math-agents/pull/10467)). The Lean statement there is over the real numbers, with
a(n) = U_{2n}(sqrt(11)/2) (read on 2026-12-05; that proof was not compiled here).

How this repository differs: the statements here have an arbitrary shift r >= 0 (the sum runs
over a(r+k*n) and the value is 1/(a(r) + a(r+k))), and the partial sums are given in closed form
with an explicit remainder. For r = 0 the limit proved here is the earlier result.

## Building

Lean 4.35.0 (`lean-toolchain`), Mathlib v4.35.0 (`lake-manifest.json`, revision
56a005855ea17e0b0958f73ec801ae140b0a1679); no other dependency.

    lake exe cache get
    lake build

Axioms of `OeisA057081.finite_sum`, `OeisA057081.infinite_sum`: `propext`, `Classical.choice`, `Quot.sound`.

## How this was made

The Lean proof was written by AI coding agents directed by the author, James Campbell Ross Stuart Kerr, and compiled
locally. It has not been reviewed by a third party, and no written proof of the statement is an
approved comment of the OEIS entry.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-oeis-a057081/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence

Apache-2.0 (`LICENSE`).
