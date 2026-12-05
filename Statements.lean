module

public import Mathlib

/-!
# Statements

The claims of this repository, isolated from their proofs. This file imports only Mathlib and
contains no proofs. `Verify.lean` proves the four statements below from the proof module, and
`FiniteSum` and `InfiniteSum` from `Solution.lean`, and prints the axioms used.

`FiniteSum` and `InfiniteSum` are the claims of this repository. `NameLine` is a check of the
definition: the sequence defined here by the recurrence is the sequence of the name line of the
entry. `Bala` is the conjecture of the entry as printed (the case r = 0 of `InfiniteSum`); an
earlier Lean proof of it by another person is credited in `README.md`.

"Entry" means the page https://oeis.org/A057081 as read on 2026-12-05.
-/

@[expose] public section

namespace Statements

namespace A057081

/-- A057081 (offset 0) by the recurrence of the entry's formula line, a(n) = 9*a(n-1) - a(n-2),
a(0) = 1, a(1) = 10.  The name line is "Even-indexed Chebyshev U-polynomials evaluated at
sqrt(11)/2"; `NameLine` states that the two descriptions agree. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | n + 2 => 9 * a (n + 1) - a n

/-- s(k) = a(0) + a(1) + ... + a(k-1), as in the entry. -/
def s (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, a i

/-- The sequence defined by the recurrence is the sequence of the name line:
a(n) = U_{2n}(sqrt(11)/2), with Mathlib's Chebyshev polynomials of the second kind. Source:
https://oeis.org/A057081, name line. -/
def NameLine : Prop :=
  ∀ n : ℕ, (a n : ℝ) = (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval (Real.sqrt 11 / 2)

/-- Formula line of A057081 (Peter Bala, Jun 08 2025): "Conjecture: for k >= 1,
Sum_{n >= 1} (-1)^(n+1)/(a(k*n) - s(k)/a(k*n)) = 1/(1 + a(k)) where s(k) = a(0) + a(1) + ... +
a(k-1)."  The infinite sum is the limit of the partial sums, in the rational numbers. Source:
https://oeis.org/A057081, formula section. -/
def Bala : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) / ((a (k * n) : ℚ) - s k / a (k * n)))
      Filter.atTop (nhds (1 / (1 + (a k : ℚ))))

/-- Finite form with a shift r (not in the entry; it implies `Bala` for r = 0): for all
r, k, N >= 0,
Sum_{n=1..N} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k))
  = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1))).
The summand a/(a^2 - s) is the entry's 1/(a - s/a). -/
def FiniteSum : Prop :=
  ∀ r k N : ℕ,
    ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k))
      = 1 / ((a r : ℚ) + a (r + k))
        + (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1)))

/-- The infinite sum with a shift r (not in the entry): for k >= 1 and r >= 0 the partial sums of
Sum_{n>=1} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k)) tend to 1/(a(r) + a(r+k)). -/
def InfiniteSum : Prop :=
  ∀ r k : ℕ, 1 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k)))
      Filter.atTop (nhds (1 / ((a r : ℚ) + a (r + k))))

end A057081

end Statements
