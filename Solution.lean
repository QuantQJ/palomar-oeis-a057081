module

public import Mathlib
public import OeisA057081.Proof

/-!
# An alternating series for OEIS A057081, with a shift

OEIS A057081 (https://oeis.org/A057081, by Wolfdieter Lang, Aug 04 2000; offset 0) has the name

> Even-indexed Chebyshev U-polynomials evaluated at sqrt(11)/2.

The sequence begins 1, 10, 89, 791, 7030 and satisfies a(n) = 9*a(n-1) - a(n-2). A formula line
of the entry reads:

> Conjecture: for k >= 1, Sum_{n >= 1} (-1)^(n+1)/(a(k*n) - s(k)/a(k*n)) = 1/(1 + a(k)) where
> s(k) = a(0) + a(1) + ... + a(k-1). - Peter Bala, Jun 08 2025

This file states two identities that contain that line as the case r = 0. With
s(k) = a(0) + ... + a(k-1) and the summand written a/(a^2 - s) (which is 1/(a - s/a)):

* `finite_sum`: for all r, k, N >= 0,
  Sum_{n=1..N} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k))
    = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1)));
* `infinite_sum`: for k >= 1 and r >= 0 the partial sums of
  Sum_{n>=1} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k)) tend to 1/(a(r) + a(r+k)).

For r = 0, a(0) = 1 gives the value 1/(1 + a(k)) of the entry. The sums are computed in the
rational numbers.

This file is `Challenge.lean` with the proofs filled in. The proofs are `A057081.finite_sum` and
`A057081.infinite_sum` of the module `OeisA057081.Proof`, which are stated for definitions with
the same text in the namespace `A057081`; the first steps of each proof below show that the two
copies of the sequence are equal.
-/

@[expose] public section

namespace OeisA057081

/-- A057081 (offset 0) by the recurrence of the entry's formula section,
a(n) = 9*a(n-1) - a(n-2), a(0) = 1, a(1) = 10. The values are 1, 10, 89, 791, 7030, ... The name
line of the entry is "Even-indexed Chebyshev U-polynomials evaluated at sqrt(11)/2"; `Verify.lean`
of this repository proves a(n) = U_{2n}(sqrt(11)/2) with Mathlib's Chebyshev polynomials of the
second kind. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | n + 2 => 9 * a (n + 1) - a n

/-- s(k) = a(0) + a(1) + ... + a(k-1), as in the entry; s(0) = 0. -/
def s (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, a i

/-- **Finite form with a shift r.** For all r, k, N >= 0,
Sum_{n=1..N} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k))
  = 1/(a(r) + a(r+k)) + (-1)^(N+1)/(a(r+k*N) + a(r+k*(N+1))),
an identity of rational numbers. The summand a/(a^2 - s) is the 1/(a - s/a) of the conjecture
of Peter Bala (Jun 08 2025) in OEIS A057081, which is the case r = 0, N -> infinity. The case
k = 0 is included: s(0) = 0 and the identity reads
Sum_{n=1..N} (-1)^(n+1)/a(r) = (1 + (-1)^(N+1))/(2*a(r)). -/
theorem finite_sum (r k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k))
      = 1 / ((a r : ℚ) + a (r + k))
        + (-1 : ℚ) ^ (N + 1) / ((a (r + k * N) : ℚ) + a (r + k * (N + 1))) := by
  have haux : ∀ n : ℕ, a n = _root_.A057081.a n ∧ a (n + 1) = _root_.A057081.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [a, _root_.A057081.a]
      · show a 1 = _root_.A057081.a 1
        rw [a, _root_.A057081.a]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show a (n + 2) = _root_.A057081.a (n + 2)
      rw [a, _root_.A057081.a, ih.1, ih.2]
  have ha : a = _root_.A057081.a := funext fun n => (haux n).1
  have hs : s = _root_.A057081.s := by
    funext j
    unfold s _root_.A057081.s
    rw [ha]
  rw [hs, ha]
  exact _root_.A057081.finite_sum r k N

/-- **The infinite sum with a shift r.** For k >= 1 and r >= 0 the partial sums of
Sum_{n>=1} (-1)^(n+1) * a(r+k*n)/(a(r+k*n)^2 - s(k)) tend to 1/(a(r) + a(r+k)), in ℚ with its
usual topology. For r = 0 this is the conjecture of Peter Bala (Jun 08 2025) in OEIS A057081,
"for k >= 1, Sum_{n >= 1} (-1)^(n+1)/(a(k*n) - s(k)/a(k*n)) = 1/(1 + a(k))". -/
theorem infinite_sum (r k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (n + 1) * ((a (r + k * n) : ℚ) / ((a (r + k * n) : ℚ) ^ 2 - s k)))
      Filter.atTop (nhds (1 / ((a r : ℚ) + a (r + k)))) := by
  have haux : ∀ n : ℕ, a n = _root_.A057081.a n ∧ a (n + 1) = _root_.A057081.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [a, _root_.A057081.a]
      · show a 1 = _root_.A057081.a 1
        rw [a, _root_.A057081.a]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show a (n + 2) = _root_.A057081.a (n + 2)
      rw [a, _root_.A057081.a, ih.1, ih.2]
  have ha : a = _root_.A057081.a := funext fun n => (haux n).1
  have hs : s = _root_.A057081.s := by
    funext j
    unfold s _root_.A057081.s
    rw [ha]
  rw [hs, ha]
  exact _root_.A057081.infinite_sum r k hk

end OeisA057081
