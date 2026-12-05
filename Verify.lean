module

public import Statements
public import Solution
public import OeisA057081.Proof

/-!
# Verify

Proves the statements of `Statements.lean` from the proof module and from `Solution.lean`, proves
that the definitions of `Statements.lean` agree with the copies used there, and prints the axioms.
The definition `a` is recursive, so the copies are shown equal by induction.
-/

@[expose] public section

namespace Verify

/-! ## Bridges: `Statements` and the proof module (namespace `A057081`) -/

theorem a_aux (n : ℕ) :
    Statements.A057081.a n = A057081.a n ∧ Statements.A057081.a (n + 1) = A057081.a (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Statements.A057081.a, A057081.a]
    · show Statements.A057081.a 1 = A057081.a 1
      rw [Statements.A057081.a, A057081.a]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show Statements.A057081.a (n + 2) = A057081.a (n + 2)
    rw [Statements.A057081.a, A057081.a, ih.1, ih.2]

theorem a_eq : Statements.A057081.a = A057081.a :=
  funext fun n => (a_aux n).1

theorem s_eq : Statements.A057081.s = A057081.s := by
  funext k
  unfold Statements.A057081.s A057081.s
  rw [a_eq]

/-! ## Bridges: `Statements` and `Solution` (namespace `OeisA057081`) -/

theorem solution_a_aux (n : ℕ) :
    Statements.A057081.a n = OeisA057081.a n ∧ Statements.A057081.a (n + 1) = OeisA057081.a (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Statements.A057081.a, OeisA057081.a]
    · show Statements.A057081.a 1 = OeisA057081.a 1
      rw [Statements.A057081.a, OeisA057081.a]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show Statements.A057081.a (n + 2) = OeisA057081.a (n + 2)
    rw [Statements.A057081.a, OeisA057081.a, ih.1, ih.2]

theorem solution_a_eq : Statements.A057081.a = OeisA057081.a :=
  funext fun n => (solution_a_aux n).1

theorem solution_s_eq : Statements.A057081.s = OeisA057081.s := by
  funext k
  unfold Statements.A057081.s OeisA057081.s
  rw [solution_a_eq]

/-! ## The statements -/

theorem A057081_nameLine : Statements.A057081.NameLine := by
  unfold Statements.A057081.NameLine
  rw [a_eq]
  exact A057081.a_eq_chebyshev

theorem A057081_bala : Statements.A057081.Bala := by
  unfold Statements.A057081.Bala
  rw [s_eq, a_eq]
  exact A057081.bala

theorem A057081_finiteSum : Statements.A057081.FiniteSum := by
  unfold Statements.A057081.FiniteSum
  rw [s_eq, a_eq]
  exact A057081.finite_sum

theorem A057081_infiniteSum : Statements.A057081.InfiniteSum := by
  unfold Statements.A057081.InfiniteSum
  rw [s_eq, a_eq]
  exact A057081.infinite_sum

/-- The theorems of `Solution.lean` have the types recorded in `Statements.lean`. -/
theorem solution_finite_sum : Statements.A057081.FiniteSum := by
  unfold Statements.A057081.FiniteSum
  rw [solution_s_eq, solution_a_eq]
  exact OeisA057081.finite_sum

theorem solution_infinite_sum : Statements.A057081.InfiniteSum := by
  unfold Statements.A057081.InfiniteSum
  rw [solution_s_eq, solution_a_eq]
  exact OeisA057081.infinite_sum

end Verify

#print axioms Verify.A057081_nameLine
#print axioms Verify.A057081_bala
#print axioms Verify.A057081_finiteSum
#print axioms Verify.A057081_infiniteSum
#print axioms Verify.solution_finite_sum
#print axioms Verify.solution_infinite_sum
#print axioms OeisA057081.finite_sum
#print axioms OeisA057081.infinite_sum
