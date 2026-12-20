module

public import Mathlib.Data.Int.Basic

@[expose] public section

/-! Numerical interface only. Arithmetic takes place in `ℤ`, not truncated `ℕ`. -/
namespace TriangularGinzburg

/-- Edge multiplicities of `0 → 1 → 2 → 0`. -/
structure ArrowCounts where
  /-- Number of arrows from vertex `0` to vertex `1`. -/
  a : ℕ
  /-- Number of arrows from vertex `1` to vertex `2`. -/
  b : ℕ
  /-- Number of arrows from vertex `2` to vertex `0`. -/
  c : ℕ
  deriving DecidableEq, Repr

/-- Zero arrow counts are outside the source theorem. -/
def ArrowCounts.Positive (q : ArrowCounts) : Prop :=
  0 < q.a ∧ 0 < q.b ∧ 0 < q.c

/-- Integer-valued Markov invariant. -/
def markov (q : ArrowCounts) : ℤ :=
  (q.a : ℤ) ^ 2 + (q.b : ℤ) ^ 2 + (q.c : ℤ) ^ 2 -
    (q.a : ℤ) * (q.b : ℤ) * (q.c : ℤ)

/-- Purely numerical; this does not assert existence of a potential. -/
def NumericallyAdmissible (q : ArrowCounts) : Prop :=
  q.Positive ∧ markov q ≤ 0 ∧ markov q ≠ -2

/-- Sorted fundamental domain of the positive mutation action for nonpositive invariant. -/
def Reduced (q : ArrowCounts) : Prop :=
  3 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ q.c ∧ 2 * q.c ≤ q.a * q.b

end TriangularGinzburg
