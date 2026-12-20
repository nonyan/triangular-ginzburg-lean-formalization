module

public import TriangularGinzburg.Numeric.Hilbert
public import TriangularGinzburg.DG.Path
import Mathlib.Tactic.Ring

/-! Scalar elimination of the first-arrow recurrences in Proposition 2.5. -/
public section
namespace TriangularGinzburg

private theorem eliminate (a b c : ℤ) (X Y Z : ℕ → ℤ)
    (hx : ∀ n, X (n+1) = a * Y n - c * Z n + X n)
    (hy : ∀ n, Y (n+1) = b * Z (n+1) - a * X (n+1) + Y n)
    (hz : ∀ n, Z (n+1) = c * X (n+1) - b * Y n + Z n) (n : ℕ) :
    let C := a^2 + b^2 + c^2 - a*b*c
    X (n+3) = -(C-3) * X (n+2) + (C-3) * X (n+1) + X n := by
  intro C
  let f (i : ℕ) := X (i+1) - (a * Y i - c * Z i + X i)
  let g (i : ℕ) := Y (i+1) - (b * Z (i+1) - a * X (i+1) + Y i)
  let k (i : ℕ) := Z (i+1) - (c * X (i+1) - b * Y i + Z i)
  have hf : ∀ i, f i = 0 := fun i => sub_eq_zero.mpr (hx i)
  have hg : ∀ i, g i = 0 := fun i => sub_eq_zero.mpr (hy i)
  have hk : ∀ i, k i = 0 := fun i => sub_eq_zero.mpr (hz i)
  apply sub_eq_zero.mp
  calc
    _ = f (n+2) + (b^2-2)*f (n+1) + f n + a*g (n+1) + (b*c-a)*g n +
        (a*b-c)*k (n+1) + c*k n := by
          dsimp [f, g, k, C]
          ring
    _ = 0 := by simp [hf, hg, hk]

private theorem scalar_prefix (a b c : ℤ) (U V W : ℕ → ℤ) (h0 : U 0 = 1)
    (hu : ∀ m, U (m+1) = a * V m - (if 1 ≤ m then c * W (m-1) else 0) +
      (if 2 ≤ m then U (m-2) else 0))
    (hv : ∀ m, V (m+1) = b * W m - (if 1 ≤ m then a * U (m-1) else 0) +
      (if 2 ≤ m then V (m-2) else 0))
    (hw : ∀ m, W (m+1) = c * U m - (if 1 ≤ m then b * V (m-1) else 0) +
      (if 2 ≤ m then W (m-2) else 0)) :
    DiagonalPrefix (a^2+b^2+c^2-a*b*c) b (fun n => U (3*n)) := by
  let X := fun n => U (3*n)
  let Y := fun n => V (3*n+2)
  let Z := fun n => W (3*n+1)
  have hx : ∀ n, X (n+1) = a * Y n - c * Z n + X n := by
    intro n
    simpa [X, Y, Z, Nat.mul_succ] using hu (3*n+2)
  have hy : ∀ n, Y (n+1) = b * Z (n+1) - a * X (n+1) + Y n := by
    intro n
    simpa [X, Y, Z, Nat.mul_succ] using hv (3*n+4)
  have hz : ∀ n, Z (n+1) = c * X (n+1) - b * Y n + Z n := by
    intro n
    simpa [X, Y, Z, Nat.mul_succ] using hw (3*n+3)
  have hz0 : Z 0 = c * X 0 := by simpa [X, Z] using hw 0
  have hy0 : Y 0 = b * Z 0 - a * X 0 := by simpa [X, Y, Z] using hv 1
  have hx0 : X 0 = 1 := h0
  have step := eliminate a b c X Y Z hx hy hz
  change DiagonalPrefix _ _ X
  refine ⟨hx0, ?_, ?_, step 0, step 1⟩
  · rw [hx 0, hy0, hz0, hx0]
    ring
  · rw [hx 1, hy 0, hz 0, hx 0, hy0, hz0, hx0]
    ring

open DG DG.Vertex

/-- Diagonal entries through weight 12, in vertex order A, B, C. -/
theorem diagonal_prefix (q : ArrowCounts) (H : Vertex → Vertex → ℕ → ℤ)
    (h0 : ∀ u v, H u v 0 = if u = v then 1 else 0)
    (hA : ∀ v m, H A v (m+1) = q.a * H B v m - (if 1 ≤ m then q.c * H C v (m-1) else 0) +
      (if 2 ≤ m then H A v (m-2) else 0))
    (hB : ∀ v m, H B v (m+1) = q.b * H C v m - (if 1 ≤ m then q.a * H A v (m-1) else 0) +
      (if 2 ≤ m then H B v (m-2) else 0))
    (hC : ∀ v m, H C v (m+1) = q.c * H A v m - (if 1 ≤ m then q.b * H B v (m-1) else 0) +
      (if 2 ≤ m then H C v (m-2) else 0)) :
    DiagonalPrefix (markov q) q.b (fun n => H A A (3*n)) ∧
    DiagonalPrefix (markov q) q.c (fun n => H B B (3*n)) ∧
    DiagonalPrefix (markov q) q.a (fun n => H C C (3*n)) := by
  refine ⟨scalar_prefix q.a q.b q.c (H A A) (H B A) (H C A) (by simp [h0])
    (hA A) (hB A) (hC A), ?_, ?_⟩
  · rw [show markov q = (q.b : ℤ)^2 + q.c^2 + q.a^2 - q.b*q.c*q.a by unfold markov; ring]
    exact scalar_prefix q.b q.c q.a (H B B) (H C B) (H A B) (by simp [h0])
      (hB B) (hC B) (hA B)
  · rw [show markov q = (q.c : ℤ)^2 + q.a^2 + q.b^2 - q.c*q.a*q.b by unfold markov; ring]
    exact scalar_prefix q.c q.a q.b (H C C) (H A C) (H B C) (by simp [h0])
      (hC C) (hA C) (hB C)

end TriangularGinzburg
