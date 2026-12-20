module

public import TriangularGinzburg.DG.First
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The matrix of signed path counts is the two-sided inverse of the Euler denominator
`D(t) = I - M t + Mᵀ t² - I t³`. The first-arrow recurrences give `D·H = I`; any sequence
with `R·D = I` (for instance a normal-word count obtained from a last-arrow recurrence)
therefore coincides with `H`. -/

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Vertex

/-- Two-sided inverse uniqueness for convolution in a (noncommutative) ring. -/
theorem conv_unique {A : Type*} [Ring A] (R L d : ℕ → A)
    (hR : ∀ n, ∑ p ∈ Finset.antidiagonal n, R p.1 * d p.2 = if n = 0 then 1 else 0)
    (hL : ∀ n, ∑ p ∈ Finset.antidiagonal n, d p.1 * L p.2 = if n = 0 then 1 else 0) :
    R = L := by
  have h1 : PowerSeries.mk R * PowerSeries.mk d = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk]
    rw [hR]
  have h2 : PowerSeries.mk d * PowerSeries.mk L = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk]
    rw [hL]
  have : PowerSeries.mk R = PowerSeries.mk L := by
    calc PowerSeries.mk R = PowerSeries.mk R * (PowerSeries.mk d * PowerSeries.mk L) := by
          rw [h2, mul_one]
      _ = PowerSeries.mk L := by rw [← mul_assoc, h1, one_mul]
  funext n
  have := congrArg (PowerSeries.coeff n) this
  simpa using this

section Support

variable {A : Type*} [Ring A]

theorem sum_anti_tail (f d : ℕ → A) (hd : ∀ k, 4 ≤ k → d k = 0) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, f p.1 * d (p.2 + 3) = f n * d 3 := by
  rw [Finset.sum_eq_single (n, 0)]
  · rintro ⟨i, j⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    have : j ≠ 0 := by
      rintro rfl
      exact hne (by simp at hp; simp [hp])
    rw [hd (j + 3) (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

theorem sum_anti_head (f d : ℕ → A) (hd : ∀ k, 4 ≤ k → d k = 0) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, d (p.1 + 3) * f p.2 = d 3 * f n := by
  rw [Finset.sum_eq_single (0, n)]
  · rintro ⟨i, j⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    have : i ≠ 0 := by
      rintro rfl
      exact hne (by simp at hp; simp [hp])
    rw [hd (i + 3) (by omega), zero_mul]
  · intro h; exact absurd (by simp) h

theorem sum_anti_right_succ3 (f d : ℕ → A) (hd : ∀ k, 4 ≤ k → d k = 0) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal (n + 3), f p.1 * d p.2 =
      f (n + 3) * d 0 + f (n + 2) * d 1 + f (n + 1) * d 2 + f n * d 3 := by
  rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [sum_anti_tail f d hd n]
  abel

theorem sum_anti_left_succ3 (f d : ℕ → A) (hd : ∀ k, 4 ≤ k → d k = 0) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal (n + 3), d p.1 * f p.2 =
      d 0 * f (n + 3) + d 1 * f (n + 2) + d 2 * f (n + 1) + d 3 * f n := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [sum_anti_head f d hd n]
  abel

end Support

/-- Adjacency matrix of `Q(a,b,c)` in the vertex order `A,B,C`. -/
def adj (q : ArrowCounts) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, (q.a : ℤ), 0; 0, 0, (q.b : ℤ); (q.c : ℤ), 0, 0]

def vtx : Fin 3 → Vertex := ![A, B, Vertex.C]

/-- The matrix of signed path counts at weight `m`. -/
def Hmat (q : ArrowCounts) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => H q (vtx i) (vtx j) m

/-- Coefficients of `D(t) = I - M t + Mᵀ t² - I t³`. -/
def eulerDen (q : ArrowCounts) : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 1
  | 1 => -adj q
  | 2 => (adj q).transpose
  | 3 => -1
  | _ => 0

theorem eulerDen_zero (q : ArrowCounts) : ∀ k, 4 ≤ k → eulerDen q k = 0 := by
  intro k hk
  match k, hk with
  | k + 4, _ => rfl

theorem Hmat_zero (q : ArrowCounts) : Hmat q 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hmat, vtx, H_zero]

/-- The first-arrow recurrences: `D·H = I`. -/
theorem den_mul_Hmat (q : ArrowCounts) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, eulerDen q p.1 * Hmat q p.2 = if n = 0 then 1 else 0 := by
  have hrec : ∀ (m : ℕ) (j : Fin 3),
      Hmat q (m + 1) 0 j = q.a * Hmat q m 1 j -
        (if 1 ≤ m then q.c * Hmat q (m - 1) 2 j else 0) +
        (if 2 ≤ m then Hmat q (m - 2) 0 j else 0) ∧
      Hmat q (m + 1) 1 j = q.b * Hmat q m 2 j -
        (if 1 ≤ m then q.a * Hmat q (m - 1) 0 j else 0) +
        (if 2 ≤ m then Hmat q (m - 2) 1 j else 0) ∧
      Hmat q (m + 1) 2 j = q.c * Hmat q m 0 j -
        (if 1 ≤ m then q.b * Hmat q (m - 1) 1 j else 0) +
        (if 2 ≤ m then Hmat q (m - 2) 2 j else 0) := fun m j =>
    ⟨firstA q _ m, firstB q _ m, firstC q _ m⟩
  match n with
  | 0 => simp [eulerDen, Hmat_zero]
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    ext i j
    simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [eulerDen, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, adj, Hmat_zero,
        (hrec 0 _).1, (hrec 0 _).2.1, (hrec 0 _).2.2, Matrix.one_apply]
  | 2 =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    ext i j
    simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [eulerDen, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, adj, Hmat_zero,
        (hrec 1 _).1, (hrec 1 _).2.1, (hrec 1 _).2.2, (hrec 0 _).1, (hrec 0 _).2.1,
        (hrec 0 _).2.2, Matrix.one_apply, Matrix.vecMul, dotProduct] <;> ring
  | m + 3 =>
    rw [sum_anti_left_succ3 _ _ (eulerDen_zero q)]
    ext i j
    obtain ⟨hA, hB, hC⟩ := hrec (m + 2) j
    simp only [show m + 2 + 1 = m + 3 by rfl, show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega,
      ↓reduceIte, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hA hB hC
    simp only [show m + 3 ≠ 0 by omega, ↓reduceIte, Matrix.zero_apply]
    fin_cases i <;>
      simp [eulerDen, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, adj, hA, hB, hC,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct, add_comm 2 m] <;> ring

/-- A sequence satisfying the last-arrow (right) recurrence with the same initial values
equals the matrix of signed path counts. -/
theorem Hmat_eq_of_right {R : ℕ → Matrix (Fin 3) (Fin 3) ℤ} (q : ArrowCounts)
    (h0 : R 0 = 1) (h1 : R 1 = adj q) (h2 : R 2 = adj q * adj q - (adj q).transpose)
    (h3 : ∀ n, R (n + 3) = R (n + 2) * adj q - R (n + 1) * (adj q).transpose + R n) :
    R = Hmat q := by
  refine conv_unique R (Hmat q) (eulerDen q) ?_ (den_mul_Hmat q)
  intro n
  match n with
  | 0 => simp [eulerDen, h0]
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp [eulerDen, h0, h1]
  | 2 =>
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
    simp [eulerDen, h0, h1, h2]
  | m + 3 =>
    rw [sum_anti_right_succ3 _ _ (eulerDen_zero q), h3]
    simp [eulerDen]
    abel

end TriangularGinzburg.DG
