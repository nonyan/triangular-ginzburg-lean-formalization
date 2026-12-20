module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! Lifting a transverse rank-one zero along a formal line of 334 tensors. -/
public section
noncomputable section
namespace TriangularGinzburg.Bad334
open PowerSeries
variable {K : Type*} [Field K]

/-- Strong recursion on a sequence, passing the known prefix padded with zeroes. -/
private def seqVal {α : Type*} [Zero α] (u : α) (step : ℕ → (ℕ → α) → α) : ℕ → α
  | 0 => u
  | n+1 => step n (fun i => if _h : i ≤ n then seqVal u step i else 0)
  termination_by i => i

private theorem sequence_exists {α : Type*} [Zero α] (u : α) (step : ℕ → (ℕ → α) → α) :
    ∃ z : ℕ → α, z 0 = u ∧ ∀ n, z (n+1) = step n (fun i => if i ≤ n then z i else 0) := by
  exact ⟨seqVal u step, by rw [seqVal], fun n => by rw [seqVal]; simp⟩

private theorem mul_coeff_prefix (n : ℕ) (p q p' q' : PowerSeries K)
    (hp : ∀ i ≤ n, coeff i p' = coeff i p) (hq : ∀ i ≤ n, coeff i q' = coeff i q)
    (hp' : coeff (n+1) p' = 0) (hq' : coeff (n+1) q' = 0) :
    coeff (n+1) (p*q) = coeff (n+1) (p'*q') +
      (coeff (n+1) p * coeff 0 q + coeff 0 p * coeff (n+1) q) := by
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ (f := fun ij => coeff ij.1 p' * coeff ij.2 q')]
  cases n with
  | zero => simp [hp', hq']; ring
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.sum_antidiagonal_succ' (f := fun ij => coeff (ij.1 + 1) p' * coeff ij.2 q')]
    have eq : (∑ ij ∈ Finset.antidiagonal n, coeff (ij.1+1) p' * coeff (ij.2+1) q') =
        ∑ ij ∈ Finset.antidiagonal n, coeff (ij.1+1) p * coeff (ij.2+1) q := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      have h := Finset.mem_antidiagonal.mp hij
      rw [hp _ (by omega), hq _ (by omega)]
    rw [eq, hp', hq']
    ring

private theorem step_coeff (n : ℕ) (a b : K) (p q p' q' : PowerSeries K)
    (hp : ∀ i ≤ n, coeff i p' = coeff i p) (hq : ∀ i ≤ n, coeff i q' = coeff i q)
    (hp' : coeff (n+1) p' = 0) (hq' : coeff (n+1) q' = 0) :
    coeff (n+1) ((C a + X * C b) * p * q) =
      coeff (n+1) ((C a + X * C b) * p' * q') +
        a * (coeff (n+1) p * coeff 0 q + coeff 0 p * coeff (n+1) q) := by
  have eq : coeff n (p' * q') = coeff n (p*q) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h := Finset.mem_antidiagonal.mp hij
    rw [hp _ (by omega), hq _ (by omega)]
  simp only [mul_assoc, add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, eq,
    mul_coeff_prefix n p q p' q' hp hq hp' hq']
  ring

/-- A zero of four bilinear forms whose tangent map is onto lifts along any
one-parameter linear deformation. Neither field extension nor division by
integer factorials is needed. -/
theorem lift_334 (W₀ W : Fin 3 → Fin 3 → Fin 4 → K) (x y : Fin 3 → K)
    (hxy : ∀ k, ∑ i, ∑ j, W₀ i j k * x i * y j = 0)
    (hs : Function.Surjective (fun d : (Fin 3 → K) × (Fin 3 → K) =>
      fun k => ∑ i, ∑ j, W₀ i j k * (d.1 i * y j + x i * d.2 j))) :
    ∃ p q : Fin 3 → PowerSeries K,
      (∀ i, constantCoeff (p i) = x i) ∧ (∀ j, constantCoeff (q j) = y j) ∧
      ∀ k, ∑ i, ∑ j, (C (W₀ i j k) + X * C (W i j k)) * p i * q j = 0 := by
  let P := fun (z : ℕ → (Fin 3 → K) × (Fin 3 → K)) i => mk fun n => (z n).1 i
  let Q := fun (z : ℕ → (Fin 3 → K) × (Fin 3 → K)) j => mk fun n => (z n).2 j
  let T := fun i j k => C (W₀ i j k) + X * C (W i j k)
  let E := fun n z k => ∑ i, ∑ j, coeff (n+1) (T i j k * P z i * Q z j)
  obtain ⟨z, hz, hn⟩ := sequence_exists (x,y) (fun n w => (hs (-(E n w))).choose)
  refine ⟨P z, Q z, fun i => by simp [P, constantCoeff_mk, hz],
    fun j => by simp [Q, constantCoeff_mk, hz], fun k => ?_⟩
  apply PowerSeries.ext
  rintro (_ | n)
  · simpa [coeff_zero_eq_constantCoeff_apply, P, Q, constantCoeff_mk, hz] using hxy k
  let w := fun i => if i ≤ n then z i else 0
  have hd : (∑ i, ∑ j, W₀ i j k * ((z (n+1)).1 i * y j + x i * (z (n+1)).2 j)) =
      -E n w k := by
    rw [hn]
    exact congrFun (hs (-(E n w))).choose_spec k
  have eq (i j : Fin 3) : coeff (n+1) (T i j k * P z i * Q z j) =
      coeff (n+1) (T i j k * P w i * Q w j) +
        W₀ i j k * ((z (n+1)).1 i * y j + x i * (z (n+1)).2 j) := by
    have h := step_coeff n (W₀ i j k) (W i j k) (P z i) (Q z j) (P w i) (Q w j)
      (fun m hm => by simp [P, w, hm]) (fun m hm => by simp [Q, w, hm])
      (by simp [P, w]) (by simp [Q, w])
    simpa only [P, Q, T, coeff_mk, hz] using h
  change coeff (n+1) (∑ i, ∑ j, T i j k * P z i * Q z j) = _
  simp only [map_sum, eq, Finset.sum_add_distrib, hd, map_zero]
  exact add_neg_cancel _

end TriangularGinzburg.Bad334
