module

public import TriangularGinzburg.DG.Two
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

@[expose] public section
namespace TriangularGinzburg
open Matrix Mutation

variable {K : Type*} [CommRing K]

private theorem minors (A B : Two.Mat K) (r : K) (hm : B * adjugate A = r • (1 : Two.Mat K))
    (hn : adjugate A * B = r • (1 : Two.Mat K)) (i k l m : Fin 2) :
    B i k * A l m = A i k * B l m := by
  have m00 := congrArg (fun X : Two.Mat K => X 0 0) hm
  have m01 := congrArg (fun X : Two.Mat K => X 0 1) hm
  have m10 := congrArg (fun X : Two.Mat K => X 1 0) hm
  have m11 := congrArg (fun X : Two.Mat K => X 1 1) hm
  have n00 := congrArg (fun X : Two.Mat K => X 0 0) hn
  have n01 := congrArg (fun X : Two.Mat K => X 0 1) hn
  have n10 := congrArg (fun X : Two.Mat K => X 1 0) hn
  have n11 := congrArg (fun X : Two.Mat K => X 1 1) hn
  simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    at m00 m01 m10 m11 n00 n01 n10 n11
  have two (x : Fin 2) : x = 0 ∨ x = 1 := by omega
  rcases two i with rfl|rfl <;> rcases two k with rfl|rfl <;>
    rcases two l with rfl|rfl <;> rcases two m with rfl|rfl
  · ring
  · linear_combination -m01
  · linear_combination -n10
  · linear_combination m00 - n11
  · linear_combination -(-m01)
  · ring
  · linear_combination n00 - m00
  · linear_combination n01
  · linear_combination -(-n10)
  · linear_combination -(n00 - m00)
  · ring
  · linear_combination m10
  · linear_combination -(m00 - n11)
  · linear_combination -(n01)
  · linear_combination -(m10)
  · ring

theorem no222 [Nontrivial K] (W : Potential ⟨2,2,2⟩ K) : ¬ GinzburgRegular W := by
  intro h
  let A : Two.Mat K := Matrix.of fun i k => W i 0 k
  let B : Two.Mat K := Matrix.of fun i k => W i 1 k
  obtain ⟨r,hm,hn⟩ := scalar222 W h (B * adjugate A) (adjugate A * B) (by
    intro j
    fin_cases j
    · change B * adjugate A * A = A * (adjugate A * B)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, adjugate_mul, mul_adjugate,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    · exact Matrix.mul_assoc _ _ _)
  have inj := h.injective_y
  have kill (i k : Fin 2) : (![B i k, -A i k] : Fin 2 → K) = 0 := by
    apply inj
    rw [map_zero]
    ext ⟨m,l⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      flatten, Matrix.of_apply, Pi.zero_apply]
    change A l m * B i k + B l m * -A i k = 0
    rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero, mul_comm, minors A B r hm hn, mul_comm]
  have zero (i k : Fin 2) : W i 0 k = 0 := by
    have hz := congrFun (kill i k) 1
    change -W i 0 k = 0 at hz
    exact neg_eq_zero.mp hz
  have bad : (![1,0] : Fin 2 → K) = 0 := by
    apply inj
    ext ⟨k,i⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      flatten, zero]
  exact one_ne_zero (congrFun bad 0 : (1 : K) = 0)

end TriangularGinzburg
