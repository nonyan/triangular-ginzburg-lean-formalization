module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The finite-window argument of §8.2, step 4.
The transition counts and the initial 45 comparisons are separate inputs. -/
public section

namespace TriangularGinzburg.Certificate

open Module Polynomial Matrix

section Linear
variable {S U V : Type*} [AddCommGroup S] [AddCommGroup U] [AddCommGroup V]
    [Module.Free ℤ S] [Module.Finite ℤ S] [Module.Free ℤ U] [Module.Finite ℤ U]

/-- Vanishing of the first rank-many outputs forces vanishing forever, even for
a rank-zero state module. The output module need not be free. -/
theorem zero_output (T : End ℤ S) (x : S) (f : S →ₗ[ℤ] V)
    (h : ∀ n < finrank ℤ S, f ((T ^ n) x) = 0) (n : ℕ) : f ((T ^ n) x) = 0 := by
  rw [T.pow_eq_aeval_mod_charpoly n, as_sum_support_C_mul_X_pow (X ^ n %ₘ T.charpoly), map_sum,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hl := lt_of_le_of_lt (le_degree_of_mem_supp i hi)
    (degree_modByMonic_lt (X ^ n) T.charpoly_monic)
  rw [degree_eq_natDegree T.charpoly_monic.ne_zero, T.charpoly_natDegree] at hl
  have hiDim : i < finrank ℤ S := WithBot.coe_lt_coe.mp hl
  rw [map_mul, aeval_C, map_pow, aeval_X, End.mul_apply, algebraMap_end_apply,
    map_smul, h i hiDim, smul_zero]

/-- Compare two linear evolutions by taking their direct sum and the difference
of their outputs. Time zero is included in the finite comparison. -/
theorem finite_automaton_identity (T : End ℤ S) (R : End ℤ U)
    (x : ℕ → S) (y : ℕ → U) (f : S →ₗ[ℤ] V) (g : U →ₗ[ℤ] V)
    (hx : ∀ n, x (n+1) = T (x n)) (hy : ∀ n, y (n+1) = R (y n))
    (h : ∀ n < finrank ℤ S + finrank ℤ U, f (x n) = g (y n)) (n : ℕ) :
    f (x n) = g (y n) := by
  let L : End ℤ (S × U) := T.prodMap R
  let F := f.coprod (-g)
  have state (m : ℕ) : (L ^ m) (x 0, y 0) = (x m, y m) := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ', End.mul_apply, ih, hx m, hy m]
      rfl
  have output (m : ℕ) : F ((L ^ m) (x 0, y 0)) = 0 ↔ f (x m) = g (y m) := by
    rw [state, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  apply (output n).mp
  refine zero_output L (x 0, y 0) F ?_ n
  rw [finrank_prod]
  exact fun i hi => (output i).mpr (h i hi)

end Linear

private abbrev Row := Fin 3 → ℤ
private abbrev History := Row × Row × Row

/-- The length-three memory for a row of the inverse Hilbert denominator. -/
private def shift (M : Matrix (Fin 3) (Fin 3) ℤ) : End ℤ History where
  toFun z := (M.vecMulLinear z.1 - Mᵀ.vecMulLinear z.2.1 + z.2.2, z.1, z.2.1)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
      smul_sub, Prod.smul_mk]

/-- Step 4 of the verifier for 346. Agreement for all nine entries at lengths
0 through 44 implies agreement at every length, with the prescribed recurrence. -/
theorem automaton_346 (S : Matrix (Fin 3) (Fin 36) ℤ)
    (T : Matrix (Fin 36) (Fin 36) ℤ) (B : Matrix (Fin 36) (Fin 3) ℤ)
    (M : Matrix (Fin 3) (Fin 3) ℤ) (H : ℕ → Matrix (Fin 3) (Fin 3) ℤ)
    (recurrence : ∀ n, H (n+1) = H n * M -
      (if 1 ≤ n then H (n-1) else 0) * Mᵀ + (if 2 ≤ n then H (n-2) else 0))
    (h : ∀ n < 45, S * T ^ n * B = H n) (n : ℕ) : S * T ^ n * B = H n := by
  ext i j
  let x := fun m : ℕ => (S * T ^ m).row i
  let y := fun m : ℕ => ((H m).row i, (if 1 ≤ m then H (m-1) else 0).row i,
    (if 2 ≤ m then H (m-2) else 0).row i)
  have hx (m : ℕ) : x (m+1) = T.vecMulLinear (x m) := by
    dsimp only [x]
    rw [pow_succ, ← Matrix.mul_assoc, row_mul_eq_vecMul_row]
    rfl
  have hy (m : ℕ) : y (m+1) = shift M (y m) := by
    dsimp only [y]
    simp only [recurrence m, Nat.add_sub_cancel,
      Nat.succ_le_succ_iff, show m+1-2 = m-1 by omega]
    rfl
  have first (m : ℕ) (hm : m < finrank ℤ (Fin 36 → ℤ) + finrank ℤ History) :
      B.vecMulLinear (x m) = LinearMap.fst ℤ Row (Row × Row) (y m) := by
    simp only [History, Row, finrank_prod, finrank_pi, Fintype.card_fin] at hm
    exact congrArg (fun A => Matrix.row A i) (h m hm)
  exact congrFun (finite_automaton_identity _ _ _ _ _ _ hx hy first n) j

end TriangularGinzburg.Certificate
