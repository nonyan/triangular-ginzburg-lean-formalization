module

public import TriangularGinzburg.DG.Weight
import Mathlib.Tactic.Ring

/-! The final exactness test when all cohomology below degree -1 vanishes. -/

public section
namespace TriangularGinzburg.DG
open LinearMap Module

variable {q : ArrowCounts} {K : Type*} [Field K] {W : Potential q K}

theorem exact_diff_iff_D (W : Potential q K) (u v : Vertex) (m n : ℕ) :
    Function.Exact (diff W u v m (n+1)) (diff W u v m n) ↔
      Function.Exact (D K W u v m (n+1)) (D K W u v m n) := by
  apply LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    (coord K q u v m (n+2)).toLinearMap (coord K q u v m (n+1)).toLinearMap
    (coord K q u v m n).toLinearMap _ _
    (coord K q u v m (n+2)).surjective (coord K q u v m (n+1)).bijective
    (coord K q u v m n).injective
  all_goals
    apply LinearMap.ext
    intro x
    simp [D]

theorem D_squared (W : Potential q K) (u v : Vertex) (m n : ℕ) :
    (D K W u v m n).comp (D K W u v m (n+1)) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← LinearMap.comp_apply (diff W u v m n), diff_sq, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

private theorem first_partial (u v : Vertex) (m : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → Function.Exact (diff W u v m (n+1)) (diff W u v m n))
    (t : ℕ) :
    ∑ n ∈ Finset.range (t+2), (-1:ℤ)^n * (Nat.card (PathIndex q u v m (-(n:ℤ))) : ℤ) =
      (finrank K (H0corner K W u v m) : ℤ) - finrank K (ker (D K W u v m 0)) +
        finrank K (range (D K W u v m 1)) +
        (-1:ℤ)^(t+1) * (finrank K (range (D K W u v m (t+1))) : ℤ) := by
  induction t with
  | zero =>
    have e0 := (range (D K W u v m 0)).finrank_quotient_add_finrank
    have e1 := (D K W u v m 0).finrank_range_add_finrank_ker
    rw [finrank_P] at e0 e1
    unfold H0corner
    simp only [Nat.zero_add] at e1
    have er : finrank K (range (D K W u v m (0+1))) = finrank K (range (D K W u v m 1)) := rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      one_mul, neg_mul, zero_add]
    omega
  | succ t ih =>
    have ex := (exact_diff_iff_D W u v m (t+1)).mp (h (t+1) (by omega))
    have eq := (D K W u v m (t+1)).finrank_range_add_finrank_ker
    rw [ex.linearMap_ker_eq, finrank_P] at eq
    rw [Finset.sum_range_succ, ih, ← eq, Nat.cast_add (finrank K (range (D K W u v m (t+1)))) _]
    ring

theorem exact_first_of_euler (u v : Vertex) (m : ℕ)
    (hd : (finrank K (H0corner K W u v m) : ℤ) = H q u v m)
    (h : ∀ n : ℕ, 1 ≤ n → Function.Exact (diff W u v m (n+1)) (diff W u v m n)) :
    Function.Exact (diff W u v m 1) (diff W u v m 0) := by
  have noPath (n : ℕ) (hn : m < n) : Nat.card (PathIndex q u v m (-(n : ℤ))) = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    constructor
    rintro ⟨p,hp,hd⟩
    have := weight_degree_bound p
    omega
  have eq := (D K W u v m (m+1)).finrank_range_add_finrank_ker
  rw [finrank_P, noPath (m+2) (by omega)] at eq
  have hz : finrank K (range (D K W u v m (m+1))) = 0 := by omega
  have he := first_partial u v m h m
  rw [Finset.sum_range_succ, ← H_euler, noPath (m+1) (by omega), hz] at he
  simp only [Nat.cast_zero, mul_zero, add_zero] at he
  rw [exact_diff_iff_D, LinearMap.exact_iff]
  exact (Submodule.eq_of_le_of_finrank_eq (range_le_ker_iff.mpr (D_squared W u v m 0))
    (by
      change finrank K (range (D K W u v m 1)) = finrank K (ker (D K W u v m 0))
      omega)).symm

theorem regular_iff_euler_and_higher (W : Potential q K) :
    GinzburgRegular W ↔ ∀ u v m,
      (finrank K (H0corner K W u v m) : ℤ) = H q u v m ∧
      ∀ n : ℕ, 1 ≤ n → Function.Exact (diff W u v m (n+1)) (diff W u v m n) := by
  constructor
  · intro h u v m
    exact ⟨(H_eq_finrank h u v m).symm, fun n _ => (regular_iff_exact _).mp h u v m n⟩
  · intro h
    apply (regular_iff_exact _).mpr
    intro u v m n
    obtain ⟨hd, he⟩ := h u v m
    cases n with
    | zero => exact exact_first_of_euler u v m hd he
    | succ n => exact he _ (by omega)

end TriangularGinzburg.DG
