module

public import TriangularGinzburg.DG.Tensor
public import TriangularGinzburg.DG.Concise
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! Endpointwise Euler characteristic of the actual weighted Ginzburg complex. -/

public section

namespace TriangularGinzburg.DG
open LinearMap Module

variable {q : ArrowCounts} {K : Type*} [Field K] {W : Potential q K}

theorem exact_D (h : GinzburgRegular W) (u v : Vertex) (m n : ℕ) :
    Function.Exact (D K W u v m (n+1)) (D K W u v m n) := by
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (diff W u v m (n+1)) (diff W u v m n) _ _
    (coord K q u v m (n+2)).toLinearMap (coord K q u v m (n+1)).toLinearMap
    (coord K q u v m n).toLinearMap _ _
    (coord K q u v m (n+2)).surjective (coord K q u v m (n+1)).bijective
    (coord K q u v m n).injective).mp
  · exact (regular_iff_exact W).mp h u v m n
  all_goals
    apply LinearMap.ext
    intro x
    simp [D]

theorem finrank_P (K : Type*) [Field K] (q : ArrowCounts) (u v : Vertex) (m n : ℕ) :
    finrank K (P K q u v m n) = Nat.card (PathIndex q u v m (-(n : ℤ))) :=
  (coord K q u v m n).symm.finrank_eq.trans
    (Module.finrank_eq_nat_card_basis (pathBasis K q u v m (-(n : ℤ))))

theorem euler_partial (h : GinzburgRegular W) (u v : Vertex) (m t : ℕ) :
    ∑ n ∈ Finset.range (t+1), (-1:ℤ)^n * (Nat.card (PathIndex q u v m (-(n:ℤ))) : ℤ) =
      (finrank K (H0corner K W u v m) : ℤ) +
        (-1:ℤ)^t * (finrank K (range (D K W u v m t)) : ℤ) := by
  induction t with
  | zero =>
    have eq := (range (D K W u v m 0)).finrank_quotient_add_finrank
    rw [finrank_P] at eq
    simpa [H0corner] using congrArg (Nat.cast : ℕ → ℤ) eq.symm
  | succ t ih =>
    have eq := (D K W u v m t).finrank_range_add_finrank_ker
    rw [(exact_D h u v m t).linearMap_ker_eq, finrank_P] at eq
    rw [Finset.sum_range_succ, ih, ← eq, Nat.cast_add (finrank K (range (D K W u v m t))) _, pow_succ]
    ring

theorem euler_eq_finrank (h : GinzburgRegular W) (u v : Vertex) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), (-1:ℤ)^n * (Nat.card (PathIndex q u v m (-(n:ℤ))) : ℤ) =
      (finrank K (H0corner K W u v m) : ℤ) := by
  have empty : IsEmpty (PathIndex q u v m (-((m+1:ℕ):ℤ))) := by
    constructor
    rintro ⟨p,hp,hd⟩
    have := weight_degree_bound p
    omega
  have eq := (D K W u v m m).finrank_range_add_finrank_ker
  rw [finrank_P, Nat.card_eq_zero.mpr (Or.inl empty)] at eq
  have hz : finrank K (range (D K W u v m m)) = 0 := by omega
  simp only [euler_partial h, hz, Nat.cast_zero, mul_zero, add_zero]

theorem euler_nonneg (h : GinzburgRegular W) (u v : Vertex) (m : ℕ) :
    0 ≤ ∑ n ∈ Finset.range (m+1), (-1:ℤ)^n * (Nat.card (PathIndex q u v m (-(n:ℤ))) : ℤ) := by
  rw [euler_eq_finrank h]
  exact Int.natCast_nonneg _

end TriangularGinzburg.DG
