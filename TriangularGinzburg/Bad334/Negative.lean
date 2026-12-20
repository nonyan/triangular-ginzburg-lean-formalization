module

public import TriangularGinzburg.Bad334.Corner

@[expose] public section
noncomputable section
namespace TriangularGinzburg
open Module LinearMap

namespace DG
variable {K : Type*} [Field K] {q : ArrowCounts}

/-- Bound from the three generator bidegrees, including the degree −2 loop. -/
theorem Path.cost_bound {u v : Vertex} (p : Path q u v) :
    -(3 * p.degree) ≤ 2 * (p.weight : ℤ) := by
  induction p with
  | nil => simp [Path.weight, Path.degree]
  | cons g p ih =>
    have h : g.cost ≤ 2 := by cases g <;> simp [Arrow.cost]
    rw [Path.weight, Path.degree]
    omega

theorem D_range_le_ker (W : Potential q K) (u v : Vertex) (m n : ℕ) :
    range (D K W u v m (n+1)) ≤ ker (D K W u v m n) := by
  rintro _ ⟨x,rfl⟩
  rw [mem_ker]
  have h := LinearMap.congr_fun (diff_sq W u v m n) ((coord K q u v m (n+2)).symm x)
  simp only [comp_apply, zero_apply] at h
  simp only [D, comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, h, map_zero]

/-- Actual cohomology at degree −(n+1), fixed weight and pair of vertices. -/
abbrev HnegCorner (W : Potential q K) (u v : Vertex) (m n : ℕ) :=
  ↥(ker (D K W u v m n)) ⧸
    (range (D K W u v m (n+1))).comap (ker (D K W u v m n)).subtype

theorem HnegCorner_finrank (W : Potential q K) (u v : Vertex) (m n : ℕ) :
    finrank K (HnegCorner W u v m n) + finrank K (range (D K W u v m (n+1))) =
      finrank K (ker (D K W u v m n)) := by
  have h := ((range (D K W u v m (n+1))).comap (ker (D K W u v m n)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (D_range_le_ker W u v m n)).finrank_eq] at h
  exact h

end DG

namespace Bad334
open DG
variable {K : Type*} [Field K] {W : Potential counts K}

theorem four_terms (K : Type*) [Field K] :
    (finrank K (P K counts .A .C 5 0) : ℤ) - finrank K (P K counts .A .C 5 1) +
      finrank K (P K counts .A .C 5 2) - finrank K (P K counts .A .C 5 3) = 29 := by
  have hz (n : ℕ) (hn : 3 < n) : Nat.card (PathIndex counts .A .C 5 (-(n:ℤ))) = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    constructor
    rintro ⟨p,hp,hd⟩
    have := p.cost_bound
    omega
  have he := signed_paths
  rw [H_euler] at he
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz 4 (by decide), hz 5 (by decide)] at he
  simp only [finrank_P]
  norm_num at he ⊢
  omega

theorem negative_334 (h : 30 ≤ finrank K (H0corner K W .A .C 5))
    (inj : Function.Injective (D K W .A .C 5 2)) :
    1 ≤ finrank K (HnegCorner W .A .C 5 0) := by
  have h₀ := (range (D K W .A .C 5 0)).finrank_quotient_add_finrank
  have h₁ := (D K W .A .C 5 0).finrank_range_add_finrank_ker
  have h₂ := (D K W .A .C 5 1).finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono (D_range_le_ker W .A .C 5 1)
  rw [finrank_range_of_inj inj] at h₃
  have he := four_terms K
  have hd := HnegCorner_finrank W .A .C 5 0
  unfold H0corner at h
  simp only [Nat.reduceAdd] at h₁ h₂ h₃ hd
  omega

end Bad334
end TriangularGinzburg
