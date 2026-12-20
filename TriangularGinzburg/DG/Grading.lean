module

public import TriangularGinzburg.DG.Path

@[expose] public section
noncomputable section

namespace TriangularGinzburg
namespace DG

variable {q : ArrowCounts} {u v w : Vertex} {m : ℕ} {n : ℤ} {R : Type*} [CommRing R]

theorem basis_mem (p : Path q u v) (hw : p.weight = m) (hd : p.degree = n) :
    basis p ∈ piece q R u v m n :=
  Submodule.subset_span ⟨p, ⟨hw, hd⟩, rfl⟩

theorem on_piece {M : Type*} [AddCommGroup M] [Module R M]
    (f : Chains q R u v →ₗ[R] M) (s : Submodule R M)
    (h : ∀ p : Path q u v, p.weight = m → p.degree = n → f (basis p) ∈ s)
    {a : Chains q R u v} (ha : a ∈ piece q R u v m n) : f a ∈ s := by
  suffices piece q R u v m n ≤ s.comap f from this ha
  apply Submodule.span_le.mpr
  rintro _ ⟨p, ⟨hw, hd⟩, rfl⟩
  exact h p hw hd

theorem left_mem (g : Arrow q u v) {a : Chains q R v w} (ha : a ∈ piece q R v w m n) :
    left g a ∈ piece q R u w (g.cost + 1 + m) (-(g.cost : ℤ) + n) := by
  refine on_piece _ _ ?_ ha
  intro p hw hd
  rw [left_basis]
  exact basis_mem _ (by rw [Path.weight, hw]) (by rw [Path.degree, hd])

theorem delta_basis_mem (W : Potential q R) (g : Arrow q u v) (p : Path q v w) :
    delta W g (basis p) ∈ piece q R u w (g.cost + 1 + p.weight)
      (-(g.cost : ℤ) + p.degree + 1) := by
  cases g
  case' t => cases u
  all_goals
    simp only [delta, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, left_basis]
    repeat' first
      | exact Submodule.zero_mem _
      | apply Submodule.sub_mem
      | apply Submodule.sum_mem; intro _ _
      | apply Submodule.smul_mem
      | apply basis_mem <;> simp [Path.weight, Path.degree, Arrow.cost] <;> omega

theorem dPath_mem (W : Potential q R) (p : Path q u v) :
    dPath W p ∈ piece q R u v p.weight (p.degree + 1) := by
  induction p with
  | nil => rw [dPath]; exact Submodule.zero_mem _
  | cons g p ih =>
    rw [dPath, Path.weight, Path.degree]
    refine Submodule.add_mem _ (delta_basis_mem W g p) (Submodule.smul_mem _ _ ?_)
    rw [add_assoc (-(g.cost : ℤ))]
    exact left_mem g ih

theorem d_mem (W : Potential q R) {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    d W a ∈ piece q R u v m (n + 1) := by
  refine on_piece _ _ ?_ ha
  rintro p rfl rfl
  rw [d_basis]
  exact dPath_mem W p

end DG

open DG

/-- Every negative cycle of fixed weight and endpoints is a boundary in that component. -/
def GinzburgRegular {q : ArrowCounts} {R : Type*} [CommRing R] (W : Potential q R) : Prop :=
  ∀ (u v : Vertex) (m : ℕ) (n : ℤ), n < 0 →
    ∀ a ∈ piece q R u v m n, d W a = 0 →
      ∃ b ∈ piece q R u v m (n - 1), d W b = a

end TriangularGinzburg
