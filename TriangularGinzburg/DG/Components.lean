module

public import TriangularGinzburg.DG.Grading
public import Mathlib.Algebra.Exact.Basic

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG

/-- Homological index n corresponds to cohomological degree -n. -/
abbrev C (q : ArrowCounts) (R : Type*) [CommRing R] (u v : Vertex) (m n : ℕ) :=
  ↥(piece q R u v m (-(n : ℤ)))

variable {q : ArrowCounts} {R : Type*} [CommRing R]

/-- The restriction of the actual Ginzburg differential. -/
def diff (W : Potential q R) (u v : Vertex) (m n : ℕ) :
    C q R u v m (n+1) →ₗ[R] C q R u v m n :=
  ((d W).comp (piece q R u v m (-((n+1 : ℕ) : ℤ))).subtype).codRestrict _ (by
    intro x
    have h := d_mem W x.property
    rw [show -((n+1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at h
    exact h)

@[simp] theorem diff_val (W : Potential q R) (u v : Vertex) (m n : ℕ)
    (x : C q R u v m (n+1)) : (diff W u v m n x).val = d W x.val := rfl

theorem diff_sq (W : Potential q R) (u v : Vertex) (m n : ℕ) :
    (diff W u v m n).comp (diff W u v m (n+1)) = 0 := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (d_squared W x.val)

theorem regular_iff_exact (W : Potential q R) : GinzburgRegular W ↔
    ∀ u v m n, Function.Exact (diff W u v m (n+1)) (diff W u v m n) := by
  constructor
  · intro h u v m n a
    constructor
    · intro ha
      obtain ⟨b,hb,e⟩ := h u v m _ (by omega) a.val a.property (congrArg Subtype.val ha)
      rw [show -((n+1 : ℕ) : ℤ) - 1 = -((n+1+1 : ℕ) : ℤ) by omega] at hb
      exact ⟨⟨b,hb⟩,Subtype.ext e⟩
    · rintro ⟨b,rfl⟩
      exact DFunLike.congr_fun (diff_sq W u v m n) b
  · intro h u v m j hj a ha e
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -((n+1 : ℕ) : ℤ) := ⟨(-j-1).toNat, by omega⟩
    obtain ⟨b,hb⟩ := (h u v m n ⟨a,ha⟩).mp (Subtype.ext e)
    rw [show -((n+1 : ℕ) : ℤ) - 1 = -((n+1+1 : ℕ) : ℤ) by omega]
    exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

theorem Path.degree_nonpos {u v : Vertex} (p : Path q u v) : p.degree ≤ 0 := by
  induction p with
  | nil => exact le_rfl
  | cons g p ih => rw [Path.degree]; omega

theorem piece_eq_bot_of_pos (q : ArrowCounts) (R : Type*) [CommRing R] (u v : Vertex)
    (m : ℕ) {n : ℤ} (hn : 0 < n) : piece q R u v m n = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨p, ⟨_,rfl⟩, rfl⟩
  exact (not_lt.mpr p.degree_nonpos hn).elim

theorem d_zero_degree (W : Potential q R) {u v : Vertex} {m : ℕ} (x : C q R u v m 0) :
    d W x.val = 0 := by
  have h := d_mem W x.property
  rw [piece_eq_bot_of_pos _ _ _ _ _ (by decide)] at h
  exact h

end TriangularGinzburg.DG
