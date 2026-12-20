module

public import TriangularGinzburg.Mutation.Transfer2

/-! The opposite potentials of a mutation pair form a mutation pair.  The
statements at the target `B` for `U` follow by word reversal. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem Reverse Matrix

section Reindex
variable {R I J D I' : Type*} [CommRing R]
  [Fintype I] [Fintype J] [Fintype D] [Fintype I'] [DecidableEq I] [DecidableEq J]
  [DecidableEq D] [DecidableEq I']
  {M : Matrix I J R} {P : Matrix J I R} {Q : Matrix D I R} {S : Matrix I D R}

theorem Coordinates.reindex (h : Coordinates M P Q S) (e : I' ≃ I) :
    Coordinates (M.submatrix e id) (P.submatrix id e) (Q.submatrix id e) (S.submatrix e id) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, h1, submatrix_id_id]
  · rw [submatrix_mul_equiv, h2, submatrix_id_id]
  · rw [submatrix_mul_equiv, h3, submatrix_id_id]
  · rw [submatrix_mul_equiv, h4, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, ← submatrix_one_equiv e, ← h5]
    rfl
end Reindex

variable {a b c d : ℕ} {K : Type*} [Field K]
variable {U : Potential ⟨a, b, d⟩ K} {P : Matrix (Fin c) (Fin a × Fin b) K}
variable {W : Potential ⟨a, b, c⟩ K} {S : Matrix (Fin a × Fin b) (Fin d) K}

/-- The opposite pair. -/
theorem coord_op (h : Coordinates (flatten W) P (flatten U)ᵀ S) :
    Coordinates (flatten (op (q := ⟨a, b, c⟩) W)) (P.submatrix id (Equiv.prodComm (Fin b) (Fin a)))
      (flatten (op (q := ⟨a, b, d⟩) U))ᵀ
      (S.submatrix (Equiv.prodComm (Fin b) (Fin a)) (id : Fin d → Fin d)) := by
  have := h.reindex (Equiv.prodComm (Fin b) (Fin a))
  have e1 : (flatten W).submatrix (Equiv.prodComm (Fin b) (Fin a)) id = flatten (op (q := ⟨a, b, c⟩) W) := by
    ext ⟨j, i⟩ k; rfl
  have e2 : (flatten U)ᵀ.submatrix id (Equiv.prodComm (Fin b) (Fin a)) = (flatten (op (q := ⟨a, b, d⟩) U))ᵀ := by
    ext l ⟨j, i⟩; rfl
  rwa [e1, e2] at this

local notation "XU" => X (q := ArrowCounts.mk a b d) (K := K)
local notation "YU" => Y (q := ArrowCounts.mk a b d) (K := K)

section
variable (h : Coordinates (flatten W) P (flatten U)ᵀ S) (hr : GinzburgRegular W)
include h hr

/-- **R1.** No right socle of `J(U)` at `B` for corner sources. -/
theorem R1 {u : Vertex} (hu : u ≠ .B) {n : ℕ} {x : Fr ⟨a, b, d⟩ K}
    (hx : x ∈ Vw ⟨a, b, d⟩ K u .B n) (hY : ∀ j : Fin b, x * YU j ∈ Idl U) : x ∈ Idl U := by
  have hx' : rv x ∈ Vw ⟨b, a, d⟩ K .B (flip u) n := rv_mem_Vw hx
  have hX : ∀ j : Fin b, X (q := ⟨b, a, d⟩) (K := K) j * rv x ∈ Idl (op U) := by
    intro j
    have := rv_Idl U (hY j)
    rwa [rv_mul, rv_Y] at this
  have := T1 (a := b) (b := a) (c := c) (d := d) (op U) _ (coord_op h) (regular_op (q := ⟨a, b, c⟩) (W := W) hr) (w := flip u) (by cases u <;> simp_all) hx' hX
  exact (rv_Idl_iff U).mp this

/-- **R2.** Exactness of the right complex of `J(U)` at `J(u,C)^b`, `u` in the corner,
up to lengths. -/
theorem R2 {u : Vertex} (hu : u ≠ .B) {n : ℕ} (g : Fin b → Fr ⟨a, b, d⟩ K)
    (hg : ∀ j, g j ∈ Vw ⟨a, b, d⟩ K u .C n) (hI : ∀ i : Fin a, ∑ j, g j * vv U i j ∈ Idl U) :
    ∃ y : Fr ⟨a, b, d⟩ K, (∃ L, y ∈ Vw ⟨a, b, d⟩ K u .B L) ∧
      ∀ j : Fin b, g j - y * YU j ∈ Idl U := by
  have hg' : ∀ j, rv (g j) ∈ Vw ⟨b, a, d⟩ K .A (flip u) n := fun j => rv_mem_Vw (hg j)
  have hI' : ∀ i : Fin a, ∑ j, vv (op U) j i * rv (g j) ∈ Idl (op U) := by
    intro i
    have := rv_Idl U (hI i)
    simpa only [map_sum, rv_mul, rv_vv] using this
  obtain ⟨y, ⟨L, hy⟩, hyI⟩ := T2 (a := b) (b := a) (c := c) (d := d) (op U) _ (coord_op h) (regular_op (q := ⟨a, b, c⟩) (W := W) hr) (w := flip u)
    (by cases u <;> simp_all) (fun j => rv (g j)) hg' hI'
  refine ⟨rv y, ⟨L, ?_⟩, fun j => ?_⟩
  · have h1 : y ∈ Vw ⟨b, a, d⟩ K (flip .B) (flip u) L := hy
    exact rv_mem_Vw' h1
  · have := rv_Idl (op U) (hyI j)
    simp only [map_sub, rv_mul, rv_rv, rv_X] at this
    exact this

end

end TriangularGinzburg.Mutation
