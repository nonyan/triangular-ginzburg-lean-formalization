module

public import TriangularGinzburg.Mutation.Transfer

/-! No left socle of `J(U)` at the corner vertices, for corner targets. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem Reverse
open scoped Matrix

variable {a b c d : ℕ} {K : Type*} [Field K]
variable (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K)
variable {W : Potential ⟨a, b, c⟩ K} {S : Matrix (Fin a × Fin b) (Fin d) K}

local notation "XU" => X (q := ArrowCounts.mk a b d) (K := K)
local notation "YU" => Y (q := ArrowCounts.mk a b d) (K := K)
local notation "ZU" => Z (q := ArrowCounts.mk a b d) (K := K)
local notation "XW" => X (q := ArrowCounts.mk a b c) (K := K)
local notation "YW" => Y (q := ArrowCounts.mk a b c) (K := K)
local notation "ZW" => Z (q := ArrowCounts.mk a b c) (K := K)

/-- The columns of `flatten W` and of `S` span. -/
theorem spanning (h : Coordinates (flatten W) P (flatten U)ᵀ S) {M : Type*} [AddCommGroup M]
    [Module K M] (e : Fin a × Fin b → M) (ij : Fin a × Fin b) :
    e ij = ∑ k, P k ij • ∑ ab : Fin a × Fin b, W ab.1 ab.2 k • e ab +
      ∑ l, U ij.1 ij.2 l • ∑ ab : Fin a × Fin b, S ab l • e ab := by
  have E : ∀ ab : Fin a × Fin b, ∑ k, P k ij * W ab.1 ab.2 k + ∑ l, U ij.1 ij.2 l * S ab l =
      if ab = ij then 1 else 0 := by
    intro ab
    have := congrFun (congrFun h.2.2.2.2 ab) ij
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, flatten, Matrix.of_apply,
      Matrix.transpose_apply] at this
    rw [← this]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun l ab => (U ij.1 ij.2 l * S ab l) • e ab),
    ← Finset.sum_add_distrib]
  simp only [← Finset.sum_smul, ← add_smul, E, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_P_vv (h : Coordinates (flatten W) P (flatten U)ᵀ S) (k : Fin c) :
    ∑ ij : Fin a × Fin b, P k ij • vv W ij.1 ij.2 = ZW k := by
  rw [← Psi_zImg U P h k]
  simp only [zImg, map_sum, map_smul, Phi_XY]

section
variable (h : Coordinates (flatten W) P (flatten U)ᵀ S) (hr : GinzburgRegular W)
include h hr

/-- No left socle of `J(U)` at `A` for corner targets. -/
theorem L3A {w : Vertex} (hw : w ≠ .B) {n : ℕ} {x : Fr ⟨a, b, d⟩ K}
    (hx : x ∈ Vw ⟨a, b, d⟩ K .A w n) (hZ : ∀ l : Fin d, ZU l * x ∈ Idl U) : x ∈ Idl U := by
  obtain ⟨N, hN⟩ := Phi_mem_ex W Sᵀ (u := .A) (v := w) (by simp) hw n
  have hg : Phi W Sᵀ x ∈ Vw ⟨a, b, c⟩ K w .A N := hN x hx
  set g := Phi W Sᵀ x
  let e : Fin a × Fin b → Fr ⟨a, b, c⟩ K := fun ab => g * (XW ab.1 * YW ab.2)
  have hS : ∀ l : Fin d, ∑ ab : Fin a × Fin b, S ab l • e ab ∈ Idl W := by
    intro l
    have h1 := Phi_Idl W Sᵀ (coord_symm U P h) (hZ l)
    have hz : ZU l ∈ Vw ⟨a, b, d⟩ K .C .A 1 := Z_mem (q := ⟨a, b, d⟩) (K := K) l
    rw [Phi_mul W Sᵀ (u := .C) (s := .A) (v := w) (by simp) (by simp) hw hz hx, Phi_Z] at h1
    simp only [zImg, Finset.mul_sum, mul_smul_comm, Matrix.transpose_apply] at h1
    exact h1
  have hW : ∀ k : Fin c, ∑ ab : Fin a × Fin b, W ab.1 ab.2 k • e ab ∈ Idl W := by
    intro k
    have := Idl_mul_left W g (DZ_mem W k)
    simp only [DZ, Finset.mul_sum, mul_smul_comm] at this
    exact this
  have he : ∀ ab, e ab ∈ Idl W := by
    intro ab
    rw [spanning U P h e ab]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hW k))
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hS l))
  have hgx : ∀ i : Fin a, g * XW i ∈ Idl W := by
    intro i
    refine nrs_of_regular hr w .B (N + 1) _ (mul_mem_Vw hg (X_mem (q := ⟨a, b, c⟩) (K := K) i)) fun ar har => ?_
    cases ar with
    | y j => have := he (i, j); simpa [e, mul_assoc] using this
    | x _ => exact absurd har (by simp [OrdArrow.src])
    | z _ => exact absurd har (by simp [OrdArrow.src])
  have hgI : g ∈ Idl W := by
    refine nrs_of_regular hr w .A N g hg fun ar har => ?_
    cases ar with
    | x i => exact hgx i
    | y _ => exact absurd har (by simp [OrdArrow.src])
    | z _ => exact absurd har (by simp [OrdArrow.src])
  have h1 := PhiPsi U P h (u := .A) (v := w) (by simp) hw hx
  have h2 := Phi_Idl U P h hgI
  have := Submodule.sub_mem _ h2 h1
  rwa [sub_sub_cancel] at this

/-- No left socle of `J(U)` at `C` for corner targets. -/
theorem L3C {w : Vertex} (hw : w ≠ .B) {n : ℕ} {x : Fr ⟨a, b, d⟩ K}
    (hx : x ∈ Vw ⟨a, b, d⟩ K .C w n) (hY : ∀ j : Fin b, YU j * x ∈ Idl U) : x ∈ Idl U := by
  obtain ⟨N, hN⟩ := Phi_mem_ex W Sᵀ (u := .C) (v := w) (by simp) hw n
  have hg : Phi W Sᵀ x ∈ Vw ⟨a, b, c⟩ K w .C N := hN x hx
  set g := Phi W Sᵀ x
  have hv : ∀ (i : Fin a) (j : Fin b), g * vv W i j ∈ Idl W := by
    intro i j
    have h1 := Phi_Idl W Sᵀ (coord_symm U P h) (Idl_mul_left U (XU i) (hY j))
    have hxy : XU i * YU j ∈ Vw ⟨a, b, d⟩ K .A .C (1 + 1) :=
      mul_mem_Vw (X_mem (q := ⟨a, b, d⟩) (K := K) i) (Y_mem (q := ⟨a, b, d⟩) (K := K) j)
    rw [← mul_assoc, Phi_mul W Sᵀ (u := .A) (s := .C) (v := w) (by simp) (by simp) hw hxy hx,
      Phi_XY] at h1
    exact h1
  have hgI : g ∈ Idl W := by
    refine nrs_of_regular hr w .C N g hg fun ar har => ?_
    cases ar with
    | z k =>
      change g * ZW k ∈ Idl W
      rw [← sum_P_vv U P h k, Finset.mul_sum]
      exact Submodule.sum_mem _ fun ij _ => by
        rw [mul_smul_comm]; exact Submodule.smul_mem _ _ (hv ij.1 ij.2)
    | x _ => exact absurd har (by simp [OrdArrow.src])
    | y _ => exact absurd har (by simp [OrdArrow.src])
  have h1 := PhiPsi U P h (u := .C) (v := w) (by simp) hw hx
  have h2 := Phi_Idl U P h hgI
  have := Submodule.sub_mem _ h2 h1
  rwa [sub_sub_cancel] at this

end

end TriangularGinzburg.Mutation
