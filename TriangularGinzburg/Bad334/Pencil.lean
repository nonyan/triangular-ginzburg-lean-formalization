module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334
open Matrix Module LinearMap Polynomial

variable {K L I J : Type*} [Field K] [Field L] [Fintype I] [Fintype J]

theorem compress (A : Matrix I J K) :
    ∃ (P : Matrix (Fin A.rank) I K) (Q : Matrix J (Fin A.rank) K), P * A * Q = 1 := by
  classical
  let f := A.toLin'
  let b : range f ≃ₗ[K] (Fin A.rank → K) := (finBasis K (range f)).equivFun
  obtain ⟨p,hp⟩ := (range f).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (Submodule.injective_subtype _))
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  refine ⟨(b.toLinearMap.comp p).toMatrix', (s.comp b.symm.toLinearMap).toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', toLin'_one]
  apply LinearMap.ext
  intro x
  change b (p ((range f).subtype (f.rangeRestrict (s (b.symm x))))) = x
  rw [show f.rangeRestrict (s (b.symm x)) = b.symm x from DFunLike.congr_fun hs _,
      show p ((range f).subtype (b.symm x)) = b.symm x from DFunLike.congr_fun hp _,
      b.apply_symm_apply]

theorem rank_pencil (A B : Matrix I J K) (φ : K[X] →+* L) (hi : Function.Injective φ) :
    A.rank ≤ (B.map (φ.comp C) + φ X • A.map (φ.comp C)).rank := by
  classical
  obtain ⟨P,Q,h⟩ := compress A
  let f := φ.comp C
  let T := B.map f + φ X • A.map f
  have e : P.map f * T * Q.map f = (charmatrix (-(P*B*Q))).map φ := by
    unfold T
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [f, charmatrix_apply_eq, add_comm]
    · simp [f, charmatrix_apply_ne, hij]
  have hd : (P.map f * T * Q.map f).det ≠ 0 := by
    rw [e]
    change (φ.mapMatrix (charmatrix (-(P*B*Q)))).det ≠ 0
    rw [← RingHom.map_det]
    exact fun hz => (charpoly_monic (-(P*B*Q))).ne_zero (hi (hz.trans (map_zero φ).symm))
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact hr.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

end TriangularGinzburg.Bad334
