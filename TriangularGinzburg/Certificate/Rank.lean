module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Flat.Localization

/-! All-characteristic rank and row containment tests for §8.1. -/

@[expose] public section

namespace TriangularGinzburg.Certificate

open Matrix Module LinearMap
open scoped nonZeroDivisors

variable {I J L : Type*} [Fintype J]

/-- Rationalization preserves the rank of the integral column module. -/
theorem rational_rank (A : Matrix I J ℤ) :
    (A.map (Int.castRingHom ℚ)).rank = A.rank := by
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
  let f : (I → ℤ) →ₗ[ℤ] (I → ℚ) := (Int.castAddHom ℚ).toIntLinearMap.compLeft I
  have hf : Function.Injective f := by
    intro x y h
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)
  have h := (Submodule.equivMapOfInjective f hf
    (Submodule.span ℤ (Set.range A.col))).finrank_eq
  rw [LinearMap.map_span, ← Set.range_comp] at h
  let S := Set.range (A.map (Int.castRingHom ℚ)).col
  have : Module.Finite ℤ (Submodule.span ℤ S) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range _)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Submodule.finrank_span_eq_finrank_span ℤ ℚ S]
  exact h.symm

/-- Factor through integral coordinates for the image, before any scalar change. -/
theorem integral_factor (A : Matrix I J ℤ) :
    ∃ (P : Matrix I (Fin A.rank) ℤ) (Q : Matrix (Fin A.rank) J ℤ), P * Q = A := by
  classical
  let f := A.toLin'
  let b : range f ≃ₗ[ℤ] (Fin A.rank → ℤ) := (finBasis ℤ (range f)).equivFun
  refine ⟨((range f).subtype.comp b.symm.toLinearMap).toMatrix',
    (b.toLinearMap.comp f.rangeRestrict).toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change ((b.symm (b (f.rangeRestrict x))) : range f).val = f x
  rw [b.symm_apply_apply]
  rfl

variable (K : Type*) [Field K]

theorem rank_le_of_product {A : Matrix I J ℤ} {r : ℕ}
    (P : Matrix I (Fin r) ℤ) (Q : Matrix (Fin r) J ℤ) (h : P * Q = A) :
    (A.map (Int.castRingHom K)).rank ≤ r := by
  calc
    _ = (P.map (Int.castRingHom K) * Q.map (Int.castRingHom K)).rank := by
      rw [← Matrix.map_mul, h]
    _ ≤ (P.map (Int.castRingHom K)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
    _ = _ := Fintype.card_fin _

theorem rank_le_rational (A : Matrix I J ℤ) :
    (A.map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom ℚ)).rank := by
  obtain ⟨P,Q,h⟩ := integral_factor A
  rw [rational_rank]
  exact rank_le_of_product K P Q h

theorem rank_ge_unit_minor {A : Matrix I J ℤ} {r : ℕ}
    (rows : Fin r → I) (cols : Fin r → J) (hd : IsUnit (A.submatrix rows cols).det) :
    r ≤ (A.map (Int.castRingHom K)).rank := by
  have he := (hd.map (Int.castRingHom K)).ne_zero
  rw [RingHom.map_det] at he
  have hr := Matrix.rank_of_det_ne_zero he
  rw [Fintype.card_fin] at hr
  exact hr.ge.trans (Matrix.rank_submatrix_le (A.map (Int.castRingHom K)) rows cols)

theorem integer_rank_soundness {A : Matrix I J ℤ} {r : ℕ}
    (hu : (A.map (Int.castRingHom ℚ)).rank ≤ r)
    (rows : Fin r → I) (cols : Fin r → J) (hd : IsUnit (A.submatrix rows cols).det) :
    (A.map (Int.castRingHom K)).rank = r :=
  le_antisymm ((rank_le_rational K A).trans hu) (rank_ge_unit_minor K rows cols hd)

theorem rank_zero_of_rational {A : Matrix I J ℤ}
    (h : (A.map (Int.castRingHom ℚ)).rank = 0) :
    (A.map (Int.castRingHom K)).rank = 0 :=
  Nat.eq_zero_of_le_zero ((rank_le_rational K A).trans h.le)

/-- Row space after extension of the integral entries to the indicated field. -/
def rowSpace (A : Matrix I J ℤ) : Submodule K (J → K) :=
  Submodule.span K (Set.range (A.map (Int.castRingHom K)).row)

omit [Fintype J] in
theorem rowSpace_fromRows (A : Matrix I J ℤ) (B : Matrix L J ℤ) :
    rowSpace K (Matrix.fromRows A B) = rowSpace K A ⊔ rowSpace K B := by
  unfold rowSpace
  rw [← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    rcases i with i | i
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

variable [Fintype I] [Fintype L]

theorem rowSpace_finrank (A : Matrix I J ℤ) :
    finrank K (rowSpace K A) = (A.map (Int.castRingHom K)).rank :=
  (Matrix.rank_eq_finrank_span_row _).symm

theorem rowSpace_le_iff_rank_fromRows (A : Matrix I J ℤ) (B : Matrix L J ℤ) :
    rowSpace K B ≤ rowSpace K A ↔
      ((Matrix.fromRows A B).map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom K)).rank := by
  rw [← rowSpace_finrank, ← rowSpace_finrank, rowSpace_fromRows]
  constructor
  · intro h
    rw [sup_eq_left.mpr h]
  · intro h
    have hl : rowSpace K A ≤ rowSpace K A ⊔ rowSpace K B := le_sup_left
    have he := Submodule.eq_of_le_of_finrank_eq hl
      (le_antisymm (Submodule.finrank_mono hl) h)
    exact sup_eq_left.mp he.symm

/-- Sufficient for the cover and degree-one colon checks of the 345 verifier.
Only the unstacked matrix needs the lower bound in the target field. -/
theorem rowSpace_le_of_rational_rank {A : Matrix I J ℤ} {B : Matrix L J ℤ} {r : ℕ}
    (hu : ((Matrix.fromRows A B).map (Int.castRingHom ℚ)).rank ≤ r)
    (hl : r ≤ (A.map (Int.castRingHom K)).rank) :
    rowSpace K B ≤ rowSpace K A :=
  (rowSpace_le_iff_rank_fromRows K A B).mpr
    (((rank_le_rational K _).trans hu).trans hl)

theorem rowSpace_le_of_rational {A : Matrix I J ℤ} {B : Matrix L J ℤ}
    (h : rowSpace ℚ B ≤ rowSpace ℚ A)
    (hr : (A.map (Int.castRingHom K)).rank = (A.map (Int.castRingHom ℚ)).rank) :
    rowSpace K B ≤ rowSpace K A :=
  rowSpace_le_of_rational_rank K ((rowSpace_le_iff_rank_fromRows ℚ A B).mp h) hr.ge

theorem rowSpace_le_of_unit_minor {A : Matrix I J ℤ} {B : Matrix L J ℤ} {r : ℕ}
    (hu : ((Matrix.fromRows A B).map (Int.castRingHom ℚ)).rank ≤ r)
    (rows : Fin r → I) (cols : Fin r → J) (hd : IsUnit (A.submatrix rows cols).det) :
    rowSpace K B ≤ rowSpace K A :=
  rowSpace_le_of_rational_rank K hu (rank_ge_unit_minor K rows cols hd)

theorem unit_det_of_right_inverse {r : ℕ} {U V : Matrix (Fin r) (Fin r) ℤ}
    (h : U * V = 1) : IsUnit U.det := by
  have he : U.det * V.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact ⟨⟨U.det, V.det, he, (mul_comm _ _).trans he⟩, rfl⟩

omit [Fintype I] in
/-- The only data-dependent proof obligations are two equalities over ℤ. -/
theorem rank_of_products {A : Matrix I J ℤ} {r : ℕ}
    (P : Matrix I (Fin r) ℤ) (Q : Matrix (Fin r) J ℤ) (h : P * Q = A)
    (rows : Fin r → I) (cols : Fin r → J) (V : Matrix (Fin r) (Fin r) ℤ)
    (hi : A.submatrix rows cols * V = 1) :
    (A.map (Int.castRingHom K)).rank = r :=
  integer_rank_soundness K (rank_le_of_product ℚ P Q h) rows cols (unit_det_of_right_inverse hi)

theorem rowSpace_le_of_products {A : Matrix I J ℤ} {B : Matrix L J ℤ} {r : ℕ}
    (P : Matrix (I ⊕ L) (Fin r) ℤ) (Q : Matrix (Fin r) J ℤ) (h : P * Q = Matrix.fromRows A B)
    (rows : Fin r → I) (cols : Fin r → J) (V : Matrix (Fin r) (Fin r) ℤ)
    (hi : A.submatrix rows cols * V = 1) : rowSpace K B ≤ rowSpace K A :=
  rowSpace_le_of_unit_minor K (rank_le_of_product ℚ P Q h) rows cols (unit_det_of_right_inverse hi)

end TriangularGinzburg.Certificate
