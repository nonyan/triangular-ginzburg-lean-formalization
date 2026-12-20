module

public import TriangularGinzburg.Mutation.Coordinates
public import TriangularGinzburg.Split.Fibers
public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section

namespace TriangularGinzburg.Mutation

open Matrix LinearMap Module

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- Compare entrywise extension of an integral matrix with tensor extension of its map. -/
theorem injective_baseChange (M : Matrix I J ℤ) (K : Type) [Field K]
    (h : Function.Injective (M.map (algebraMap ℤ K)).toLin') :
    Function.Injective (M.toLin'.baseChange K) := by
  let b := Algebra.TensorProduct.basis K (Pi.basisFun ℤ J)
  let c := Algebra.TensorProduct.basis K (Pi.basisFun ℤ I)
  have e : toMatrix b c (M.toLin'.baseChange K) = M.map (algebraMap ℤ K) := by
    unfold b c
    rw [toMatrix_baseChange]
    congr 1
    ext
    simp [toMatrix_apply, Matrix.toLin'_apply]
  intro x y he
  apply b.equivFun.injective
  apply h
  rw [← e, Matrix.toLin'_apply, Matrix.toLin'_apply, Basis.equivFun_apply, Basis.equivFun_apply,
    toMatrix_mulVec_repr, toMatrix_mulVec_repr, he]

variable {a b c : ℕ}

/-- One integral choice of quotient tensor, compatible with every specialization.
The input only requires tests in small fields. -/
theorem exists_integral_quotientTensor (W : Fin a → Fin b → Fin c → ℤ)
    (h : ∀ (K : Type) [Field K],
      Function.Injective (flatten (fun i j l => (W i j l : K))).toLin') :
    ∃ U : Fin a → Fin b → Fin (a * b - c) → ℤ, QuotientTensor W U ∧
      ∀ (A : Type*) [CommRing A], QuotientTensor (fun i j l => (W i j l : A))
        (fun i j l => (U i j l : A)) := by
  have hi := Split.retraction (flatten W).toLin' (fun K _ =>
    injective_baseChange _ K (by simp only [algebraMap_int_eq]; exact h K))
  obtain ⟨U,hu⟩ := exists_quotientTensor hi
  refine ⟨U,hu,fun A _ => ?_⟩
  simpa using hu.map (algebraMap ℤ A)

end TriangularGinzburg.Mutation
