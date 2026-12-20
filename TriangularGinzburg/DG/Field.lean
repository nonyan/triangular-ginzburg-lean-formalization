module

public import TriangularGinzburg.DG.Tensor
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Preservation and reflection of actual Ginzburg regularity under field extension. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG
open TensorProduct Module

variable {q : ArrowCounts} {u v w : Vertex} {m : ℕ} {n : ℤ}
  {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

abbrev extend (W : Potential q R) : Potential q S :=
  fun i j k => algebraMap R S (W i j k)

def extendChains : Chains q R u v →ₗ[R] Chains q S u v :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R S)

theorem extend_eval (a : Chains q R u v) (p : Path q u v) :
    extendChains S a p = algebraMap R S (a p) := rfl

@[simp] theorem extend_basis (p : Path q u v) :
    extendChains S (basis p : Chains q R u v) = basis p := by
  change Finsupp.mapRange (algebraMap R S) (map_zero _) (Finsupp.single p 1) = _
  rw [Finsupp.mapRange_single, map_one]
  rfl

theorem extend_mem {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    extendChains S a ∈ piece q S u v m n := by
  refine on_piece (extendChains S) ((piece q S u v m n).restrictScalars R) ?_ ha
  intro p hw hd
  rw [extend_basis]
  exact basis_mem p hw hd

theorem extend_left (g : Arrow q u v) (a : Chains q R v w) :
    extendChains S (left g a) = left g (extendChains S a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, LinearMap.map_smul_of_tower]
    simp

theorem extend_delta (W : Potential q R) (g : Arrow q u v) (a : Chains q R v w) :
    extendChains S (delta W g a) = delta (extend S W) g (extendChains S a) := by
  cases g
  case' t => cases u
  all_goals simp [delta, LinearMap.sum_apply, extend_left, extend]

theorem extend_dPath (W : Potential q R) (p : Path q u v) :
    extendChains S (dPath W p) = dPath (extend S W) p := by
  induction p with
  | nil => simp [dPath]
  | cons g p ih =>
    rw [dPath, dPath, map_add, extend_delta, extend_basis, map_smul, extend_left, ih,
      ← IsScalarTower.algebraMap_smul S ((-1 : R)^g.cost), map_pow, map_neg, map_one]

theorem extend_d (W : Potential q R) (a : Chains q R u v) :
    extendChains S (d W a) = d (extend S W) (extendChains S a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, LinearMap.map_smul_of_tower]
    simp [extend_dPath]

def extensionEquiv (q : ArrowCounts) (u v : Vertex) (m : ℕ) (n : ℤ) :
    (S ⊗[R] ↥(piece q R u v m n)) ≃ₗ[S] piece q S u v m n :=
  (Algebra.TensorProduct.basis S (pathBasis R q u v m n)).repr ≪≫ₗ
    (pathBasis S q u v m n).repr.symm

theorem extension_one (x : piece q R u v m n) :
    (extensionEquiv S q u v m n (1 ⊗ₜ[R] x)).val = extendChains S x.val := by
  suffices extensionEquiv S q u v m n (1 ⊗ₜ[R] x) = ⟨extendChains S x.val, extend_mem S x.property⟩
    from congrArg Subtype.val this
  apply (pathBasis S q u v m n).repr.injective
  ext p
  simp only [extensionEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, repr_path,
    extend_eval]

theorem extension_diff (W : Potential q R) (u v : Vertex) (m j : ℕ)
    (x : S ⊗[R] C q R u v m (j+1)) :
    extensionEquiv S q u v m (-(j : ℤ)) ((diff W u v m j).baseChange S x) =
      diff (extend S W) u v m j (extensionEquiv S q u v m (-((j+1 : ℕ) : ℤ)) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul r x =>
    rw [show r ⊗ₜ[R] x = r • ((1 : S) ⊗ₜ[R] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul, LinearMap.baseChange_tmul]
    congr 1
    apply Subtype.ext
    simp only [extension_one, diff_val, extend_d]

theorem regular_faithfullyFlat [Module.FaithfullyFlat R S] (W : Potential q R) :
    GinzburgRegular W ↔ GinzburgRegular (extend S W) := by
  rw [regular_iff_exact, regular_iff_exact]
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun m =>
    forall_congr' fun j => ?_
  let e (i : ℕ) := extensionEquiv (R := R) S q u v m (-(i : ℤ))
  have hh := Module.FaithfullyFlat.lTensor_exact_iff_exact R S
    (N1 := C q R u v m (j+2)) (N2 := C q R u v m (j+1)) (N3 := C q R u v m j)
    (diff W u v m (j+1)) (diff W u v m j)
  have h : Function.Exact (diff W u v m (j+1)) (diff W u v m j) ↔
      Function.Exact ((diff W u v m (j+1)).baseChange S) ((diff W u v m j).baseChange S) :=
    hh.symm
  exact h.trans (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    (e (j+2)).toLinearMap (e (j+1)).toLinearMap (e j).toLinearMap
    (LinearMap.ext fun x => (extension_diff S W u v m (j+1) x).symm)
    (LinearMap.ext fun x => (extension_diff S W u v m j x).symm)
    (e (j+2)).surjective (e (j+1)).bijective (e j).injective)

theorem regular_field_extension {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    (W : Potential q K) :
    GinzburgRegular W ↔ GinzburgRegular (extend L W) :=
  regular_faithfullyFlat L W

end TriangularGinzburg.DG
