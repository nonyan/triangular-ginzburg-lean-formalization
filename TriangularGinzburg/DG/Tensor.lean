module
public import TriangularGinzburg.DG.Cast
public import TriangularGinzburg.DG.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import TriangularGinzburg.Split.Transport
public import TriangularGinzburg.DG.Components

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open TensorProduct Module

variable (R : Type*) [CommRing R] {q : ArrowCounts} {u v : Vertex} {m : ℕ} {n : ℤ}

def pathBasis (q : ArrowCounts) (u v : Vertex) (m : ℕ) (n : ℤ) :
    Basis (PathIndex q u v m n) R (piece q R u v m n) :=
  Basis.ofRepr (LinearEquiv.ofEq _ _ (Finsupp.supported_eq_span_single R
    {p : Path q u v | p.weight = m ∧ p.degree = n}).symm ≪≫ₗ
    Finsupp.supportedEquivFinsupp _)

theorem repr_path (a : piece q R u v m n) (p : PathIndex q u v m n) :
    (pathBasis R q u v m n).repr a p = a.val p.val := rfl

instance pieceFree : Module.Free R (piece q R u v m n) :=
  Module.Free.of_basis (pathBasis R q u v m n)

instance pieceFinite : Module.Finite R (piece q R u v m n) :=
  Module.Finite.equiv (coordinates q R u v m n).symm

def tensorEquiv (q : ArrowCounts) (u v : Vertex) (m : ℕ) (n : ℤ) :
    (R ⊗[ℤ] ↥(piece q ℤ u v m n)) ≃ₗ[R] piece q R u v m n :=
  (Algebra.TensorProduct.basis R (pathBasis ℤ q u v m n)).repr ≪≫ₗ
    (pathBasis R q u v m n).repr.symm

theorem cast_eval (a : Chains q ℤ u v) (p : Path q u v) :
    cast R a p = (a p : R) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s r => simp [cast_single, Finsupp.single_apply]

theorem tensor_one (x : piece q ℤ u v m n) :
    (tensorEquiv R q u v m n (1 ⊗ₜ[ℤ] x)).val = cast R x.val := by
  suffices tensorEquiv R q u v m n (1 ⊗ₜ[ℤ] x) = ⟨cast R x.val, cast_mem R x.property⟩ from
    congrArg Subtype.val this
  apply (pathBasis R q u v m n).repr.injective
  ext p
  simp only [tensorEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, repr_path,
    cast_eval, algebraMap_int_eq, Int.coe_castRingHom]

abbrev specialize (W : Potential q ℤ) : Potential q R := fun i j k => (W i j k : R)

abbrev change (q : ArrowCounts) (u v : Vertex) (m n : ℕ) :
    (R ⊗[ℤ] C q ℤ u v m n) ≃ₗ[R] C q R u v m n :=
  tensorEquiv R q u v m (-(n : ℤ))

theorem natural (W : Potential q ℤ) (u v : Vertex) (m n : ℕ)
    (x : R ⊗[ℤ] C q ℤ u v m (n+1)) :
    change R q u v m n ((diff W u v m n).baseChange R x) =
      diff (specialize R W) u v m n (change R q u v m (n+1) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul r x =>
    rw [show r ⊗ₜ[ℤ] x = r • ((1 : R) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul, LinearMap.baseChange_tmul]
    congr 1
    apply Subtype.ext
    simp only [change, tensor_one, diff_val, cast_d]


abbrev P (q : ArrowCounts) (u v : Vertex) (m n : ℕ) :=
  PathIndex q u v m (-(n : ℤ)) → R

abbrev coord (q : ArrowCounts) (u v : Vertex) (m n : ℕ) :
    C q R u v m n ≃ₗ[R] P R q u v m n := coordinates q R u v m _

def D (T : Potential q R) (u v : Vertex) (m n : ℕ) :
    P R q u v m (n+1) →ₗ[R] P R q u v m n :=
  (coord R q u v m n).toLinearMap.comp ((diff T u v m n).comp
    (coord R q u v m (n+1)).symm.toLinearMap)

abbrev H0corner (T : Potential q R) (u v : Vertex) (m : ℕ) :=
  P R q u v m 0 ⧸ LinearMap.range (D R T u v m 0)

abbrev H0 (T : Potential q R) (m : ℕ) := (u v : Vertex) → H0corner R T u v m

def GoodFibers (W : Potential q ℤ) : Prop :=
  ∀ (K : Type) [Field K], GinzburgRegular (specialize K W)

theorem exact_change (W : Potential q ℤ) (u v : Vertex) (m n : ℕ) :
    Function.Exact ((diff W u v m (n+1)).baseChange R) ((diff W u v m n).baseChange R) ↔
    Function.Exact (diff (specialize R W) u v m (n+1)) (diff (specialize R W) u v m n) := by
  let a := change R q u v m (n+2)
  let b := change R q u v m (n+1)
  let c := change R q u v m n
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := b.surjective y
    rw [show b = change R q u v m (n+1) from rfl, ← natural, map_eq_zero_iff _ c.injective, h x]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨a z, (natural R W u v m (n+1) z).symm⟩
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := a.surjective z
      exact ⟨w,b.injective ((natural R W u v m (n+1) w).trans hz)⟩
  · intro h x
    rw [← map_eq_zero_iff _ c.injective, show c = change R q u v m n from rfl, natural, h]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := a.surjective z
      exact ⟨w,b.injective ((natural R W u v m (n+1) w).trans hz)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨a z,(natural R W u v m (n+1) z).symm⟩

theorem good_exact {W : Potential q ℤ} (h : GoodFibers W) (u v : Vertex) (m n : ℕ)
    (K : Type) [Field K] :
    Function.Exact ((diff W u v m (n+1)).baseChange K) ((diff W u v m n).baseChange K) :=
  (exact_change K W u v m n).mpr ((regular_iff_exact _).mp (h K) u v m n)

theorem good_regular {W : Potential q ℤ} (h : GoodFibers W) :
    GinzburgRegular (specialize R W) := by
  apply (regular_iff_exact _).mpr
  intro u v m n
  exact (exact_change R W u v m n).mp
    (Split.exactBaseChange _ _ (diff_sq W u v m n) (good_exact h u v m n) R)

theorem good_corner {W : Potential q ℤ} (h : GoodFibers W) (u v : Vertex) (m : ℕ) :
    Module.Finite R (H0corner R (specialize R W) u v m) ∧
    Module.Free R (H0corner R (specialize R W) u v m) := by
  refine Split.finiteFreeCokerTransport (diff W u v m 1) (diff W u v m 0)
    (D R (specialize R W) u v m 0)
    ((change R q u v m 1).trans (coord R q u v m 1))
    ((change R q u v m 0).trans (coord R q u v m 0)) ?_
    (diff_sq W u v m 0) (good_exact h u v m 0)
  intro x
  simp only [LinearEquiv.trans_apply, natural, D, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem dg_base_change {W : Potential q ℤ} (h : GoodFibers W) :
    GinzburgRegular (specialize R W) ∧ ∀ m : ℕ,
      Module.Finite R (H0 R (specialize R W) m) ∧ Module.Free R (H0 R (specialize R W) m) := by
  refine ⟨good_regular R h, fun m => ?_⟩
  let fin (u v : Vertex) := (good_corner R h u v m).1
  let free (u v : Vertex) := (good_corner R h u v m).2
  exact ⟨by unfold H0; infer_instance, by unfold H0; infer_instance⟩

end TriangularGinzburg.DG
