module

public import TriangularGinzburg.Bad334.Corner
public import TriangularGinzburg.Bad334.Linear
import Mathlib.Tactic.Ring

/-! The middle factor of §4.5 in the actual 334 tensor coordinates. -/
@[expose] public section
noncomputable section

namespace TriangularGinzburg.Bad334

open Module Matrix
variable {K : Type*} [Field K] (W : Potential counts K)

def tau (x y : Fin 3 → K) (k : Fin 4) : K :=
  ∑ i : Fin 3, ∑ j : Fin 3, W i j k * x i * y j

def contraction : (Fin 4 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun z := Matrix.of fun i j => ∑ k : Fin 4, W i j k * z k
  map_add' z w := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a z := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm a]

theorem contraction_mulVec (y : Fin 3 → K) (z : Fin 4 → K)
    (hy : ∀ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4, W i j k * y j * z k = 0) :
    contraction W z *ᵥ y = 0 := by
  funext i
  change ∑ j, (∑ k, W i j k * z k) * y j = 0
  simp only [Finset.sum_mul, mul_right_comm _ _ (y _)]
  exact hy i

def tauLeft (y : Fin 3 → K) : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun x := tau W x y
  map_add' x u := by
    funext k
    simp [tau, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext k
    simp only [tau, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def tauRight (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun y := tau W x y
  map_add' y v := by
    funext k
    simp [tau, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext k
    simp only [tau, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For ordered pairs (x,y), (u,v), the two mixed relations use y and u. -/
theorem middle_coordinates (x y u v : Fin 3 → K) (hx : x ≠ 0) (hv : v ≠ 0)
    (hxy : tau W x y = 0) (huv : tau W u v = 0) (huy : tau W u y ≠ 0) :
    ∃ z : Fin 4 → K, z ≠ 0 ∧
      (∀ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4, W i j k * y j * z k = 0) ∧
      (∀ j : Fin 3, ∑ k : Fin 4, ∑ i : Fin 3, W i j k * u i * z k = 0) := by
  obtain ⟨ζ, hz, hf, hg⟩ := middle_factor (tauLeft W y) (tauRight W u)
    (by simp) (by simp) (by simp)
    ((Submodule.ne_bot_iff _).mpr ⟨x, hxy, hx⟩)
    ((Submodule.ne_bot_iff _).mpr ⟨v, huv, hv⟩)
    ((Submodule.ne_bot_iff _).mpr ⟨tau W u y, ⟨⟨u,rfl⟩, ⟨y,rfl⟩⟩, huy⟩)
  let z := fun k : Fin 4 => ζ (Pi.basisFun K (Fin 4) k)
  have eval (a : Fin 4 → K) : ∑ k, a k * z k = ζ a := by
    have e := congrArg ζ ((Pi.basisFun K (Fin 4)).sum_repr a)
    simpa only [Pi.basisFun_repr, map_sum, map_smul, smul_eq_mul] using e
  refine ⟨z, ?_, ?_, ?_⟩
  · intro he
    apply hz
    apply LinearMap.ext
    intro a
    rw [← eval, he]
    simp
  · intro i
    have hi := (eval (tau W (Pi.single i 1) y)).trans (hf (Pi.single i 1))
    rw [Finset.sum_comm]
    simpa [tau, Pi.single_apply, mul_ite, ite_mul, Finset.sum_mul] using hi
  · intro j
    have hj := (eval (tau W u (Pi.single j 1))).trans (hg (Pi.single j 1))
    simpa [tau, Pi.single_apply, mul_ite, Finset.sum_mul] using hj

end TriangularGinzburg.Bad334
