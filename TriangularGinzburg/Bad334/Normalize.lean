module

public import TriangularGinzburg.Bad334.Corner
public import TriangularGinzburg.Bad334.Independence
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators

/-! Normalization of the six rank-one directions of §4.5 over arbitrary fields. -/
public section
namespace TriangularGinzburg.Bad334
open Module Mutation Matrix
variable {K : Type*} [Field K]

/-- The common kernel of the four slices has dimension five for an injective
third flattening. No independence among the annihilating tensors is assumed. -/
theorem span_le_five {ι : Type*} (W : Potential counts K)
    (hinj : Function.Injective (flatten W).toLin') (p : ι → XY K)
    (hp : ∀ r (k : Fin 4), ∑ i, ∑ j, W i j k * p r i j = 0) :
    finrank K (Submodule.span K (Set.range p)) ≤ 5 := by
  let M : Matrix (Fin 3 × Fin 3) (Fin 4) K := flatten W
  have hr : M.rank = 4 := by
    change finrank K (LinearMap.range M.toLin') = 4
    rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin]
  have hk : finrank K (LinearMap.ker Mᵀ.toLin') = 5 := by
    have h := Mᵀ.toLin'.finrank_range_add_finrank_ker
    change Mᵀ.rank + _ = _ at h
    rw [Matrix.rank_transpose, hr, finrank_pi, Fintype.card_prod, Fintype.card_fin] at h
    omega
  let e : XY K ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
    { toFun := Function.uncurry
      invFun := Function.curry
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_map_eq (Submodule.span K (Set.range p)), ← hk]
  apply Submodule.finrank_mono
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨r,rfl⟩
  change Mᵀ.toLin' (e (p r)) = 0
  funext k
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact hp r k

/-- Any six vectors spanning dimension at most five, with every five
independent, admit a dependence with no zero coefficient. -/
theorem normalize_six (p : Option (Fin 5) → XY K)
    (hi : ∀ i, LinearIndependent K (fun j : {j // j ≠ i} => p j.val))
    (hd : finrank K (Submodule.span K (Set.range p)) ≤ 5) :
    ∃ a : Option (Fin 5) → K, (∀ i, a i ≠ 0) ∧
      a none • p none = -∑ i : Fin 5, a (some i) • p (some i) := by
  have hn : ¬LinearIndependent K p := by
    intro h
    rw [finrank_span_eq_card h, Fintype.card_option, Fintype.card_fin] at hd
    omega
  obtain ⟨a,ha,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨a, ?_, ?_⟩
  · intro i hzero
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hzero, zero_smul, zero_add] at ha
    have hji : j ≠ i := by rintro rfl; exact hj hzero
    exact hj (Fintype.linearIndependent_iff.mp (hi i) (fun t => a t.val) ha ⟨j,hji⟩)
  · rw [Fintype.sum_option] at ha
    exact eq_neg_of_add_eq_zero_left ha

/-- Normalizing preserves independence of the five chosen vectors. -/
theorem independent_normalized (p : Option (Fin 5) → XY K)
    (hi : ∀ i, LinearIndependent K (fun j : {j // j ≠ i} => p j.val))
    (a : Option (Fin 5) → K) (ha : ∀ i, a i ≠ 0) :
    LinearIndependent K (fun i : Fin 5 => a (some i) • p (some i)) := by
  have hv : LinearIndependent K (fun i : Fin 5 => p (some i)) :=
    (hi none).comp (fun i => ⟨some i, by simp⟩)
      (fun _ _ h => Option.some.inj (congrArg Subtype.val h))
  exact hv.units_smul (fun i => Units.mk0 (a (some i)) (ha _))

end TriangularGinzburg.Bad334
