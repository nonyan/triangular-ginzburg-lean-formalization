module

public import TriangularGinzburg.Bad334.Lift
public import TriangularGinzburg.Bad334.Specialization
public import TriangularGinzburg.Bad334.Middle
public import TriangularGinzburg.Bad334.RankTransfer

/-! Deformation of six transverse pairs for the 334 obstruction. -/
@[expose] public section
noncomputable section

namespace TriangularGinzburg.Bad334
open PowerSeries

def seriesEmbedding (K : Type*) [Field K] : Polynomial K →+* FractionRing K⟦X⟧ :=
  (algebraMap K⟦X⟧ (FractionRing K⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom

theorem seriesEmbedding_injective (K : Type*) [Field K] :
    Function.Injective (seriesEmbedding K) :=
  (IsFractionRing.injective K⟦X⟧ (FractionRing K⟦X⟧)).comp (Polynomial.coe_injective K)

variable {K : Type*} [Field K] (W₀ W : Potential counts K)

theorem series_entry (i j : Fin 3) (k : Fin 4) :
    pencilPotential W₀ W (seriesEmbedding K) i j k =
      algebraMap K⟦X⟧ (FractionRing K⟦X⟧) (C (W₀ i j k) + X * C (W i j k)) := by
  simp only [pencilPotential, seriesEmbedding, RingHom.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_C,
    Polynomial.coe_mul, Polynomial.coe_X]

theorem deform_rank (hr : ∀ z : Fin 4 → K, z ≠ 0 →
    2 ≤ (∑ k, z k • Matrix.of fun (i j : Fin 3) => W₀ i j k).rank)
    (z : Fin 4 → FractionRing K⟦X⟧) (hz : z ≠ 0) :
    2 ≤ (contraction (pencilPotential W₀ W (seriesEmbedding K)) z).rank := by
  let A : Fin 3 → Fin 3 → Fin 4 → K⟦X⟧ := fun i j k => C (W₀ i j k) + X * C (W i j k)
  have he : contraction (pencilPotential W₀ W (seriesEmbedding K)) z =
      ∑ k, z k • Matrix.of fun i j => algebraMap K⟦X⟧ (FractionRing K⟦X⟧) (A i j k) := by
    ext i j
    simp only [contraction, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, series_entry, A]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [he]
  exact rank_two_powerSeries A (fun a ha => by simpa [A] using hr a ha) z hz

theorem deform_334 (x y : Option (Fin 5) → Fin 3 → K)
    (hxy : ∀ s, tau W₀ (x s) (y s) = 0)
    (hs : ∀ s, Function.Surjective (fun d : (Fin 3 → K) × (Fin 3 → K) =>
      fun k : Fin 4 => ∑ i : Fin 3, ∑ j : Fin 3, W₀ i j k * (d.1 i * y s j + x s i * d.2 j)))
    (hc : ∀ s t, s ≠ t → tau W₀ (x s) (y t) ≠ 0)
    (hi : ∀ i, LinearIndependent K
      (fun j : {j // j ≠ i} => fun a b => x j.val a * y j.val b))
    (hr : ∀ z : Fin 4 → K, z ≠ 0 →
      2 ≤ (∑ k, z k • Matrix.of fun (i j : Fin 3) => W₀ i j k).rank) :
    let T := pencilPotential W₀ W (seriesEmbedding K)
    ∃ x' y' : Option (Fin 5) → Fin 3 → FractionRing K⟦X⟧,
      (∀ s, tau T (x' s) (y' s) = 0) ∧
      (∀ s t, s ≠ t → tau T (x' s) (y' t) ≠ 0) ∧
      (∀ i, LinearIndependent (FractionRing K⟦X⟧)
        (fun j : {j // j ≠ i} => fun a b => x' j.val a * y' j.val b)) ∧
      ∀ z, z ≠ 0 → 2 ≤ (contraction T z).rank := by
  choose p q hp hq hzero using fun s => lift_334 W₀ W (x s) (y s)
    (fun k => congrFun (hxy s) k) (hs s)
  let φ := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
  let T := pencilPotential W₀ W (seriesEmbedding K)
  let x' := fun s i => φ (p s i)
  let y' := fun s j => φ (q s j)
  have he (s t : Option (Fin 5)) (k : Fin 4) :
      tau T (x' s) (y' t) k =
        φ (∑ i : Fin 3, ∑ j : Fin 3, (C (W₀ i j k) + X * C (W i j k)) * p s i * q t j) := by
    simp only [tau, T, x', y', φ, series_entry]
    simp only [map_sum, map_mul]
  refine ⟨x', y', ?_, ?_, ?_, deform_rank W₀ W hr⟩
  · intro s
    funext k
    rw [he, hzero, map_zero]
    rfl
  · intro s t hst h
    apply hc s t hst
    funext k
    have hz := (he s t k).symm.trans (congrFun h k)
    change φ _ = 0 at hz
    rw [map_eq_zero_iff φ (IsFractionRing.injective _ _)] at hz
    simpa [tau, map_sum, hp, hq] using congrArg (constantCoeff (R := K)) hz
  · intro i
    have h := independent_forms_generic (L := FractionRing K⟦X⟧) constantCoeff
      (fun j : {j // j ≠ i} => fun a b => p j.val a * q j.val b)
      (by simpa only [map_mul, hp, hq] using hi i)
    simpa only [map_mul] using h

end TriangularGinzburg.Bad334
