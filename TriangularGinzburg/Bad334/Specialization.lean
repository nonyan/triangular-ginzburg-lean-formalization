module

public import TriangularGinzburg.Bad334.Linear
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Lifting the no-rank-one condition along a one-parameter deformation of 334 tensors. -/
@[expose] public section
noncomputable section

namespace TriangularGinzburg.Bad334

open Matrix PowerSeries

variable {K : Type*} [Field K] {ι κ σ : Type*}

section Normalize

variable (A : Type*) [CommRing A] [IsDomain A] [ValuationRing A]
  {L : Type*} [Field L] [Algebra A L] [IsFractionRing A L]

/-- A finite nonzero vector over the fraction field of a valuation ring has an
integral representative with a coordinate equal to one. -/
theorem primitive_vector [Fintype σ] (z : σ → L) (hz : z ≠ 0) :
    ∃ (a : σ → A) (c : L), c ≠ 0 ∧ (∃ i, a i = 1) ∧
      ∀ i, algebraMap A L (a i) = c * z i := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  let v := ValuationRing.valuation A L
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (z j))
    ⟨k, Finset.mem_univ k⟩
  have hp : 0 < v (z i) :=
    lt_of_lt_of_le (pos_of_ne_zero (v.ne_zero_iff.mpr hk)) (hi k (Finset.mem_univ _))
  have hn := v.ne_zero_iff.mp hp.ne'
  have h (j) : ∃ u : A, algebraMap A L u = z j / z i := by
    apply (ValuationRing.mem_integer_iff A L _).mp
    rw [Valuation.mem_integer_iff, Valuation.map_div, div_le_one₀ hp]
    exact hi j (Finset.mem_univ _)
  choose a ha using h
  refine ⟨a,(z i)⁻¹, inv_ne_zero hn, ⟨i, ?_⟩, fun j => ?_⟩
  · apply IsFractionRing.injective A L
    rw [ha, div_self hn, map_one]
  · rw [ha, div_eq_mul_inv, mul_comm]

end Normalize

section Minors

variable [Fintype ι] [Fintype κ]

theorem rank_lt_two_iff_minors (B : Matrix ι κ K) :
    B.rank < 2 ↔ ∀ i j k l, B i k * B j l = B i l * B j k := by
  constructor
  · intro h
    rcases (show B.rank = 0 ∨ B.rank = 1 by omega) with hz | ho
    · rw [eq_zero_of_rank_zero hz]
      simp
    obtain ⟨u,v,rfl⟩ := exists_vecMulVec_of_rank_one ho
    intro i j k l
    simp only [vecMulVec_apply]
    ac_rfl
  · intro h
    by_cases hb : B = 0
    · simp [hb]
    obtain ⟨j,l,hjl⟩ : ∃ j l, B j l ≠ 0 := by
      by_contra! he
      exact hb (Matrix.ext he)
    have he : B = vecMulVec (fun i => B i l) (fun k => B j k / B j l) := by
      ext i k
      rw [vecMulVec_apply, ← mul_div_assoc]
      exact (eq_div_iff hjl).mpr (h i j k l)
    rw [he]
    exact Nat.lt_succ_of_le (Matrix.rank_vecMulVec_le _ _)

theorem rank_two_generic {A L : Type*} [CommRing A] [Field L]
    (φ : A →+* K) (ψ : A →+* L) (hψ : Function.Injective ψ) (B : Matrix ι κ A)
    (h : 2 ≤ (B.map φ).rank) : 2 ≤ (B.map ψ).rank := by
  contrapose! h
  rw [rank_lt_two_iff_minors] at h ⊢
  intro i j k l
  have e : B i k * B j l = B i l * B j k := by
    apply hψ
    rw [map_mul,map_mul]
    exact h i j k l
  simpa only [Matrix.map_apply, map_mul] using congrArg φ e

end Minors

section Generic

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
  (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L] [Fintype σ]

/-- Independent specializations of a family of functions give independent
vectors over the fraction field. The coordinate set need not be finite. -/
theorem independent_generic (φ : A →+* K) (v : σ → ι → A)
    (h : LinearIndependent K (fun k i => φ (v k i))) :
    LinearIndependent L (fun k i => algebraMap A L (v k i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro z hz k
  by_contra hk
  obtain ⟨a,c,_,⟨j,hj⟩,ha⟩ := primitive_vector A z (fun e => hk (congrFun e k))
  have he (i) : ∑ t, a t * v t i = 0 := by
    apply IsFractionRing.injective A L
    simp only [map_sum,map_mul,ha,mul_assoc,map_zero,← Finset.mul_sum]
    have hh := congrFun hz i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    rw [hh,mul_zero]
  have hs : ∑ t, φ (a t) • (fun i => φ (v t i)) = 0 := by
    ext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,
      map_zero] using congrArg φ (he i)
  have := h (fun t => φ (a t)) hs j
  simp [hj] at this

/-- Lift a uniform lower rank bound of two for the members of a matrix pencil. -/
theorem pencil_generic [Fintype ι] [Fintype κ] (φ : A →+* K) (W : ι → κ → σ → A)
    (h : ∀ z : σ → K, z ≠ 0 →
      2 ≤ (Matrix.of fun i j => ∑ k, z k * φ (W i j k)).rank)
    (z : σ → L) (hz : z ≠ 0) :
    2 ≤ (Matrix.of fun i j => ∑ k, z k * algebraMap A L (W i j k)).rank := by
  obtain ⟨a,c,hc,⟨j,hj⟩,ha⟩ := primitive_vector A z hz
  let B := Matrix.of fun i j => ∑ k, a k * W i j k
  have hs : 2 ≤ (B.map φ).rank := by
    have hn : (fun k => φ (a k)) ≠ 0 := by
      intro hz'
      have := congrFun hz' j
      simp [hj] at this
    have e : B.map φ = Matrix.of fun i j => ∑ k, φ (a k) * φ (W i j k) := by
      ext
      simp [B, map_sum]
    rw [e]
    exact h _ hn
  have hg := rank_two_generic φ (algebraMap A L) (IsFractionRing.injective A L) B hs
  have e : B.map (algebraMap A L) =
      c • Matrix.of fun i j => ∑ k, z k * algebraMap A L (W i j k) := by
    ext
    simp [B,map_sum,ha,mul_assoc,Finset.mul_sum]
  rwa [e,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)] at hg

end Generic

variable (W : Fin 3 → Fin 3 → Fin 4 → K⟦X⟧)

private theorem sum_as_matrix {F : Type*} [Field F] (f : K⟦X⟧ →+* F) (a : Fin 4 → F) :
      (∑ k, a k • Matrix.of fun i j => f (W i j k)) =
      Matrix.of fun i j => ∑ k, a k * f (W i j k) := by
    ext
    simp [Matrix.sum_apply]

/-- §4.4, with the nonzero coefficient vector allowed to depend on X. -/
theorem rank_two_powerSeries
    (h : ∀ z : Fin 4 → K, z ≠ 0 →
      2 ≤ (∑ k, z k • Matrix.of fun i j => constantCoeff (W i j k)).rank)
    (z : Fin 4 → FractionRing K⟦X⟧) (hz : z ≠ 0) :
    2 ≤ (∑ k, z k • Matrix.of fun i j => algebraMap K⟦X⟧ (FractionRing K⟦X⟧) (W i j k)).rank := by
  rw [sum_as_matrix W]
  exact pencil_generic _ constantCoeff W (fun a ha => by
    rw [← sum_as_matrix W]
    exact h a ha) z hz


private theorem independent_uncurry {F : Type*} [Field F] [Fintype σ]
    (v : σ → ι → κ → F) :
    LinearIndependent F (fun t (x : ι × κ) => v t x.1 x.2) ↔ LinearIndependent F v := by
  simp only [Fintype.linearIndependent_iff]
  have he (a : σ → F) :
      (∑ t, a t • (fun x : ι × κ => v t x.1 x.2)) = 0 ↔ ∑ t, a t • v t = 0 := by
    simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Prod.forall]
  simp_rw [he]

/-- In particular, independence of five rank-one forms can be checked at X = 0. -/
theorem independent_forms_generic {A L : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field L] [Algebra A L] [IsFractionRing A L] [Fintype σ]
    (φ : A →+* K) (v : σ → ι → κ → A)
    (h : LinearIndependent K (fun t i j => φ (v t i j))) :
    LinearIndependent L (fun t i j => algebraMap A L (v t i j)) := by
  apply (independent_uncurry _).mp
  exact independent_generic L φ (fun t (x : ι × κ) => v t x.1 x.2)
    ((independent_uncurry _).mpr h)

end TriangularGinzburg.Bad334
