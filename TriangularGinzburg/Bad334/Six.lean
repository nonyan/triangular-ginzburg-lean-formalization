module
public import TriangularGinzburg.Bad334.Edges
public import TriangularGinzburg.Bad334.Middle
public import TriangularGinzburg.Bad334.Normalize

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334
open Mutation Matrix

variable {K : Type*} [Field K] (W : Potential counts K)
    (x y : Six → Fin 3 → K)
    (hzero : ∀ i, tau W (x i) (y i) = 0)
    (hcross : ∀ i j, i ≠ j → tau W (x i) (y j) ≠ 0)

include hzero hcross in
theorem independent_eta (i j : Six) (h : i ≠ j) :
    LinearIndependent K ![y i,y j] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_two] at ha
  change a 0 • y i + a 1 • y j = 0 at ha
  have e (s : Six) : a 0 • tau W (x s) (y i) + a 1 • tau W (x s) (y j) = 0 := by
    have he := congrArg (tauRight W (x s)) ha
    rw [map_add, map_smul, map_smul, map_zero] at he
    exact he
  intro k
  change Fin 2 at k
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · have he := e j
    rw [hzero, smul_zero, add_zero] at he
    exact (smul_eq_zero.mp he).resolve_right (hcross _ _ h.symm)
  · have he := e i
    rw [hzero, smul_zero, zero_add] at he
    exact (smul_eq_zero.mp he).resolve_right (hcross _ _ h)

theorem injective_of_rank (hr : ∀ z, z ≠ 0 → 2 ≤ (contraction W z).rank) :
    Function.Injective (flatten W).toLin' := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  by_contra hn
  have he : contraction W z = 0 := by
    ext i j
    exact congrFun hz (i,j)
  have h := hr z hn
  rw [he, Matrix.rank_zero] at h
  omega

include hzero hcross in
theorem six_pairs (hi : ∀ i, LinearIndependent K
      (fun j : {j // j ≠ i} => outer (x j.val) (y j.val)))
    (hr : ∀ z, z ≠ 0 → 2 ≤ (contraction W z).rank) :
    30 ≤ Module.finrank K (DG.H0corner K W .A .C 5) := by
  classical
  let p (i : Six) := outer (x i) (y i)
  have ha (i : Six) (l : Fin 4) : ∑ a, ∑ b, W a b l * p i a b = 0 := by
    simpa only [p, outer, ← mul_assoc, tau, Pi.zero_apply] using congrFun (hzero i) l
  obtain ⟨a,hne,he⟩ := normalize_six p hi
    (span_le_five W (injective_of_rank W hr) p ha)
  have hxy (i : Six) : x i ≠ 0 ∧ y i ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    constructor
    · intro hx
      exact hcross i j hj.symm (by simp [hx,tau,funext_iff])
    · intro hy
      exact hcross j i hj (by simp [hy,tau,funext_iff])
  choose z hz hl hu using fun e : Edge =>
    middle_coordinates W (x (src e)) (y (src e)) (x (dst e)) (y (dst e))
      (hxy _).1 (hxy _).2 (hzero _) (hzero _) (hcross _ _ (distinct e).symm)
  have hlin : LinearIndependent K (fun i : Fin 5 => p (some i)) :=
    (hi none).comp (fun i => ⟨some i, by simp⟩) (by intro i j h; simpa using h)
  refine lower_of_pairs W x y a hne (fun t l => congrFun (hzero t) l) hlin he z ?_ hz hl hu
  intro r
  exact opposite_pair (contraction W) hr _ _ (hz (.inl r)) (hz (.inr (.inl r)))
    _ (independent_eta W x y hzero hcross (some r) none (by simp))
    (contraction_mulVec W _ _ (hl (.inl r))) (contraction_mulVec W _ _ (hl (.inr (.inl r))))

end TriangularGinzburg.Bad334
