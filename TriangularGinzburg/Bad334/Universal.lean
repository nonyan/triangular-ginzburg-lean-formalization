module
public import TriangularGinzburg.Bad334.Top
public import TriangularGinzburg.Bad334.Negative
public import TriangularGinzburg.Bad334.Deform
public import TriangularGinzburg.Bad334.Six
public import TriangularGinzburg.Bad334.BasePoint

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334
open DG Module

variable {K : Type*} [Field K]

theorem lower_infinite [Infinite K] (W : Potential counts K) :
    30 ≤ finrank K (H0corner K W .A .C 5) := by
  classical
  obtain ⟨M,ha,hm,hn⟩ := good_vandermonde K
  let e : Six ≃ GaleIndex := Fintype.equivOfCardEq (by decide)
  have hi (s : Six) : LinearIndependent K
      (fun j : {j // j ≠ s} => point M (e j.val)) := by
    let f : {j // j ≠ s} → {t // t ≠ e s} := fun j => ⟨e j.val, e.injective.ne j.property⟩
    exact (point_independent hm (e s)).comp f (fun _ _ h =>
      Subtype.ext (e.injective (congrArg Subtype.val h)))
  obtain ⟨x,y,hxy,hc,hp,hr⟩ := deform_334 (baseTensor M) W
    (fun s => xi M (e s)) (fun s => eta M (e s))
    (fun s => tau_base_zero hm (e s))
    (fun s => (base_lift_input hm hn (e s)).2)
    (fun s t h => base_cross_ne hm hn _ _ (e.injective.ne h)) hi (base_rank_two hm ha)
  exact thirty_transfer (baseTensor M) W _ (seriesEmbedding_injective K)
    (six_pairs _ x y hxy hc hp hr)

/-- Weight-five lower bound in Theorem 4.1, including finite fields. -/
theorem corner_lower (W : Potential counts K) :
    30 ≤ finrank K (H0corner K W .A .C 5) := by
  let L := FractionRing (Polynomial K)
  let φ := algebraMap (Polynomial K) L
  have hi := IsFractionRing.injective (Polynomial K) L
  let _ : Infinite L := Infinite.of_injective φ hi
  exact thirty_transfer 0 W φ hi (lower_infinite _)

theorem no334 (W : Potential counts K) : ¬ GinzburgRegular W :=
  irregular_of_dimension (corner_lower W)

/-- Theorem 4.1 for the actual Ginzburg complex in the specified corner. -/
theorem universal_334 (W : Potential counts K) :
    30 ≤ finrank K (H0corner K W .A .C 5) ∧
    1 ≤ finrank K (HnegCorner W .A .C 5 0) ∧ ¬ GinzburgRegular W :=
  ⟨corner_lower W, negative_334 (corner_lower W) (top_injective W), no334 W⟩

end TriangularGinzburg.Bad334
