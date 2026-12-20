import TriangularGinzburg

/-! Infrastructure checks, not the classification theorem. -/
open TriangularGinzburg

example : markov ⟨3, 3, 3⟩ = 0 := by decide
example : markov ⟨3, 3, 4⟩ = -2 := by decide
example : markov ⟨3, 4, 6⟩ = -11 := by decide

#print axioms TriangularGinzburg.markov
#print axioms TriangularGinzburg.NumericallyAdmissible
#print axioms TriangularGinzburg.numerical_descent
#print axioms TriangularGinzburg.reach_334_iff
#print axioms TriangularGinzburg.DG.d_squared
#print axioms TriangularGinzburg.DG.regular_iff_total
#print axioms TriangularGinzburg.GinzburgRegular.injective_z
#check TriangularGinzburg.DG.dg_base_change
#print axioms TriangularGinzburg.DG.dg_base_change
#print axioms TriangularGinzburg.uniform_of_good
#print axioms TriangularGinzburg.UniformWitness.over
#print axioms TriangularGinzburg.integral_mutation_input
#check TriangularGinzburg.GinzburgRegular.nonpositive
#print axioms TriangularGinzburg.GinzburgRegular.nonpositive
#print axioms TriangularGinzburg.no222
#print axioms TriangularGinzburg.Bad334.regular_dimension
#check TriangularGinzburg.Bad334.universal_334
#print axioms TriangularGinzburg.Bad334.universal_334
#print axioms TriangularGinzburg.Bad334.no334
#print axioms TriangularGinzburg.DG.strip_criterion
#print axioms TriangularGinzburg.DG.regular_iff_dimensions_and_socle
#print axioms TriangularGinzburg.DG.PBW.pair_cover
#print axioms TriangularGinzburg.DG.PBW.regular
#check TriangularGinzburg.DG.Presentation.outgoing_exact
#print axioms TriangularGinzburg.DG.Presentation.outgoing_exact
#print axioms TriangularGinzburg.DG.Presentation.attach_surjective
#check TriangularGinzburg.DG.boundary_zero_iff
#print axioms TriangularGinzburg.DG.boundary_zero_iff
#print axioms TriangularGinzburg.DG.Presentation.cls_zero_iff_insertions

/-! Theorem 1.1 (root theorem) and its transitive axioms. -/
#check @TriangularGinzburg.classification
#print axioms TriangularGinzburg.classification
#print axioms TriangularGinzburg.goodFibers_of_markov
#print axioms TriangularGinzburg.ExistsRegularPotential.markov_cond
#print axioms TriangularGinzburg.Mutation.regular_of_quotientTensor

/-! Semantic sanity checks of the root statement (see notes/verification.md).
The statement is not vacuous in either direction, regularity is not trivially true,
`H0` is the cokernel of the actual differential, and the integral witness is uniform
across universes. -/
section Semantics
open DG

private theorem pos333 : (⟨3,3,3⟩ : ArrowCounts).Positive := by simp [ArrowCounts.Positive]
private theorem pos334 : (⟨3,3,4⟩ : ArrowCounts).Positive := by simp [ArrowCounts.Positive]
private theorem pos111 : (⟨1,1,1⟩ : ArrowCounts).Positive := by simp [ArrowCounts.Positive]

example : ExistsRegularPotential ⟨3,3,3⟩ ℚ :=
  (((classification ⟨3,3,3⟩ pos333 ℚ).out 2 1 :
    (markov ⟨3,3,3⟩ ≤ 0 ∧ markov ⟨3,3,3⟩ ≠ -2) ↔ ExistsRegularPotential ⟨3,3,3⟩ ℚ)).mp
    ⟨by simp [markov], by simp [markov]⟩

example : UniformWitness.{0} ⟨3,3,3⟩ :=
  (((classification.{0} ⟨3,3,3⟩ pos333 ℚ).out 2 3 :
    (markov ⟨3,3,3⟩ ≤ 0 ∧ markov ⟨3,3,3⟩ ≠ -2) ↔ UniformWitness.{0} ⟨3,3,3⟩)).mp
    ⟨by simp [markov], by simp [markov]⟩

example : ¬ ExistsRegularPotential ⟨3,3,4⟩ ℚ := fun h =>
  (((classification ⟨3,3,4⟩ pos334 ℚ).out 1 2 :
    ExistsRegularPotential ⟨3,3,4⟩ ℚ ↔ (markov ⟨3,3,4⟩ ≤ 0 ∧ markov ⟨3,3,4⟩ ≠ -2)).mp h).2
    (by simp [markov])

example : ¬ ExistsRegularPotential ⟨1,1,1⟩ ℚ := by
  intro h
  have := (((classification ⟨1,1,1⟩ pos111 ℚ).out 1 2 :
    ExistsRegularPotential ⟨1,1,1⟩ ℚ ↔ (markov ⟨1,1,1⟩ ≤ 0 ∧ markov ⟨1,1,1⟩ ≠ -2)).mp h).1
  simp [markov] at this

/-- The zero potential is not regular. -/
example : ¬ GinzburgRegular (0 : Potential ⟨3,3,3⟩ ℚ) := by
  intro h
  have e : (Mutation.flatten (0 : Potential ⟨3,3,3⟩ ℚ)).toLin' (Pi.single 0 1) =
      (Mutation.flatten (0 : Potential ⟨3,3,3⟩ ℚ)).toLin' 0 := by
    ext x; simp [Mutation.flatten, Matrix.mulVec, dotProduct]
  have := congrFun (h.injective_z e) 0
  simp at this

/-- A class in `H0corner` vanishes iff its representative is a boundary of the actual `d`. -/
example {R : Type} [CommRing R] (W : Potential ⟨3,3,3⟩ R) (u v : Vertex) (m : ℕ)
    (y : C ⟨3,3,3⟩ R u v m 0) :
    (Submodule.Quotient.mk (coord R _ u v m 0 y) : H0corner R W u v m) = 0 ↔
      ∃ x : C ⟨3,3,3⟩ R u v m 1, diff W u v m 0 x = y := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(coord R _ u v m 1).symm x, (coord R _ u v m 0).injective hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨coord R _ u v m 1 x, by simp⟩

/-- One integral `W` (chosen before any universe) serves rings of every universe. -/
example {q : ArrowCounts} (hp : q.Positive) (h : markov q ≤ 0 ∧ markov q ≠ -2) :
    ∃ W : Potential q ℤ, GoodFibers W ∧ UniformWitness.{0} q ∧ UniformWitness.{1} q ∧
      UniformWitness.{2} q := by
  obtain ⟨W, hW⟩ := goodFibers_of_markov hp h.1 h.2
  exact ⟨W, hW, ⟨W, fun R _ => dg_base_change R hW⟩, ⟨W, fun R _ => dg_base_change R hW⟩,
    ⟨W, fun R _ => dg_base_change R hW⟩⟩

end Semantics
