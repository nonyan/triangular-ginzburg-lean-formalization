module
public import TriangularGinzburg.DG.Tensor
public import TriangularGinzburg.DG.Concise

@[expose] public section
namespace TriangularGinzburg
open DG Mutation
universe u

/-- Condition (1) in Theorem 1.1. -/
def ExistsRegularPotential (q : ArrowCounts) (K : Type*) [Field K] : Prop :=
  ∃ W : Potential q K, GinzburgRegular W

/-- Condition (3). The integral array precedes the ring quantifier. -/
def UniformWitness (q : ArrowCounts) : Prop :=
  ∃ W : Potential q ℤ, ∀ (R : Type u) [CommRing R],
    GinzburgRegular (specialize R W) ∧ ∀ m : ℕ,
      Module.Finite R (H0 R (specialize R W) m) ∧ Module.Free R (H0 R (specialize R W) m)

variable {q : ArrowCounts}

theorem uniform_of_good {W : Potential q ℤ} (h : GoodFibers W) : UniformWitness.{u} q :=
  ⟨W, fun R _ => dg_base_change R h⟩

theorem UniformWitness.over (h : UniformWitness.{u} q) (K : Type u) [Field K] :
    ExistsRegularPotential q K := by
  obtain ⟨W,hW⟩ := h
  exact ⟨_,(hW K).1⟩

theorem integral_mutation_input {W : Potential q ℤ} (h : GoodFibers W) :
    ∃ U : Potential ⟨q.a,q.b,q.a*q.b-q.c⟩ ℤ, QuotientTensor W U ∧
      ∀ (R : Type u) [CommRing R], QuotientTensor (specialize R W) (specialize (q := ⟨q.a,q.b,q.a*q.b-q.c⟩) R U) :=
  exists_integral_quotientTensor W (fun K _ => (h K).injective_z)

end TriangularGinzburg
