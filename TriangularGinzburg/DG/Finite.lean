module

public import TriangularGinzburg.DG.Grading
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Vertex Arrow

instance : Finite Vertex := by
  apply Finite.of_injective (fun v : Vertex => match v with
    | A => (0 : Fin 3)
    | B => 1
    | C => 2)
  intro i j
  cases i <;> cases j <;> decide

variable {q : ArrowCounts} {u v : Vertex}

instance : Finite (Arrow q u v) := by
  cases u <;> cases v
  · apply Finite.of_surjective (fun _ : Unit => t A)
    intro g; cases g; exact ⟨(), rfl⟩
  · apply Finite.of_surjective x
    intro g; cases g; exact ⟨_, rfl⟩
  · apply Finite.of_surjective z'
    intro g; cases g; exact ⟨_, rfl⟩
  · apply Finite.of_surjective x'
    intro g; cases g; exact ⟨_, rfl⟩
  · apply Finite.of_surjective (fun _ : Unit => t B)
    intro g; cases g; exact ⟨(), rfl⟩
  · apply Finite.of_surjective y
    intro g; cases g; exact ⟨_, rfl⟩
  · apply Finite.of_surjective z
    intro g; cases g; exact ⟨_, rfl⟩
  · apply Finite.of_surjective y'
    intro g; cases g; exact ⟨_, rfl⟩
  · apply Finite.of_surjective (fun _ : Unit => t C)
    intro g; cases g; exact ⟨(), rfl⟩

theorem finite_bounded (q : ArrowCounts) (u v : Vertex) (m : ℕ) :
    Set.Finite {p : Path q u v | p.weight ≤ m} := by
  have h0 : ∀ i : Vertex, Set.Finite {p : Path q i v | p.weight ≤ 0} := by
    intro i
    apply Set.Subsingleton.finite
    intro a ha b hb
    change a.weight ≤ 0 at ha
    change b.weight ≤ 0 at hb
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons => rw [Path.weight] at hb; omega
    | cons => rw [Path.weight] at ha; omega
  induction m generalizing u with
  | zero => exact h0 u
  | succ m ih =>
    have hf : Set.Finite (⋃ i : Vertex, ⋃ g : Arrow q u i,
        Path.cons g '' {p : Path q i v | p.weight ≤ m}) :=
      Set.finite_iUnion fun i => Set.finite_iUnion fun g => (ih i).image (Path.cons g)
    apply ((h0 u).union hf).subset
    intro p hp
    change p.weight ≤ m + 1 at hp
    cases p with
    | nil => exact Or.inl (le_refl 0)
    | cons g p =>
      rw [Path.weight] at hp
      exact Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
        ⟨g, p, show p.weight ≤ m by omega, rfl⟩⟩)

abbrev PathIndex (q : ArrowCounts) (u v : Vertex) (m : ℕ) (n : ℤ) :=
  {p : Path q u v // p.weight = m ∧ p.degree = n}

instance {m : ℕ} {n : ℤ} : Finite (PathIndex q u v m n) := by
  have h : Set.Finite {p : Path q u v | p.weight = m ∧ p.degree = n} :=
    (finite_bounded q u v m).subset fun _ hp => hp.1.le
  exact h.to_subtype

/-- A finite coordinate model over every commutative ring, including the zero ring. -/
def coordinates (q : ArrowCounts) (R : Type*) [CommRing R] (u v : Vertex) (m : ℕ) (n : ℤ) :
    piece q R u v m n ≃ₗ[R] (PathIndex q u v m n → R) :=
  LinearEquiv.ofEq _ _ (Finsupp.supported_eq_span_single R
    {p : Path q u v | p.weight = m ∧ p.degree = n}).symm ≪≫ₗ
    Finsupp.supportedEquivFinsupp _ ≪≫ₗ Finsupp.linearEquivFunOnFinite R R (PathIndex q u v m n)

end TriangularGinzburg.DG
