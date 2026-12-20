module

public import TriangularGinzburg.Numeric.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section

namespace TriangularGinzburg

/-- The coefficient of the cyclic representative xᵢ yⱼ zₖ. -/
abbrev Potential (q : ArrowCounts) (R : Type*) := Fin q.a → Fin q.b → Fin q.c → R

namespace DG

inductive Vertex where
  | A | B | C
  deriving DecidableEq

open Vertex

/-- The extended quiver. Primes denote the degree −1 arrows. -/
inductive Arrow (q : ArrowCounts) : Vertex → Vertex → Type where
  | x : Fin q.a → Arrow q A B
  | y : Fin q.b → Arrow q B C
  | z : Fin q.c → Arrow q C A
  | x' : Fin q.a → Arrow q B A
  | y' : Fin q.b → Arrow q C B
  | z' : Fin q.c → Arrow q A C
  | t : (v : Vertex) → Arrow q v v

/-- Paths are read from left to right. -/
inductive Path (q : ArrowCounts) : Vertex → Vertex → Type where
  | nil (v) : Path q v v
  | cons {u v w} : Arrow q u v → Path q v w → Path q u w

variable {q : ArrowCounts} {u v w : Vertex}

def Arrow.cost : Arrow q u v → ℕ
  | .x _ | .y _ | .z _ => 0
  | .x' _ | .y' _ | .z' _ => 1
  | .t _ => 2

def Path.weight {u v : Vertex} : Path q u v → ℕ
  | .nil _ => 0
  | .cons g p => g.cost + 1 + p.weight

def Path.degree {u v : Vertex} : Path q u v → ℤ
  | .nil _ => 0
  | .cons g p => -(g.cost : ℤ) + p.degree

variable {R : Type*} [CommRing R]

abbrev Chains (q : ArrowCounts) (R : Type*) [CommRing R] (u v : Vertex) :=
  Path q u v →₀ R

def basis (p : Path q u v) : Chains q R u v := Finsupp.single p 1

def piece (q : ArrowCounts) (R : Type*) [CommRing R] (u v : Vertex) (m : ℕ) (n : ℤ) :
    Submodule R (Chains q R u v) :=
  Submodule.span R (basis '' {p : Path q u v | p.weight = m ∧ p.degree = n})

def left (g : Arrow q u v) : Chains q R v w →ₗ[R] Chains q R u w :=
  Finsupp.linearCombination R fun p => basis (.cons g p)

@[simp] theorem left_basis (g : Arrow q u v) (p : Path q v w) :
    left g (basis p : Chains q R v w) = basis (.cons g p) := by
  simp [basis, left, Finsupp.linearCombination_single]

open Arrow

/-- Left multiplication by the differential of a generator. -/
def delta (W : Potential q R) : Arrow q u v → (Chains q R v w →ₗ[R] Chains q R u w)
  | x _ | y _ | z _ => 0
  | x' i => ∑ j, ∑ k, W i j k • (left (y j)).comp (left (z k))
  | y' j => ∑ k, ∑ i, W i j k • (left (z k)).comp (left (x i))
  | z' k => ∑ i, ∑ j, W i j k • (left (x i)).comp (left (y j))
  | t A => (∑ i : Fin q.a, (left (x i)).comp (left (x' i))) -
      ∑ k : Fin q.c, (left (z' k)).comp (left (z k))
  | t B => (∑ j : Fin q.b, (left (y j)).comp (left (y' j))) -
      ∑ i : Fin q.a, (left (x' i)).comp (left (x i))
  | t C => (∑ k : Fin q.c, (left (z k)).comp (left (z' k))) -
      ∑ j : Fin q.b, (left (y' j)).comp (left (y j))

def dPath (W : Potential q R) {u v : Vertex} : Path q u v → Chains q R u v
  | .nil _ => 0
  | .cons g p => delta W g (basis p) + (-1 : R)^g.cost • left g (dPath W p)

def d (W : Potential q R) : Chains q R u v →ₗ[R] Chains q R u v :=
  Finsupp.linearCombination R (dPath W)

@[simp] theorem d_basis (W : Potential q R) (p : Path q u v) :
    d W (basis p) = dPath W p := by
  simp [basis, d, Finsupp.linearCombination_single]

theorem d_left (W : Potential q R) (g : Arrow q u v) (a : Chains q R v w) :
    d W (left g a) = delta W g a + (-1 : R)^g.cost • left g (d W a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add, add_add_add_comm]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp only [map_smul, left_basis, d_basis, dPath, smul_add]
    rw [smul_comm]

private theorem cancelCycle {M : Type*} [AddCommGroup M] (a b c e : M)
    (h : a = c) : a + -b - (c + -e) = e - b := by
  rw [h, add_sub_add_left_eq_sub, neg_sub_neg]

/-- In a loop the two sums over the cyclic triples cancel by reindexing. -/
theorem d_delta (W : Potential q R) (g : Arrow q u v) (a : Chains q R v w) :
    d W (delta W g a) = -((-1 : R)^g.cost • delta W g (d W a)) := by
  cases g with
  | t =>
    cases u <;>
      simp [delta, cost, LinearMap.sum_apply, d_left, Finset.sum_add_distrib] <;>
      apply cancelCycle <;> symm <;> rw [Finset.sum_comm] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> exact Finset.sum_comm
  | _ => simp [delta, cost, LinearMap.sum_apply, d_left]

theorem d_squared_basis (W : Potential q R) (p : Path q u v) :
    d W (d W (basis p)) = 0 := by
  induction p with
  | nil => simp [dPath]
  | cons g p ih =>
    rw [← left_basis, d_left, map_add, d_delta, map_smul, d_left, ih]
    simp

theorem d_squared (W : Potential q R) (a : Chains q R u v) :
    d W (d W a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, d_squared_basis, smul_zero]

end DG
end TriangularGinzburg
