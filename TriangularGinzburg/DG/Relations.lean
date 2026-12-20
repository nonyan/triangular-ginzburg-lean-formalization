module

public import TriangularGinzburg.DG.Grading
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Degree-zero boundaries are spanned by insertions of the quadratic relations

The actual degree −1 chains are spanned by paths with exactly one reverse arrow `f`
(cost 1) and otherwise ordinary arrows. Such a path is `p · f · r` with ordinary `p, r`,
and its differential is the insertion `p · ∂_f W · r`. Hence the degree-zero boundaries of
weight `m` are exactly the span of all insertions of the quadratic relations `∂_f W`
between ordinary paths. This holds over any commutative ring and uses no regularity.
-/

@[expose] public section
noncomputable section

namespace TriangularGinzburg
namespace DG

variable {q : ArrowCounts} {u v w : Vertex} {R : Type*} [CommRing R]

/-- Concatenation of paths (read from left to right). -/
def Path.append {a b c : Vertex} : Path q a b → Path q b c → Path q a c
  | .nil _, r => r
  | .cons g p, r => .cons g (p.append r)

@[simp] theorem Path.nil_append (r : Path q u w) : (Path.nil u).append r = r := rfl

@[simp] theorem Path.cons_append (g : Arrow q u v) {v'} (p : Path q v v') (r : Path q v' w) :
    (Path.cons g p).append r = .cons g (p.append r) := rfl

@[simp] theorem Path.weight_append (p : Path q u v) (r : Path q v w) :
    (p.append r).weight = p.weight + r.weight := by
  induction p with
  | nil => simp [Path.weight]
  | cons g p ih => simp only [Path.cons_append, Path.weight, ih]; omega

@[simp] theorem Path.degree_append (p : Path q u v) (r : Path q v w) :
    (p.append r).degree = p.degree + r.degree := by
  induction p with
  | nil => simp [Path.degree]
  | cons g p ih => simp only [Path.cons_append, Path.degree, ih]; omega

theorem Path.degree_nonpos (p : Path q u v) : p.degree ≤ 0 := by
  induction p with
  | nil => simp [Path.degree]
  | cons g p ih => rw [Path.degree]; omega

/-- Left multiplication by a path. -/
def lmul {a b c : Vertex} : Path q a b → (Chains q R b c →ₗ[R] Chains q R a c)
  | .nil _ => LinearMap.id
  | .cons g p => (left g).comp (lmul p)

@[simp] theorem lmul_basis (p : Path q u v) (r : Path q v w) :
    lmul p (basis r : Chains q R v w) = basis (p.append r) := by
  induction p with
  | nil => rfl
  | cons g p ih => simp [lmul, ih]

/-- An ordinary path (degree zero) is a cycle. -/
theorem dPath_of_degree_zero (W : Potential q R) {p : Path q u v} (hp : p.degree = 0) :
    dPath W p = 0 := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [Path.degree] at hp
    have h0 := p.degree_nonpos
    have hg : g.cost = 0 := by omega
    have hp' : p.degree = 0 := by omega
    rw [dPath, ih hp', map_zero, smul_zero, add_zero]
    cases g <;> simp_all [Arrow.cost, delta]

/-- The differential of an ordinary prefix followed by a chain. -/
theorem dPath_append_of_degree_zero (W : Potential q R) {p : Path q u v} (hp : p.degree = 0)
    (r : Path q v w) : dPath W (p.append r) = lmul p (dPath W r) := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [Path.degree] at hp
    have h0 := p.degree_nonpos
    have hg : g.cost = 0 := by omega
    have hp' : p.degree = 0 := by omega
    rw [Path.cons_append, dPath, ih hp', hg, pow_zero, one_smul]
    have hδ : delta W g (basis (p.append r) : Chains q R _ w) = 0 := by
      cases g <;> simp_all [Arrow.cost, delta]
    rw [hδ, zero_add]
    rfl

/-- The differential of `p · f · r` with `p, r` ordinary is the insertion `p · ∂_f W · r`
(for a reverse arrow `f`, `∂_f W` is the quadratic relation). -/
theorem dPath_insertion (W : Potential q R) {v' : Vertex} {p : Path q u v} (hp : p.degree = 0)
    (f : Arrow q v v') {r : Path q v' w} (hr : r.degree = 0) :
    dPath W (p.append (.cons f r)) = lmul p (delta W f (basis r)) := by
  rw [dPath_append_of_degree_zero W hp, dPath, dPath_of_degree_zero W hr, map_zero, smul_zero,
    add_zero]

/-- Every path of degree −1 is `p · f · r` with ordinary `p, r` and one reverse arrow `f`. -/
theorem Path.split_of_degree_neg_one {P : Path q u w} (hP : P.degree = -1) :
    ∃ (v v' : Vertex) (p : Path q u v) (f : Arrow q v v') (r : Path q v' w),
      p.degree = 0 ∧ f.cost = 1 ∧ r.degree = 0 ∧ P = p.append (.cons f r) := by
  induction P with
  | nil => simp [Path.degree] at hP
  | @cons u₀ v₀ w₀ g P ih =>
    rw [Path.degree] at hP
    have h0 := P.degree_nonpos
    by_cases hg : g.cost = 0
    · obtain ⟨v, v', p, f, r, hp, hf, hr, rfl⟩ := ih (by omega)
      exact ⟨v, v', .cons g p, f, r, by rw [Path.degree, hg, hp]; rfl, hf, hr, rfl⟩
    · have hg1 : g.cost = 1 := by
        have : (g.cost : ℤ) ≤ 1 := by omega
        omega
      exact ⟨u₀, v₀, .nil u₀, g, P, rfl, hg1, by omega, rfl⟩

/-- All insertions of a quadratic relation `∂_f W` between ordinary paths, of total weight `m`. -/
def insertions (W : Potential q R) (u w : Vertex) (m : ℕ) : Set (Chains q R u w) :=
  {a | ∃ (v v' : Vertex) (p : Path q u v) (f : Arrow q v v') (r : Path q v' w),
    p.degree = 0 ∧ f.cost = 1 ∧ r.degree = 0 ∧ p.weight + 2 + r.weight = m ∧
      a = lmul p (delta W f (basis r))}

theorem dPath_image_eq_insertions (W : Potential q R) (u w : Vertex) (m : ℕ) :
    dPath W '' {P : Path q u w | P.weight = m ∧ P.degree = -1} = insertions W u w m := by
  ext a
  constructor
  · rintro ⟨P, ⟨hw, hd⟩, rfl⟩
    obtain ⟨v, v', p, f, r, hp, hf, hr, rfl⟩ := Path.split_of_degree_neg_one hd
    refine ⟨v, v', p, f, r, hp, hf, hr, ?_, dPath_insertion W hp f hr⟩
    rw [← hw, Path.weight_append, Path.weight, hf]
    omega
  · rintro ⟨v, v', p, f, r, hp, hf, hr, hw, rfl⟩
    refine ⟨p.append (.cons f r), ⟨?_, ?_⟩, dPath_insertion W hp f hr⟩
    · rw [Path.weight_append, Path.weight, hf, ← hw]
      omega
    · rw [Path.degree_append, Path.degree, hp, hr, hf]; rfl

/-- The image of the actual differential on degree −1, weight `m` chains is the span of all
insertions of the quadratic relations between ordinary paths. -/
theorem map_d_piece_neg_one (W : Potential q R) (u w : Vertex) (m : ℕ) :
    (piece q R u w m (-1)).map (d W) = Submodule.span R (insertions W u w m) := by
  rw [piece, Submodule.map_span, ← dPath_image_eq_insertions, Set.image_image]
  congr 1
  ext a
  simp only [Set.mem_image, d_basis]

/-- Degree-zero boundaries of weight `m` are exactly the span of all insertions of the
quadratic relations `∂_f W` between ordinary paths. -/
theorem boundary_zero_iff (W : Potential q R) {m : ℕ} (a : Chains q R u w) :
    (∃ b ∈ piece q R u w m (-1), d W b = a) ↔ a ∈ Submodule.span R (insertions W u w m) := by
  rw [← map_d_piece_neg_one]
  rfl

end DG
end TriangularGinzburg
