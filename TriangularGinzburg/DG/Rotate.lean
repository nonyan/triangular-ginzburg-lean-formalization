module

public import TriangularGinzburg.DG.Grading

@[expose] public section
noncomputable section

namespace TriangularGinzburg

abbrev ArrowCounts.rotate (q : ArrowCounts) : ArrowCounts := ⟨q.b, q.c, q.a⟩

variable {q : ArrowCounts} {R : Type*} [CommRing R]

abbrev Potential.rotate (W : Potential q R) : Potential q.rotate R :=
  fun j k i => W i j k

namespace DG

variable {u v w : Vertex}

abbrev Vertex.rotate : Vertex → Vertex
  | .A => .C
  | .B => .A
  | .C => .B

theorem Vertex.rotate_three (u : Vertex) : u.rotate.rotate.rotate = u := by
  cases u <;> rfl

abbrev Arrow.rotate : Arrow q u v → Arrow q.rotate u.rotate v.rotate
  | .x i => .z i
  | .y j => .x j
  | .z k => .y k
  | .x' i => .z' i
  | .y' j => .x' j
  | .z' k => .y' k
  | .t r => .t r.rotate

@[simp] theorem Arrow.cost_rotate (g : Arrow q u v) : g.rotate.cost = g.cost := by
  cases g <;> rfl

theorem Arrow.rotate_three (g : Arrow q u v) : HEq g.rotate.rotate.rotate g := by
  cases g
  case' t => cases u
  all_goals rfl

def Path.rotate {u v : Vertex} : Path q u v → Path q.rotate u.rotate v.rotate
  | .nil r => .nil r.rotate
  | .cons g p => .cons g.rotate p.rotate

private theorem cons_heq {i j k : Vertex} (hi : i = u) (hj : j = v) (hk : k = w)
    {g : Arrow q u v} {p : Path q v w} {g' : Arrow q i j} {p' : Path q j k}
    (hg : HEq g' g) (hp : HEq p' p) : HEq (Path.cons g' p') (Path.cons g p) := by
  subst i j k
  rw [eq_of_heq hg, eq_of_heq hp]

theorem Path.rotate_three (p : Path q u v) : HEq p.rotate.rotate.rotate p := by
  induction p with
  | nil r => cases r <;> rfl
  | cons g p ih =>
    exact cons_heq (Vertex.rotate_three _) (Vertex.rotate_three _) (Vertex.rotate_three _)
      g.rotate_three ih

@[simp] theorem Path.weight_rotate (p : Path q u v) : p.rotate.weight = p.weight := by
  induction p with
  | nil => rfl
  | cons g p ih => simp [Path.rotate, Path.weight, ih]

@[simp] theorem Path.degree_rotate (p : Path q u v) : p.rotate.degree = p.degree := by
  induction p with
  | nil => rfl
  | cons g p ih => simp [Path.rotate, Path.degree, ih]

def rotate : Chains q R u v →ₗ[R] Chains q.rotate R u.rotate v.rotate :=
  Finsupp.linearCombination R fun p => basis p.rotate

@[simp] theorem rotate_basis (p : Path q u v) :
    rotate (basis p : Chains q R u v) = basis p.rotate := by
  simp [rotate, basis, Finsupp.linearCombination_single]

theorem rotate_mem {m : ℕ} {n : ℤ} {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    rotate a ∈ piece q.rotate R u.rotate v.rotate m n := by
  refine on_piece _ _ ?_ ha
  intro p hw hd
  rw [rotate_basis]
  exact basis_mem _ (by simpa using hw) (by simpa using hd)

theorem rotate_left (g : Arrow q u v) (a : Chains q R v w) :
    rotate (left g a) = left g.rotate (rotate a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp [Path.rotate]

private theorem rotate_pair {s : Vertex} (g : Arrow q u v) (h : Arrow q v s)
    (a : Chains q R s w) :
    rotate (left g (left h a)) = left g.rotate (left h.rotate (rotate a)) := by
  rw [rotate_left, rotate_left]

theorem rotate_delta (W : Potential q R) (g : Arrow q u v) (a : Chains q R v w) :
    rotate (delta W g a) = delta (Potential.rotate W) g.rotate (rotate a) := by
  cases g
  case' t => cases u
  all_goals simp [delta, LinearMap.sum_apply, Potential.rotate]
  all_goals
    first
      | refine congrArg₂ (· - ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_) <;>
          intro i _ <;> exact rotate_pair _ _ a
      | refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        exact congrArg (_ • ·) (rotate_pair _ _ a)

theorem rotate_dPath (W : Potential q R) (p : Path q u v) :
    rotate (dPath W p) = dPath (Potential.rotate W) p.rotate := by
  induction p with
  | nil => simp [Path.rotate, dPath]
  | cons g p ih =>
    rw [Path.rotate, dPath, dPath, map_add, rotate_delta, rotate_basis, map_smul,
      rotate_left, ih, Arrow.cost_rotate]

theorem rotate_d (W : Potential q R) (a : Chains q R u v) :
    rotate (d W a) = d (Potential.rotate W) (rotate a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp [rotate_dPath]

private theorem basis_heq {i j : Vertex} (hi : i = u) (hj : j = v)
    {p' : Path q i j} {p : Path q u v} (hp : HEq p' p) :
    HEq (basis p' : Chains q R i j) (basis p : Chains q R u v) := by
  subst i j
  rw [eq_of_heq hp]

private theorem chain_heq {i j : Vertex} (hi : i = u) (hj : j = v)
    (f : Chains q R u v → Chains q R i j)
    (hz : f 0 = 0) (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ (r : R) a, f (r • a) = r • f a)
    (hf : ∀ p : Path q u v, HEq (f (basis p)) (basis p : Chains q R u v))
    (a : Chains q R u v) : HEq (f a) a := by
  subst i j
  apply heq_of_eq
  induction a using Finsupp.induction_linear with
  | zero => exact hz
  | add a b ha' hb => rw [ha, ha', hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he, hs, eq_of_heq (hf p)]

theorem rotate_three (a : Chains q R u v) : HEq (rotate (rotate (rotate a))) a := by
  refine chain_heq (q := q) (R := R) u.rotate_three v.rotate_three (fun x => rotate (rotate (rotate x)))
    (by simp) (by intros; simp) (by intros; simp) ?_ a
  intro p
  simp only [rotate_basis]
  exact basis_heq (q := q) (R := R) u.rotate_three v.rotate_three p.rotate_three

private theorem boundary_heq {i j : Vertex} (hi : i = u) (hj : j = v)
    {a : Chains q R u v} {b : Chains q R i j} {m : ℕ} {n : ℤ} {W : Potential q R}
    (he : HEq b a) (hb : ∃ t ∈ piece q R i j m n, d W t = b) :
    ∃ t ∈ piece q R u v m n, d W t = a := by
  subst i j
  rwa [eq_of_heq he] at hb

end DG

open DG

theorem GinzburgRegular.rotate {W : Potential q R} (h : GinzburgRegular W) :
    GinzburgRegular (Potential.rotate W) := by
  intro u v m n hn a ha hz
  have cycle : d W (DG.rotate (DG.rotate a)) = 0 := by
    change d (Potential.rotate (Potential.rotate (Potential.rotate W))) _ = 0
    rw [← rotate_d, ← rotate_d, hz, map_zero, map_zero]
  obtain ⟨b, hb, hd⟩ := h _ _ m n hn _ (rotate_mem (rotate_mem ha)) cycle
  apply boundary_heq u.rotate_three v.rotate_three (rotate_three a)
  exact ⟨DG.rotate b, rotate_mem hb, by rw [← rotate_d, hd]⟩

theorem ginzburgRegular_rotate_iff (W : Potential q R) :
    GinzburgRegular (Potential.rotate W) ↔ GinzburgRegular W :=
  ⟨fun h => h.rotate.rotate, fun h => h.rotate⟩

end TriangularGinzburg
