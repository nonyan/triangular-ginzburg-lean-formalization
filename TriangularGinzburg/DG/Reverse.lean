module

public import TriangularGinzburg.DG.Grading

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG.Reverse

open Arrow Vertex

variable {q : ArrowCounts} {u v w s : Vertex} {R : Type*} [CommRing R]

abbrev swap (q : ArrowCounts) : ArrowCounts := ⟨q.b,q.a,q.c⟩
def op (W : Potential q R) : Potential (swap q) R := fun j i k => W i j k

abbrev flip : Vertex → Vertex
  | A => Vertex.C
  | B => B
  | Vertex.C => A

def mirror : Arrow q u v → Arrow (swap q) (flip v) (flip u)
  | x i => y i
  | y j => x j
  | z k => z k
  | x' i => y' i
  | y' j => x' j
  | z' k => z' k
  | t a => t (flip a)

@[simp] theorem cost_mirror (g : Arrow q u v) : (mirror g).cost = g.cost := by
  cases g <;> rfl

def sign (R : Type*) [CommRing R] (n m : ℕ) : R :=
  if n = 1 ∧ m = 1 then -1 else 1

def push {u v : Vertex} : Path q u v → Arrow q v w → Chains q R u w
  | .nil _, g => (if g.cost = 2 then (-1 : R) else 1) • basis (.cons g (.nil _))
  | .cons h p, g => sign R g.cost h.cost • left h (push p g)

def right (g : Arrow q v w) : Chains q R u v →ₗ[R] Chains q R u w :=
  Finsupp.linearCombination R (fun p => push p g)

@[simp] private theorem right_basis (g : Arrow q v w) (p : Path q u v) :
    right g (basis p : Chains q R u v) = push p g := by
  simp [basis, right, Finsupp.linearCombination_single]

private theorem right_left (g : Arrow q w s) (h : Arrow q u v) (a : Chains q R v w) :
    right g (left h a) = sign R g.cost h.cost • left h (right g a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb,smul_add]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp [push,smul_comm r]

/-- Signed right insertion of the differential of the generator. -/
private def rd (W : Potential q R) : Arrow q v w → (Chains q R u v →ₗ[R] Chains q R u w)
  | x _ | y _ | z _ => 0
  | x' i => ∑ j, ∑ k, W i j k • (right (z k)).comp (right (y j))
  | y' j => ∑ k, ∑ i, W i j k • (right (x i)).comp (right (z k))
  | z' k => ∑ i, ∑ j, W i j k • (right (y j)).comp (right (x i))
  | t A => (∑ k : Fin q.c, (right (z k)).comp (right (z' k))) -
      ∑ i : Fin q.a, (right (x' i)).comp (right (x i))
  | t B => (∑ i : Fin q.a, (right (x i)).comp (right (x' i))) -
      ∑ j : Fin q.b, (right (y' j)).comp (right (y j))
  | t Vertex.C => (∑ j : Fin q.b, (right (y j)).comp (right (y' j))) -
      ∑ k : Fin q.c, (right (z' k)).comp (right (z k))

private theorem right_delta (W : Potential q R) (g : Arrow q w s) (h : Arrow q u v)
    (a : Chains q R v w) :
    right g (delta W h a) = sign R g.cost (if h.cost = 1 then 0 else 1) • delta W h (right g a) := by
  cases h
  case' t => cases u
  all_goals by_cases hg : g.cost = 1 <;>
    simp [delta,LinearMap.sum_apply,right_left,sign,hg,cost.eq_1,cost.eq_2,cost.eq_3,cost.eq_4,cost.eq_5,cost.eq_6,cost.eq_7,Finset.sum_neg_distrib,neg_add_eq_sub]

private theorem rd_left (W : Potential q R) (g : Arrow q w s) (h : Arrow q u v)
    (a : Chains q R v w) :
    rd W g (left h a) = sign R (if g.cost = 1 then 0 else 1) h.cost • left h (rd W g a) := by
  cases g
  case' t => cases w
  all_goals by_cases hh : h.cost = 1 <;>
    simp [rd,LinearMap.sum_apply,right_left,sign,hh,cost.eq_1,cost.eq_2,cost.eq_3,cost.eq_4,cost.eq_5,cost.eq_6,cost.eq_7,Finset.sum_neg_distrib,neg_add_eq_sub]

private theorem pow_cost (g : Arrow q u v) :
    (-1 : R)^g.cost = if g.cost = 1 then -1 else 1 := by
  cases g <;> simp [cost]

private theorem d_right_basis (W : Potential q R) (g : Arrow q v w) (p : Path q u v) :
    d W (right g (basis p)) = rd W g (basis p) + (-1 : R)^g.cost • right g (d W (basis p)) := by
  induction p with
  | nil =>
    cases g
    case' t => cases w
    all_goals simp [push,dPath,delta,rd,LinearMap.sum_apply,cost,sign]
  | cons h p ih =>
    rw [← left_basis, right_left, map_smul, d_left, ih, rd_left, d_left, map_add (right g), right_delta,
      map_smul (right g), right_left, pow_cost g, pow_cost h]
    by_cases hg : g.cost = 1 <;> by_cases hh : h.cost = 1 <;>
      simp [hg,hh,sign,add_comm,add_left_comm,add_assoc]

private theorem d_right (W : Potential q R) (g : Arrow q v w) (a : Chains q R u v) :
    d W (right g a) = rd W g a + (-1 : R)^g.cost • right g (d W a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add, add_add_add_comm]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp only [map_smul,d_right_basis,smul_add]
    rw [smul_comm]

def reversePath {u v : Vertex} : Path q u v → Chains (swap q) R (flip v) (flip u)
  | .nil _ => basis (.nil _)
  | .cons h p => right (mirror h) (reversePath p)

def rev : Chains q R u v →ₗ[R] Chains (swap q) R (flip v) (flip u) :=
  Finsupp.linearCombination R reversePath

@[simp] theorem rev_basis (p : Path q u v) :
    rev (basis p : Chains q R u v) = reversePath p := by
  simp [basis,rev,Finsupp.linearCombination_single]

theorem rev_left (g : Arrow q u v) (a : Chains q R v w) :
    rev (left g a) = right (mirror g) (rev a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp [reversePath]

set_option maxHeartbeats 800000 in
private theorem rev_delta (W : Potential q R) (g : Arrow q u v) (a : Chains q R v w) :
    rev (delta W g a) = rd (op W) (mirror g) (rev a) := by
  cases g
  case' t => cases u
  all_goals simp [delta, LinearMap.sum_apply]
  all_goals simp [mirror,rd,flip,LinearMap.sum_apply,op]
  all_goals first
    | apply congrArg₂ (· - ·) <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      rw [rev_left,rev_left] <;> rfl
    | rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [rev_left,rev_left]
      rfl

theorem rev_d_basis (W : Potential q R) (p : Path q u v) :
    rev (d W (basis p)) = d (op W) (rev (basis p)) := by
  induction p with
  | nil => simp [reversePath,dPath]
  | cons h p ih =>
    rw [← left_basis,d_left,map_add,rev_delta,map_smul,rev_left,ih,rev_left,d_right,cost_mirror]

theorem rev_d (W : Potential q R) (a : Chains q R u v) :
    rev (d W a) = d (op W) (rev a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp only [map_smul,rev_d_basis]

private theorem rev_right_basis (g : Arrow q v w) (p : Path q u v) :
    rev (right g (basis p : Chains q R u v)) = left (mirror g) (rev (basis p)) := by
  induction p with
  | nil =>
    simp [push,reversePath]
    split <;> simp_all [reversePath,push]
  | cons h p ih =>
    rw [← left_basis,right_left,map_smul,rev_left,ih,rev_left,right_left,cost_mirror,cost_mirror]
    by_cases hg : g.cost = 1 <;> by_cases hh : h.cost = 1 <;> simp [sign,hg,hh]

theorem rev_right (g : Arrow q v w) (a : Chains q R u v) :
    rev (right g a) = left (mirror g) (rev a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp only [map_smul,rev_right_basis]

private theorem flip_flip (u : Vertex) : flip (flip u) = u := by cases u <;> rfl

private theorem left_heq {i j k : Vertex} (hi : i = u) (hj : j = v) (hk : k = w)
    {g : Arrow q i j} {h : Arrow q u v} (hg : HEq g h)
    {a : Chains q R j k} {b : Chains q R v w} (ha : HEq a b) :
    HEq (left g a) (left h b) := by
  subst i j k
  rw [eq_of_heq hg,eq_of_heq ha]

private theorem mirror_mirror (g : Arrow q u v) : HEq (mirror (mirror g)) g := by
  cases g
  case' t => cases u
  all_goals rfl

theorem rev_rev_basis (p : Path q u v) :
    HEq (rev (rev (basis p : Chains q R u v))) (basis p : Chains q R u v) := by
  induction p with
  | nil a => simp only [rev_basis,reversePath]; cases a <;> rfl
  | cons h p ih =>
    rw [← left_basis,rev_left,rev_right]
    exact left_heq (flip_flip _) (flip_flip _) (flip_flip _) (mirror_mirror h) ih

private theorem chain_heq {i j : Vertex} (hi : i = u) (hj : j = v)
    (f : Chains q R u v →ₗ[R] Chains q R i j)
    (hf : ∀ p : Path q u v, HEq (f (basis p)) (basis p : Chains q R u v))
    (a : Chains q R u v) : HEq (f a) a := by
  subst i j
  apply heq_of_eq
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he,map_smul,eq_of_heq (hf p)]

theorem rev_rev (a : Chains q R u v) : HEq (rev (rev a)) a :=
  chain_heq (flip_flip u) (flip_flip v) ((rev (q := swap q) (R := R)).comp (rev (q := q) (u := u) (v := v))) (fun p => rev_rev_basis p) a

private theorem push_mem (g : Arrow q v w) (p : Path q u v) :
    (push p g : Chains q R u w) ∈ piece q R u w (g.cost + 1 + p.weight)
      (-(g.cost : ℤ) + p.degree) := by
  induction p with
  | nil =>
    rw [push]
    exact Submodule.smul_mem _ _ (basis_mem _ rfl rfl)
  | cons h p ih =>
    rw [push,Path.weight,Path.degree,add_left_comm (g.cost + 1),add_left_comm (-(g.cost : ℤ))]
    exact Submodule.smul_mem _ _ (left_mem h (ih g))

theorem right_mem (g : Arrow q v w) {m : ℕ} {n : ℤ}
    {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    right g a ∈ piece q R u w (g.cost + 1 + m) (-(g.cost : ℤ) + n) := by
  refine on_piece _ _ ?_ ha
  rintro p rfl rfl
  rw [right_basis]
  exact push_mem _ _

theorem rev_mem {m : ℕ} {n : ℤ} {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    rev a ∈ piece (swap q) R (flip v) (flip u) m n := by
  refine on_piece _ _ ?_ ha
  rintro p rfl rfl
  clear ha a
  induction p with
  | nil => rw [rev_basis,reversePath]; exact basis_mem _ rfl rfl
  | cons h p ih =>
    rw [← left_basis,rev_left,Path.weight,Path.degree,← cost_mirror h]
    exact right_mem (mirror h) ih

private theorem boundary_heq {i j : Vertex} (hi : i = u) (hj : j = v)
    {a : Chains q R u v} {b : Chains q R i j} {m : ℕ} {n : ℤ} {W : Potential q R}
    (he : HEq b a) (hb : ∃ t ∈ piece q R i j m n, d W t = b) :
    ∃ t ∈ piece q R u v m n, d W t = a := by
  subst i j
  rwa [eq_of_heq he] at hb

theorem regular_op {W : Potential q R} (h : GinzburgRegular W) :
    GinzburgRegular (op W) := by
  intro u v m n hn a ha hz
  have cycle : d W (rev a) = 0 := by
    change d (op (op W)) _ = 0
    rw [← rev_d,hz,map_zero]
  obtain ⟨b,hb,hd⟩ := h _ _ m n hn _ (rev_mem ha) cycle
  apply boundary_heq (flip_flip u) (flip_flip v) (rev_rev a)
  exact ⟨rev b,rev_mem hb,by rw [← rev_d,hd]⟩

theorem regular_op_iff (W : Potential q R) :
    GinzburgRegular (op W) ↔ GinzburgRegular W :=
  ⟨fun h => regular_op h, fun h => regular_op h⟩

end TriangularGinzburg.DG.Reverse

namespace TriangularGinzburg

abbrev ArrowCounts.reverse (q : ArrowCounts) : ArrowCounts := DG.Reverse.swap q

variable {q : ArrowCounts} {R : Type*} [CommRing R]

abbrev Potential.reverse (W : Potential q R) : Potential q.reverse R := DG.Reverse.op W

theorem GinzburgRegular.reverse {W : Potential q R} (h : GinzburgRegular W) :
    GinzburgRegular (Potential.reverse W) :=
  DG.Reverse.regular_op h

theorem ginzburgRegular_reverse_iff (W : Potential q R) :
    GinzburgRegular (Potential.reverse W) ↔ GinzburgRegular W :=
  DG.Reverse.regular_op_iff W

end TriangularGinzburg
