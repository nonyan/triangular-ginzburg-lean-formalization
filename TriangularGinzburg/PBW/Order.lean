module

public import TriangularGinzburg.DG.Finite

/-! A natural-valued order for cancelling leading terms of Ginzburg boundaries. -/

@[expose] public section
namespace TriangularGinzburg.DG.PBW

variable {q : ArrowCounts} {u v w s : Vertex} {R : Type*} [CommRing R]
  (B : ℕ) (code : ∀ {i j}, Arrow q i j → ℕ)

def value {u v : Vertex} : Path q u v → ℕ
  | .nil _ => 0
  | .cons g p => code g * B ^ p.weight + value p

def prefixLen {u v : Vertex} : Path q u v → ℕ
  | .nil _ => 0
  | .cons g p => if g.cost = 0 then prefixLen p + 1 else 0

def rank (p : Path q u v) : ℕ :=
  value B code p * (p.weight + 1) + prefixLen p

theorem prefixLen_le_weight (p : Path q u v) : prefixLen p ≤ p.weight := by
  induction p with
  | nil => exact le_refl _
  | cons g p ih =>
    rw [Path.weight, prefixLen]
    split <;> omega

theorem rank_lt_of_value_lt {p t : Path q u v} (hw : p.weight = t.weight)
    (h : value B code p < value B code t) : rank B code p < rank B code t := by
  have e := Nat.mul_le_mul_right (p.weight + 1) h
  rw [Nat.succ_mul] at e
  have := prefixLen_le_weight p
  unfold rank
  rw [← hw]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le this) _)
    (e.trans (Nat.le_add_right _ _))

theorem rank_cons_lt (a : Arrow q u v) (ha : a.cost = 0) {p t : Path q v w}
    (hw : p.weight = t.weight) (h : rank B code p < rank B code t) :
    rank B code (.cons a p) < rank B code (.cons a t) := by
  have ht : (Path.cons a p).weight = (Path.cons a t).weight := by simp [Path.weight, hw]
  rcases lt_trichotomy (value B code p) (value B code t) with h' | h' | h'
  · apply rank_lt_of_value_lt B code ht
    simp [value, hw, h']
  · unfold rank at h ⊢
    rw [hw, h'] at h
    simp only [value, prefixLen, ha, ite_true, ht, hw, h']
    exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.lt_of_add_lt_add_left h)) _
  · exact False.elim ((rank_lt_of_value_lt B code hw.symm h').not_ge h.le)

theorem piece_support {m : ℕ} {n : ℤ} {x : Chains q R u v} {p : Path q u v}
    (hx : x ∈ piece q R u v m n) (hp : x p ≠ 0) : p.weight = m ∧ p.degree = n := by
  have he : x ∈ Finsupp.supported R R {p : Path q u v | p.weight = m ∧ p.degree = n} := by
    rw [Finsupp.supported_eq_span_single]
    exact hx
  exact (Finsupp.mem_supported R _).mp he (Finsupp.mem_support_iff.mpr hp)

theorem left_support_order {g : Arrow q u v} {x : Chains q R v w} {p : Path q u w}
    (hp : left g x p ≠ 0) : ∃ t, x t ≠ 0 ∧ p = .cons g t := by
  classical
  rw [left, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum] at hp
  obtain ⟨t,ht,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  refine ⟨t, Finsupp.mem_support_iff.mp ht, ?_⟩
  by_contra hn
  simp [basis, Ne.symm hn] at he

def DeltaBound (W : Potential q R) : Prop :=
  ∀ {u v w : Vertex} (g : Arrow q u v) (p : Path q v w) (t : Path q u w),
    delta W g (basis p) t ≠ 0 → value B code t ≤ value B code (.cons g p)

variable {W : Potential q R}

theorem dPath_value_le (hd : DeltaBound B code W) (p : Path q u v) (t : Path q u v)
    (ht : dPath W p t ≠ 0) : value B code t ≤ value B code p := by
  induction p with
  | nil => simp [dPath] at ht
  | cons g p ih =>
    rw [dPath, Finsupp.add_apply] at ht
    by_cases hδ : delta W g (basis p) t = 0
    · rw [hδ, zero_add, Finsupp.smul_apply] at ht
      have hh : left g (dPath W p) t ≠ 0 := fun h => ht (by rw [h, smul_zero])
      obtain ⟨a, ha, rfl⟩ := left_support_order hh
      have hw := (piece_support (dPath_mem W p) ha).1
      rw [value, value, hw]
      exact Nat.add_le_add_left (ih a ha) _
    · exact hd g p t hδ

theorem rank_tail_lt (hd : DeltaBound B code W) (g : Arrow q u v)
    (a : Arrow q u s) (b : Arrow q s v) (p : Path q v w)
    (hg : 0 < g.cost) (ha : a.cost = 0)
    (hw : (Path.cons g p).weight = (Path.cons a (.cons b p)).weight)
    (hv : value B code (.cons g p) = value B code (.cons a (.cons b p)))
    (t : Path q v w) (ht : dPath W p t ≠ 0) :
    rank B code (.cons g t) < rank B code (.cons a (.cons b p)) := by
  have wt := (piece_support (dPath_mem W p) ht).1
  have hval : value B code (.cons g t) ≤ value B code (.cons a (.cons b p)) := by
    rw [← hv, value, value, wt]
    exact Nat.add_le_add_left (dPath_value_le B code hd p t ht) _
  have he : (Path.cons g t).weight = (Path.cons a (.cons b p)).weight := by
    rw [← hw, Path.weight, Path.weight, wt]
  have e := Nat.mul_le_mul_right ((Path.cons a (.cons b p)).weight + 1) hval
  unfold rank
  rw [he, prefixLen, ite_eq_right hg.ne', prefixLen, ite_eq_left ha]
  exact Nat.add_lt_add_of_le_of_lt e (Nat.succ_pos _)

end TriangularGinzburg.DG.PBW
