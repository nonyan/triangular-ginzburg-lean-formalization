module

public import TriangularGinzburg.PBW.Order
public import TriangularGinzburg.PBW.Leading

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG.PBW

open Path

variable {q : ArrowCounts} {u v w s : Vertex} {R : Type*} [CommRing R]
  {B : ℕ} {code : ∀ {i j}, Arrow q i j → ℕ}

/-- Append a common path on the right, without any graded reversal. -/
def append {u v : Vertex} : Path q u v → Path q v w → Path q u w
  | nil _, p => p
  | cons g t, p => cons g (append t p)

theorem weight_append (t : Path q u v) (p : Path q v w) :
    (append t p).weight = t.weight + p.weight := by
  induction t with
  | nil => simp [append,weight]
  | cons h t ih => simp [append,weight,ih,add_assoc]

theorem append_injective (p : Path q v w) :
    Function.Injective (fun t : Path q u v => append t p) := by
  intro t a he
  change append t p = append a p at he
  have hw := congrArg Path.weight he
  rw [weight_append,weight_append] at hw
  induction t with
  | nil =>
    cases a with
    | nil => rfl
    | cons => simp only [weight] at hw; omega
  | cons g t ih =>
    cases a with
    | nil => simp only [weight] at hw; omega
    | cons f a =>
      rw [append,append] at he
      obtain ⟨rfl,hf,ha⟩ := Path.cons.inj he
      cases eq_of_heq hf
      rw [ih (p := p) (a := a) (eq_of_heq ha) (by
        simp only [weight] at hw
        omega)]

theorem value_append (B : ℕ) (code : ∀ {i j}, Arrow q i j → ℕ)
    (t : Path q u v) (p : Path q v w) :
    value B code (append t p) = value B code t * B ^ p.weight + value B code p := by
  induction t with
  | nil => simp [append,value]
  | cons g t ih =>
    rw [append,value,value,weight_append,ih,pow_add,add_mul,mul_assoc,add_assoc]

theorem prefixLen_append_le (t : Path q u v) (p : Path q v w) :
    prefixLen t ≤ prefixLen (append t p) := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons g t ih =>
    rw [append,prefixLen,prefixLen]
    split
    · exact Nat.succ_le_succ (ih p)
    · exact le_rfl

theorem prefixLen_append_eq (t : Path q u v) (p : Path q v w)
    (h : prefixLen t < t.weight) : prefixLen (append t p) = prefixLen t := by
  induction t with
  | nil => simp [prefixLen,weight] at h
  | cons g t ih =>
    by_cases hg : g.cost = 0
    · simp only [prefixLen,weight,hg,ite_true] at h
      simp [append,prefixLen,hg,ih p (by omega)]
    · simp [append,prefixLen,hg]

theorem rank_append_lt (hB : 0 < B) {t l : Path q u v} (p : Path q v w)
    (hw : t.weight = l.weight) (hr : rank B code t < rank B code l) :
    rank B code (append t p) < rank B code (append l p) := by
  have he : (append t p).weight = (append l p).weight := by simp [weight_append,hw]
  rcases lt_trichotomy (value B code t) (value B code l) with h|h|h
  · apply rank_lt_of_value_lt B code he
    rw [value_append,value_append]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hB)) _
  · unfold rank at hr ⊢
    rw [hw,h] at hr
    have hp := Nat.lt_of_add_lt_add_left hr
    have ht := prefixLen_le_weight l
    rw [he,value_append,value_append,h,prefixLen_append_eq t p (by omega)]
    exact Nat.add_lt_add_left (lt_of_lt_of_le hp (prefixLen_append_le l p)) _
  · exact ((rank_lt_of_value_lt B code hw.symm h).not_ge hr.le).elim

def appendMap (p : Path q v w) : Chains q R u v →ₗ[R] Chains q R u w :=
  Finsupp.lmapDomain R R (fun t => append t p)

@[simp] theorem appendMap_basis (p : Path q v w) (t : Path q u v) :
    appendMap p (basis t : Chains q R u v) = basis (append t p) := by
  simp [appendMap,basis,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem appendMap_apply (p : Path q v w) (a : Chains q R u v) (t : Path q u v) :
    appendMap p a (append t p) = a t :=
  Finsupp.mapDomain_apply_of_injective (append_injective p) a t

theorem appendMap_support (p : Path q v w) (a : Chains q R u v) (t : Path q u w)
    (h : appendMap p a t ≠ 0) : ∃ x, append x p = t ∧ a x ≠ 0 := by
  have hr : t ∈ Set.range (fun x : Path q u v => append x p) := by
    by_contra hn
    exact h (Finsupp.mapDomain_of_notMem_range a _ hn)
  obtain ⟨x,rfl⟩ := hr
  exact ⟨x,rfl,by rwa [appendMap_apply] at h⟩

theorem appendMap_delta (W : Potential q R) (g : Arrow q u v) (p : Path q v w) :
    appendMap p (delta W g (basis (nil v))) = delta W g (basis p) := by
  cases g
  case' t => cases u
  all_goals simp [delta,LinearMap.sum_apply,append]

variable {W : Potential q R} {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v}

theorem Leads.delta_suffix
    (h : Leads (rank B code) (delta W g (basis (nil v))) (cons a (cons b (nil v))))
    (hB : 0 < B) (p : Path q v w) :
    Leads (rank B code) (delta W g (basis p)) (cons a (cons b p)) := by
  rw [← appendMap_delta]
  let l := cons a (cons b (nil v))
  change Leads _ _ (append l p)
  refine ⟨by rw [appendMap_apply]; exact h.1, ?_⟩
  intro t ht hn
  obtain ⟨x,rfl,hx⟩ := appendMap_support p _ _ ht
  have hd := delta_basis_mem W g (nil v)
  exact rank_append_lt hB p
    ((piece_support hd hx).1.trans (piece_support hd h.1).1.symm)
    (h.2 x hx (fun e => hn (congrArg (fun y => append y p) e)))

theorem deltaBound_of_nil
    (h : ∀ {u v : Vertex} (g : Arrow q u v) (t : Path q u v),
      delta W g (basis (nil v)) t ≠ 0 → value B code t ≤ value B code (cons g (nil v))) :
    DeltaBound B code W := by
  intro u v w g p t ht
  rw [← appendMap_delta] at ht
  obtain ⟨x,rfl,hx⟩ := appendMap_support p _ _ ht
  change value B code (append x p) ≤ value B code (append (cons g (nil v)) p)
  rw [value_append,value_append]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (h g x hx)) _

end TriangularGinzburg.DG.PBW
