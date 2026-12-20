module
public import TriangularGinzburg.PBW.Leading
public import TriangularGinzburg.PBW.Order
public import TriangularGinzburg.PBW.Matching
public import TriangularGinzburg.PBW.Elimination

@[expose] public section
namespace TriangularGinzburg.DG.PBW

open Path
variable {q : ArrowCounts} {K : Type*} [Field K] {u v s w : Vertex}
  (B : ℕ) (code : ∀ {u v}, Arrow q u v → ℕ) (L : Rules q) (W : Potential q K)

def Codes : Prop :=
  ∀ {u v s} {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v},
    L.rel g a b → code g = code a * B ^ (b.cost + 1) + code b

def LocalLeads : Prop :=
  ∀ {u v s w} {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v},
    L.rel g a b → ∀ p : Path q v w,
      Leads (rank B code) (delta W g (basis p)) (.cons a (.cons b p))

variable {B code L W}

theorem Codes.expand (hc : Codes B code L)
    {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v}
    (h : L.rel g a b) (p : Path q v w) :
    value B code (.cons g p) = value B code (.cons a (.cons b p)) := by
  simp only [value, weight, hc h, pow_add, add_mul, mul_assoc, add_assoc]

theorem LocalLeads.bound (hl : LocalLeads B code L W) (hc : Codes B code L) :
    DeltaBound B code W := by
  intro u v w g p t ht
  by_cases h : 0 < g.cost
  · obtain ⟨s,a,b,e⟩ := L.total g h
    rw [hc.expand e p]
    by_contra! hlt
    have hw := (piece_support (delta_basis_mem W g p) ht).1
    have hw' := (piece_support (delta_basis_mem W g p) (hl e p).1).1
    have hr := rank_lt_of_value_lt B code (hw'.trans hw.symm) hlt
    exact (not_lt_of_ge hr.le) ((hl e p).2 t ht (fun he => by rw [he] at hr; exact lt_irrefl _ hr))
  cases g <;> simp [Arrow.cost,delta] at h ht

theorem Pair.leading {p t : Path q u w} (hp : Pair L p t)
    (hl : LocalLeads B code L W) (hc : Codes B code L) :
    Leads (rank B code) (dPath W p) t := by
  induction hp with
  | head e p =>
    obtain ⟨ha,hg⟩ := L.shape e
    exact (hl e p).dPath_cons (rank_tail_lt B code (hl.bound hc) _ _ _ p
      (by omega) ha (Pair.head e p).grading.1 (hc.expand e p))
  | skip h _ _ ih =>
    exact ih.dPath_ordinary h (fun _ _ => rank_cons_lt B code _ h)

theorem regular (hc : Codes B code L) (hl : LocalLeads B code L W) : GinzburgRegular W :=
  TriangularGinzburg.PBW.regular_of_pairs W (rank B code) (Pair L) (pair_cover L)
    (fun h => h.grading) (fun h e => h.left_unique e) (fun h => h.leading hl hc)

end TriangularGinzburg.DG.PBW
