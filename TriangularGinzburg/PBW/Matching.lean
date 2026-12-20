module
public import TriangularGinzburg.DG.Grading

@[expose] public section
namespace TriangularGinzburg.DG.PBW
open Path
variable {q : ArrowCounts} {u v w s : Vertex}

structure Rules (q : ArrowCounts) where
  rel : ∀ {u v s : Vertex}, Arrow q u v → Arrow q u s → Arrow q s v → Prop
  shape : ∀ {u v s} {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v},
    rel g a b → a.cost = 0 ∧ g.cost = b.cost + 1
  total : ∀ {u v} (g : Arrow q u v), 0 < g.cost →
    ∃ (s : Vertex) (a : Arrow q u s) (b : Arrow q s v), rel g a b
  unique : ∀ {u v s} {g f : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v},
    rel g a b → rel f a b → g = f
  overlap : ∀ {u v s w} {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v}
    {x : Arrow q w u} {y : Arrow q w s}, rel g a b → rel y x a →
    ∃ z : Arrow q w v, rel z x g

variable (L : Rules q)

def Redex {u v} : Path q u v → Prop
  | cons a (cons b _) => ∃ g, L.rel g a b
  | _ => False

inductive Pair (L : Rules q) : ∀ {u v}, Path q u v → Path q u v → Prop
  | head {u v s w : Vertex} {g : Arrow q u v} {a : Arrow q u s} {b : Arrow q s v}
      (h : L.rel g a b) (p : Path q v w) : Pair L (cons g p) (cons a (cons b p))
  | skip {u v w : Vertex} {g : Arrow q u v} {p t : Path q v w} (h : g.cost = 0)
      (hn : ¬ Redex L (cons g t)) (hp : Pair L p t) : Pair L (cons g p) (cons g t)

variable {L} {p t : Path q u w}

theorem Pair.grading (hp : Pair L p t) :
    p.weight = t.weight ∧ p.degree = t.degree - 1 := by
  induction hp with
  | head h p =>
    obtain ⟨ha,hg⟩ := L.shape h
    simp only [weight,degree,ha,hg]
    constructor <;> omega
  | skip h hn hp ih =>
    simp only [weight,degree]
    constructor <;> omega

theorem Pair.left_unique (hp : Pair L p t) {r : Path q u w} (hr : Pair L r t) : p = r := by
  induction hp with
  | head h p =>
    cases hr with
    | head e => rw [L.unique h e]
    | skip _ hn => exact False.elim (hn ⟨_,h⟩)
  | skip _ hn _ ih =>
    cases hr with
    | head e => exact False.elim (hn ⟨_,e⟩)
    | skip _ _ he => rw [ih he]

theorem Pair.pull (hp : Pair L p t) (g : Arrow q v u)
    (h : Redex L (cons g t)) : Redex L (cons g p) := by
  cases hp with
  | head e => obtain ⟨_,f⟩ := h; exact L.overlap e f
  | skip => exact h

theorem contract (h : Redex L p) : ∃ r, Pair L r p := by
  cases p with
  | nil => contradiction
  | cons a p =>
    cases p with
    | nil => contradiction
    | cons b t => obtain ⟨_,e⟩ := h; exact ⟨_,.head e t⟩

theorem pair_cover (L : Rules q) (p : Path q u w) (h : p.degree < 0) :
    (∃ t, Pair L p t) ∨ ∃ r, Pair L r p := by
  induction p with
  | nil => simp [degree] at h
  | cons g p ih =>
    by_cases hg : g.cost = 0
    · by_cases hr : Redex L (cons g p)
      · exact .inr (contract hr)
      rw [degree,hg] at h
      rcases ih (by omega) with ⟨t,ht⟩|⟨r,hr'⟩
      · exact .inl ⟨_,.skip hg (fun e => hr (ht.pull g e)) ht⟩
      · exact .inr ⟨_,.skip hg hr hr'⟩
    obtain ⟨_,_,_,e⟩ := L.total g (by omega)
    exact .inl ⟨_,.head e p⟩

end TriangularGinzburg.DG.PBW
