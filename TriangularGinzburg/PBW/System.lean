module

public import TriangularGinzburg.PBW.Direct
public import TriangularGinzburg.PBW.Quadratic
public import TriangularGinzburg.PBW.Loop
public import TriangularGinzburg.PBW.Suffix
public import TriangularGinzburg.Numeric.Cover
public import TriangularGinzburg.Witness

/-! A general 0/1 PBW data structure feeding directly into `DG.PBW.regular`,
together with simultaneous extension (§6.2). -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG.PBW

open Vertex Arrow Path

def Lex2 {α β : Type*} (f : α → ℕ) (g : β → ℕ) (x y : α × β) : Prop :=
  f x.1 < f y.1 ∨ (f x.1 = f y.1 ∧ g x.2 < g y.2)

theorem lex2_val {α β : Type*} {f : α → ℕ} {g : β → ℕ} {B : ℕ}
    (hg : ∀ b, g b < B) {x y : α × β} (h : Lex2 f g x y) :
    f x.1 * B + g x.2 < f y.1 * B + g y.2 := by
  rcases h with hlt | ⟨heq, hlt⟩
  · have h1 : (f x.1 + 1) * B ≤ f y.1 * B := Nat.mul_le_mul_right B hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := hg x.2
    omega
  · rw [heq]
    omega

/-- Combinatorial data for a 0/1 triangular cubic potential whose differentials
admit a direct leading-term cancellation on the Ginzburg dg complex. -/
structure PBWSystem (q : ArrowCounts) where
  supp : Fin q.a → Fin q.b → Fin q.c → Prop
  B : ℕ
  hB : 0 < B
  cx : Fin q.a → ℕ
  cy : Fin q.b → ℕ
  cz : Fin q.c → ℕ
  cx_lt : ∀ i, cx i < B
  cy_lt : ∀ j, cy j < B
  cz_lt : ∀ k, cz k < B
  lx : Fin q.a → Fin q.b × Fin q.c
  ly : Fin q.b → Fin q.c × Fin q.a
  lz : Fin q.c → Fin q.a × Fin q.b
  supp_lx : ∀ i, supp i (lx i).1 (lx i).2
  supp_ly : ∀ j, supp (ly j).2 j (ly j).1
  supp_lz : ∀ k, supp (lz k).1 (lz k).2 k
  top_lx : ∀ i j k, supp i j k → (j, k) ≠ lx i → Lex2 cy cz (j, k) (lx i)
  top_ly : ∀ i j k, supp i j k → (k, i) ≠ ly j → Lex2 cz cx (k, i) (ly j)
  top_lz : ∀ i j k, supp i j k → (i, j) ≠ lz k → Lex2 cx cy (i, j) (lz k)
  lx_inj : Function.Injective lx
  ly_inj : Function.Injective ly
  lz_inj : Function.Injective lz
  px : Fin q.a
  py : Fin q.b
  pz : Fin q.c
  px_top : ∀ i, i ≠ px → cx i < cx px
  py_top : ∀ j, j ≠ py → cy j < cy py
  pz_top : ∀ k, k ≠ pz → cz k < cz pz
  px_unused : ∀ j, (ly j).2 ≠ px
  py_unused : ∀ k, (lz k).2 ≠ py
  pz_unused : ∀ i, (lx i).2 ≠ pz
  overlapA : ∀ k i, (lz k).2 = (lx i).1 → (lz k).1 = px ∧ i = px
  overlapB : ∀ i j, (lx i).2 = (ly j).1 → (lx i).1 = py ∧ j = py
  overlapC : ∀ j k, (ly j).2 = (lz k).1 → (ly j).1 = pz ∧ k = pz

namespace PBWSystem

variable {q : ArrowCounts} (S : PBWSystem q)

/-- The 0/1 integral potential associated to `S.supp`. -/
def potential : Potential q ℤ :=
  fun i j k => by classical exact if S.supp i j k then 1 else 0

theorem specialize_ne_zero (K : Type*) [Field K] (i : Fin q.a) (j : Fin q.b) (k : Fin q.c) :
    specialize K S.potential i j k ≠ 0 ↔ S.supp i j k := by
  classical
  unfold specialize potential
  by_cases h : S.supp i j k <;> simp [h]

def Rel : ∀ {u v s : Vertex}, Arrow q u v → Arrow q u s → Arrow q s v → Prop
  | _, _, _, .x' i, .y j, .z k => S.lx i = (j, k)
  | _, _, _, .y' j, .z k, .x i => S.ly j = (k, i)
  | _, _, _, .z' k, .x i, .y j => S.lz k = (i, j)
  | _, _, _, .t .A, .x i, .x' i' => i = S.px ∧ i' = S.px
  | _, _, _, .t .B, .y j, .y' j' => j = S.py ∧ j' = S.py
  | _, _, _, .t .C, .z k, .z' k' => k = S.pz ∧ k' = S.pz
  | _, _, _, _, _, _ => False

def rules : Rules q where
  rel := S.Rel
  shape := by
    intro u v s g a b h
    cases g <;> cases a <;> cases b <;> simp [Rel, Arrow.cost] at h ⊢
  total := by
    intro u v g hg
    cases g with
    | x i | y j | z k => simp [Arrow.cost] at hg
    | x' i => exact ⟨_, .y (S.lx i).1, .z (S.lx i).2, rfl⟩
    | y' j => exact ⟨_, .z (S.ly j).1, .x (S.ly j).2, rfl⟩
    | z' k => exact ⟨_, .x (S.lz k).1, .y (S.lz k).2, rfl⟩
    | t u =>
      cases u with
      | A => exact ⟨_, .x S.px, .x' S.px, ⟨rfl, rfl⟩⟩
      | B => exact ⟨_, .y S.py, .y' S.py, ⟨rfl, rfl⟩⟩
      | C => exact ⟨_, .z S.pz, .z' S.pz, ⟨rfl, rfl⟩⟩
  unique := by
    intro u v s g f a b hg hf
    cases g <;> cases f <;> cases a <;> cases b <;> simp only [Rel] at hg hf
    · exact congrArg Arrow.x' (S.lx_inj (hg.trans hf.symm))
    · exact congrArg Arrow.y' (S.ly_inj (hg.trans hf.symm))
    · exact congrArg Arrow.z' (S.lz_inj (hg.trans hf.symm))
    · rfl
    · rfl
    · rfl
  overlap := by
    intro u v s w g a b x y hg hy
    cases g <;> cases a <;> cases b <;> simp only [Rel] at hg
    · rename_i i j k
      cases y <;> cases x <;> simp only [Rel] at hy
      rename_i k' i'
      have h2 : (S.lz k').2 = (S.lx i).1 := by rw [hy, hg]
      obtain ⟨h1, h3⟩ := S.overlapA k' i h2
      have hi' : i' = S.px := by rw [← h1, hy]
      exact ⟨.t .A, ⟨hi', h3⟩⟩
    · rename_i j k i
      cases y <;> cases x <;> simp only [Rel] at hy
      rename_i i' j'
      have h2 : (S.lx i').2 = (S.ly j).1 := by rw [hy, hg]
      obtain ⟨h1, h3⟩ := S.overlapB i' j h2
      have hj' : j' = S.py := by rw [← h1, hy]
      exact ⟨.t .B, ⟨hj', h3⟩⟩
    · rename_i k i j
      cases y <;> cases x <;> simp only [Rel] at hy
      rename_i j' k'
      have h2 : (S.ly j').2 = (S.lz k).1 := by rw [hy, hg]
      obtain ⟨h1, h3⟩ := S.overlapC j' k h2
      have hk' : k' = S.pz := by rw [← h1, hy]
      exact ⟨.t .C, ⟨hk', h3⟩⟩
    · cases y <;> cases x <;> simp only [Rel] at hy
      rename_i j' _
      exact (S.px_unused j' (by rw [hy, hg.1])).elim
    · cases y <;> cases x <;> simp only [Rel] at hy
      rename_i k' _
      exact (S.py_unused k' (by rw [hy, hg.1])).elim
    · cases y <;> cases x <;> simp only [Rel] at hy
      rename_i i' _
      exact (S.pz_unused i' (by rw [hy, hg.1])).elim

def code : ∀ {u v : Vertex}, Arrow q u v → ℕ
  | _, _, .x i => S.cx i
  | _, _, .y j => S.cy j
  | _, _, .z k => S.cz k
  | _, _, .x' i => S.cy (S.lx i).1 * S.B + S.cz (S.lx i).2
  | _, _, .y' j => S.cz (S.ly j).1 * S.B + S.cx (S.ly j).2
  | _, _, .z' k => S.cx (S.lz k).1 * S.B + S.cy (S.lz k).2
  | _, _, .t .A => S.cx S.px * S.B ^ 2 + (S.cy (S.lx S.px).1 * S.B + S.cz (S.lx S.px).2)
  | _, _, .t .B => S.cy S.py * S.B ^ 2 + (S.cz (S.ly S.py).1 * S.B + S.cx (S.ly S.py).2)
  | _, _, .t .C => S.cz S.pz * S.B ^ 2 + (S.cx (S.lz S.pz).1 * S.B + S.cy (S.lz S.pz).2)

theorem codes : Codes S.B S.code S.rules := by
  intro u v s g a b h
  cases g <;> cases a <;> cases b <;> simp only [rules, Rel] at h
  · simp [code, Arrow.cost, h]
  · simp [code, Arrow.cost, h]
  · simp [code, Arrow.cost, h]
  · rcases h with ⟨rfl, rfl⟩; simp [code, Arrow.cost]
  · rcases h with ⟨rfl, rfl⟩; simp [code, Arrow.cost]
  · rcases h with ⟨rfl, rfl⟩; simp [code, Arrow.cost]

private theorem pair_lt_sq {u v B : ℕ} (hu : u < B) (hv : v < B) :
    u * B + v < B ^ 2 := by
  have h1 : (u + 1) * B ≤ B * B := Nat.mul_le_mul_right B hu
  rw [Nat.add_mul, Nat.one_mul, ← sq] at h1
  omega

private theorem triple_lt_of_fst {a₁ b₁ c₁ a₂ B : ℕ}
    (ha : a₁ < a₂) (hb : b₁ < B) (hc : c₁ < B) :
    (a₁ * B + b₁) * B + c₁ < a₂ * B ^ 2 := by
  have h1 : (a₁ + 1) * B ^ 2 ≤ a₂ * B ^ 2 := Nat.mul_le_mul_right (B ^ 2) ha
  have h2 : b₁ * B + c₁ < B ^ 2 := pair_lt_sq hb hc
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [Nat.add_mul, Nat.mul_assoc, ← sq]
  omega

theorem regular (K : Type*) [Field K] : GinzburgRegular (specialize K S.potential) := by
  apply DG.PBW.regular S.codes
  intro u v s w g a b h p
  apply Leads.delta_suffix _ S.hB p
  cases g <;> cases a <;> cases b <;> simp only [rules, Rel] at h
  · rename_i i j k
    have h1 : (S.lx i).1 = j := congrArg Prod.fst h
    have h2 : (S.lx i).2 = k := congrArg Prod.snd h
    subst h1 h2
    exact delta_x_leads ((S.specialize_ne_zero K _ _ _).mpr (S.supp_lx i))
      fun j' k' hne hdiff =>
        lex2_val S.cz_lt (S.top_lx i j' k' ((S.specialize_ne_zero K _ _ _).mp hne) hdiff)
  · rename_i j k i
    have h1 : (S.ly j).1 = k := congrArg Prod.fst h
    have h2 : (S.ly j).2 = i := congrArg Prod.snd h
    subst h1 h2
    exact delta_y_leads ((S.specialize_ne_zero K _ _ _).mpr (S.supp_ly j))
      fun k' i' hne hdiff =>
        lex2_val S.cx_lt (S.top_ly i' j k' ((S.specialize_ne_zero K _ _ _).mp hne) hdiff)
  · rename_i k i j
    have h1 : (S.lz k).1 = i := congrArg Prod.fst h
    have h2 : (S.lz k).2 = j := congrArg Prod.snd h
    subst h1 h2
    exact delta_z_leads ((S.specialize_ne_zero K _ _ _).mpr (S.supp_lz k))
      fun i' j' hne hdiff =>
        lex2_val S.cy_lt (S.top_lz i' j' k ((S.specialize_ne_zero K _ _ _).mp hne) hdiff)
  · rcases h with ⟨rfl, rfl⟩
    refine loopA S.B S.code (specialize K S.potential) S.px ?_ ?_
    · intro j hj
      have h1 : S.cx j * S.B ^ 2 + S.code (.x' j) < S.cx S.px * S.B ^ 2 := by
        have hlt := S.px_top j hj
        have hp := pair_lt_sq (S.cy_lt (S.lx j).1) (S.cz_lt (S.lx j).2)
        have hmul : (S.cx j + 1) * S.B ^ 2 ≤ S.cx S.px * S.B ^ 2 :=
          Nat.mul_le_mul_right (S.B ^ 2) hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        change S.cx j * S.B ^ 2 + (S.cy (S.lx j).1 * S.B + S.cz (S.lx j).2) < _
        omega
      exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · intro k
      by_cases h1 : (S.lz k).1 = S.px
      · change (S.cx (S.lz k).1 * S.B + S.cy (S.lz k).2) * S.B + S.cz k ≤
          S.cx S.px * S.B ^ 2 + (S.cy (S.lx S.px).1 * S.B + S.cz (S.lx S.px).2)
        rw [h1, Nat.add_mul, Nat.mul_assoc, ← sq, Nat.add_assoc]
        apply Nat.add_le_add_left
        by_cases h2 : ((S.lz k).2, k) = S.lx S.px
        · rw [← h2]
        · have hs := S.supp_lz k
          rw [h1] at hs
          exact (lex2_val S.cz_lt (S.top_lx S.px (S.lz k).2 k hs h2)).le
      · exact (lt_of_lt_of_le (triple_lt_of_fst (S.px_top _ h1) (S.cy_lt _) (S.cz_lt _))
          (Nat.le_add_right _ _)).le
  · rcases h with ⟨rfl, rfl⟩
    refine loopB S.B S.code (specialize K S.potential) S.py ?_ ?_
    · intro j hj
      have h1 : S.cy j * S.B ^ 2 + S.code (.y' j) < S.cy S.py * S.B ^ 2 := by
        have hlt := S.py_top j hj
        have hp := pair_lt_sq (S.cz_lt (S.ly j).1) (S.cx_lt (S.ly j).2)
        have hmul : (S.cy j + 1) * S.B ^ 2 ≤ S.cy S.py * S.B ^ 2 :=
          Nat.mul_le_mul_right (S.B ^ 2) hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        change S.cy j * S.B ^ 2 + (S.cz (S.ly j).1 * S.B + S.cx (S.ly j).2) < _
        omega
      exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · intro k
      by_cases h1 : (S.lx k).1 = S.py
      · change (S.cy (S.lx k).1 * S.B + S.cz (S.lx k).2) * S.B + S.cx k ≤
          S.cy S.py * S.B ^ 2 + (S.cz (S.ly S.py).1 * S.B + S.cx (S.ly S.py).2)
        rw [h1, Nat.add_mul, Nat.mul_assoc, ← sq, Nat.add_assoc]
        apply Nat.add_le_add_left
        by_cases h2 : ((S.lx k).2, k) = S.ly S.py
        · rw [← h2]
        · have hs := S.supp_lx k
          rw [h1] at hs
          exact (lex2_val S.cx_lt (S.top_ly k S.py (S.lx k).2 hs h2)).le
      · exact (lt_of_lt_of_le (triple_lt_of_fst (S.py_top _ h1) (S.cz_lt _) (S.cx_lt _))
          (Nat.le_add_right _ _)).le
  · rcases h with ⟨rfl, rfl⟩
    refine loopC S.B S.code (specialize K S.potential) S.pz ?_ ?_
    · intro j hj
      have h1 : S.cz j * S.B ^ 2 + S.code (.z' j) < S.cz S.pz * S.B ^ 2 := by
        have hlt := S.pz_top j hj
        have hp := pair_lt_sq (S.cx_lt (S.lz j).1) (S.cy_lt (S.lz j).2)
        have hmul : (S.cz j + 1) * S.B ^ 2 ≤ S.cz S.pz * S.B ^ 2 :=
          Nat.mul_le_mul_right (S.B ^ 2) hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        change S.cz j * S.B ^ 2 + (S.cx (S.lz j).1 * S.B + S.cy (S.lz j).2) < _
        omega
      exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · intro k
      by_cases h1 : (S.ly k).1 = S.pz
      · change (S.cz (S.ly k).1 * S.B + S.cx (S.ly k).2) * S.B + S.cy k ≤
          S.cz S.pz * S.B ^ 2 + (S.cx (S.lz S.pz).1 * S.B + S.cy (S.lz S.pz).2)
        rw [h1, Nat.add_mul, Nat.mul_assoc, ← sq, Nat.add_assoc]
        apply Nat.add_le_add_left
        by_cases h2 : ((S.ly k).2, k) = S.lz S.pz
        · rw [← h2]
        · have hs := S.supp_ly k
          rw [h1] at hs
          exact (lex2_val S.cy_lt (S.top_lz (S.ly k).2 k S.pz hs h2)).le
      · exact (lt_of_lt_of_le (triple_lt_of_fst (S.pz_top _ h1) (S.cx_lt _) (S.cy_lt _))
          (Nat.le_add_right _ _)).le

theorem goodFibers : GoodFibers S.potential :=
  fun K _ => S.regular K

/-- Simultaneous extension (§6.2): adjoin one smallest arrow in each direction,
adding `px·Y·Z + X·py·Z + X·Y·pz`. -/
def extend : PBWSystem ⟨q.a + 1, q.b + 1, q.c + 1⟩ where
  supp i j k :=
    Fin.lastCases
      (Fin.lastCases
        (Fin.lastCases False (fun k₀ => k₀ = S.pz) k)
        (fun j₀ => Fin.lastCases (j₀ = S.py) (fun _ => False) k)
        j)
      (fun i₀ => Fin.lastCases
        (Fin.lastCases (i₀ = S.px) (fun _ => False) k)
        (fun j₀ => Fin.lastCases False (fun k₀ => S.supp i₀ j₀ k₀) k)
        j)
      i
  B := S.B + 1
  hB := Nat.succ_pos _
  cx := Fin.lastCases 0 (fun i => S.cx i + 1)
  cy := Fin.lastCases 0 (fun j => S.cy j + 1)
  cz := Fin.lastCases 0 (fun k => S.cz k + 1)
  cx_lt := fun i => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simp
    · simpa using Nat.succ_lt_succ (S.cx_lt i₀)
  cy_lt := fun j => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · simp
    · simpa using Nat.succ_lt_succ (S.cy_lt j₀)
  cz_lt := fun k => by
    refine Fin.lastCases ?_ (fun k₀ => ?_) k
    · simp
    · simpa using Nat.succ_lt_succ (S.cz_lt k₀)
  lx := Fin.lastCases (Fin.castSucc S.py, Fin.last q.c)
    (fun i => (Fin.castSucc (S.lx i).1, Fin.castSucc (S.lx i).2))
  ly := Fin.lastCases (Fin.castSucc S.pz, Fin.last q.a)
    (fun j => (Fin.castSucc (S.ly j).1, Fin.castSucc (S.ly j).2))
  lz := Fin.lastCases (Fin.castSucc S.px, Fin.last q.b)
    (fun k => (Fin.castSucc (S.lz k).1, Fin.castSucc (S.lz k).2))
  supp_lx := fun i => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simp
    · simpa using S.supp_lx i₀
  supp_ly := fun j => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · simp
    · simpa using S.supp_ly j₀
  supp_lz := fun k => by
    refine Fin.lastCases ?_ (fun k₀ => ?_) k
    · simp
    · simpa using S.supp_lz k₀
  top_lx := fun i j k hs hne => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i hs hne
    · refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · refine Fin.lastCases ?_ (fun k₀ => ?_) k
        · intro hs; simp at hs
        · intro _ _; left; simp
      · refine Fin.lastCases ?_ (fun k₀ => ?_) k
        · intro hs hne
          simp at hs
          subst hs
          exact (hne (by simp)).elim
        · intro hs; simp at hs
    · refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · refine Fin.lastCases ?_ (fun k₀ => ?_) k
        · intro _ _; left; simp
        · intro hs; simp at hs
      · refine Fin.lastCases ?_ (fun k₀ => ?_) k
        · intro hs; simp at hs
        · intro hs hne
          simp only [Lex2, Fin.lastCases_castSucc] at hs hne ⊢
          have hne' : (j₀, k₀) ≠ S.lx i₀ := fun e => hne (by rw [← e])
          rcases S.top_lx i₀ j₀ k₀ hs hne' with hlt | ⟨heq, hlt⟩
          · exact Or.inl (Nat.succ_lt_succ hlt)
          · exact Or.inr ⟨congrArg Nat.succ heq, Nat.succ_lt_succ hlt⟩
  top_ly := fun i j k hs hne => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) j hs hne
    · refine Fin.lastCases ?_ (fun k₀ => ?_) k
      · refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · intro hs; simp at hs
        · intro _ _; left; simp
      · refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · intro hs hne
          simp at hs
          subst hs
          exact (hne (by simp)).elim
        · intro hs; simp at hs
    · refine Fin.lastCases ?_ (fun k₀ => ?_) k
      · refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · intro _ _; left; simp
        · intro hs; simp at hs
      · refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · intro hs; simp at hs
        · intro hs hne
          simp only [Lex2, Fin.lastCases_castSucc] at hs hne ⊢
          have hne' : (k₀, i₀) ≠ S.ly j₀ := fun e => hne (by rw [← e])
          rcases S.top_ly i₀ j₀ k₀ hs hne' with hlt | ⟨heq, hlt⟩
          · exact Or.inl (Nat.succ_lt_succ hlt)
          · exact Or.inr ⟨congrArg Nat.succ heq, Nat.succ_lt_succ hlt⟩
  top_lz := fun i j k hs hne => by
    refine Fin.lastCases ?_ (fun k₀ => ?_) k hs hne
    · refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro hs; simp at hs
        · intro _ _; left; simp
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro hs hne
          simp at hs
          subst hs
          exact (hne (by simp)).elim
        · intro hs; simp at hs
    · refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro _ _; left; simp
        · intro hs; simp at hs
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro hs; simp at hs
        · intro hs hne
          simp only [Lex2, Fin.lastCases_castSucc] at hs hne ⊢
          have hne' : (i₀, j₀) ≠ S.lz k₀ := fun e => hne (by rw [← e])
          rcases S.top_lz i₀ j₀ k₀ hs hne' with hlt | ⟨heq, hlt⟩
          · exact Or.inl (Nat.succ_lt_succ hlt)
          · exact Or.inr ⟨congrArg Nat.succ heq, Nat.succ_lt_succ hlt⟩
  lx_inj := fun i₁ i₂ h => by
    refine Fin.lastCases ?_ (fun a₁ => ?_) i₁ h <;>
    refine Fin.lastCases ?_ (fun a₂ => ?_) i₂
    · intro _; rfl
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact (Fin.castSucc_ne_last _ h.2.symm).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact (Fin.castSucc_ne_last _ h.2).elim
    · intro h
      simp only [Fin.lastCases_castSucc, Prod.mk.injEq, Fin.castSucc_inj] at h
      exact congrArg Fin.castSucc (S.lx_inj (Prod.ext h.1 h.2))
  ly_inj := fun j₁ j₂ h => by
    refine Fin.lastCases ?_ (fun a₁ => ?_) j₁ h <;>
    refine Fin.lastCases ?_ (fun a₂ => ?_) j₂
    · intro _; rfl
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact (Fin.castSucc_ne_last _ h.2.symm).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact (Fin.castSucc_ne_last _ h.2).elim
    · intro h
      simp only [Fin.lastCases_castSucc, Prod.mk.injEq, Fin.castSucc_inj] at h
      exact congrArg Fin.castSucc (S.ly_inj (Prod.ext h.1 h.2))
  lz_inj := fun k₁ k₂ h => by
    refine Fin.lastCases ?_ (fun a₁ => ?_) k₁ h <;>
    refine Fin.lastCases ?_ (fun a₂ => ?_) k₂
    · intro _; rfl
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact (Fin.castSucc_ne_last _ h.2.symm).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Prod.mk.injEq] at h
      exact (Fin.castSucc_ne_last _ h.2).elim
    · intro h
      simp only [Fin.lastCases_castSucc, Prod.mk.injEq, Fin.castSucc_inj] at h
      exact congrArg Fin.castSucc (S.lz_inj (Prod.ext h.1 h.2))
  px := Fin.castSucc S.px
  py := Fin.castSucc S.py
  pz := Fin.castSucc S.pz
  px_top := fun i h => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i h
    · intro _; simp
    · intro h; simp only [Fin.lastCases_castSucc]
      exact Nat.succ_lt_succ (S.px_top i₀ (fun e => h (congrArg Fin.castSucc e)))
  py_top := fun j h => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) j h
    · intro _; simp
    · intro h; simp only [Fin.lastCases_castSucc]
      exact Nat.succ_lt_succ (S.py_top j₀ (fun e => h (congrArg Fin.castSucc e)))
  pz_top := fun k h => by
    refine Fin.lastCases ?_ (fun k₀ => ?_) k h
    · intro _; simp
    · intro h; simp only [Fin.lastCases_castSucc]
      exact Nat.succ_lt_succ (S.pz_top k₀ (fun e => h (congrArg Fin.castSucc e)))
  px_unused := fun j => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · simp only [Fin.lastCases_last]; exact Ne.symm (Fin.castSucc_ne_last _)
    · simp [S.px_unused j₀]
  py_unused := fun k => by
    refine Fin.lastCases ?_ (fun k₀ => ?_) k
    · simp only [Fin.lastCases_last]; exact Ne.symm (Fin.castSucc_ne_last _)
    · simp [S.py_unused k₀]
  pz_unused := fun i => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simp only [Fin.lastCases_last]; exact Ne.symm (Fin.castSucc_ne_last _)
    · simp [S.pz_unused i₀]
  overlapA := fun k i h => by
    refine Fin.lastCases ?_ (fun k₀ => ?_) k h <;>
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · intro h; simp only [Fin.lastCases_last] at h; exact (Fin.castSucc_ne_last _ h.symm).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (Fin.castSucc_ne_last _ h.symm).elim
    · intro h; simp [S.py_unused k₀] at h
    · intro h
      simp only [Fin.lastCases_castSucc, Fin.castSucc_inj] at h ⊢
      exact S.overlapA k₀ i₀ h
  overlapB := fun i j h => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i h <;>
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · intro h; simp only [Fin.lastCases_last] at h; exact (Fin.castSucc_ne_last _ h.symm).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (Fin.castSucc_ne_last _ h.symm).elim
    · intro h; simp [S.pz_unused i₀] at h
    · intro h
      simp only [Fin.lastCases_castSucc, Fin.castSucc_inj] at h ⊢
      exact S.overlapB i₀ j₀ h
  overlapC := fun j k h => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) j h <;>
    refine Fin.lastCases ?_ (fun k₀ => ?_) k
    · intro h; simp only [Fin.lastCases_last] at h; exact (Fin.castSucc_ne_last _ h.symm).elim
    · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (Fin.castSucc_ne_last _ h.symm).elim
    · intro h; simp [S.px_unused j₀] at h
    · intro h
      simp only [Fin.lastCases_castSucc, Fin.castSucc_inj] at h ⊢
      exact S.overlapC j₀ k₀ h

def extendN (S : PBWSystem q) : ∀ (k : ℕ), PBWSystem (simultaneousCounts q k)
  | 0 => S
  | k + 1 => (extendN S k).extend

end PBWSystem
end TriangularGinzburg.DG.PBW
