module

public import TriangularGinzburg.Numeric.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace TriangularGinzburg

/-- Exchange adjacent edges or perform a positive Vieta move on the last edge. -/
inductive Move : ArrowCounts → ArrowCounts → Prop
  | ab {a b c : ℕ} (hp : ArrowCounts.Positive ⟨a,b,c⟩) :
      Move ⟨a,b,c⟩ ⟨b,a,c⟩
  | bc {a b c : ℕ} (hp : ArrowCounts.Positive ⟨a,b,c⟩) :
      Move ⟨a,b,c⟩ ⟨a,c,b⟩
  | vieta {a b c : ℕ} (hp : ArrowCounts.Positive ⟨a,b,c⟩) (h : c < a*b) :
      Move ⟨a,b,c⟩ ⟨a,b,a*b-c⟩

abbrev Reach := Relation.ReflTransGen Move

variable {q r : ArrowCounts}

theorem Move.symm (m : Move q r) : Move r q := by
  cases m with
  | ab h => exact .ab ⟨h.2.1,h.1,h.2.2⟩
  | bc h => exact .bc ⟨h.1,h.2.2,h.2.1⟩
  | @vieta a b c hp h =>
    have hc : 0 < c := hp.2.2
    have back : Move ⟨a,b,a*b-c⟩ ⟨a,b,a*b-(a*b-c)⟩ :=
      .vieta ⟨hp.1,hp.2.1,Nat.sub_pos_of_lt h⟩ (by omega)
    rwa [Nat.sub_sub_self h.le] at back

theorem Move.invariant (m : Move q r) : markov r = markov q := by
  cases m with
  | ab | bc => unfold markov; dsimp; ring
  | vieta _ h =>
    simp only [markov, Nat.cast_sub h.le, Nat.cast_mul]
    ring

theorem reach_invariant (p : Reach q r) : markov r = markov q := by
  induction p with
  | refl => rfl
  | tail _ m ih => exact m.invariant.trans ih

theorem reach_reverse (p : Reach q r) : Reach r q := by
  induction p with
  | refl => exact .refl
  | tail _ m ih => exact .head m.symm ih

theorem lower_bound (hp : q.Positive) (h : markov q ≤ 0) : 3 ≤ q.a := by
  obtain ⟨a,b,c⟩ := q
  simp only [ArrowCounts.Positive, markov] at hp h ⊢
  by_contra! ha
  have ha' : (a : ℤ) ≤ 2 := by omega
  have hb : (0 : ℤ) < b := by omega
  have hc : (0 : ℤ) < c := by omega
  have ha0 : (0 : ℤ) < a := by omega
  nlinarith only [h, sq_pos_of_pos ha0, sq_nonneg ((b : ℤ)-c),
    mul_nonneg (sub_nonneg.mpr ha') (mul_pos hb hc).le]

theorem all_lower_bounds (hp : q.Positive) (h : markov q ≤ 0) :
    3 ≤ q.a ∧ 3 ≤ q.b ∧ 3 ≤ q.c := by
  obtain ⟨a,b,c⟩ := q
  exact ⟨lower_bound hp h, lower_bound (q := ⟨b,a,c⟩) ⟨hp.2.1,hp.1,hp.2.2⟩
    ((Move.ab hp).invariant.le.trans h),
    lower_bound (q := ⟨c,a,b⟩) ⟨hp.2.2,hp.1,hp.2.1⟩
      ((Move.ab (a := a) (b := c) (c := b) ⟨hp.1,hp.2.2,hp.2.1⟩).invariant.le.trans
        ((Move.bc hp).invariant.le.trans h))⟩

theorem legal_last (hp : q.Positive) (h : markov q ≤ 0) : q.c < q.a*q.b := by
  by_contra! he
  have he' : (q.a : ℤ)*q.b ≤ q.c := by exact_mod_cast he
  have ha : (0 : ℤ) < q.a := by exact_mod_cast hp.1
  have hc : (0 : ℤ) < q.c := by exact_mod_cast hp.2.2
  unfold markov at h
  nlinarith only [h, sq_pos_of_pos ha, sq_nonneg (q.b : ℤ), mul_le_mul_of_nonneg_right he' hc.le]

theorem reduced_bound (hr : Reduced q) :
    markov q ≤ (q.a : ℤ)^2 - ((q.a : ℤ)-2)*(q.b : ℤ)^2 := by
  obtain ⟨_,_,hbc,hc⟩ := hr
  have h₁ : (q.b : ℤ) ≤ q.c := by exact_mod_cast hbc
  have h₂ : 2*(q.c : ℤ) ≤ (q.a : ℤ)*q.b := by exact_mod_cast hc
  unfold markov
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁)
    (show (0 : ℤ) ≤ q.a*q.b-q.c-q.b by omega)]

theorem reduced_exception (hr : Reduced q) (h : markov q = -2) : q = ⟨3,3,4⟩ := by
  obtain ⟨a,b,c⟩ := q
  have bound := reduced_bound hr
  rw [h] at bound
  simp only [Reduced] at hr bound
  have ha : a = 3 := by
    by_contra he
    have ha : (4 : ℤ) ≤ a := by omega
    have hab : (a : ℤ) ≤ b := by omega
    nlinarith only [bound, ha, hab, mul_nonneg (show (0 : ℤ) ≤ a-4 by omega)
      (sq_nonneg (b : ℤ))]
  subst a
  norm_num at bound
  have hb : b = 3 := by
    by_contra he
    nlinarith [show (4 : ℤ) ≤ b by omega]
  subst b
  have hc : c = 3 ∨ c = 4 := by omega
  rcases hc with rfl | rfl
  · revert h; decide
  · rfl

theorem reduced_nonpositive (hr : Reduced q) : markov q ≤ 0 := by
  have ha : (3 : ℤ) ≤ q.a := by exact_mod_cast hr.1
  have hab : (q.a : ℤ) ≤ q.b := by exact_mod_cast hr.2.1
  nlinarith only [ha, hab, reduced_bound hr,
    mul_nonneg (show (0 : ℤ) ≤ q.a - 3 by omega) (sq_nonneg (q.b : ℤ))]

private theorem sorted_large {a b c : ℕ} (hp : ArrowCounts.Positive ⟨a,b,c⟩)
    (hab : a ≤ b) (hbc : b ≤ c) (h : markov ⟨a,b,c⟩ < 4)
    (hne : (⟨a,b,c⟩ : ArrowCounts) ≠ ⟨1,1,1⟩) : 3 ≤ a := by
  simp only [ArrowCounts.Positive, markov, ne_eq, ArrowCounts.mk.injEq] at hp h hne
  by_contra! ha
  rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
  · norm_num at h
    have hb1 : b = 1 := by
      by_contra hn
      nlinarith [sq_nonneg ((b : ℤ)-c), show (2 : ℤ) ≤ b by omega,
        show (2 : ℤ) ≤ c by omega]
    subst b
    norm_num at h
    nlinarith [show (2 : ℤ) ≤ c by omega]
  · norm_num at h
    nlinarith [sq_nonneg ((b : ℤ)-c)]

private theorem descendAux (a b c : ℕ) (hp : ArrowCounts.Positive ⟨a,b,c⟩)
    (h : markov ⟨a,b,c⟩ < 4) (hne : (⟨a,b,c⟩ : ArrowCounts) ≠ ⟨1,1,1⟩) :
    ∃ r, Reach ⟨a,b,c⟩ r ∧ Reduced r := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · have ha := sorted_large hp hab hbc h hne
      by_cases hstop : 2*c ≤ a*b
      · exact ⟨_, .refl, ha, hab, hbc, hstop⟩
      have hlegal : c < a*b := by
        by_contra! he
        have he' : (a : ℤ)*b ≤ c := by exact_mod_cast he
        simp only [markov] at h
        nlinarith only [h, show (3 : ℤ) ≤ a by omega, sq_nonneg (b : ℤ),
          mul_le_mul_of_nonneg_right he' (show (0 : ℤ) ≤ c by omega)]
      have m := Move.vieta hp hlegal
      obtain ⟨r,p,hr⟩ := descendAux a b (a*b-c) ⟨hp.1,hp.2.1,Nat.sub_pos_of_lt hlegal⟩
        (m.invariant.trans_lt h) (by simp; omega)
      exact ⟨r,.head m p,hr⟩
    · have m := Move.bc hp
      obtain ⟨r,p,hr⟩ := descendAux a c b ⟨hp.1,hp.2.2,hp.2.1⟩
        (m.invariant.trans_lt h) (by simp; omega)
      exact ⟨r,.head m p,hr⟩
  · have m := Move.ab hp
    obtain ⟨r,p,hr⟩ := descendAux b a c ⟨hp.2.1,hp.1,hp.2.2⟩
      (m.invariant.trans_lt h) (by simp; omega)
    exact ⟨r,.head m p,hr⟩
termination_by 3*a+2*b+c
decreasing_by all_goals omega

theorem numerical_descent (hp : q.Positive) (h : markov q ≤ 0) :
    ∃ r, Reach q r ∧ Reduced r := by
  obtain ⟨a,b,c⟩ := q
  apply descendAux a b c hp (by omega)
  intro he
  rw [he] at h
  revert h
  decide

theorem reach_334_iff (hp : q.Positive) : Reach q ⟨3,3,4⟩ ↔ markov q = -2 := by
  constructor
  · intro p
    rw [← reach_invariant p]
    decide
  · intro h
    obtain ⟨r,p,hr⟩ := numerical_descent hp (by omega)
    rw [reduced_exception hr ((reach_invariant p).trans h)] at p
    exact p

theorem small_positive (hp : q.Positive) (h₀ : 0 < markov q) (h₄ : markov q < 4) :
    q = ⟨1,1,1⟩ := by
  obtain ⟨a,b,c⟩ := q
  by_contra hn
  obtain ⟨r,p,hr⟩ := descendAux a b c hp h₄ hn
  rw [← reach_invariant p] at h₀
  exact (not_lt.mpr (reduced_nonpositive hr)) h₀

end TriangularGinzburg
