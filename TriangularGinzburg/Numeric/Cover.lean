module

public import TriangularGinzburg.Numeric.Basic

@[expose] public section

/-! The arithmetic of the covering table in §9. No existence of potentials is assumed. -/
namespace TriangularGinzburg

/-- Counts in (X,Y,Z) order after `n` successive extensions with `r` colours,
starting from the counts of §7.3 converted from (X,Z,Y) to (X,Y,Z). -/
def bridgeCounts (q : ArrowCounts) (r n : ℕ) : ArrowCounts :=
  ⟨q.a, q.b + n, q.c + r * n⟩

theorem bridgeCounts_zero (q : ArrowCounts) (r : ℕ) : bridgeCounts q r 0 = q := by
  simp [bridgeCounts]

theorem bridgeCounts_succ (q : ArrowCounts) (r n : ℕ) :
    bridgeCounts q r (n + 1) = bridgeCounts (bridgeCounts q r n) r 1 := by
  simp [bridgeCounts, Nat.mul_succ, Nat.add_assoc]

/-- The five bridge families carry the numbers of iterations, in execution order. -/
inductive CoverPlan where
  | pbw
  | first (one : ℕ)
  | second (two one : ℕ)
  | third (two : ℕ)
  | fourth (two : ℕ)
  | fifth (three : ℕ)
  | seed345
  | seed346
  deriving DecidableEq, Repr

/-- Arithmetic input needed by each construction, including the full range of Theorem 6.2. -/
def CoverPlan.Fits (q : ArrowCounts) : CoverPlan → Prop
  | .pbw => 3 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ q.c ∧ q.c ≤ (q.a - 2) * (q.b - 2) + 2
  | .first n => q = bridgeCounts ⟨3, 5, 6⟩ 1 n
  | .second m n => q = bridgeCounts (bridgeCounts ⟨3, 5, 7⟩ 2 m) 1 n
  | .third n => q = bridgeCounts ⟨4, 4, 8⟩ 2 n
  | .fourth n => q = bridgeCounts ⟨4, 4, 7⟩ 2 n
  | .fifth n => q = bridgeCounts ⟨5, 4, 9⟩ 3 n
  | .seed345 => q = ⟨3, 4, 5⟩
  | .seed346 => q = ⟨3, 4, 6⟩

/-- Computational choice of a construction. Correctness is restricted to reduced,
nonexceptional triples. -/
def coverPlan (q : ArrowCounts) : CoverPlan :=
  if q.c ≤ (q.a - 2) * (q.b - 2) + 2 then .pbw
  else if q.a = 5 then .fifth (q.b - 4)
  else if q.a = 4 then
    if q.c = 2 * q.b then .third (q.b - 4) else .fourth (q.b - 4)
  else if q.b = 4 then
    if q.c = 5 then .seed345 else .seed346
  else if q.c = q.b + 1 then .first (q.b - 5)
  else .second (q.c - q.b - 2) (q.b - (q.c - q.b) - 3)

private theorem large_pbw {a b c : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) (hc : 2 * c ≤ a * b) :
    c ≤ (a - 2) * (b - 2) + 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ b by omega)
  rw [show 6 + x - 2 = 4 + x by omega, show 6 + y - 2 = 4 + y by omega]
  simp only [Nat.add_mul, Nat.mul_add] at hc ⊢
  omega

/-- The complete covering table, with the bridge iteration counts verified by
exact equality of triples. -/
theorem reduced_cases (q : ArrowCounts) (hr : Reduced q) (hne : markov q ≠ -2) :
    (coverPlan q).Fits q := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨ha, hab, hbc, hc⟩ := hr
  change 3 ≤ a at ha
  change a ≤ b at hab
  change b ≤ c at hbc
  change 2 * c ≤ a * b at hc
  simp only [coverPlan]
  split
  · exact ⟨ha, hab, hbc, by assumption⟩
  next h =>
    have hsmall : a < 6 := by
      apply Nat.lt_of_not_ge
      intro hbig
      exact h (large_pbw hbig hab hc)
    have hcases : a = 5 ∨ a = 4 ∨ a = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [show (5 : ℕ) - 2 = 3 by decide] at h
      simp [CoverPlan.Fits, bridgeCounts]
      omega
    · simp only [show (4 : ℕ) - 2 = 2 by decide] at h
      simp only [↓reduceIte, show (4 : ℕ) ≠ 5 by decide]
      split <;> simp [CoverPlan.Fits, bridgeCounts] <;> omega
    · simp only [show (3 : ℕ) - 2 = 1 by decide, Nat.one_mul] at h
      have hb : 4 ≤ b := by
        apply Nat.le_of_not_gt
        intro hb
        have hb3 : b = 3 := by omega
        have hc4 : c = 4 := by omega
        subst b c
        exact hne (by decide)
      simp only [↓reduceIte, show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 4 by decide]
      split <;> split <;> simp [CoverPlan.Fits, bridgeCounts] <;> omega

/-- The arithmetic inputs for the three-arrow and rectangle seeds of §§6.3–6.4. -/
def PBWSeed (q : ArrowCounts) : Prop :=
  (q.a = 3 ∧ 3 ≤ q.b ∧ q.c = q.b) ∨
  (4 ≤ q.a ∧ q.a ≤ q.b ∧ q.a + q.b - 3 ≤ q.c ∧ q.c ≤ (q.a - 2) * (q.b - 2) + 2)

/-- Counts after repeatedly adjoining one arrow in each direction, as in §6.2. -/
def simultaneousCounts (q : ArrowCounts) (k : ℕ) : ArrowCounts :=
  ⟨q.a + k, q.b + k, q.c + k⟩

private theorem rectangle_bounds {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    a + b - 3 ≤ (a - 2) * (b - 2) + 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 4 + x - 2 = 2 + x by omega, show 4 + y - 2 = 2 + y by omega]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Arithmetic part of §6.5. No claim about leading words or regularity is made here. -/
theorem pbw_seed_cases (q : ArrowCounts) (h : CoverPlan.Fits q .pbw) :
    ∃ seed k, PBWSeed seed ∧ q = simultaneousCounts seed k := by
  obtain ⟨a, b, c⟩ := q
  change 3 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ (a - 2) * (b - 2) + 2 at h
  obtain ⟨ha, hab, hbc, hc⟩ := h
  by_cases he : c = b
  · refine ⟨⟨3, b - a + 3, b - a + 3⟩, a - 3, Or.inl ⟨rfl, by dsimp; omega, rfl⟩, ?_⟩
    simp [simultaneousCounts]
    omega
  have ha4 : 4 ≤ a := by
    apply Nat.le_of_not_gt
    intro hlt
    rw [show a - 2 = 1 by omega, Nat.one_mul] at hc
    omega
  by_cases hlo : a + b - 3 ≤ c
  · exact ⟨⟨a, b, c⟩, 0, Or.inr ⟨ha4, hab, hlo, hc⟩, rfl⟩
  let k := a + b - c - 3
  have hk : k = a + b - c - 3 := rfl
  refine ⟨⟨a - k, b - k, c - k⟩, k, Or.inr ?_, ?_⟩
  · change 4 ≤ a - k ∧ a - k ≤ b - k ∧ a - k + (b - k) - 3 ≤ c - k ∧
      c - k ≤ (a - k - 2) * (b - k - 2) + 2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show c - k = a - k + (b - k) - 3 by omega]
    exact rectangle_bounds (by omega) (by omega)
  · simp [simultaneousCounts]
    omega

end TriangularGinzburg
