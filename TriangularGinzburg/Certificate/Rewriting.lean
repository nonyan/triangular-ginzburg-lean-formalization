module

public import TriangularGinzburg.Koszul.Peel
public import TriangularGinzburg.DG.Reverse
public import TriangularGinzburg.DG.Euler
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Monic path rewriting systems, Bergman's Diamond Lemma over an arbitrary field `K`
via a multiplicative `ℕ`-valued word order, exact identification of `Boundary W m 0`
with the Jacobian ideal in `piece q K u v m 0`, and right-extendability ⇒ `NoLeftSocle (op W)`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Certificate

open DG DG.Vertex DG.Arrow DG.Path Module Submodule

/-! ### Part 1: Bergman's Diamond Lemma on `List α` -/

section Diamond

variable {α : Type*} [DecidableEq α]

/-- A finite homogeneous monic rewriting system over alphabet `α` with a base-`B`
length-and-right-to-left-lex order `wordCode`. -/
structure RewriteSystem (α : Type*) [DecidableEq α] where
  B : ℕ
  hB : 1 < B
  rank : α → ℕ
  rank_inj : Function.Injective rank
  hrank : ∀ a, rank a + 1 < B
  rules : List (List α × (List α →₀ ℤ))
  lhs_nonempty : ∀ r ∈ rules, r.1 ≠ []
  rhs_homog : ∀ r ∈ rules, ∀ t ∈ r.2.support, t.length = r.1.length
  rhs_lt : ∀ r ∈ rules, ∀ t ∈ r.2.support,
    t.foldr (fun a acc => (rank a + 1) + B * acc) 0 <
      r.1.foldr (fun a acc => (rank a + 1) + B * acc) 0
  rules_nodup : rules.Pairwise fun r₁ r₂ => r₁.1 ≠ r₂.1
  no_inclusion : ∀ r₁ ∈ rules, ∀ r₂ ∈ rules, ∀ p s : List α,
    r₁.1 = p ++ r₂.1 ++ s → p = [] ∧ s = []

namespace RewriteSystem

variable (R : RewriteSystem α)

/-- Multiplicative `ℕ`-valued order: `wordCode (a₀ :: ... :: a_{L-1}) = ∑ (rank a_k + 1) B^k`. -/
def wordCode (w : List α) : ℕ :=
  w.foldr (fun a acc => (R.rank a + 1) + R.B * acc) 0

@[simp] theorem wordCode_nil : R.wordCode [] = 0 := rfl

@[simp] theorem wordCode_cons (a : α) (w : List α) :
    R.wordCode (a :: w) = (R.rank a + 1) + R.B * R.wordCode w := rfl

theorem wordCode_append (u v : List α) :
    R.wordCode (u ++ v) = R.wordCode u + R.B ^ u.length * R.wordCode v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, wordCode_cons, ih, List.length_cons, pow_succ']
    ring

theorem wordCode_mul_lt {u v w₁ w₂ : List α} (hlen : w₁.length = w₂.length)
    (hlt : R.wordCode w₁ < R.wordCode w₂) :
    R.wordCode (u ++ w₁ ++ v) < R.wordCode (u ++ w₂ ++ v) := by
  rw [wordCode_append, wordCode_append, wordCode_append, wordCode_append,
    List.length_append, List.length_append, hlen]
  have hpos : 0 < R.B ^ u.length := Nat.pow_pos (by have := R.hB; omega)
  have hmul : R.B ^ u.length * R.wordCode w₁ < R.B ^ u.length * R.wordCode w₂ :=
    Nat.mul_lt_mul_of_pos_left hlt hpos
  omega

theorem wordCode_mul_le {u v w₁ w₂ : List α} (hlen : w₁.length = w₂.length)
    (hle : R.wordCode w₁ ≤ R.wordCode w₂) :
    R.wordCode (u ++ w₁ ++ v) ≤ R.wordCode (u ++ w₂ ++ v) := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [wordCode_append, wordCode_append, wordCode_append, wordCode_append,
      List.length_append, List.length_append, hlen, heq]
  · exact (R.wordCode_mul_lt hlen hlt).le

theorem wordCode_injective : Function.Injective R.wordCode := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [wordCode_nil, wordCode_cons] at hv
      omega
  | cons a u ih =>
    intro v hv
    cases v with
    | nil =>
      simp only [wordCode_nil, wordCode_cons] at hv
      omega
    | cons b v =>
      simp only [wordCode_cons] at hv
      have ha := R.hrank a
      have hb := R.hrank b
      have hmod : (R.rank a + 1) % R.B = (R.rank b + 1) % R.B := by
        have h1 := congrArg (· % R.B) hv
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      have hcode : R.wordCode u = R.wordCode v := by
        have hB : 0 < R.B := by have := R.hB; omega
        have h2 : R.B * R.wordCode u = R.B * R.wordCode v := by omega
        exact Nat.eq_of_mul_eq_mul_left hB h2
      have hrank_eq : R.rank a = R.rank b := by omega
      exact congrArg₂ List.cons (R.rank_inj hrank_eq) (ih hcode)

/-- Left/right concatenation linear map on `List α →₀ K`. -/
def mulLR (K : Type*) [CommRing K] (p s : List α) : (List α →₀ K) →ₗ[K] (List α →₀ K) :=
  Finsupp.linearCombination K fun w => Finsupp.single (p ++ w ++ s) 1

omit [DecidableEq α] in
@[simp] theorem mulLR_single (K : Type*) [CommRing K] (p s w : List α) (c : K) :
    mulLR K p s (Finsupp.single w c) = Finsupp.single (p ++ w ++ s) c := by
  have he : Finsupp.single w c = c • (Finsupp.single w 1 : List α →₀ K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, mulLR, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one]

omit [DecidableEq α] in
theorem mulLR_comp (K : Type*) [CommRing K] (p₁ p₂ s₁ s₂ : List α) (x : List α →₀ K) :
    mulLR K p₁ s₁ (mulLR K p₂ s₂ x) = mulLR K (p₁ ++ p₂) (s₂ ++ s₁) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w c => simp [List.append_assoc]

/-- Cast an integer `Finsupp` to a commutative ring `K`. -/
def castFinsupp (K : Type*) [CommRing K] : (List α →₀ ℤ) →+ (List α →₀ K) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom K)

omit [DecidableEq α] in
@[simp] theorem castFinsupp_single (K : Type*) [CommRing K] (w : List α) (c : ℤ) :
    castFinsupp K (Finsupp.single w c) = Finsupp.single w (c : K) := by
  simp [castFinsupp]

omit [DecidableEq α] in
theorem castFinsupp_zsmul (K : Type*) [CommRing K] (n : ℤ) (x : List α →₀ ℤ) :
    castFinsupp K (n • x) = (n : K) • castFinsupp K x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [smul_add, ha, hb]
  | single w c =>
    rw [Finsupp.smul_single, smul_eq_mul, castFinsupp_single, castFinsupp_single,
      Finsupp.smul_single, smul_eq_mul, Int.cast_mul]

omit [DecidableEq α] in
theorem castFinsupp_mulLR (K : Type*) [CommRing K] (p s : List α) (x : List α →₀ ℤ) :
    castFinsupp K (mulLR ℤ p s x) = mulLR K p s (castFinsupp K x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w c => simp

/-- The rule element `lhs - rhs` over any commutative ring `K`. -/
def ruleRel (K : Type*) [CommRing K] (r : List α × (List α →₀ ℤ)) : List α →₀ K :=
  Finsupp.single r.1 1 - castFinsupp K r.2

omit [DecidableEq α] in
theorem castFinsupp_ruleRel (K : Type*) [CommRing K] (r : List α × (List α →₀ ℤ)) :
    castFinsupp K (ruleRel ℤ r) = ruleRel K r := by
  simp only [ruleRel, map_sub, castFinsupp_single, Int.cast_one]
  congr 1
  ext w
  simp [castFinsupp]

/-- Submodule of `List α →₀ K` spanned by `p ⬝ (lhs_r - rhs_r) ⬝ s` with `wordCode (p ++ lhs_r ++ s) < N`. -/
def belowIdeal (K : Type*) [CommRing K] (N : ℕ) : Submodule K (List α →₀ K) :=
  Submodule.span K { x | ∃ r ∈ R.rules, ∃ p s : List α,
    R.wordCode (p ++ r.1 ++ s) < N ∧ x = mulLR K p s (ruleRel K r) }

/-- Full two-sided ideal spanned by all `p ⬝ (lhs_r - rhs_r) ⬝ s`. -/
def ruleIdeal (K : Type*) [CommRing K] : Submodule K (List α →₀ K) :=
  Submodule.span K { x | ∃ r ∈ R.rules, ∃ p s : List α, x = mulLR K p s (ruleRel K r) }

theorem belowIdeal_mono (K : Type*) [CommRing K] {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    R.belowIdeal K N₁ ≤ R.belowIdeal K N₂ := by
  apply Submodule.span_mono
  rintro x ⟨r, hr, p, s, hlt, rfl⟩
  exact ⟨r, hr, p, s, lt_of_lt_of_le hlt h, rfl⟩

theorem belowIdeal_le_ruleIdeal (K : Type*) [CommRing K] (N : ℕ) :
    R.belowIdeal K N ≤ R.ruleIdeal K := by
  apply Submodule.span_mono
  rintro x ⟨r, hr, p, s, _, rfl⟩
  exact ⟨r, hr, p, s, rfl⟩

/-- Overlap resolution over `ℤ` (automatically holds over every field `K` by casting):
for every non-trivial overlap `l₁ = a ++ b`, `l₂ = b ++ c`, the S-polynomial lies in
the homogeneous `belowIdeal ℤ (wordCode (a ++ b ++ c))`. -/
def OverlapsResolved : Prop :=
  ∀ r₁ ∈ R.rules, ∀ r₂ ∈ R.rules, ∀ a b c : List α,
    a ≠ [] → b ≠ [] → c ≠ [] → r₁.1 = a ++ b → r₂.1 = b ++ c →
      mulLR ℤ [] c r₁.2 - mulLR ℤ a [] r₂.2 ∈
        Submodule.span ℤ { x : List α →₀ ℤ | ∃ r ∈ R.rules, ∃ p s : List α,
          (p ++ r.1 ++ s).length = (a ++ b ++ c).length ∧
          R.wordCode (p ++ r.1 ++ s) < R.wordCode (a ++ b ++ c) ∧
          x = mulLR ℤ p s (ruleRel ℤ r) }

/-- A word `w` is normal if no rule LHS appears as a contiguous subword. -/
def IsNormal (w : List α) : Prop :=
  ∀ r ∈ R.rules, ∀ p s : List α, w ≠ p ++ r.1 ++ s

theorem rules_eq_of_lhs_eq {r₁ r₂ : List α × (List α →₀ ℤ)}
    (h1 : r₁ ∈ R.rules) (h2 : r₂ ∈ R.rules) (heq : r₁.1 = r₂.1) : r₁ = r₂ := by
  have hpw := R.rules_nodup
  generalize R.rules = rs at h1 h2 hpw
  induction rs with
  | nil => cases h1
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact (hpw.1 r₂ h2' heq).elim
    · exact (hpw.1 r₁ h1' heq.symm).elim
    · exact ih h1' h2' hpw.2

/-- Every pair of rule occurrences in a word `w` is either identical, disjoint, or an overlap. -/
private theorem two_occurrences {w : List α} {r₁ r₂ : List α × (List α →₀ ℤ)}
    (hr₁ : r₁ ∈ R.rules) (hr₂ : r₂ ∈ R.rules) {p₁ s₁ p₂ s₂ : List α}
    (h1 : w = p₁ ++ r₁.1 ++ s₁) (h2 : w = p₂ ++ r₂.1 ++ s₂)
    (hle : p₁.length ≤ p₂.length) :
    (p₁ = p₂ ∧ r₁ = r₂ ∧ s₁ = s₂) ∨
    (∃ m : List α, p₂ = p₁ ++ r₁.1 ++ m ∧ s₁ = m ++ r₂.1 ++ s₂) ∨
    (∃ a b c : List α, a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧
      r₁.1 = a ++ b ∧ r₂.1 = b ++ c ∧ p₂ = p₁ ++ a ∧ s₁ = c ++ s₂) := by
  have heq : p₁ ++ (r₁.1 ++ s₁) = p₂ ++ (r₂.1 ++ s₂) := by
    simpa [List.append_assoc] using h1.symm.trans h2
  have hfirst : ∃ a : List α, p₂ = p₁ ++ a ∧ r₁.1 ++ s₁ = a ++ (r₂.1 ++ s₂) := by
    rcases List.append_eq_append_iff.mp heq with ⟨a, hp2, htail⟩ | ⟨t, hp1, htail⟩
    · exact ⟨a, hp2, htail⟩
    · have ht0 : t = [] := by
        have hlen : p₁.length = p₂.length + t.length := by rw [hp1, List.length_append]
        have : t.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst ht0
      simp only [List.append_nil, List.nil_append] at hp1 htail
      exact ⟨[], by simpa using hp1.symm, by simpa using htail.symm⟩
  obtain ⟨a, hp2, htail⟩ := hfirst
  by_cases ha : a = []
  · subst ha
    simp only [List.append_nil, List.nil_append] at hp2 htail
    subst hp2
    rcases List.append_eq_append_iff.mp htail with ⟨t, hr2, hs1⟩ | ⟨t, hr1, hs2⟩
    · have ⟨_, ht0⟩ := R.no_inclusion r₂ hr₂ r₁ hr₁ [] t (by simpa using hr2)
      subst ht0; simp at hr2 hs1
      have hrr := R.rules_eq_of_lhs_eq hr₁ hr₂ hr2.symm
      exact Or.inl ⟨rfl, hrr, hs1⟩
    · have ⟨_, ht0⟩ := R.no_inclusion r₁ hr₁ r₂ hr₂ [] t (by simpa using hr1)
      subst ht0; simp at hr1 hs2
      have hrr := R.rules_eq_of_lhs_eq hr₁ hr₂ hr1
      exact Or.inl ⟨rfl, hrr, hs2.symm⟩
  · rcases List.append_eq_append_iff.mp htail with ⟨m, hm1, hm2⟩ | ⟨b, hb1, hb2⟩
    · right; left
      exact ⟨m, by rw [hp2, hm1, List.append_assoc], by simpa [List.append_assoc] using hm2⟩
    · by_cases hb : b = []
      · subst hb
        simp only [List.append_nil, List.nil_append] at hb1 hb2
        right; left
        exact ⟨[], by rw [hp2, ← hb1, List.append_nil], by simpa using hb2.symm⟩
      · rcases List.append_eq_append_iff.mp hb2.symm with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
        · by_cases hc : c = []
          · subst hc
            simp only [List.append_nil] at hc1
            have ⟨ha0, _⟩ := R.no_inclusion r₁ hr₁ r₂ hr₂ a [] (by simpa [hc1] using hb1)
            exact (ha ha0).elim
          · right; right
            exact ⟨a, b, c, ha, hb, hc, hb1, hc1, hp2, hc2⟩
        · have ⟨ha0, _⟩ := R.no_inclusion r₁ hr₁ r₂ hr₂ a c (by simpa [hc1, List.append_assoc] using hb1)
          exact (ha ha0).elim

/-- Bergman's Diamond Lemma over any field `K`: if all overlaps resolve over `ℤ`,
then there is a linear normal-form projection `nf : (List α →₀ K) →ₗ[K] (List α →₀ K)`
that fixes normal words, kills `ruleIdeal K`, preserves length, never increases `wordCode`,
and satisfies `x - nf x ∈ ruleIdeal K`. -/
theorem diamond_lemma (hres : R.OverlapsResolved) (K : Type*) [Field K] :
    ∃ nf : (List α →₀ K) →ₗ[K] (List α →₀ K),
      (∀ w, R.IsNormal w → nf (Finsupp.single w 1) = Finsupp.single w 1) ∧
      (∀ x ∈ R.ruleIdeal K, nf x = 0) ∧
      (∀ x, x - nf x ∈ R.ruleIdeal K) ∧
      (∀ w t, t ∈ (nf (Finsupp.single w 1)).support →
        R.IsNormal t ∧ t.length = w.length ∧ R.wordCode t ≤ R.wordCode w) := by
  classical
  let nfWord : List α → (List α →₀ K) :=
    WellFounded.fix (InvImage.wf R.wordCode Nat.lt_wfRel.wf) fun w rec =>
      if h : ∃ r ∈ R.rules, ∃ p s : List α, w = p ++ r.1 ++ s then
        let r := h.choose
        let hr := h.choose_spec.1
        let p := h.choose_spec.2.choose
        let s := h.choose_spec.2.choose_spec.choose
        let hw : w = p ++ r.1 ++ s := h.choose_spec.2.choose_spec.choose_spec
        Finset.sum r.2.support.attach fun t =>
          (r.2 t.1 : K) • rec (p ++ t.1 ++ s) (by
            rw [hw]
            exact R.wordCode_mul_lt (R.rhs_homog r hr t.1 t.2) (R.rhs_lt r hr t.1 t.2))
      else
        Finsupp.single w 1
  let nf : (List α →₀ K) →ₗ[K] (List α →₀ K) := Finsupp.linearCombination K nfWord
  have hnf_single (w : List α) : nf (Finsupp.single w 1) = nfWord w := by
    simp [nf, Finsupp.linearCombination_single]
  have hnf_normal (w : List α) (hn : R.IsNormal w) : nfWord w = Finsupp.single w 1 := by
    rw [show nfWord w = _ from WellFounded.fix_eq ..]
    have hnot : ¬ ∃ r ∈ R.rules, ∃ p s : List α, w = p ++ r.1 ++ s := by
      rintro ⟨r, hr, p, s, hw⟩; exact hn r hr p s hw
    exact dite_eq_right hnot
  have hnf_cast (p s : List α) (f : List α →₀ ℤ) :
      nf (mulLR K p s (castFinsupp K f)) = ∑ t ∈ f.support, (f t : K) • nfWord (p ++ t ++ s) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [castFinsupp_single, mulLR_single]
    have he : Finsupp.single (p ++ t ++ s) (f t : K) = (f t : K) • (Finsupp.single (p ++ t ++ s) 1 : List α →₀ K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [he, map_smul, hnf_single]
  have hnf_choose (w : List α) (h : ∃ r ∈ R.rules, ∃ p s : List α, w = p ++ r.1 ++ s) :
      nfWord w = nf (mulLR K h.choose_spec.2.choose h.choose_spec.2.choose_spec.choose
        (castFinsupp K h.choose.2)) := by
    rw [show nfWord w = _ from WellFounded.fix_eq .., dite_eq_left h, hnf_cast]
    rw [Finset.sum_attach h.choose.2.support (fun t => (h.choose.2 t : K) • nfWord
      (h.choose_spec.2.choose ++ t ++ h.choose_spec.2.choose_spec.choose))]
  -- Strong induction on `N = R.wordCode w`:
  have hind : ∀ N : ℕ, ∀ w : List α, R.wordCode w = N →
      (∀ t ∈ (nfWord w).support, R.IsNormal t ∧ t.length = w.length ∧ R.wordCode t ≤ R.wordCode w) ∧
      (Finsupp.single w 1 - nfWord w ∈ R.ruleIdeal K) ∧
      (∀ r ∈ R.rules, ∀ p s : List α, w = p ++ r.1 ++ s →
        nfWord w = nf (mulLR K p s (castFinsupp K r.2))) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      have hbelow : ∀ x ∈ R.belowIdeal K N, nf x = 0 := by
        intro x hx
        have hle : R.belowIdeal K N ≤ LinearMap.ker nf := by
          apply Submodule.span_le.mpr
          rintro _ ⟨r, hr, p, s, hlt, rfl⟩
          change nf (mulLR K p s (ruleRel K r)) = 0
          rw [ruleRel, map_sub, mulLR_single, map_sub, hnf_single, sub_eq_zero]
          exact (ih _ hlt (p ++ r.1 ++ s) rfl).2.2 r hr p s rfl
        exact hle hx
      -- Helper: for any two occurrences in `w` with `p₁.length ≤ p₂.length` and `wordCode w = N`,
      -- their two rewrites agree under `nf`.
      have hpair (w : List α) (hwN : R.wordCode w = N)
          {r₁ r₂ : List α × (List α →₀ ℤ)} (hr₁ : r₁ ∈ R.rules) (hr₂ : r₂ ∈ R.rules)
          {p₁ s₁ p₂ s₂ : List α} (h1 : w = p₁ ++ r₁.1 ++ s₁) (h2 : w = p₂ ++ r₂.1 ++ s₂)
          (hle : p₁.length ≤ p₂.length) :
          nf (mulLR K p₁ s₁ (castFinsupp K r₁.2)) = nf (mulLR K p₂ s₂ (castFinsupp K r₂.2)) := by
        rw [← sub_eq_zero, ← map_sub]
        apply hbelow
        rcases R.two_occurrences hr₁ hr₂ h1 h2 hle with
          ⟨rfl, rfl, rfl⟩ | ⟨m, hp2, hs1⟩ | ⟨a, b, c, ha, hb, hc, hr1, hr2, hp2, hs1⟩
        · rw [sub_self]; exact Submodule.zero_mem _
        · -- Disjoint occurrences!
          have hdiff : mulLR K p₁ s₁ (castFinsupp K r₁.2) - mulLR K p₂ s₂ (castFinsupp K r₂.2) =
              (∑ t₁ ∈ r₁.2.support, (r₁.2 t₁ : K) • mulLR K (p₁ ++ t₁ ++ m) s₂ (ruleRel K r₂)) -
              (∑ t₂ ∈ r₂.2.support, (r₂.2 t₂ : K) • mulLR K p₁ (m ++ t₂ ++ s₂) (ruleRel K r₁)) := by
            have hA : ∑ t₁ ∈ r₁.2.support, (r₁.2 t₁ : K) • mulLR K (p₁ ++ t₁ ++ m) s₂ (ruleRel K r₂) =
                mulLR K p₁ s₁ (castFinsupp K r₁.2) -
                  ∑ t₁ ∈ r₁.2.support, ∑ t₂ ∈ r₂.2.support,
                    ((r₁.2 t₁ : K) * (r₂.2 t₂ : K)) • (Finsupp.single (p₁ ++ t₁ ++ m ++ t₂ ++ s₂) (1 : K)) := by
              have hleft : mulLR K p₁ s₁ (castFinsupp K r₁.2) =
                  ∑ t₁ ∈ r₁.2.support, (r₁.2 t₁ : K) • Finsupp.single (p₁ ++ t₁ ++ m ++ r₂.1 ++ s₂) 1 := by
                conv_lhs => rw [← Finsupp.sum_single r₁.2]
                rw [Finsupp.sum, map_sum, map_sum]
                refine Finset.sum_congr rfl fun t₁ _ => ?_
                rw [castFinsupp_single, mulLR_single, hs1, Finsupp.smul_single, smul_eq_mul, mul_one]
                simp [List.append_assoc]
              rw [hleft, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun t₁ _ => ?_
              rw [ruleRel, map_sub, mulLR_single, smul_sub]
              congr 1
              conv_lhs => rw [← Finsupp.sum_single r₂.2]
              rw [Finsupp.sum, map_sum, map_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun t₂ _ => ?_
              rw [castFinsupp_single, mulLR_single, Finsupp.smul_single, Finsupp.smul_single,
                smul_eq_mul, smul_eq_mul, mul_one]
            have hB : ∑ t₂ ∈ r₂.2.support, (r₂.2 t₂ : K) • mulLR K p₁ (m ++ t₂ ++ s₂) (ruleRel K r₁) =
                mulLR K p₂ s₂ (castFinsupp K r₂.2) -
                  ∑ t₂ ∈ r₂.2.support, ∑ t₁ ∈ r₁.2.support,
                    ((r₂.2 t₂ : K) * (r₁.2 t₁ : K)) • (Finsupp.single (p₁ ++ t₁ ++ m ++ t₂ ++ s₂) (1 : K)) := by
              have hleft : mulLR K p₂ s₂ (castFinsupp K r₂.2) =
                  ∑ t₂ ∈ r₂.2.support, (r₂.2 t₂ : K) • Finsupp.single (p₁ ++ r₁.1 ++ m ++ t₂ ++ s₂) 1 := by
                conv_lhs => rw [← Finsupp.sum_single r₂.2]
                rw [Finsupp.sum, map_sum, map_sum]
                refine Finset.sum_congr rfl fun t₂ _ => ?_
                rw [castFinsupp_single, mulLR_single, hp2, Finsupp.smul_single, smul_eq_mul, mul_one]
              rw [hleft, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun t₂ _ => ?_
              rw [ruleRel, map_sub, mulLR_single, smul_sub]
              congr 1
              · simp [List.append_assoc]
              · conv_lhs => rw [← Finsupp.sum_single r₁.2]
                rw [Finsupp.sum, map_sum, map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun t₁ _ => ?_
                rw [castFinsupp_single, mulLR_single, Finsupp.smul_single, Finsupp.smul_single,
                  smul_eq_mul, smul_eq_mul, mul_one]
                simp [List.append_assoc]
            rw [hA, hB]
            have hcomm : (∑ t₁ ∈ r₁.2.support, ∑ t₂ ∈ r₂.2.support,
                ((r₁.2 t₁ : K) * (r₂.2 t₂ : K)) • (Finsupp.single (p₁ ++ t₁ ++ m ++ t₂ ++ s₂) (1 : K))) =
                ∑ t₂ ∈ r₂.2.support, ∑ t₁ ∈ r₁.2.support,
                  ((r₂.2 t₂ : K) * (r₁.2 t₁ : K)) • (Finsupp.single (p₁ ++ t₁ ++ m ++ t₂ ++ s₂) (1 : K)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun t₁ _ => by rw [mul_comm]
            rw [hcomm]
            abel
          rw [hdiff]
          apply Submodule.sub_mem
          · apply Submodule.sum_mem
            intro t₁ ht₁
            apply Submodule.smul_mem
            apply Submodule.subset_span
            refine ⟨r₂, hr₂, p₁ ++ t₁ ++ m, s₂, ?_, rfl⟩
            have hlt1 := R.wordCode_mul_lt (u := p₁) (v := m ++ r₂.1 ++ s₂)
              (R.rhs_homog r₁ hr₁ t₁ ht₁) (R.rhs_lt r₁ hr₁ t₁ ht₁)
            have heq1 : p₁ ++ t₁ ++ (m ++ r₂.1 ++ s₂) = p₁ ++ t₁ ++ m ++ r₂.1 ++ s₂ := by
              simp [List.append_assoc]
            have heq2 : p₁ ++ r₁.1 ++ (m ++ r₂.1 ++ s₂) = w := by rw [← hs1, ← h1]
            rwa [heq1, heq2, hwN] at hlt1
          · apply Submodule.sum_mem
            intro t₂ ht₂
            apply Submodule.smul_mem
            apply Submodule.subset_span
            refine ⟨r₁, hr₁, p₁, m ++ t₂ ++ s₂, ?_, rfl⟩
            have hlt2 := R.wordCode_mul_lt (u := p₁ ++ r₁.1 ++ m) (v := s₂)
              (R.rhs_homog r₂ hr₂ t₂ ht₂) (R.rhs_lt r₂ hr₂ t₂ ht₂)
            have heq1 : (p₁ ++ r₁.1 ++ m) ++ t₂ ++ s₂ = p₁ ++ r₁.1 ++ (m ++ t₂ ++ s₂) := by
              simp [List.append_assoc]
            have heq2 : (p₁ ++ r₁.1 ++ m) ++ r₂.1 ++ s₂ = w := by rw [← hp2, ← h2]
            rwa [heq1, heq2, hwN] at hlt2
        · -- Overlap!
          have hover := hres r₁ hr₁ r₂ hr₂ a b c ha hb hc hr1 hr2
          have hmap : mulLR K p₁ s₂ (castFinsupp K (mulLR ℤ [] c r₁.2 - mulLR ℤ a [] r₂.2)) =
              mulLR K p₁ s₁ (castFinsupp K r₁.2) - mulLR K p₂ s₂ (castFinsupp K r₂.2) := by
            rw [map_sub, map_sub, castFinsupp_mulLR, castFinsupp_mulLR, mulLR_comp, mulLR_comp]
            simp [hp2, hs1]
          rw [← hmap]
          have hmem : ∀ z ∈ Submodule.span ℤ { x : List α →₀ ℤ | ∃ r ∈ R.rules, ∃ p s : List α,
              (p ++ r.1 ++ s).length = (a ++ b ++ c).length ∧
              R.wordCode (p ++ r.1 ++ s) < R.wordCode (a ++ b ++ c) ∧
              x = mulLR ℤ p s (ruleRel ℤ r) },
              mulLR K p₁ s₂ (castFinsupp K z) ∈ R.belowIdeal K N := by
            intro z hz
            induction hz using Submodule.span_induction with
            | mem x hx =>
              rcases hx with ⟨r, hr, p, s, hlen, hlt, rfl⟩
              rw [castFinsupp_mulLR, castFinsupp_ruleRel, mulLR_comp]
              apply Submodule.subset_span
              refine ⟨r, hr, p₁ ++ p, s ++ s₂, ?_, rfl⟩
              have hlt' := R.wordCode_mul_lt (u := p₁) (v := s₂) hlen hlt
              have heq1 : p₁ ++ (p ++ r.1 ++ s) ++ s₂ = p₁ ++ p ++ r.1 ++ (s ++ s₂) := by
                simp [List.append_assoc]
              have heq2 : p₁ ++ (a ++ b ++ c) ++ s₂ = w := by
                rw [h1, hr1, hs1]; simp [List.append_assoc]
              rwa [heq1, heq2, hwN] at hlt'
            | zero => simp
            | add x y _ _ hx hy =>
              rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
            | smul n x _ hx =>
              rw [castFinsupp_zsmul, map_smul]; exact Submodule.smul_mem _ _ hx
          exact hmem _ hover
      intro w hwN
      by_cases h : ∃ r ∈ R.rules, ∃ p s : List α, w = p ++ r.1 ++ s
      · let r₀ := h.choose
        have hr₀ : r₀ ∈ R.rules := h.choose_spec.1
        let p₀ := h.choose_spec.2.choose
        let s₀ := h.choose_spec.2.choose_spec.choose
        have hw₀ : w = p₀ ++ r₀.1 ++ s₀ := h.choose_spec.2.choose_spec.choose_spec
        have hnf₀ : nfWord w = ∑ t ∈ r₀.2.support, (r₀.2 t : K) • nfWord (p₀ ++ t ++ s₀) := by
          rw [hnf_choose w h, hnf_cast]
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          rw [hnf₀] at hu
          obtain ⟨t, ht, htu⟩ : ∃ t ∈ r₀.2.support, u ∈ ((r₀.2 t : K) • nfWord (p₀ ++ t ++ s₀)).support := by
            by_contra hall
            push Not at hall
            have h0 : (∑ t ∈ r₀.2.support, (r₀.2 t : K) • nfWord (p₀ ++ t ++ s₀)) u = 0 := by
              rw [Finsupp.finsetSum_apply]
              apply Finset.sum_eq_zero
              intro t ht
              exact Finsupp.notMem_support_iff.mp (hall t ht)
            exact Finsupp.mem_support_iff.mp hu h0
          have htu' : u ∈ (nfWord (p₀ ++ t ++ s₀)).support := Finsupp.support_smul htu
          have hlt : R.wordCode (p₀ ++ t ++ s₀) < N := by
            rw [← hwN, hw₀]
            exact R.wordCode_mul_lt (R.rhs_homog r₀ hr₀ t ht) (R.rhs_lt r₀ hr₀ t ht)
          have ⟨hn, hlen, hle⟩ := (ih _ hlt (p₀ ++ t ++ s₀) rfl).1 u htu'
          refine ⟨hn, ?_, le_trans hle (by omega)⟩
          rw [hlen, hw₀, List.length_append, List.length_append, List.length_append,
            List.length_append, R.rhs_homog r₀ hr₀ t ht]
        · have h1 : Finsupp.single w 1 - mulLR K p₀ s₀ (castFinsupp K r₀.2) ∈ R.ruleIdeal K := by
            have heq : Finsupp.single w 1 - mulLR K p₀ s₀ (castFinsupp K r₀.2) =
                mulLR K p₀ s₀ (ruleRel K r₀) := by
              rw [ruleRel, map_sub, mulLR_single, hw₀]
            rw [heq]
            exact Submodule.subset_span ⟨r₀, hr₀, p₀, s₀, rfl⟩
          have h2 : mulLR K p₀ s₀ (castFinsupp K r₀.2) - nfWord w ∈ R.ruleIdeal K := by
            have hcast : mulLR K p₀ s₀ (castFinsupp K r₀.2) =
                ∑ t ∈ r₀.2.support, (r₀.2 t : K) • Finsupp.single (p₀ ++ t ++ s₀) 1 := by
              conv_lhs => rw [← Finsupp.sum_single r₀.2]
              rw [Finsupp.sum, map_sum, map_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [castFinsupp_single, mulLR_single, Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hcast, hnf₀, ← Finset.sum_sub_distrib]
            apply Submodule.sum_mem
            intro t ht
            rw [← smul_sub]
            apply Submodule.smul_mem
            have hlt : R.wordCode (p₀ ++ t ++ s₀) < N := by
              rw [← hwN, hw₀]
              exact R.wordCode_mul_lt (R.rhs_homog r₀ hr₀ t ht) (R.rhs_lt r₀ hr₀ t ht)
            exact (ih _ hlt (p₀ ++ t ++ s₀) rfl).2.1
          simpa using Submodule.add_mem _ h1 h2
        · intro r hr p s hw
          rw [hnf_choose w h]
          rcases le_total p₀.length p.length with hle | hle
          · exact hpair w hwN hr₀ hr hw₀ hw hle
          · exact (hpair w hwN hr hr₀ hw hw₀ hle).symm
      · have hnorm : R.IsNormal w := fun r hr p s hw => h ⟨r, hr, p, s, hw⟩
        have hnf1 : nfWord w = Finsupp.single w 1 := hnf_normal w hnorm
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          rw [hnf1] at ht
          have htw : t = w := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
          subst htw
          exact ⟨hnorm, rfl, le_rfl⟩
        · rw [hnf1, sub_self]; exact Submodule.zero_mem _
        · intro r hr p s hw; exact (hnorm r hr p s hw).elim
  refine ⟨nf, ?_, ?_, ?_, ?_⟩
  · intro w hn; rw [hnf_single, hnf_normal w hn]
  · intro x hx
    have hle : R.ruleIdeal K ≤ LinearMap.ker nf := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, p, s, rfl⟩
      change nf (mulLR K p s (ruleRel K r)) = 0
      rw [ruleRel, map_sub, mulLR_single, map_sub, hnf_single, sub_eq_zero]
      exact (hind _ (p ++ r.1 ++ s) rfl).2.2 r hr p s rfl
    exact hle hx
  · intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, show a + b - (nf a + nf b) = (a - nf a) + (b - nf b) by abel]
      exact Submodule.add_mem _ ha hb
    | single w c =>
      have he : Finsupp.single w c = c • (Finsupp.single w 1 : List α →₀ K) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [he, map_smul, ← smul_sub, hnf_single]
      exact Submodule.smul_mem _ _ (hind _ w rfl).2.1
  · intro w t ht
    rw [hnf_single] at ht
    exact (hind _ w rfl).1 t ht

end RewriteSystem
end Diamond
end TriangularGinzburg.Certificate
