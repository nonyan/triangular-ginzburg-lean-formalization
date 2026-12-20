module

public import TriangularGinzburg.Certificate.RewritingGinzburg
public import TriangularGinzburg.Certificate.Automaton

@[expose] public section

namespace TriangularGinzburg.Certificate.Seed346

open TriangularGinzburg.DG
open TriangularGinzburg.Certificate

def q346 : ArrowCounts := ⟨3, 4, 6⟩

def W346 : Potential q346 ℤ :=
  fun i j k =>
    if (i.1 == 0 && j.1 == 1 && k.1 == 0) || (i.1 == 0 && j.1 == 2 && k.1 == 1) || (i.1 == 0 && j.1 == 3 && k.1 == 2) || (i.1 == 1 && j.1 == 0 && k.1 == 3) || (i.1 == 1 && j.1 == 1 && k.1 == 1) || (i.1 == 1 && j.1 == 2 && k.1 == 2) || (i.1 == 1 && j.1 == 3 && k.1 == 4) || (i.1 == 2 && j.1 == 0 && k.1 == 4) || (i.1 == 2 && j.1 == 1 && k.1 == 3) || (i.1 == 2 && j.1 == 2 && k.1 == 5) || (i.1 == 2 && j.1 == 3 && k.1 == 0) then 1 else 0

def rank346 : OrdArrow q346 → ℕ
  | .x ⟨0, _⟩ => 0
  | .z ⟨0, _⟩ => 1
  | .y ⟨1, _⟩ => 2
  | .x ⟨2, _⟩ => 3
  | .z ⟨5, _⟩ => 4
  | .z ⟨2, _⟩ => 5
  | .z ⟨4, _⟩ => 6
  | .y ⟨2, _⟩ => 7
  | .x ⟨1, _⟩ => 8
  | .z ⟨3, _⟩ => 9
  | .y ⟨0, _⟩ => 10
  | .z ⟨1, _⟩ => 11
  | .y ⟨3, _⟩ => 12

theorem rank346_inj : Function.Injective rank346 := by
  intro a b h
  rcases a with i | j | k <;> rcases b with i' | j' | k'
  · fin_cases i <;> fin_cases i' <;> simp_all [rank346]
  · fin_cases i <;> fin_cases j' <;> simp_all [rank346]
  · fin_cases i <;> fin_cases k' <;> simp_all [rank346]
  · fin_cases j <;> fin_cases i' <;> simp_all [rank346]
  · fin_cases j <;> fin_cases j' <;> simp_all [rank346]
  · fin_cases j <;> fin_cases k' <;> simp_all [rank346]
  · fin_cases k <;> fin_cases i' <;> simp_all [rank346]
  · fin_cases k <;> fin_cases j' <;> simp_all [rank346]
  · fin_cases k <;> fin_cases k' <;> simp_all [rank346]

noncomputable def rules346 : List (List (OrdArrow q346) × (List (OrdArrow q346) →₀ ℤ)) := [
  ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨1, by decide⟩], Finsupp.single [OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨2, by decide⟩] (-1)),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨1, by decide⟩], Finsupp.single [OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨3, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨2, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨4, by decide⟩] (-1)),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨3, by decide⟩], Finsupp.single [OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨4, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨5, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩] (-1)),
  ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] (-1)),
  ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩] (-1)),
  ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩] (-1)),
  ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] (-1)),
  ([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨3, by decide⟩], Finsupp.single [OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1)),
  ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨2, by decide⟩], Finsupp.single [OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1)),
  ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩], Finsupp.single [OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩] (-1)),
  ([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1)),
  ([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨3, by decide⟩], Finsupp.single [OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩] (-1)),
  ([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨2, by decide⟩], 0),
  ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨2, by decide⟩], Finsupp.single [OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩] 1),
  ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1 + Finsupp.single [OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1 + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1),
  ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1),
  ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1),
  ([OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1),
  ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1),
  ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1),
  ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩] (-1)),
  ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩] (-1)),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], Finsupp.single [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩] (-1) + Finsupp.single [OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩] 1),
  ([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩] 1 + Finsupp.single [OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] (-1) + Finsupp.single [OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] (-1) + Finsupp.single [OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] (-1)),
  ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1),
  ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1),
  ([OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1),
  ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], Finsupp.single [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩] (-1) + Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩] 1 + Finsupp.single [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩] 1)
]

noncomputable def R346 : RewriteSystem (OrdArrow q346) where
  B := 16
  hB := by decide
  rank := rank346
  rank_inj := rank346_inj
  hrank a := by
    rcases a with i | j | k
    · fin_cases i <;> decide
    · fin_cases j <;> decide
    · fin_cases k <;> decide
  rules := rules346
  lhs_nonempty r hr := by
    simp only [rules346, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  rhs_homog r hr t ht := by
    simp only [rules346, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finsupp.coe_zero, Pi.zero_apply] at ht
        try split_ifs at ht
        all_goals (try contradiction)
        all_goals (subst_vars; rfl)
  rhs_lt r hr t ht := by
    simp only [rules346, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finsupp.coe_zero, Pi.zero_apply] at ht
        try split_ifs at ht
        all_goals (try contradiction)
        all_goals (subst_vars; decide)
  rules_nodup := by decide
  no_inclusion := by
    intro r₁ hr₁ r₂ hr₂ p s h
    have hmem : ∀ r ∈ rules346, r.1 ∈ rules346.map Prod.fst := fun r hr => List.mem_map.mpr ⟨r, hr, rfl⟩
    have hl₁ := hmem r₁ hr₁
    have hl₂ := hmem r₂ hr₂
    have hcheck : (rules346.map Prod.fst).all (fun l₁ => (rules346.map Prod.fst).all (fun l₂ =>
        (List.range (l₁.length + 1)).all (fun i =>
          !((l₁.drop i).take l₂.length == l₂) || (i == 0 && l₂.length == l₁.length)))) = true := by
      decide
    rw [List.all_eq_true] at hcheck
    have h1 := hcheck r₁.1 hl₁
    rw [List.all_eq_true] at h1
    have h2 := h1 r₂.1 hl₂
    rw [List.all_eq_true] at h2
    have hlen : p.length + r₂.1.length + s.length = r₁.1.length := by
      have := congrArg List.length h
      simp only [List.length_append] at this
      omega
    have h3 := h2 p.length (List.mem_range.mpr (by omega))
    have hdrop : (r₁.1.drop p.length).take r₂.1.length = r₂.1 := by
      rw [h, List.append_assoc, List.drop_left, List.take_left]
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      Bool.and_eq_true, beq_iff_eq, hdrop, not_true_eq_false, false_or] at h3
    rcases h3 with ⟨hp0, hl⟩
    have hs0 : s.length = 0 := by omega
    exact ⟨List.eq_nil_of_length_eq_zero hp0, List.eq_nil_of_length_eq_zero hs0⟩

set_option maxHeartbeats 400000 in
theorem R346_rulesValid : RulesValid R346 := by
  intro r hr
  simp only [R346, rules346, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (refine ⟨.A, .A, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.A, .B, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.A, .C, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.B, .A, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.B, .B, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.B, .C, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.C, .A, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.C, .B, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    | (refine ⟨.C, .C, ?_, ?_⟩; · (simp [ValidWord, OrdArrow.src, OrdArrow.tgt]; done))
    intro t ht
    try (rw [Finsupp.mem_support_iff, Finsupp.coe_zero, Pi.zero_apply] at ht; exact absurd rfl ht)
    repeat (first | exact absurd rfl ht | (rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht | ht))
    all_goals
      have ht' := Finsupp.support_single_subset ht
      rw [Finset.mem_singleton] at ht'
      subst ht'
      simp [ValidWord, OrdArrow.src, OrdArrow.tgt]


def stateVertex346 (s : Fin 36) : Vertex :=
  match s.1 with
  | 0 => .A
  | 1 => .B
  | 2 => .C
  | 3 => .B
  | 4 => .B
  | 5 => .B
  | 6 => .C
  | 7 => .C
  | 8 => .A
  | 9 => .A
  | 10 => .A
  | 11 => .A
  | 12 => .A
  | 13 => .A
  | 14 => .C
  | 15 => .C
  | 16 => .A
  | 17 => .A
  | 18 => .A
  | 19 => .B
  | 20 => .B
  | 21 => .B
  | 22 => .B
  | 23 => .B
  | 24 => .B
  | 25 => .B
  | 26 => .A
  | 27 => .B
  | 28 => .C
  | 29 => .C
  | 30 => .C
  | 31 => .C
  | 32 => .A
  | 33 => .A
  | 34 => .A
  | 35 => .A
  | _ => .A

def step346 (s : Fin 36) (a : OrdArrow q346) : Option (Fin 36) :=
  match s.1, a with
  | 0, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 0, .x ⟨2, _⟩ => some ⟨4, by decide⟩
  | 0, .x ⟨1, _⟩ => some ⟨5, by decide⟩
  | 1, .y ⟨1, _⟩ => some ⟨6, by decide⟩
  | 1, .y ⟨2, _⟩ => some ⟨7, by decide⟩
  | 1, .y ⟨0, _⟩ => some ⟨2, by decide⟩
  | 1, .y ⟨3, _⟩ => some ⟨2, by decide⟩
  | 2, .z ⟨0, _⟩ => some ⟨8, by decide⟩
  | 2, .z ⟨5, _⟩ => some ⟨9, by decide⟩
  | 2, .z ⟨2, _⟩ => some ⟨10, by decide⟩
  | 2, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 2, .z ⟨3, _⟩ => some ⟨12, by decide⟩
  | 2, .z ⟨1, _⟩ => some ⟨13, by decide⟩
  | 3, .y ⟨1, _⟩ => some ⟨14, by decide⟩
  | 3, .y ⟨0, _⟩ => some ⟨2, by decide⟩
  | 4, .y ⟨1, _⟩ => some ⟨6, by decide⟩
  | 4, .y ⟨0, _⟩ => some ⟨2, by decide⟩
  | 5, .y ⟨1, _⟩ => some ⟨15, by decide⟩
  | 5, .y ⟨2, _⟩ => some ⟨7, by decide⟩
  | 6, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 6, .z ⟨5, _⟩ => some ⟨9, by decide⟩
  | 6, .z ⟨2, _⟩ => some ⟨17, by decide⟩
  | 6, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 7, .z ⟨0, _⟩ => some ⟨8, by decide⟩
  | 7, .z ⟨5, _⟩ => some ⟨18, by decide⟩
  | 7, .z ⟨2, _⟩ => some ⟨10, by decide⟩
  | 7, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 7, .z ⟨3, _⟩ => some ⟨12, by decide⟩
  | 8, .x ⟨0, _⟩ => some ⟨19, by decide⟩
  | 8, .x ⟨2, _⟩ => some ⟨20, by decide⟩
  | 8, .x ⟨1, _⟩ => some ⟨5, by decide⟩
  | 9, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 9, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | 9, .x ⟨1, _⟩ => some ⟨5, by decide⟩
  | 10, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 10, .x ⟨2, _⟩ => some ⟨22, by decide⟩
  | 11, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 11, .x ⟨2, _⟩ => some ⟨23, by decide⟩
  | 12, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 12, .x ⟨2, _⟩ => some ⟨24, by decide⟩
  | 13, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 13, .x ⟨2, _⟩ => some ⟨25, by decide⟩
  | 14, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 14, .z ⟨5, _⟩ => some ⟨9, by decide⟩
  | 14, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 15, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 15, .z ⟨5, _⟩ => some ⟨26, by decide⟩
  | 15, .z ⟨2, _⟩ => some ⟨17, by decide⟩
  | 15, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 16, .x ⟨0, _⟩ => some ⟨19, by decide⟩
  | 16, .x ⟨2, _⟩ => some ⟨20, by decide⟩
  | 17, .x ⟨0, _⟩ => some ⟨27, by decide⟩
  | 17, .x ⟨2, _⟩ => some ⟨22, by decide⟩
  | 18, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 18, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | 19, .y ⟨1, _⟩ => some ⟨14, by decide⟩
  | 20, .y ⟨1, _⟩ => some ⟨28, by decide⟩
  | 21, .y ⟨1, _⟩ => some ⟨29, by decide⟩
  | 22, .y ⟨1, _⟩ => some ⟨6, by decide⟩
  | 23, .y ⟨1, _⟩ => some ⟨30, by decide⟩
  | 24, .y ⟨1, _⟩ => some ⟨31, by decide⟩
  | 25, .y ⟨1, _⟩ => some ⟨6, by decide⟩
  | 26, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 26, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | 27, .y ⟨1, _⟩ => some ⟨14, by decide⟩
  | 28, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 28, .z ⟨5, _⟩ => some ⟨32, by decide⟩
  | 28, .z ⟨2, _⟩ => some ⟨17, by decide⟩
  | 28, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 29, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 29, .z ⟨5, _⟩ => some ⟨33, by decide⟩
  | 29, .z ⟨2, _⟩ => some ⟨17, by decide⟩
  | 29, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 30, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 30, .z ⟨5, _⟩ => some ⟨34, by decide⟩
  | 30, .z ⟨2, _⟩ => some ⟨17, by decide⟩
  | 30, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 31, .z ⟨0, _⟩ => some ⟨16, by decide⟩
  | 31, .z ⟨5, _⟩ => some ⟨35, by decide⟩
  | 31, .z ⟨2, _⟩ => some ⟨17, by decide⟩
  | 31, .z ⟨4, _⟩ => some ⟨11, by decide⟩
  | 32, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 32, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | 33, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 33, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | 34, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 34, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | 35, .x ⟨0, _⟩ => some ⟨3, by decide⟩
  | 35, .x ⟨2, _⟩ => some ⟨21, by decide⟩
  | _, _ => none

def dfaExtend346 : Bool :=
  (List.finRange 36).all fun s =>
    (List.finRange 3).any (fun i => (step346 s (.x i)).isSome) ||
    (List.finRange 4).any (fun j => (step346 s (.y j)).isSome) ||
    (List.finRange 6).any (fun k => (step346 s (.z k)).isSome)

theorem dfaExtend346_true : dfaExtend346 = true := by decide

def vtxToFin : Vertex → Fin 3
  | .A => 0
  | .B => 1
  | .C => 2

def S346 : Matrix (Fin 3) (Fin 36) ℤ :=
  fun i j => if i.1 == j.1 then 1 else 0

def B346 : Matrix (Fin 36) (Fin 3) ℤ :=
  fun s j => if vtxToFin (stateVertex346 s) == j then 1 else 0

def allArrows346 : List (OrdArrow q346) :=
  (List.finRange 3).map (OrdArrow.x (q := q346)) ++ (List.finRange 4).map (OrdArrow.y (q := q346)) ++ (List.finRange 6).map (OrdArrow.z (q := q346))

def T346 : Matrix (Fin 36) (Fin 36) ℤ :=
  fun s t => ((allArrows346.filter (fun a => step346 s a == some t)).length : ℤ)

def M346 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 3, 0; 0, 0, 4; 6, 0, 0]

def H346 : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 1
  | 1 => M346
  | 2 => M346 * M346 - M346.transpose
  | n + 3 => H346 (n + 2) * M346 - H346 (n + 1) * M346.transpose + H346 n

theorem H346_recurrence (n : ℕ) :
    H346 (n + 1) = H346 n * M346 -
      (if 1 ≤ n then H346 (n - 1) else 0) * M346.transpose + (if 2 ≤ n then H346 (n - 2) else 0) := by
  rcases n with _ | _ | n
  · simp [H346]
  · simp [H346]
  · simp [H346]

def S_pow346 : ℕ → Matrix (Fin 3) (Fin 36) ℤ
  | 0 => S346
  | n + 1 => S_pow346 n * T346

theorem S_pow346_eq (n : ℕ) : S_pow346 n = S346 * T346 ^ n := by
  induction n with
  | zero => simp [S_pow346]
  | succ n ih => simp [S_pow346, ih, pow_succ, Matrix.mul_assoc]

def vecDot (u v : List ℤ) : ℤ :=
  (List.zipWith (· * ·) u v).foldl (· + ·) 0

def matMulList (A B : List (List ℤ)) : List (List ℤ) :=
  let Bt := (List.range (B.headD []).length).map fun j => B.map fun row => row.getD j 0
  A.map fun row => Bt.map fun col => vecDot row col

def T346_list : List (List ℤ) := [
  [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def inEdges346 : List (List (Nat × ℤ)) := [
  [],
  [],
  [(1, 2), (3, 1), (4, 1)],
  [(0, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (18, 1), (26, 1), (32, 1), (33, 1), (34, 1), (35, 1)],
  [(0, 1)],
  [(0, 1), (8, 1), (9, 1)],
  [(1, 1), (4, 1), (22, 1), (25, 1)],
  [(1, 1), (5, 1)],
  [(2, 1), (7, 1)],
  [(2, 1), (6, 1), (14, 1)],
  [(2, 1), (7, 1)],
  [(2, 1), (6, 1), (7, 1), (14, 1), (15, 1), (28, 1), (29, 1), (30, 1), (31, 1)],
  [(2, 1), (7, 1)],
  [(2, 1)],
  [(3, 1), (19, 1), (27, 1)],
  [(5, 1)],
  [(6, 1), (14, 1), (15, 1), (28, 1), (29, 1), (30, 1), (31, 1)],
  [(6, 1), (15, 1), (28, 1), (29, 1), (30, 1), (31, 1)],
  [(7, 1)],
  [(8, 1), (16, 1)],
  [(8, 1), (16, 1)],
  [(9, 1), (18, 1), (26, 1), (32, 1), (33, 1), (34, 1), (35, 1)],
  [(10, 1), (17, 1)],
  [(11, 1)],
  [(12, 1)],
  [(13, 1)],
  [(15, 1)],
  [(17, 1)],
  [(20, 1)],
  [(21, 1)],
  [(23, 1)],
  [(24, 1)],
  [(28, 1)],
  [(29, 1)],
  [(30, 1)],
  [(31, 1)]
]

def stepRow346 (row : List ℤ) : List ℤ :=
  inEdges346.map fun edges => edges.foldl (fun acc (s, c) => acc + row.getD s 0 * c) 0

def S346_list : List (List ℤ) :=
  (List.range 3).map fun i => (List.range 36).map fun j => if i == j then 1 else 0

def B346_list : List (List ℤ) :=
  (List.finRange 36).map fun s =>
    let v := vtxToFin (stateVertex346 s)
    (List.range 3).map fun j => if v.1 == j then 1 else 0

def matAddList (A B : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (List.zipWith (· + ·)) A B

def matSubList (A B : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (List.zipWith (· - ·)) A B

def M346_list : List (List ℤ) := [[0, 3, 0], [0, 0, 4], [6, 0, 0]]
def M346T_list : List (List ℤ) := [[0, 0, 6], [3, 0, 0], [0, 4, 0]]
def I3_list : List (List ℤ) := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

def checkS_pow346_aux : ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | 0, _, _, _, _ => true
  | n + 1, cur, h0, h1, h2 =>
    (matMulList cur B346_list == h0) &&
    let h3 := matAddList (matSubList (matMulList h2 M346_list) (matMulList h1 M346T_list)) h0
    checkS_pow346_aux n (cur.map stepRow346) h1 h2 h3

def H346_1_list : List (List ℤ) := M346_list
def H346_2_list : List (List ℤ) := matSubList (matMulList M346_list M346_list) M346T_list

theorem checkS_pow346_true :
    checkS_pow346_aux 45 S346_list I3_list H346_1_list H346_2_list = true := by decide

def matOfList (L : List (List ℤ)) {m n : ℕ} : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (L.getD i.1 []).getD j.1 0

theorem matOfList_S346 : matOfList S346_list = S346 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem matOfList_B346 : matOfList B346_list = B346 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem matOfList_M346 : matOfList M346_list = M346 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem matOfList_M346T : matOfList M346T_list = M346.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem matOfList_I3 : matOfList I3_list = (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem inEdges346_eq (s t : Fin 36) :
    ((inEdges346.getD t.1 []).filter (fun p => p.1 == s.1)).foldl (fun acc p => acc + p.2) 0 =
      T346 s t := by
  fin_cases s <;> fin_cases t <;> decide

theorem inEdges346_length : inEdges346.length = 36 := by decide

set_option maxHeartbeats 800000 in
theorem automaton_346_all (n : ℕ) : S346 * T346 ^ n * B346 = H346 n := by
  refine automaton_346 S346 T346 B346 M346 H346 H346_recurrence ?_ n
  intro m hm
  rw [← S_pow346_eq m]
  have hstep : ∀ k (cur : List (List ℤ)) (h0 h1 h2 : List (List ℤ)) (idx : ℕ),
      checkS_pow346_aux k cur h0 h1 h2 = true →
      cur.length = 3 → (∀ r ∈ cur, r.length = 36) →
      h0.length = 3 → (∀ r ∈ h0, r.length = 3) →
      h1.length = 3 → (∀ r ∈ h1, r.length = 3) →
      h2.length = 3 → (∀ r ∈ h2, r.length = 3) →
      matOfList cur = S_pow346 idx →
      matOfList h0 = H346 idx →
      matOfList h1 = H346 (idx + 1) →
      matOfList h2 = H346 (idx + 2) →
      ∀ j < k, S_pow346 (idx + j) * B346 = H346 (idx + j) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; omega
    | succ k ih =>
      intro cur h0 h1 h2 idx hchk hcl hcr hh0l hh0r hh1l hh1r hh2l hh2r hcur hh0 hh1 hh2 j hj
      simp only [checkS_pow346_aux, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨heq, hrest⟩
      rcases j with _ | j
      · simp only [Nat.add_zero]
        rw [← hh0, ← matOfList_B346, ← hcur, ← heq]
        ext a b
        simp only [matOfList, Matrix.mul_apply, matMulList]
        have hvd : ∀ (u v : List ℤ), u.length = 36 → v.length = 36 →
            vecDot u v = ∑ k : Fin 36, u.getD k.1 0 * v.getD k.1 0 := by
          intro u v hu hv
          simp only [vecDot, Fin.sum_univ_eq_sum_range]
          clear heq hrest
          have hfoldl_add : ∀ (a : ℤ) (l : List ℤ), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
            intro a l
            induction l generalizing a with
            | nil => simp
            | cons x l ih => rw [List.foldl_cons, List.foldl_cons, zero_add, ih (a + x), ih x, add_assoc]
          have : ∀ n (u v : List ℤ), u.length = n → v.length = n →
              (List.zipWith (· * ·) u v).foldl (· + ·) 0 =
                ∑ k ∈ Finset.range n, u.getD k 0 * v.getD k 0 := by
            intro n
            induction n with
            | zero =>
              intro u v hu hv
              cases u <;> cases v <;> simp at hu hv ⊢
            | succ n ih =>
              intro u v hu hv
              rcases u with _ | ⟨x, u⟩
              · simp at hu
              rcases v with _ | ⟨y, v⟩
              · simp at hv
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
              rw [List.zipWith_cons_cons, List.foldl_cons, zero_add, hfoldl_add, ih u v hu hv,
                Finset.sum_range_succ']
              simp [add_comm]
          exact this 36 u v hu hv
        have ha : a.1 < cur.length := by omega
        have hb : b.1 < 3 := b.2
        have hBl : (B346_list.headD []).length = 3 := by decide
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha,
          Option.map_some, Option.getD_some, hBl, List.getElem?_range hb]
        rw [hvd _ _ (hcr _ (List.getElem_mem ha)) (by simp [B346_list])]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [B346_list, stateVertex346, vtxToFin, List.getD_eq_getElem?_getD]
      · have hj' : j < k := by omega
        have hrec := ih (cur.map stepRow346) h1 h2
          (matAddList (matSubList (matMulList h2 M346_list) (matMulList h1 M346T_list)) h0)
          (idx + 1) hrest
          (by simp [hcl]) (fun r hr => by
            rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
            simp [stepRow346, inEdges346])
          hh1l hh1r hh2l hh2r
          (by simp [matAddList, matSubList, matMulList, hh2l, hh1l, hh0l])
          (fun r hr => by
            have hzw : ∀ {α : Type} (f : α → α → α) (A B : List (List α)),
                A.length = 3 → (∀ x ∈ A, x.length = 3) →
                B.length = 3 → (∀ x ∈ B, x.length = 3) →
                ∀ x ∈ List.zipWith (List.zipWith f) A B, x.length = 3 := by
              intro α f A B hAl hAr hBl hBr x hx
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
              simp [List.getElem_zipWith, hAr _ (List.getElem_mem _), hBr _ (List.getElem_mem _)]
            refine hzw (· + ·) _ _ (by simp [matSubList, matMulList, hh2l, hh1l])
              (hzw (· - ·) _ _ (by simp [matMulList, hh2l])
                (fun x hx => by
                  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
                  simp [M346_list])
                (by simp [matMulList, hh1l])
                (fun x hx => by
                  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
                  simp [M346T_list]))
              hh0l hh0r r hr)
          ?_ hh1 hh2 ?_ j hj'
        · rwa [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc] at hrec
        · have hfold : ∀ (f : ℕ → ℤ) (b : Fin 36),
              (inEdges346.getD b.1 []).foldl (fun acc (p : ℕ × ℤ) => acc + f p.1 * p.2) 0 =
                ∑ s : Fin 36, f s.1 *
                  ((inEdges346.getD b.1 []).filter (fun p => p.1 == s.1)).foldl (fun acc p => acc + p.2) 0 := by
            intro f b
            fin_cases b <;> simp [inEdges346, Fin.sum_univ_succ] <;> ring
          ext a b
          simp only [S_pow346, Matrix.mul_apply, matOfList]
          rw [← hcur]
          simp only [matOfList, List.getD_eq_getElem?_getD, List.getElem?_map]
          have ha : a.1 < cur.length := by omega
          simp only [List.getElem?_eq_getElem ha, Option.map_some, Option.getD_some, stepRow346]
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [inEdges346_length]; exact b.2),
            Option.map_some, Option.getD_some]
          have hb_lt : b.1 < inEdges346.length := by rw [inEdges346_length]; exact b.2
          have hget : inEdges346[b.1] = inEdges346.getD b.1 [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt, Option.getD_some]
          rw [hget, hfold (fun s => (cur[a.1]'ha).getD s 0) b]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [inEdges346_eq s b, List.getD_eq_getElem?_getD]
        · have h3_eq : ∀ (L : List (List ℤ)), L.length = 3 → (∀ r ∈ L, r.length = 3) →
              ∃ a00 a01 a02 a10 a11 a12 a20 a21 a22,
                L = [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] := by
            intro L hL hLr
            rcases L with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | L'⟩⟩⟩
            · simp at hL
            · simp at hL
            · simp at hL
            · have hr0 : r0.length = 3 := hLr r0 (by simp)
              have hr1 : r1.length = 3 := hLr r1 (by simp)
              have hr2 : r2.length = 3 := hLr r2 (by simp)
              rcases r0 with _ | ⟨a00, _ | ⟨a01, _ | ⟨a02, _ | _⟩⟩⟩ <;> simp at hr0
              rcases r1 with _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | _⟩⟩⟩ <;> simp at hr1
              rcases r2 with _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | _⟩⟩⟩ <;> simp at hr2
              exact ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, rfl⟩
            · simp at hL
          obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h3_eq h0 hh0l hh0r
          obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h3_eq h1 hh1l hh1r
          obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h3_eq h2 hh2l hh2r
          ext a b
          simp only [H346]
          rw [← hh2, ← hh1, ← hh0, ← matOfList_M346T, ← matOfList_M346]
          fin_cases a <;> fin_cases b <;>
            simp [matOfList, matAddList, matSubList, matMulList, vecDot, Matrix.mul_apply,
              M346_list, M346T_list, Fin.sum_univ_succ] <;> ring
  simpa using hstep 45 S346_list I3_list H346_1_list H346_2_list 0 checkS_pow346_true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    matOfList_S346 matOfList_I3 (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) m hm

end TriangularGinzburg.Certificate.Seed346
