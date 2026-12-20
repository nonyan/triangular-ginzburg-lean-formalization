module

public import TriangularGinzburg.Certificate.Seed346

@[expose] public section

namespace TriangularGinzburg.Certificate.Seed346

open TriangularGinzburg.DG
open TriangularGinzburg.Certificate

/-! ### Right-extendability from the 36-state DFA -/

def runDFA346 : Fin 36 → List (OrdArrow q346) → Option (Fin 36)
  | s, [] => some s
  | s, a :: w => (step346 s a).bind fun s' => runDFA346 s' w

def initState346 : Vertex → Fin 36
  | .A => ⟨0, by decide⟩
  | .B => ⟨1, by decide⟩
  | .C => ⟨2, by decide⟩

theorem runDFA346_append (s : Fin 36) (w₁ w₂ : List (OrdArrow q346)) :
    runDFA346 s (w₁ ++ w₂) = (runDFA346 s w₁).bind fun s' => runDFA346 s' w₂ := by
  induction w₁ generalizing s with
  | nil => simp [runDFA346]
  | cons a w₁ ih =>
    simp only [List.cons_append, runDFA346]
    cases step346 s a with
    | none => rfl
    | some s' => exact ih s'


def stateSuf346 (s : Fin 36) : List (OrdArrow q346) :=
  match s.1 with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [OrdArrow.x ⟨0, by decide⟩]
  | 4 => [OrdArrow.x ⟨2, by decide⟩]
  | 5 => [OrdArrow.x ⟨1, by decide⟩]
  | 6 => [OrdArrow.y ⟨1, by decide⟩]
  | 7 => [OrdArrow.y ⟨2, by decide⟩]
  | 8 => [OrdArrow.z ⟨0, by decide⟩]
  | 9 => [OrdArrow.z ⟨5, by decide⟩]
  | 10 => [OrdArrow.z ⟨2, by decide⟩]
  | 11 => [OrdArrow.z ⟨4, by decide⟩]
  | 12 => [OrdArrow.z ⟨3, by decide⟩]
  | 13 => [OrdArrow.z ⟨1, by decide⟩]
  | 14 => [OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩]
  | 15 => [OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨1, by decide⟩]
  | 16 => [OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩]
  | 17 => [OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨2, by decide⟩]
  | 18 => [OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨5, by decide⟩]
  | 19 => [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩]
  | 20 => [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩]
  | 21 => [OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩]
  | 22 => [OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨2, by decide⟩]
  | 23 => [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩]
  | 24 => [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩]
  | 25 => [OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩]
  | 26 => [OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩]
  | 27 => [OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩]
  | 28 => [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩]
  | 29 => [OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩]
  | 30 => [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩]
  | 31 => [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩]
  | 32 => [OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩]
  | 33 => [OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩]
  | 34 => [OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩]
  | 35 => [OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩]
  | _ => []

def lhs346 : List (List (OrdArrow q346)) := [
  [.y ⟨2, by decide⟩, .z ⟨1, by decide⟩],
  [.y ⟨1, by decide⟩, .z ⟨1, by decide⟩],
  [.y ⟨1, by decide⟩, .z ⟨3, by decide⟩],
  [.z ⟨3, by decide⟩, .x ⟨1, by decide⟩],
  [.z ⟨1, by decide⟩, .x ⟨1, by decide⟩],
  [.z ⟨4, by decide⟩, .x ⟨2, by decide⟩],
  [.x ⟨0, by decide⟩, .y ⟨3, by decide⟩],
  [.x ⟨1, by decide⟩, .y ⟨0, by decide⟩],
  [.x ⟨2, by decide⟩, .y ⟨2, by decide⟩],
  [.z ⟨0, by decide⟩, .x ⟨0, by decide⟩, .y ⟨0, by decide⟩],
  [.z ⟨1, by decide⟩, .x ⟨2, by decide⟩, .y ⟨0, by decide⟩],
  [.z ⟨2, by decide⟩, .x ⟨2, by decide⟩, .y ⟨0, by decide⟩],
  [.x ⟨0, by decide⟩, .y ⟨1, by decide⟩, .z ⟨2, by decide⟩],
  [.x ⟨0, by decide⟩, .y ⟨1, by decide⟩, .z ⟨3, by decide⟩],
  [.x ⟨0, by decide⟩, .y ⟨1, by decide⟩, .z ⟨4, by decide⟩],
  [.x ⟨0, by decide⟩, .y ⟨1, by decide⟩, .z ⟨5, by decide⟩],
  [.x ⟨1, by decide⟩, .y ⟨1, by decide⟩, .z ⟨0, by decide⟩],
  [.x ⟨1, by decide⟩, .y ⟨1, by decide⟩, .z ⟨2, by decide⟩],
  [.x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨0, by decide⟩],
  [.x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨2, by decide⟩],
  [.x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨4, by decide⟩],
  [.y ⟨1, by decide⟩, .z ⟨2, by decide⟩, .x ⟨0, by decide⟩, .y ⟨0, by decide⟩],
  [.x ⟨1, by decide⟩, .y ⟨1, by decide⟩, .z ⟨5, by decide⟩, .x ⟨1, by decide⟩],
  [.z ⟨4, by decide⟩, .x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨5, by decide⟩, .x ⟨1, by decide⟩],
  [.z ⟨3, by decide⟩, .x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨5, by decide⟩, .x ⟨1, by decide⟩],
  [.z ⟨5, by decide⟩, .x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨5, by decide⟩, .x ⟨1, by decide⟩],
  [.z ⟨0, by decide⟩, .x ⟨2, by decide⟩, .y ⟨1, by decide⟩, .z ⟨5, by decide⟩, .x ⟨1, by decide⟩]
]

theorem step346_some_spec :
    ((List.finRange 36).all fun s => allArrows346.all fun a =>
      match step346 s a with
      | none => true
      | some s' =>
        (a.src == stateVertex346 s) && (stateVertex346 s' == a.tgt) &&
        ((stateSuf346 s').isSuffixOf (stateSuf346 s ++ [a]))) = true := by
  decide

theorem step346_none_spec :
    ((List.finRange 36).all fun s => allArrows346.all fun a =>
      match step346 s a with
      | some _ => true
      | none =>
        (a.src != stateVertex346 s) ||
        (R346.rules.map Prod.fst).any fun l => l.isSuffixOf (stateSuf346 s ++ [a])) = true := by
  decide

theorem step346_no_rule :
    ((List.finRange 36).all fun s => allArrows346.all fun a =>
      match step346 s a with
      | none => true
      | some _ => !((R346.rules.map Prod.fst).any fun l => l.isSuffixOf (stateSuf346 s ++ [a]))) = true := by
  decide

theorem step346_prefix_inv :
    ((List.finRange 36).all fun s => allArrows346.all fun a =>
      match step346 s a with
      | none => true
      | some s' =>
        (R346.rules.map Prod.fst).all fun l =>
          (List.range l.length).all fun k =>
            !((l.take k).isSuffixOf (stateSuf346 s ++ [a])) ||
            (l.take k).isSuffixOf (stateSuf346 s')) = true := by
  decide

theorem mem_allArrows346 (a : OrdArrow q346) : a ∈ allArrows346 := by
  rcases a with i | j | k
  · fin_cases i <;> decide
  · fin_cases j <;> decide
  · fin_cases k <;> decide

theorem validWord_append_singleton {u v : Vertex} {w : List (OrdArrow q346)} {a : OrdArrow q346}
    (h : ValidWord q346 u v (w ++ [a])) : ∃ v', ValidWord q346 u v' w ∧ a.src = v' ∧ a.tgt = v := by
  induction w generalizing u with
  | nil =>
    rcases h with ⟨rfl, rfl, hnil⟩
    exact ⟨_, rfl, rfl, rfl⟩
  | cons b w ih =>
    rcases h with ⟨rfl, htl⟩
    obtain ⟨v', hw', hs, ht⟩ := ih htl
    exact ⟨v', ⟨rfl, hw'⟩, hs, ht⟩

theorem runDFA346_of_valid_normal {u v : Vertex} (w : List (OrdArrow q346))
    (hw : ValidWord q346 u v w) (hn : R346.IsNormal w) :
    ∃ s : Fin 36, runDFA346 (initState346 u) w = some s ∧
      stateVertex346 s = v ∧
      (stateSuf346 s).isSuffixOf w = true ∧
      (∀ l ∈ R346.rules.map Prod.fst, ∀ k < l.length,
        (l.take k).isSuffixOf w = true → (l.take k).isSuffixOf (stateSuf346 s) = true) := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    cases hw
    refine ⟨initState346 u, rfl, ?_, ?_, ?_⟩
    · cases u <;> rfl
    · cases u <;> decide
    · intro l _ k hk hl
      cases k with
      | zero => simp
      | succ k =>
        have hl' := List.suffix_nil.mp (List.isSuffixOf_iff_suffix.mp hl)
        rw [List.take_eq_nil_iff] at hl'
        rcases hl' with h | hl'
        · omega
        · subst hl'; simp at hk
  | append_singleton w a ih =>
    obtain ⟨v', hw', ha_src, rfl⟩ := validWord_append_singleton hw
    have hn' : R346.IsNormal w := fun r hr p s heq => hn r hr p (s ++ [a]) (by simp [heq])
    obtain ⟨s, hrun, hv', hsuf, hinv⟩ := ih hw' hn'
    have hnone_or : ∃ s', step346 s a = some s' := by
      cases hst : step346 s a with
      | some s' => exact ⟨s', rfl⟩
      | none =>
        exfalso
        have hspec := List.all_eq_true.mp (List.all_eq_true.mp step346_none_spec s (List.mem_finRange s))
          a (mem_allArrows346 a)
        rw [hst] at hspec
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hspec
        rcases hspec with hne | ⟨l, hl, hlsuf⟩
        · exact hne (ha_src.trans hv'.symm)
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
          obtain ⟨p₁, hp₁⟩ := List.isSuffixOf_iff_suffix.mp hlsuf
          obtain ⟨p₂, hp₂⟩ := List.isSuffixOf_iff_suffix.mp hsuf
          exact hn r hr (p₂ ++ p₁) [] (by rw [List.append_nil, List.append_assoc, hp₁, ← List.append_assoc, hp₂])
    obtain ⟨s', hst⟩ := hnone_or
    refine ⟨s', ?_, ?_, ?_, ?_⟩
    · rw [runDFA346_append, hrun]; simp [runDFA346, hst]
    · have hspec := List.all_eq_true.mp (List.all_eq_true.mp step346_some_spec s (List.mem_finRange s))
        a (mem_allArrows346 a)
      rw [hst] at hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hspec
      exact hspec.1.2
    · have hspec := List.all_eq_true.mp (List.all_eq_true.mp step346_some_spec s (List.mem_finRange s))
        a (mem_allArrows346 a)
      rw [hst] at hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hspec
      obtain ⟨p₁, hp₁⟩ := List.isSuffixOf_iff_suffix.mp hspec.2
      obtain ⟨p₂, hp₂⟩ := List.isSuffixOf_iff_suffix.mp hsuf
      exact List.isSuffixOf_iff_suffix.mpr ⟨p₂ ++ p₁, by rw [List.append_assoc, hp₁, ← List.append_assoc, hp₂]⟩
    · intro l hl k hk hlk
      cases k with
      | zero => simp
      | succ k' =>
        obtain ⟨p, hp⟩ := List.isSuffixOf_iff_suffix.mp hlk
        have htake : l.take (k' + 1) = l.take k' ++ [l[k']] := by
          simp [List.take_add_one, List.getElem?_eq_getElem hk]
        rw [htake, ← List.append_assoc] at hp
        have hlast : l.take k' <:+ w := ⟨p, by
          have := congrArg List.dropLast hp
          simp only [List.dropLast_concat] at this
          exact this⟩
        have ha_eq : l[k'] = a := by
          have := congrArg List.getLast? hp
          simp only [List.getLast?_concat] at this
          exact Option.some.inj this
        have hinv' := hinv l hl k' (by omega) (List.isSuffixOf_iff_suffix.mpr hlast)
        obtain ⟨p₀, hp₀⟩ := List.isSuffixOf_iff_suffix.mp hinv'
        have hsuf_s : l.take (k' + 1) <:+ stateSuf346 s ++ [a] := by
          rw [htake, ha_eq]
          exact ⟨p₀, by rw [← List.append_assoc, hp₀]⟩
        have hpi := List.all_eq_true.mp (List.all_eq_true.mp step346_prefix_inv s (List.mem_finRange s))
          a (mem_allArrows346 a)
        rw [hst] at hpi
        have hpi' := List.all_eq_true.mp (List.all_eq_true.mp hpi l hl) (k' + 1) (List.mem_range.mpr hk)
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isSuffixOf_iff_suffix.mpr hsuf_s] at hpi'
        rcases hpi' with h | h
        · simp at h
        · exact h

theorem R346_rightExtendable : RightExtendable R346 := by
  intro u v w hw hnorm
  obtain ⟨s, _, hv, hsuf, hinv⟩ := runDFA346_of_valid_normal w hw hnorm
  have hext := List.all_eq_true.mp dfaExtend346_true s (List.mem_finRange s)
  have hsome : ∃ a : OrdArrow q346, (step346 s a).isSome = true := by
    simp only [dfaExtend346, Bool.or_eq_true, List.any_eq_true] at hext
    rcases hext with (⟨i, _, hi⟩ | ⟨j, _, hj⟩) | ⟨k, _, hk⟩
    · exact ⟨.x i, hi⟩
    · exact ⟨.y j, hj⟩
    · exact ⟨.z k, hk⟩
  obtain ⟨a, ha⟩ := hsome
  obtain ⟨s', hst⟩ := Option.isSome_iff_exists.mp ha
  have hspec := List.all_eq_true.mp (List.all_eq_true.mp step346_some_spec s (List.mem_finRange s))
    a (mem_allArrows346 a)
  rw [hst] at hspec
  simp only [Bool.and_eq_true, beq_iff_eq] at hspec
  refine ⟨a, hspec.1.1.trans hv, fun r hr p s₀ heq => ?_⟩
  induction s₀ using List.reverseRecOn with
  | nil =>
    have hnr := List.all_eq_true.mp (List.all_eq_true.mp step346_no_rule s (List.mem_finRange s))
      a (mem_allArrows346 a)
    rw [hst] at hnr
    simp only [Bool.not_eq_true'] at hnr
    have hmem : r.1 ∈ R346.rules.map Prod.fst := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hlen_r : r.1 ≠ [] := R346.lhs_nonempty r hr
    have hr_drop : r.1.take (r.1.length - 1) <:+ w := by
      have h' : p ++ r.1 = w ++ [a] := by simpa using heq.symm
      have hlast : r.1.dropLast ++ [r.1.getLast hlen_r] = r.1 :=
        List.dropLast_append_getLast hlen_r
      have h'' : (p ++ r.1.dropLast) ++ [r.1.getLast hlen_r] = w ++ [a] := by
        rw [List.append_assoc, hlast, h']
      have hdl := congrArg List.dropLast h''
      simp only [List.dropLast_concat] at hdl
      rw [List.dropLast_eq_take] at hdl
      exact ⟨p, hdl⟩
    have ha_eq : r.1.getLast hlen_r = a := by
      have h' : p ++ r.1 = w ++ [a] := by simpa using heq.symm
      have h'' := congrArg List.getLast? h'
      simp only [List.getLast?_append, hlen_r] at h''
      rw [List.getLast?_eq_some_getLast hlen_r] at h''
      exact Option.some.inj h''
    have hk_lt : r.1.length - 1 < r.1.length := Nat.sub_lt (List.length_pos_of_ne_nil hlen_r) Nat.one_pos
    have h1 := hinv r.1 hmem (r.1.length - 1) hk_lt (List.isSuffixOf_iff_suffix.mpr hr_drop)
    obtain ⟨p₀, hp₀⟩ := List.isSuffixOf_iff_suffix.mp h1
    have h2 : r.1 <:+ stateSuf346 s ++ [a] := by
      refine ⟨p₀, ?_⟩
      rw [← List.dropLast_append_getLast hlen_r, List.dropLast_eq_take, ha_eq]
      rw [← List.append_assoc, hp₀]
    have h3 : (R346.rules.map Prod.fst).any (fun l => l.isSuffixOf (stateSuf346 s ++ [a])) = true :=
      List.any_eq_true.mpr ⟨r.1, hmem, List.isSuffixOf_iff_suffix.mpr h2⟩
    rw [hnr] at h3
    cases h3
  | append_singleton s₀ b _ =>
    have : p ++ r.1 ++ s₀ = w := by
      have h' : (p ++ r.1 ++ s₀) ++ [b] = w ++ [a] := by simpa [List.append_assoc] using heq.symm
      have h'' := congrArg List.dropLast h'
      simpa using h''
    exact hnorm r hr p s₀ this.symm

theorem valid_normal_of_runDFA346 {u : Vertex} (w : List (OrdArrow q346)) {s : Fin 36}
    (hrun : runDFA346 (initState346 u) w = some s) :
    ValidWord q346 u (stateVertex346 s) w ∧ R346.IsNormal w := by
  -- Forward induction on w using reverseRecOn, using step346_some_spec and step346_no_rule
  -- Actually we already know every step in runDFA346 is valid and avoids rules!
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    simp only [runDFA346, Option.some.injEq] at hrun
    subst hrun
    refine ⟨?_, fun r hr p s₀ heq => ?_⟩
    · cases u <;> rfl
    · have := R346.lhs_nonempty r hr
      simp_all
  | append_singleton w a ih =>
    rw [runDFA346_append] at hrun
    cases h1 : runDFA346 (initState346 u) w with
    | none => rw [h1] at hrun; simp at hrun
    | some s₀ =>
      rw [h1] at hrun
      simp only [Option.bind_some, runDFA346] at hrun
      cases hst : step346 s₀ a with
      | none => rw [hst] at hrun; simp at hrun
      | some s' =>
        rw [hst] at hrun
        simp only [Option.bind_some, Option.some.injEq] at hrun
        subst hrun
        obtain ⟨hw, hn⟩ := ih h1
        have hspec := List.all_eq_true.mp (List.all_eq_true.mp step346_some_spec s₀ (List.mem_finRange s₀))
          a (mem_allArrows346 a)
        rw [hst] at hspec
        simp only [Bool.and_eq_true, beq_iff_eq] at hspec
        have hw' : ValidWord q346 u (stateVertex346 s') (w ++ [a]) :=
          validWord_append hw (by rw [hspec.1.2]; exact ⟨hspec.1.1, rfl⟩)
        refine ⟨hw', fun r hr p s₁ heq => ?_⟩
        obtain ⟨_, _, _, _, hinv⟩ := runDFA346_of_valid_normal w hw hn
        have hrun_eq : runDFA346 (initState346 u) w = some s₀ := h1
        obtain ⟨s₂, hrun₂, _, _, hinv₂⟩ := runDFA346_of_valid_normal w hw hn
        rw [hrun_eq] at hrun₂
        cases hrun₂
        induction s₁ using List.reverseRecOn with
        | nil =>
          have hnr := List.all_eq_true.mp (List.all_eq_true.mp step346_no_rule s₀ (List.mem_finRange s₀))
            a (mem_allArrows346 a)
          rw [hst] at hnr
          simp only [Bool.not_eq_true'] at hnr
          have hmem : r.1 ∈ R346.rules.map Prod.fst := List.mem_map.mpr ⟨r, hr, rfl⟩
          have hlen_r : r.1 ≠ [] := R346.lhs_nonempty r hr
          have hr_drop : r.1.take (r.1.length - 1) <:+ w := by
            have h' : p ++ r.1 = w ++ [a] := by simpa using heq.symm
            have hlast : r.1.dropLast ++ [r.1.getLast hlen_r] = r.1 :=
              List.dropLast_append_getLast hlen_r
            have h'' : (p ++ r.1.dropLast) ++ [r.1.getLast hlen_r] = w ++ [a] := by
              rw [List.append_assoc, hlast, h']
            have hdl := congrArg List.dropLast h''
            simp only [List.dropLast_concat] at hdl
            rw [List.dropLast_eq_take] at hdl
            exact ⟨p, hdl⟩
          have ha_eq : r.1.getLast hlen_r = a := by
            have h' : p ++ r.1 = w ++ [a] := by simpa using heq.symm
            have h'' := congrArg List.getLast? h'
            simp only [List.getLast?_append] at h''
            rw [List.getLast?_eq_some_getLast hlen_r] at h''
            exact Option.some.inj h''
          have hk_lt : r.1.length - 1 < r.1.length := Nat.sub_lt (List.length_pos_of_ne_nil hlen_r) Nat.one_pos
          have h1' := hinv₂ r.1 hmem (r.1.length - 1) hk_lt (List.isSuffixOf_iff_suffix.mpr hr_drop)
          obtain ⟨p₀, hp₀⟩ := List.isSuffixOf_iff_suffix.mp h1'
          have h2 : r.1 <:+ stateSuf346 s₀ ++ [a] := by
            refine ⟨p₀, ?_⟩
            rw [← List.dropLast_append_getLast hlen_r, List.dropLast_eq_take, ha_eq]
            rw [← List.append_assoc, hp₀]
          have h3 : (R346.rules.map Prod.fst).any (fun l => l.isSuffixOf (stateSuf346 s₀ ++ [a])) = true :=
            List.any_eq_true.mpr ⟨r.1, hmem, List.isSuffixOf_iff_suffix.mpr h2⟩
          rw [hnr] at h3
          cases h3
        | append_singleton s₁ b _ =>
          have : p ++ r.1 ++ s₁ = w := by
            have h' : (p ++ r.1 ++ s₁) ++ [b] = w ++ [a] := by simpa [List.append_assoc] using heq.symm
            have h'' := congrArg List.dropLast h'
            simpa using h''
          exact hn r hr p s₁ this.symm

instance : Fintype (OrdArrow q346) :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin 4 ⊕ Fin 6)
    { toFun := fun
        | .inl i => .x i
        | .inr (.inl j) => .y j
        | .inr (.inr k) => .z k
      invFun := fun
        | .x i => .inl i
        | .y j => .inr (.inl j)
        | .z k => .inr (.inr k)
      left_inv := fun x => by rcases x with i | j | k <;> rfl
      right_inv := fun x => by rcases x with i | j | k <;> rfl }

theorem card_dfa_paths (s : Fin 36) (v : Vertex) (m : ℕ) :
    (Nat.card { w : List (OrdArrow q346) // w.length = m ∧ ∃ s', runDFA346 s w = some s' ∧ stateVertex346 s' = v } : ℤ) =
      (T346 ^ m * B346) s (vtxToFin v) := by
  have hbool : ∀ (s : Fin 36) (w : List (OrdArrow q346)),
      (∃ s', runDFA346 s w = some s' ∧ stateVertex346 s' = v) ↔
        ((runDFA346 s w).map stateVertex346 == some v) := by
    intro s w
    cases h : runDFA346 s w <;> simp
  simp_rw [hbool]
  clear hbool
  induction m generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.one_mul, B346]
    have heq : { w : List (OrdArrow q346) // w.length = 0 ∧ (runDFA346 s w).map stateVertex346 == some v } ≃
        { _u : Unit // stateVertex346 s = v } :=
      { toFun := fun ⟨w, hw, h⟩ =>
          ⟨(), by cases w with | nil => simpa [runDFA346] using h | cons => simp at hw⟩
        invFun := fun ⟨_, h⟩ => ⟨[], rfl, by simp [runDFA346, h]⟩
        left_inv := fun ⟨w, hw, _⟩ => by cases w with | nil => rfl | cons => simp at hw
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heq]
    by_cases h : stateVertex346 s = v
    · have : Subsingleton { _u : Unit // stateVertex346 s = v } := ⟨fun ⟨(), _⟩ ⟨(), _⟩ => rfl⟩
      have : Nonempty { _u : Unit // stateVertex346 s = v } := ⟨⟨(), h⟩⟩
      simp [h, vtxToFin]
    · have : IsEmpty { _u : Unit // stateVertex346 s = v } := ⟨fun ⟨(), h'⟩ => h h'⟩
      simp only [Nat.card_of_isEmpty, Nat.cast_zero]
      cases h1 : stateVertex346 s <;> cases h2 : v <;> simp_all [vtxToFin]
  | succ m ih =>
    let S_next := Σ a : OrdArrow q346,
      { w' : List (OrdArrow q346) // w'.length = m ∧
        ((step346 s a).bind fun s₀ => (runDFA346 s₀ w').map stateVertex346) == some v }
    have heq : { w : List (OrdArrow q346) // w.length = m + 1 ∧ (runDFA346 s w).map stateVertex346 == some v } ≃
        S_next :=
      { toFun := fun ⟨w, hw, h⟩ =>
          match w, hw with
          | a :: w', hw' => ⟨a, w', by simpa using hw', by simpa [runDFA346, Option.map_bind] using h⟩
        invFun := fun ⟨a, w', hw', h⟩ =>
          ⟨a :: w', by simp [hw'], by simpa [runDFA346, Option.map_bind] using h⟩
        left_inv := fun ⟨w, hw, _⟩ => by cases w with | nil => simp at hw | cons => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [Nat.card_congr heq]
    have hfin : ∀ a : OrdArrow q346,
        Finite { w' : List (OrdArrow q346) // w'.length = m ∧
          ((step346 s a).bind fun s₀ => (runDFA346 s₀ w').map stateVertex346) == some v } := fun a =>
      Finite.of_injective (fun ⟨w', hw', _⟩ => (fun i : Fin m => w'[i.1]'(by omega)))
        (fun ⟨w₁, hw₁, _⟩ ⟨w₂, hw₂, _⟩ h => Subtype.ext (List.ext_getElem (hw₁.trans hw₂.symm)
          fun i h1 h2 => congrFun h ⟨i, hw₁ ▸ h1⟩))
    have hcard_sigma : Nat.card S_next = ∑ a : OrdArrow q346,
        Nat.card { w' : List (OrdArrow q346) // w'.length = m ∧
          ((step346 s a).bind fun s₀ => (runDFA346 s₀ w').map stateVertex346) == some v } := by
      haveI : ∀ a, Fintype { w' : List (OrdArrow q346) // w'.length = m ∧
          ((step346 s a).bind fun s₀ => (runDFA346 s₀ w').map stateVertex346) == some v } :=
        fun a => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Nat.card_eq_fintype_card]
    rw [hcard_sigma, Nat.cast_sum]
    have hterm : ∀ a : OrdArrow q346,
        (Nat.card { w' : List (OrdArrow q346) // w'.length = m ∧
          ((step346 s a).bind fun s₀ => (runDFA346 s₀ w').map stateVertex346) == some v } : ℤ) =
        ∑ t : Fin 36, (if step346 s a == some t then 1 else 0) * (T346 ^ m * B346) t (vtxToFin v) := by
      intro a
      cases hst : step346 s a with
      | none =>
        have : IsEmpty { w' : List (OrdArrow q346) // w'.length = m ∧
            ((none : Option (Fin 36)).bind fun s₀ => (runDFA346 s₀ w').map stateVertex346) == some v } :=
          ⟨fun ⟨_, _, h⟩ => by simp at h⟩
        simp [Nat.card_of_isEmpty]
      | some s₀ =>
        have heq' : { w' : List (OrdArrow q346) // w'.length = m ∧
            ((some s₀ : Option (Fin 36)).bind fun s₁ => (runDFA346 s₁ w').map stateVertex346) == some v } ≃
            { w' : List (OrdArrow q346) // w'.length = m ∧ (runDFA346 s₀ w').map stateVertex346 == some v } :=
          { toFun := fun ⟨w', hw', h⟩ => ⟨w', hw', by simpa using h⟩
            invFun := fun ⟨w', hw', h⟩ => ⟨w', hw', by simpa using h⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Nat.card_congr heq', ih s₀]
        simp [Finset.sum_ite_eq', Finset.mem_univ]
    simp_rw [hterm]
    rw [Finset.sum_comm, pow_succ', Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [T346]
    have hnodup : allArrows346.Nodup := by decide
    have hmem : ∀ a : OrdArrow q346, a ∈ allArrows346 := mem_allArrows346
    have hcard : (allArrows346.filter (fun a => step346 s a == some t)).length =
        (Finset.univ.filter (fun a : OrdArrow q346 => step346 s a == some t)).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1
      ext a
      simp [hmem a]
    rw [hcard, Finset.card_filter]
    simp

lemma S346_mul_eq (u : Vertex) (M : Matrix (Fin 36) (Fin 3) ℤ) (j : Fin 3) :
    (S346 * M) (vtxToFin u) j = M (initState346 u) j := by
  have hS : ∀ s : Fin 36, S346 (vtxToFin u) s = if s = initState346 u then 1 else 0 := by
    cases u <;> decide
  simp [Matrix.mul_apply, hS]

theorem R346_hdim (m : ℕ) (u v : Vertex) :
    (Nat.card { w : List (OrdArrow q346) // w.length = m ∧ ValidWord q346 u v w ∧ R346.IsNormal w } : ℤ) =
      H346 m (vtxToFin u) (vtxToFin v) := by
  have heq : { w : List (OrdArrow q346) // w.length = m ∧ ValidWord q346 u v w ∧ R346.IsNormal w } ≃
      { w : List (OrdArrow q346) //
        w.length = m ∧ ∃ s', runDFA346 (initState346 u) w = some s' ∧ stateVertex346 s' = v } :=
    { toFun := fun ⟨w, hm, hval, hnorm⟩ => ⟨w, hm, by
        rcases runDFA346_of_valid_normal w hval hnorm with ⟨s, hs, hv, _⟩
        exact ⟨s, hs, hv⟩⟩
      invFun := fun ⟨w, hm, hdfa⟩ => ⟨w, hm, by
        rcases hdfa with ⟨s, hs, rfl⟩
        exact valid_normal_of_runDFA346 w hs⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr heq, card_dfa_paths (v := v) (initState346 u) m]
  rw [← S346_mul_eq u (T346 ^ m * B346) (vtxToFin v), ← Matrix.mul_assoc]
  rw [← automaton_346_all m]

def rules346AL : List (List (OrdArrow q346) × List (List (OrdArrow q346) × ℤ)) := [
  ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨1, by decide⟩], [([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩], (-1)), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨1, by decide⟩], [([OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨3, by decide⟩], (-1)), ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨2, by decide⟩], (-1)), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨4, by decide⟩], (-1))]),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨3, by decide⟩], [([OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨4, by decide⟩], (-1)), ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨5, by decide⟩], (-1)), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩], (-1))]),
  ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩], (-1)), ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩], (-1)), ([OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], (-1)), ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨3, by decide⟩], [([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1))]),
  ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨2, by decide⟩], [([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1))]),
  ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩], [([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1))]),
  ([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨3, by decide⟩], [([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], (-1))]),
  ([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨2, by decide⟩], []),
  ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨2, by decide⟩], [([OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩], 1)]),
  ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1), ([OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1)]),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1)]),
  ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1)]),
  ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], (-1)), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1)]),
  ([OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], (-1)), ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1)]),
  ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], (-1)), ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1)]),
  ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1)]),
  ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩], [([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1)), ([OrdArrow.y ⟨2, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩], (-1)), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩], (-1)), ([OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨2, by decide⟩], (-1)), ([OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩], 1)]),
  ([OrdArrow.x ⟨1, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], 1), ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], (-1)), ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], (-1)), ([OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], (-1))]),
  ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1), ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1)]),
  ([OrdArrow.z ⟨3, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1)]),
  ([OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨1, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1), ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1)]),
  ([OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], [([OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨5, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨3, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨1, by decide⟩], (-1)), ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨1, by decide⟩, OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1), ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨2, by decide⟩, OrdArrow.x ⟨0, by decide⟩], 1), ([OrdArrow.z ⟨4, by decide⟩, OrdArrow.x ⟨0, by decide⟩, OrdArrow.y ⟨0, by decide⟩, OrdArrow.z ⟨0, by decide⟩, OrdArrow.x ⟨2, by decide⟩], 1)])
]

noncomputable def evalAL (l : List (List (OrdArrow q346) × ℤ)) : List (OrdArrow q346) →₀ ℤ :=
  l.foldr (fun (w, c) acc => Finsupp.single w c + acc) 0

@[simp] lemma evalAL_nil : evalAL [] = 0 := rfl
@[simp] lemma evalAL_cons (w : List (OrdArrow q346)) (c : ℤ) (l : List (List (OrdArrow q346) × ℤ)) :
    evalAL ((w, c) :: l) = Finsupp.single w c + evalAL l := rfl

lemma evalAL_append (l₁ l₂ : List (List (OrdArrow q346) × ℤ)) :
    evalAL (l₁ ++ l₂) = evalAL l₁ + evalAL l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => rcases x with ⟨w, c⟩; simp [ih, add_assoc]

def mulLR_AL (p s : List (OrdArrow q346)) (l : List (List (OrdArrow q346) × ℤ)) :
    List (List (OrdArrow q346) × ℤ) :=
  l.map (fun (w, c) => (p ++ w ++ s, c))

lemma evalAL_mulLR (p s : List (OrdArrow q346)) (l : List (List (OrdArrow q346) × ℤ)) :
    evalAL (mulLR_AL p s l) = RewriteSystem.mulLR ℤ p s (evalAL l) := by
  induction l with
  | nil => simp [mulLR_AL]
  | cons x xs ih =>
    rcases x with ⟨w, c⟩
    simp only [mulLR_AL, List.map_cons, evalAL_cons, map_add, ih]
    congr 1
    simp [RewriteSystem.mulLR, List.append_assoc]

def scaleAL (k : ℤ) (l : List (List (OrdArrow q346) × ℤ)) : List (List (OrdArrow q346) × ℤ) :=
  l.map (fun (w, c) => (w, k * c))

lemma evalAL_scale (k : ℤ) (l : List (List (OrdArrow q346) × ℤ)) :
    evalAL (scaleAL k l) = k • evalAL l := by
  induction l with
  | nil => simp [scaleAL]
  | cons x xs ih =>
    rcases x with ⟨w, c⟩
    simp only [scaleAL, List.map_cons, evalAL_cons, smul_add, ih]
    congr 1
    simp [Finsupp.smul_single, smul_eq_mul]

def insertAL (w : List (OrdArrow q346)) (c : ℤ) :
    List (List (OrdArrow q346) × ℤ) → List (List (OrdArrow q346) × ℤ)
  | [] => if c == 0 then [] else [(w, c)]
  | (w', c') :: rest =>
    if w == w' then
      let c'' := c + c'
      if c'' == 0 then rest else (w', c'') :: rest
    else (w', c') :: insertAL w c rest

lemma evalAL_insertAL (w : List (OrdArrow q346)) (c : ℤ) (l : List (List (OrdArrow q346) × ℤ)) :
    evalAL (insertAL w c l) = Finsupp.single w c + evalAL l := by
  induction l with
  | nil =>
    simp only [insertAL]
    split_ifs with h
    · simp [beq_iff_eq.mp h]
    · simp
  | cons x xs ih =>
    rcases x with ⟨w', c'⟩
    simp only [insertAL]
    split_ifs with hw hc
    · rw [beq_iff_eq] at hw hc
      subst hw
      simp only [evalAL_cons]
      rw [← add_assoc, ← Finsupp.single_add, hc, Finsupp.single_zero, zero_add]
    · rw [beq_iff_eq] at hw
      subst hw
      simp only [evalAL_cons]
      rw [← add_assoc, ← Finsupp.single_add]
    · simp only [evalAL_cons, ih]
      abel

def cleanAL (l : List (List (OrdArrow q346) × ℤ)) : List (List (OrdArrow q346) × ℤ) :=
  l.foldr (fun (w, c) acc => insertAL w c acc) []

lemma evalAL_cleanAL (l : List (List (OrdArrow q346) × ℤ)) :
    evalAL (cleanAL l) = evalAL l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨w, c⟩
    simp only [cleanAL, List.foldr_cons]
    change evalAL (insertAL w c (cleanAL xs)) = _
    rw [evalAL_insertAL, ih, evalAL_cons]

def findSplit (w l : List (OrdArrow q346)) : Option (List (OrdArrow q346) × List (OrdArrow q346)) :=
  (List.range (w.length + 1)).findSome? fun i =>
    if l.isPrefixOf (w.drop i) then some (w.take i, (w.drop i).drop l.length) else none

lemma findSplit_spec {w l p s : List (OrdArrow q346)} (h : findSplit w l = some (p, s)) :
    p ++ l ++ s = w := by
  simp only [findSplit, List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, i, _, _, hi, _⟩
  split_ifs at hi with hp
  cases hi
  have htake : w.take i ++ w.drop i = w := List.take_append_drop i w
  have hpre : l ++ (w.drop i).drop l.length = w.drop i := by
    rw [List.isPrefixOf_iff_prefix] at hp
    rcases hp with ⟨t, ht⟩
    rw [← ht]
    simp
  rw [List.append_assoc, hpre, htake]

def reduceWordAL (w : List (OrdArrow q346)) :
    Option (List (OrdArrow q346) × List (List (OrdArrow q346) × ℤ) × List (OrdArrow q346) × List (OrdArrow q346)) :=
  rules346AL.findSome? fun r =>
    match findSplit w r.1 with
    | some (p, s) => some (r.1, r.2, p, s)
    | none => none

def wordCode346 (w : List (OrdArrow q346)) : ℕ :=
  w.foldr (fun a acc => (rank346 a + 1) + 16 * acc) 0

lemma wordCode346_eq (w : List (OrdArrow q346)) : wordCode346 w = R346.wordCode w := rfl

def reduceAllAL (targetLen targetCode : ℕ) :
    List (List (OrdArrow q346) × ℤ) → List (List (OrdArrow q346) × ℤ)
  | [] => []
  | (w, c) :: rest =>
    if w.length == targetLen && wordCode346 w < targetCode then
      match reduceWordAL w with
      | some (_, rhs, p, s) => scaleAL c (mulLR_AL p s rhs) ++ reduceAllAL targetLen targetCode rest
      | none => (w, c) :: reduceAllAL targetLen targetCode rest
    else
      (w, c) :: reduceAllAL targetLen targetCode rest

def checkOverlap346 (fuel targetLen targetCode : ℕ) (l : List (List (OrdArrow q346) × ℤ)) : Bool :=
  let l' := cleanAL l
  if l'.isEmpty then true
  else match fuel with
  | 0 => false
  | fuel + 1 => checkOverlap346 fuel targetLen targetCode (reduceAllAL targetLen targetCode l')

lemma rules346_eq_map : rules346 = rules346AL.map (fun (l, r) => (l, evalAL r)) := by
  simp [rules346, rules346AL, evalAL, add_assoc]

lemma reduceAllAL_sound (targetLen targetCode : ℕ) (l : List (List (OrdArrow q346) × ℤ)) :
    evalAL l - evalAL (reduceAllAL targetLen targetCode l) ∈ Submodule.span ℤ
      {x | ∃ r ∈ R346.rules, ∃ p s,
        (p ++ r.1 ++ s).length = targetLen ∧
        R346.wordCode (p ++ r.1 ++ s) < targetCode ∧
        x = RewriteSystem.mulLR ℤ p s (RewriteSystem.ruleRel ℤ r)} := by
  induction l with
  | nil => simp [reduceAllAL]
  | cons x xs ih =>
    rcases x with ⟨w, c⟩
    simp only [reduceAllAL]
    split_ifs with hcond
    · cases hred : reduceWordAL w with
      | none => simpa [evalAL_cons] using ih
      | some val =>
        rcases val with ⟨lhs, rhs, p, s⟩
        simp only [reduceWordAL, List.findSome?_eq_some_iff] at hred
        rcases hred with ⟨_, r, _, hr_eq, hleft, _hsp⟩
        have hr : r ∈ rules346AL := hr_eq ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
        cases hsp2 : findSplit w r.1 with
        | none => rw [hsp2] at hleft; simp at hleft
        | some ps =>
          rw [hsp2] at hleft
          simp only [Option.some.injEq, Prod.mk.injEq] at hleft
          rcases hleft with ⟨rfl, rfl, rfl, rfl⟩
          have hw : ps.1 ++ r.1 ++ ps.2 = w := findSplit_spec hsp2
          have hmem : (r.1, evalAL r.2) ∈ R346.rules := by
            change (r.1, evalAL r.2) ∈ rules346
            rw [rules346_eq_map]
            exact List.mem_map_of_mem hr
          have hcond' : w.length = targetLen ∧ R346.wordCode w < targetCode := by
            rw [← wordCode346_eq]
            simpa using hcond
          have hterm : Finsupp.single w c - evalAL (scaleAL c (mulLR_AL ps.1 ps.2 r.2)) =
              c • RewriteSystem.mulLR ℤ ps.1 ps.2 (RewriteSystem.ruleRel ℤ (r.1, evalAL r.2)) := by
            simp only [evalAL_scale, evalAL_mulLR, RewriteSystem.ruleRel]
            rw [← hw, map_sub, smul_sub]
            simp [RewriteSystem.mulLR, RewriteSystem.castFinsupp, Finsupp.smul_single, List.append_assoc]
          have heq : evalAL ((w, c) :: xs) - evalAL (scaleAL c (mulLR_AL ps.1 ps.2 r.2) ++ reduceAllAL targetLen targetCode xs) =
              (Finsupp.single w c - evalAL (scaleAL c (mulLR_AL ps.1 ps.2 r.2))) +
                (evalAL xs - evalAL (reduceAllAL targetLen targetCode xs)) := by
            simp only [evalAL_cons, evalAL_append]
            abel
          rw [heq]
          refine Submodule.add_mem _ ?_ ih
          rw [hterm]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨(r.1, evalAL r.2), hmem, ps.1, ps.2, by rw [hw]; exact hcond'.1, by rw [hw]; exact hcond'.2, rfl⟩
    · simpa [evalAL_cons] using ih

lemma checkOverlap346_sound (fuel targetLen targetCode : ℕ) (l : List (List (OrdArrow q346) × ℤ))
    (h : checkOverlap346 fuel targetLen targetCode l = true) :
    evalAL l ∈ Submodule.span ℤ
      {x | ∃ r ∈ R346.rules, ∃ p s,
        (p ++ r.1 ++ s).length = targetLen ∧
        R346.wordCode (p ++ r.1 ++ s) < targetCode ∧
        x = RewriteSystem.mulLR ℤ p s (RewriteSystem.ruleRel ℤ r)} := by
  induction fuel generalizing l with
  | zero =>
    simp only [checkOverlap346] at h
    split_ifs at h with hempty
    · rw [← evalAL_cleanAL l, List.isEmpty_iff.mp hempty, evalAL_nil]
      exact Submodule.zero_mem _
  | succ n ih =>
    simp only [checkOverlap346] at h
    split_ifs at h with hempty
    · rw [← evalAL_cleanAL l, List.isEmpty_iff.mp hempty, evalAL_nil]
      exact Submodule.zero_mem _
    · have h1 := reduceAllAL_sound targetLen targetCode (cleanAL l)
      have h2 := ih (reduceAllAL targetLen targetCode (cleanAL l)) h
      have hsum := Submodule.add_mem _ h1 h2
      simpa [evalAL_cleanAL] using hsum

def checkRow346 (i : Fin 29) : Bool :=
  let r₁ := rules346AL[i.val]!
  rules346AL.all fun r₂ =>
    (List.range r₁.1.length).all fun j =>
      let k := r₁.1.take j
      let hk0 := r₁.1.drop j
      let hk1 := r₂.1.drop hk0.length
      if hk0.isPrefixOf r₂.1 && !hk0.isEmpty && !hk1.isEmpty then
        checkOverlap346 30 (k ++ hk0 ++ hk1).length (wordCode346 (k ++ hk0 ++ hk1))
          (mulLR_AL [] hk1 r₁.2 ++ scaleAL (-1) (mulLR_AL k [] r₂.2))
      else true
end TriangularGinzburg.Certificate.Seed346
