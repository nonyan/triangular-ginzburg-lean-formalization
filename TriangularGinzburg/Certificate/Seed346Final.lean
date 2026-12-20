module

public import TriangularGinzburg.Certificate.Seed346Cert
public import TriangularGinzburg.DG.HilbertMatrix

@[expose] public section

namespace TriangularGinzburg.Certificate.Seed346

open TriangularGinzburg.DG
open TriangularGinzburg.Certificate

theorem castFinsupp_int (x : List (OrdArrow q346) →₀ ℤ) : RewriteSystem.castFinsupp ℤ x = x := by
  ext w; simp [RewriteSystem.castFinsupp]

theorem rules346_getElem (n : ℕ) (hn : n < 29) :
    ((rules346AL[n]!).1, evalAL (rules346AL[n]!).2) ∈ R346.rules := by
  change _ ∈ rules346
  rw [rules346_eq_map]
  have hn' : n < rules346AL.length := by simpa [rules346AL] using hn
  rw [getElem!_pos rules346AL n hn']
  exact List.mem_map_of_mem (List.getElem_mem hn')

theorem evalAL_ruleRelAL (n : ℕ) :
    evalAL (ruleRelAL n) =
      RewriteSystem.ruleRel ℤ ((rules346AL[n]!).1, evalAL (rules346AL[n]!).2) := by
  simp [ruleRelAL, RewriteSystem.ruleRel, evalAL_scale, castFinsupp_int, sub_eq_add_neg]

theorem evalAL_flatMap {β : Type*} (l : List β) (f : β → List (List (OrdArrow q346) × ℤ)) :
    evalAL (l.flatMap f) = (l.map fun b => evalAL (f b)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, evalAL_append, ih]

/-- The span of smaller rule multiples appearing in `OverlapsResolved`. -/
noncomputable abbrev Below346 (len code : ℕ) : Submodule ℤ (List (OrdArrow q346) →₀ ℤ) :=
  Submodule.span ℤ {x | ∃ r ∈ R346.rules, ∃ p s,
    (p ++ r.1 ++ s).length = len ∧ R346.wordCode (p ++ r.1 ++ s) < code ∧
    x = RewriteSystem.mulLR ℤ p s (RewriteSystem.ruleRel ℤ r)}

theorem stepsAL_sound (len code : ℕ) (l : List (ℕ × List ℕ × List ℕ × ℤ))
    (h : stepsOK len code l = true) : evalAL (stepsAL l) ∈ Below346 len code := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons s l ih =>
    simp only [stepsOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hn, hlen⟩, hcode⟩, hrest⟩ := h
    have hl : stepsAL (s :: l) = scaleAL s.2.2.2
        (mulLR_AL (decodeWord s.2.1) (decodeWord s.2.2.1) (ruleRelAL s.1)) ++ stepsAL l := by
      simp [stepsAL, List.flatMap_cons]
    rw [hl, evalAL_append]
    refine Submodule.add_mem _ ?_ (ih hrest)
    rw [evalAL_scale, evalAL_mulLR, evalAL_ruleRelAL]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, rules346_getElem s.1 hn, decodeWord s.2.1, decodeWord s.2.2.1, hlen,
      by rw [← wordCode346_eq]; exact hcode, rfl⟩

theorem rowC_all (i : ℕ) (hi : i < 29) : checkRowC i = true := by
  interval_cases i
  · exact rowC_0
  · exact rowC_1
  · exact rowC_2
  · exact rowC_3
  · exact rowC_4
  · exact rowC_5
  · exact rowC_6
  · exact rowC_7
  · exact rowC_8
  · exact rowC_9
  · exact rowC_10
  · exact rowC_11
  · exact rowC_12
  · exact rowC_13
  · exact rowC_14
  · exact rowC_15
  · exact rowC_16
  · exact rowC_17
  · exact rowC_18
  · exact rowC_19
  · exact rowC_20
  · exact rowC_21
  · exact rowC_22
  · exact rowC_23
  · exact rowC_24
  · exact rowC_25
  · exact rowC_26
  · exact rowC_27
  · exact rowC_28

theorem R346_overlaps_resolved' : R346.OverlapsResolved := by
  intro r₁ hr₁ r₂ hr₂ k hk0 hk1 _hk_ne hk0_ne hk1_ne h1 h2
  change r₁ ∈ rules346 at hr₁
  change r₂ ∈ rules346 at hr₂
  rw [rules346_eq_map, List.mem_map] at hr₁ hr₂
  rcases hr₁ with ⟨r₁', hr₁', rfl⟩
  rcases hr₂ with ⟨r₂', hr₂', rfl⟩
  rw [List.mem_iff_getElem] at hr₁' hr₂'
  rcases hr₁' with ⟨i, hi, rfl⟩
  rcases hr₂' with ⟨j, hj, rfl⟩
  have hi29 : i < 29 := by simpa [rules346AL] using hi
  have hj29 : j < 29 := by simpa [rules346AL] using hj
  have hrow := rowC_all i hi29
  simp only [checkRowC, List.all_eq_true, List.mem_range] at hrow
  have hpair := hrow j hj29
  simp only [checkPairC, getElem!_pos rules346AL i hi, getElem!_pos rules346AL j hj,
    List.all_eq_true] at hpair
  dsimp only at h1 h2
  have hj_mem : k.length ∈ List.range (rules346AL[i]'hi).1.length := by
    rw [List.mem_range, h1, List.length_append]
    have := List.length_pos_of_ne_nil hk0_ne
    omega
  have hchk := hpair k.length hj_mem
  have hk_eq : (rules346AL[i]'hi).1.take k.length = k := by rw [h1, List.take_left]
  have hk0_eq : (rules346AL[i]'hi).1.drop k.length = hk0 := by rw [h1, List.drop_left]
  have hk1_eq : (rules346AL[j]'hj).1.drop hk0.length = hk1 := by rw [h2, List.drop_left]
  have hpre : hk0.isPrefixOf (rules346AL[j]'hj).1 = true := by
    rw [List.isPrefixOf_iff_prefix, h2]
    exact ⟨hk1, rfl⟩
  rw [hk_eq, hk0_eq, hk1_eq, hpre] at hchk
  have hne0 : hk0.isEmpty = false := List.isEmpty_eq_false_iff.mpr hk0_ne
  have hne1 : hk1.isEmpty = false := List.isEmpty_eq_false_iff.mpr hk1_ne
  rw [hne0, hne1] at hchk
  simp only [Bool.true_and, Bool.not_false, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hok, hclean⟩ := hchk
  have hsteps := stepsAL_sound _ _ _ hok
  have hzero := congrArg evalAL (List.isEmpty_iff.mp hclean)
  rw [evalAL_cleanAL, evalAL_nil, evalAL_append, evalAL_append, evalAL_scale, evalAL_scale,
    evalAL_mulLR, evalAL_mulLR] at hzero
  have heq : RewriteSystem.mulLR ℤ [] hk1 (evalAL (rules346AL[i]'hi).2) -
      RewriteSystem.mulLR ℤ k [] (evalAL (rules346AL[j]'hj).2) = evalAL (stepsAL (lookupCert i j k.length)) := by
    rw [← sub_eq_zero, ← hzero]
    simp only [neg_smul, one_smul]
    abel
  dsimp only
  rw [heq]
  simpa [Below346, wordCode346_eq] using hsteps

/-! ### The rule ideal is the Jacobian ideal -/

section Ideal

variable (K : Type*) [Field K]

/-- Cyclic derivative at an ordinary arrow over a field. -/
noncomputable def cdiff (W : Potential q346 K) :
    OrdArrow q346 → (List (OrdArrow q346) →₀ K)
  | .x i => cycDiffX W i
  | .y j => cycDiffY W j
  | .z k => cycDiffZ W k

/-- The same cyclic derivatives of the integral potential `W346`. -/
noncomputable def cdiffZ : OrdArrow q346 → (List (OrdArrow q346) →₀ ℤ)
  | .x i => ∑ j : Fin q346.b, ∑ k : Fin q346.c, Finsupp.single [OrdArrow.y j, OrdArrow.z k] (W346 i j k)
  | .y j => ∑ k : Fin q346.c, ∑ i : Fin q346.a, Finsupp.single [OrdArrow.z k, OrdArrow.x i] (W346 i j k)
  | .z k => ∑ i : Fin q346.a, ∑ j : Fin q346.b, Finsupp.single [OrdArrow.x i, OrdArrow.y j] (W346 i j k)

theorem evalAL_map {β : Type*} (l : List β) (f : β → List (OrdArrow q346) × ℤ) :
    evalAL (l.map f) = (l.map fun b => Finsupp.single (f b).1 (f b).2).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, show f b = ((f b).1, (f b).2) from rfl, evalAL_cons, ih]
    rfl

theorem evalAL_genAL (a : OrdArrow q346) : evalAL (genAL a) = cdiffZ a := by
  cases a with
  | x i =>
    simp only [genAL, genXAL, cdiffZ, Fin.sum_univ_def]
    rw [evalAL_flatMap]
    simp only [evalAL_map]
  | y j =>
    simp only [genAL, genYAL, cdiffZ, Fin.sum_univ_def]
    rw [evalAL_flatMap]
    simp only [evalAL_map]
  | z k =>
    simp only [genAL, genZAL, cdiffZ, Fin.sum_univ_def]
    rw [evalAL_flatMap]
    simp only [evalAL_map]

theorem castFinsupp_cdiff (a : OrdArrow q346) :
    RewriteSystem.castFinsupp K (cdiffZ a) = cdiff K (specialize K W346) a := by
  cases a <;>
    simp [cdiff, cdiffZ, cycDiffX, cycDiffY, cycDiffZ, map_sum, Finsupp.smul_single_one, specialize]

theorem mulLR_mulLR {R : Type*} [CommRing R] (p s p' s' : List (OrdArrow q346))
    (x : List (OrdArrow q346) →₀ R) :
    RewriteSystem.mulLR R p s (RewriteSystem.mulLR R p' s' x) =
      RewriteSystem.mulLR R (p ++ p') (s' ++ s) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w c => simp [List.append_assoc]

theorem cdiff_mem (p s : List (OrdArrow q346)) (a : OrdArrow q346) :
    RewriteSystem.mulLR K p s (cdiff K (specialize K W346) a) ∈ jacIdeal (specialize K W346) := by
  apply Submodule.subset_span
  cases a with
  | x i => exact Or.inl (Or.inl ⟨i, p, s, rfl⟩)
  | y j => exact Or.inl (Or.inr ⟨j, p, s, rfl⟩)
  | z k => exact Or.inr ⟨k, p, s, rfl⟩

theorem jacIdeal_mulLR (p s : List (OrdArrow q346)) {x : List (OrdArrow q346) →₀ K}
    (hx : x ∈ jacIdeal (specialize K W346)) :
    RewriteSystem.mulLR K p s x ∈ jacIdeal (specialize K W346) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨i, p', s', rfl⟩ | ⟨j, p', s', rfl⟩) | ⟨k, p', s', rfl⟩
    · rw [mulLR_mulLR]; exact cdiff_mem K _ _ (.x i)
    · rw [mulLR_mulLR]; exact cdiff_mem K _ _ (.y j)
    · rw [mulLR_mulLR]; exact cdiff_mem K _ _ (.z k)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

theorem genSteps_mem (l : List (ℕ × List ℕ × List ℕ × ℤ)) :
    RewriteSystem.castFinsupp K (evalAL (genStepsAL l)) ∈ jacIdeal (specialize K W346) := by
  induction l with
  | nil =>
    show RewriteSystem.castFinsupp K (evalAL []) ∈ _
    simp
  | cons s l ih =>
    have hl : genStepsAL (s :: l) = scaleAL s.2.2.2
        (mulLR_AL (decodeWord s.2.1) (decodeWord s.2.2.1) (genAL (decodeArr s.1))) ++
          genStepsAL l := by
      simp [genStepsAL, List.flatMap_cons]
    rw [hl, evalAL_append, map_add]
    refine Submodule.add_mem _ ?_ ih
    rw [evalAL_scale, RewriteSystem.castFinsupp_zsmul, evalAL_mulLR,
      RewriteSystem.castFinsupp_mulLR, evalAL_genAL, castFinsupp_cdiff]
    exact Submodule.smul_mem _ _ (cdiff_mem K _ _ _)

theorem evalAL_eq_of_clean {l₁ l₂ : List (List (OrdArrow q346) × ℤ)}
    (h : (cleanAL (l₁ ++ scaleAL (-1) l₂)).isEmpty = true) : evalAL l₁ = evalAL l₂ := by
  have h0 := congrArg evalAL (List.isEmpty_iff.mp h)
  rw [evalAL_cleanAL, evalAL_nil, evalAL_append, evalAL_scale, neg_one_smul, ← sub_eq_add_neg,
    sub_eq_zero] at h0
  exact h0

theorem rule_mem_rules (n : ℕ) (hn : n < 29) :
    ((rules346AL[n]!).1, evalAL (rules346AL[n]!).2) ∈ R346.rules := rules346_getElem n hn

theorem ruleIdeal_eq_jac : R346.ruleIdeal K = jacIdeal (specialize K W346) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨r, hr, p, s, rfl⟩
    change r ∈ rules346 at hr
    rw [rules346_eq_map, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    rw [List.mem_iff_getElem] at hr'
    obtain ⟨n, hn, rfl⟩ := hr'
    have hn29 : n < 29 := by simpa [rules346AL] using hn
    apply jacIdeal_mulLR
    have hc : checkRuleC n = true := by
      have := checkRuleC_all
      simp only [List.all_eq_true, List.mem_range] at this
      exact this n hn29
    have heq := evalAL_eq_of_clean hc
    rw [evalAL_ruleRelAL, getElem!_pos rules346AL n hn] at heq
    rw [← RewriteSystem.castFinsupp_ruleRel, heq]
    exact genSteps_mem K _
  · apply Submodule.span_le.mpr
    have key : ∀ (a : OrdArrow q346) (g : ℕ), g < 13 → decodeArr g = a → ∀ p s,
        RewriteSystem.mulLR K p s (cdiff K (specialize K W346) a) ∈ R346.ruleIdeal K := by
      intro a g hg hd p s
      have hc : checkGenC g = true := by
        have := checkGenC_all
        simp only [List.all_eq_true, List.mem_range] at this
        exact this g hg
      have heq := evalAL_eq_of_clean hc
      rw [hd, evalAL_genAL, evalAL_ruleRelAL] at heq
      rw [← castFinsupp_cdiff, heq, RewriteSystem.castFinsupp_ruleRel]
      exact Submodule.subset_span ⟨_, rule_mem_rules g (by omega), p, s, rfl⟩
    rintro x ((⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩)
    · exact key (.x i) i.val (by have := i.2; change i.val < 3 at this; omega) (by fin_cases i <;> rfl) p s
    · exact key (.y j) (3 + j.val) (by have := j.2; change j.val < 4 at this; omega) (by fin_cases j <;> rfl) p s
    · exact key (.z k) (7 + k.val) (by have := k.2; change k.val < 6 at this; omega) (by fin_cases k <;> rfl) p s

end Ideal

/-! ### Normal-word count equals the Euler prediction, and the final theorem -/

theorem M346_eq_adj : M346 = adj q346 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem H346_eq_Hmat : H346 = Hmat q346 := by
  apply Hmat_eq_of_right q346
  · rfl
  · rw [← M346_eq_adj]; rfl
  · rw [← M346_eq_adj]; rfl
  · intro n; rw [← M346_eq_adj]; rfl

theorem vtx_vtxToFin (u : Vertex) : vtx (vtxToFin u) = u := by cases u <;> rfl

theorem R346_hdim' (u v : Vertex) (m : ℕ) :
    (Nat.card { w : List (OrdArrow q346) //
        ValidWord q346 u v w ∧ w.length = m ∧ R346.IsNormal w } : ℤ) = H q346 u v m := by
  have e : { w : List (OrdArrow q346) // ValidWord q346 u v w ∧ w.length = m ∧ R346.IsNormal w } ≃
      { w : List (OrdArrow q346) // w.length = m ∧ ValidWord q346 u v w ∧ R346.IsNormal w } :=
    Equiv.subtypeEquivRight fun w => by tauto
  rw [Nat.card_congr e, R346_hdim, H346_eq_Hmat]
  simp [Hmat, vtx_vtxToFin]

/-- Theorem 8.2: the 11-term integral potential of type `(3,4,6)` is Ginzburg-regular
after specialization to every field. -/
theorem seed346_regular (K : Type*) [Field K] : GinzburgRegular (specialize K W346) :=
  regular_of_rewriting (specialize K W346) R346 R346_overlaps_resolved' (ruleIdeal_eq_jac K)
    R346_rulesValid R346_hdim' R346_rightExtendable

theorem seed346_goodFibers : GoodFibers W346 := fun K _ => seed346_regular K

end TriangularGinzburg.Certificate.Seed346
