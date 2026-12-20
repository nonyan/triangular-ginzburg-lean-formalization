module
public import TriangularGinzburg.DG.StripDiff
public import TriangularGinzburg.Koszul.Induction

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Arrow

variable {q : ArrowCounts} {K : Type*} [Field K] {u v w s : Vertex}
  {m k : ℕ} {n : ℤ} {W : Potential q K}

/-- The joint kernel on H⁰ of left multiplication by the incoming arrows is zero. -/
def NoLeftSocle (W : Potential q K) : Prop :=
  ∀ u w m (x : Chains q K u w), x ∈ piece q K u w m 0 →
    (∀ v (g : Arrow q u v), g.cost = 1 → Boundary W (m+1) 0 (left (dual g) x)) →
    Boundary W m 0 x

private def Below (k : ℕ) (a : Chains q K u w) : Prop :=
  ∀ v (g : Arrow q u v), k ≤ g.cost → strip g a = 0

private def Clear (W : Potential q K) (m : ℕ) (n : ℤ) (k : ℕ)
    (a : Chains q K u w) : Prop :=
  ∃ b ∈ piece q K u w m (n-1), Below k (a - d W b)

private theorem clear_sum {ι : Type} [Fintype ι] (a : ι → Chains q K u w)
    (h : ∀ i, Clear W m n k (a i)) : Clear W m n k (∑ i, a i) := by
  unfold Clear at h
  choose b hb he using h
  refine ⟨∑ i, b i, Submodule.sum_mem _ (fun i _ => hb i), ?_⟩
  intro v g hg
  rw [map_sum, ← Finset.sum_sub_distrib, map_sum]
  exact Finset.sum_eq_zero fun i _ => he i v g hg

private theorem left_below (g : Arrow q u v) (x : Chains q K v w) (h : g.cost < k) :
    Below k (left g x) := by
  intro s f hf
  by_cases he : s = v
  · subst s
    exact strip_other _ _ (fun e => (ne_of_lt (lt_of_lt_of_le h hf)) (congrArg cost (eq_of_heq e).symm)) _
  · exact strip_other_vertex _ _ he _

private theorem clear_one (g : Arrow q u v) (hm : g.cost + 1 ≤ m)
    (x : Chains q K v w) (hx : Boundary W (m-(g.cost+1)) (n+g.cost) x) :
    Clear W m n g.cost (left g x) := by
  obtain ⟨b,hb,rfl⟩ := hx
  refine ⟨(-1:K)^g.cost • left g b, Submodule.smul_mem _ _ ?_, ?_⟩
  · have h := left_mem g hb
    rw [Nat.add_sub_of_le hm, show -(g.cost : ℤ)+(n+g.cost-1) = n-1 by omega] at h
    exact h
  intro s f hf
  rw [map_sub, map_smul, map_smul, strip_d_of_higher_zero W f _ (left_below g b (by omega))]
  by_cases hs : s = v
  · subst s
    by_cases he : f = g
    · subst f
      rw [strip_left, strip_left, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
        one_smul, sub_self]
    · simp [strip_other f g (fun e => he (eq_of_heq e))]
  · simp [strip_other_vertex f g hs]

private theorem loop_boundary (hs : NoLeftSocle W)
    {a : Chains q K u w} (ha : a ∈ piece q K u w m (-2))
    (hd : d W a = 0) (hm : 3 ≤ m) :
    Boundary W (m-3) 0 (strip (t u) a) := by
  apply hs
  · simpa [cost] using strip_mem (t u) ha
  intro v g hg
  have e := strip_reverse_d W g hg a
  rw [hd, map_zero, eq_comm, sub_eq_zero] at e
  refine ⟨-(strip g a), Submodule.neg_mem _ ?_, ?_⟩
  · have h := strip_mem g ha
    rw [hg, show m-(1+1) = m-3+1 by omega] at h
    exact h
  · rw [map_neg, ← e, neg_neg]

private theorem zero_weight {a : Chains q K u w} (ha : a ∈ piece q K u w m n)
    (hm : ¬ 0 < m) (hn : n < 0) : a = 0 := by
  suffices piece q K u w m n ≤ ⊥ from this ha
  apply Submodule.span_le.mpr
  rintro _ ⟨p,⟨hw,hd'⟩,rfl⟩
  cases p with
  | nil => rw [Path.degree] at hd'; omega
  | cons => rw [Path.weight] at hw; omega

private theorem clear_step (hs : NoLeftSocle W)
    (ih : ∀ l < m, ∀ i : ℤ, i < 0 → ExactAt W l i) (hn : n ≤ -2)
    {a : Chains q K u w} (ha : a ∈ piece q K u w m n)
    (hd : d W a = 0) (hb : Below (k+1) a) : Clear W m n k a := by
  by_cases hm : 0 < m
  case neg =>
    rw [zero_weight ha hm (by omega)]
    exact ⟨0,Submodule.zero_mem _,by intro s f _; simp⟩
  rw [reconstruct ha hm]
  apply clear_sum
  intro v
  apply clear_sum
  intro g
  rcases lt_trichotomy g.cost k with lt|eq|gt
  · exact ⟨0,Submodule.zero_mem _, by rw [map_zero,sub_zero]; exact left_below _ _ lt⟩
  · subst k
    by_cases h : m < g.cost + 1
    · rw [strip_zero_of_lt g ha h,map_zero]
      exact ⟨0,Submodule.zero_mem _,by intro s f _; simp⟩
    apply clear_one g (by omega)
    by_cases neg : n + g.cost < 0
    · apply ih _ (by omega) _ neg _ _ _ (strip_mem g ha)
      have e := strip_d_of_higher_zero W g a hb
      rw [hd,map_zero,eq_comm,smul_eq_zero] at e
      exact e.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hc : g.cost ≤ 2 := by cases g <;> simp [cost]
    have en : n = -2 := by omega
    subst n
    have eg : g.cost = 2 := by omega
    cases g <;> simp [cost] at eg
    exact loop_boundary hs ha hd (by simp [cost] at h; omega)
  · rw [hb _ g gt,map_zero]
    exact ⟨0,Submodule.zero_mem _,by intro s f _; simp⟩

private theorem clear_all (hs : NoLeftSocle W)
    (ih : ∀ l < m, ∀ i : ℤ, i < 0 → ExactAt W l i) (hn : n ≤ -2)
    {a : Chains q K u w} (ha : a ∈ piece q K u w m n)
    (hd : d W a = 0) (hb : Below k a) : Boundary W m n a := by
  induction k generalizing a with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [map_zero, eq_comm]
    by_cases hm : 0 < m
    · apply strip_ext ha (Submodule.zero_mem _) hm
      intro v g
      rw [hb v g (Nat.zero_le _),map_zero]
    exact zero_weight ha hm (by omega)
  | succ k hk =>
    obtain ⟨b,hb,h⟩ := clear_step hs ih hn ha hd hb
    have hdb := d_mem W hb
    rw [sub_add_cancel] at hdb
    obtain ⟨c,hc,e⟩ := hk (Submodule.sub_mem _ ha hdb)
      (by rw [map_sub, hd, d_squared, sub_zero]) h
    exact ⟨c+b, Submodule.add_mem _ hc hb, by rw [map_add, e, sub_add_cancel]⟩

theorem strip_criterion (hd : CorrectDimensions W) (hs : NoLeftSocle W) :
    GinzburgRegular W := by
  apply regular_induct W hd
  intro m ih n hn u w a ha hz
  apply clear_all (k := 3) hs ih hn ha hz
  intro v g hg
  cases g <;> simp [cost] at hg

end TriangularGinzburg.DG
