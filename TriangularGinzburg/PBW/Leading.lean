module

public import TriangularGinzburg.DG.Finite
public import TriangularGinzburg.DG.Strip

@[expose] public section
namespace TriangularGinzburg.DG.PBW

variable {q : ArrowCounts} {K : Type*} [CommRing K]

/-- Strict maximum among the terms with nonzero coefficients.
No global injectivity of the rank is required. -/
def Leads (r : ∀ {u v : Vertex}, Path q u v → ℕ) {u v : Vertex}
    (a : Chains q K u v) (p : Path q u v) : Prop :=
  a p ≠ 0 ∧ ∀ t, a t ≠ 0 → t ≠ p → r t < r p

variable {r : ∀ {u v : Vertex}, Path q u v → ℕ} {u v w i : Vertex}

theorem left_cons (g : Arrow q u v) (a : Chains q K v w) (p : Path q v w) :
    left g a (.cons g p) = a p :=
  DFunLike.congr_fun (strip_left g a) p

theorem left_support {g : Arrow q u v} {a : Chains q K v w} {s : Path q u w}
    (h : left g a s ≠ 0) : ∃ t, s = .cons g t ∧ a t ≠ 0 := by
  cases s with
  | nil =>
    exfalso
    apply h
    clear h
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [ha,hb]
    | single t c =>
      classical
      simp [left, Finsupp.linearCombination_single, basis]
  | cons f s =>
    rename_i v₁
    by_cases he : v₁ = v ∧ HEq f g
    · obtain ⟨rfl,hfg⟩ := he
      cases (eq_of_heq hfg)
      exact ⟨s,rfl,by rwa [left_cons] at h⟩
    · exact (h (DFunLike.congr_fun (strip_disjoint f g he a) s)).elim

theorem support_weight {p t : Path q u v} {W : Potential q K}
    (ht : dPath W p t ≠ 0) : t.weight = p.weight := by
  have h := dPath_mem W p
  unfold piece basis at h
  rw [← Finsupp.supported_eq_span_single, Finsupp.mem_supported] at h
  exact (h (Finsupp.mem_support_iff.mpr ht)).1

theorem Leads.add_of_lower {a b : Chains q K u v} {p : Path q u v}
    (ha : Leads r a p) (hb : ∀ t, b t ≠ 0 → r t < r p) :
    Leads r (a + b) p := by
  have hp : b p = 0 := by
    by_contra hn
    exact (lt_irrefl _ (hb p hn))
  refine ⟨by simpa [hp] using ha.1, ?_⟩
  intro t ht hne
  by_cases h : b t = 0
  · exact ha.2 t (by simpa [h] using ht) hne
  · exact hb _ h

theorem Leads.dPath_cons {W : Potential q K} {g : Arrow q u v} {a : Arrow q u i}
    {b : Arrow q i v} {p : Path q v w}
    (hd : Leads r (delta W g (basis p)) (.cons a (.cons b p)))
    (ht : ∀ t, dPath W p t ≠ 0 → r (.cons g t) < r (.cons a (.cons b p))) :
    Leads r (dPath W (.cons g p)) (.cons a (.cons b p)) := by
  rw [dPath]
  apply hd.add_of_lower
  intro s hs
  have h : left g (dPath W p) s ≠ 0 := by
    intro he
    exact hs (by simp [he])
  obtain ⟨t,rfl,hne⟩ := left_support h
  exact ht t hne

theorem Leads.dPath_ordinary {W : Potential q K} {g : Arrow q u v} {p s : Path q v w}
    (h : Leads r (dPath W p) s) (hg : g.cost = 0)
    (mono : ∀ t s : Path q v w, t.weight = s.weight → r t < r s →
      r (.cons g t) < r (.cons g s)) :
    Leads r (dPath W (.cons g p)) (.cons g s) := by
  have hz : delta (w := w) W g = 0 := by
    cases g <;> simp [Arrow.cost, delta] at hg ⊢
  rw [dPath, hz, LinearMap.zero_apply, zero_add, hg, pow_zero, one_smul]
  refine ⟨by rw [left_cons]; exact h.1, ?_⟩
  intro z hz hne
  obtain ⟨t,rfl,ht⟩ := left_support hz
  exact mono t s ((support_weight ht).trans (support_weight h.1).symm)
    (h.2 t ht (fun he => hne (congrArg (Path.cons g) he)))

end TriangularGinzburg.DG.PBW
