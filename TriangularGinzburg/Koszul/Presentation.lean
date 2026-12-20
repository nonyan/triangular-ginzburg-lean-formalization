module

public import TriangularGinzburg.Koszul.Peel
public import TriangularGinzburg.DG.Relations
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG.Presentation

variable {q : ArrowCounts} {u v w : Vertex} {K : Type*} [Field K] {m k : ℕ}
  (W : Potential q K)

/-- Quotient by actual degree −1 boundaries. -/
def cls (u w : Vertex) (m : ℕ) : C q K u w m 0 →ₗ[K] H0corner K W u w m :=
  (LinearMap.range (D K W u w m 0)).mkQ.comp (coord K q u w m 0).toLinearMap

theorem cls_surjective (u w : Vertex) (m : ℕ) :
    Function.Surjective (cls W u w m) :=
  (Submodule.mkQ_surjective _).comp (coord K q u w m 0).surjective

theorem cls_zero (a : C q K u w m 0) :
    cls W u w m a = 0 ↔ Boundary W m 0 a.val := by
  rw [cls, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨b,hb⟩
    let t := (coord K q u w m 1).symm b
    refine ⟨t.val,t.property,?_⟩
    exact congrArg Subtype.val ((coord K q u w m 0).injective hb)
  · rintro ⟨b,hb,e⟩
    refine ⟨coord K q u w m 1 ⟨b,hb⟩,?_⟩
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg (coord K q u w m 0) (Subtype.ext e)

/-- A degree-zero class vanishes in the actual `H⁰` exactly when its representative is a
linear combination of insertions `p · ∂_f W · r` of the quadratic relations. -/
theorem cls_zero_iff_insertions (a : C q K u w m 0) :
    cls W u w m a = 0 ↔ a.val ∈ Submodule.span K (insertions W u w m) := by
  rw [cls_zero, ← boundary_zero_iff]
  rfl

/-- Outgoing extended arrows of cost k, indexed together with their target. -/
abbrev Out (q : ArrowCounts) (u : Vertex) (k : ℕ) :=
  {h : Σ v, Arrow q u v // h.2.cost = k}

instance outFintype : Fintype (Out q u k) := Fintype.ofFinite _

abbrev Tails {q : ArrowCounts} (W : Potential q K) (u w : Vertex) (m k : ℕ) :=
  (g : Out q u k) → H0corner K W g.val.1 w m

def tail (w : Vertex) (m : ℕ) (g : Out q u k) :
    C q K u w (m+(k+1)) k →ₗ[K] C q K g.val.1 w m 0 :=
  ((strip g.val.2).comp (piece q K u w (m+(k+1)) (-(k : ℤ))).subtype).codRestrict _
    (by
      intro a
      have h := strip_mem g.val.2 a.property
      rw [g.property, Nat.add_sub_cancel, neg_add_cancel] at h
      exact h)

def tails (u w : Vertex) (m k : ℕ) :
    C q K u w (m+(k+1)) k →ₗ[K] Tails W u w m k :=
  LinearMap.pi fun g => (cls W g.val.1 w m).comp (tail w m g)

theorem tails_zero (a : C q K u w (m+(k+1)) k) :
    tails W u w m k a = 0 ↔
      ∀ g : Out q u k, Boundary W m 0 (strip g.val.2 a.val) := by
  rw [funext_iff]
  exact forall_congr' fun g => cls_zero W (tail w m g a)

def assemble {n : ℤ} (x : ∀ g : Out q u k, piece q K g.val.1 w m n) :
    piece q K u w (m+(k+1)) (-(k : ℤ)+n) :=
  ⟨∑ g : Out q u k, left g.val.2 (x g).val,
    Submodule.sum_mem _ fun g _ => by
      have h := left_mem g.val.2 (x g).property
      rw [g.property, Nat.add_comm (k+1)] at h
      exact h⟩

theorem strip_assemble {n : ℤ} (x : ∀ g : Out q u k, piece q K g.val.1 w m n)
    (g : Out q u k) :
    strip g.val.2 (assemble x).val = (x g).val := by
  change strip _ (∑ f : Out q u k, left f.val.2 (x f).val) = _
  rw [map_sum, Finset.sum_eq_single_of_mem g (Finset.mem_univ _), strip_left]
  intro f _ h
  exact strip_disjoint _ _ (fun he => h (Subtype.ext (Sigma.ext he.1 he.2).symm)) _

theorem strip_assemble_other {n : ℤ} (x : ∀ g : Out q u k, piece q K g.val.1 w m n)
    (g : Arrow q u v) (hg : g.cost ≠ k) :
    strip g (assemble x).val = 0 := by
  change strip _ (∑ f : Out q u k, left f.val.2 (x f).val) = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro f _
  apply strip_disjoint
  intro he
  have h : (⟨v,g⟩ : Σ v, Arrow q u v) = f.val := Sigma.ext he.1 he.2
  exact hg ((congrArg (fun t => t.2.cost) h).trans f.property)

theorem tails_surjective (u w : Vertex) (m k : ℕ) :
    Function.Surjective (tails W u w m k) := by
  intro y
  choose x hx using fun g : Out q u k => cls_surjective W g.val.1 w m (y g)
  let a : C q K u w (m+(k+1)) k := ⟨(assemble x).val, by
    simpa using (assemble x).property⟩
  refine ⟨a,?_⟩
  funext g
  change cls W _ _ _ (tail _ _ g a) = _
  exact (congrArg (cls W _ _ _) (show tail w m g a = x g from
    Subtype.ext (strip_assemble x g))).trans (hx g)

private theorem high_zero (a : C q K u w m k) (g : Arrow q u v) (hg : k < g.cost) :
    strip g a.val = 0 := by
  have h := strip_mem g a.property
  rw [piece_eq_bot_of_pos _ _ _ _ _ (by omega)] at h
  exact h

private theorem lift_zero (a : C q K u w (m+(k+1)) k) (h : tails W u w m k a = 0) :
    ∃ b : ∀ g : Out q u k, piece q K g.val.1 w m (-1),
      ∀ g, d W (b g).val = strip g.val.2 a.val := by
  have ht := (tails_zero W a).mp h
  unfold Boundary at ht
  choose b hb hd using ht
  exact ⟨fun g => ⟨b g, hb g⟩, hd⟩

private theorem strip_assembled_diff (b : ∀ g : Out q u k, piece q K g.val.1 w m (-1))
    (g : Out q u k) :
    strip g.val.2 (d W (assemble b).val) = (-1 : K)^k • d W (b g).val := by
  rw [strip_d_of_higher_zero, strip_assemble, g.property]
  intro v f hf
  rw [g.property] at hf
  exact strip_assemble_other b f (ne_of_gt hf)

theorem ordinary_ker (u w : Vertex) (m : ℕ) :
    ∀ a, tails W u w m 0 a = 0 → cls W u w (m+1) a = 0 := by
  intro a ha
  rw [cls_zero]
  obtain ⟨b,hb⟩ := lift_zero (k := 0) (m := m) W a ha
  have hm' : (assemble b).val ∈ piece q K u w (m+1) (-1) := by
    simp
  refine ⟨(assemble b).val, hm', ?_⟩
  have hm : d W (assemble b).val ∈ piece q K u w (m+1) 0 := by
    simpa using d_mem W hm'
  apply strip_ext hm a.property (by omega)
  intro v f
  by_cases hf : f.cost = 0
  · let g : Out q u 0 := ⟨⟨v,f⟩,hf⟩
    simpa only [pow_zero,one_smul,hb] using strip_assembled_diff W b g
  · exact (high_zero (k := 0) ⟨_,hm⟩ f (by omega)).trans (high_zero a f (by omega)).symm

theorem reverse_ker (u w : Vertex) (m : ℕ) :
    ∀ a, tails W u w m 1 a = 0 →
      ((tails W u w (m+1) 0).comp (diff W u w (m+2) 0)) a = 0 := by
  intro a ha
  obtain ⟨b,hb⟩ := lift_zero (k := 1) (m := m) W a ha
  let z := a.val + d W (assemble b).val
  have hz : z ∈ piece q K u w (m+2) (-1) := by
    apply Submodule.add_mem
    · simp
    · simpa using d_mem W (assemble b).property
  have hh (v : Vertex) (g : Arrow q u v) (hg : 0 < g.cost) : strip g z = 0 := by
    by_cases h1 : g.cost = 1
    · let f : Out q u 1 := ⟨⟨v,g⟩,h1⟩
      have h := strip_assembled_diff W b f
      rw [hb, pow_one, neg_one_smul] at h
      unfold z
      rw [map_add, add_eq_zero_iff_eq_neg']
      exact h
    · exact high_zero (k := 1) ⟨_,hz⟩ g (by omega)
  rw [LinearMap.comp_apply, tails_zero]
  intro g
  refine ⟨strip g.val.2 z, ?_, ?_⟩
  · have h := strip_mem g.val.2 hz
    rw [g.property, show m+2-(0+1) = m+1 by omega] at h
    exact h
  have he := strip_d_of_higher_zero W g.val.2 z (by rw [g.property]; exact hh)
  unfold z at he
  rw [map_add,d_squared,add_zero,g.property,pow_zero,one_smul] at he
  exact he.symm

/-- Left multiplication by outgoing ordinary arrows, induced on actual degree-zero quotients:
`⊕_g A_m(t g, w) → A_{m+1}(u, w)`. -/
def attach (u w : Vertex) (m : ℕ) : Tails W u w m 0 →ₗ[K] H0corner K W u w (m+1) :=
  (tails W u w m 0).liftOfSurjective (tails_surjective W u w m 0)
    ⟨cls W u w (m+1), fun a ha =>
      LinearMap.mem_ker.mpr (ordinary_ker W u w m a (LinearMap.mem_ker.mp ha))⟩

@[simp] theorem attach_tails (a : C q K u w (m+(0+1)) 0) :
    attach W u w m (tails W u w m 0 a) = cls W u w (m+1) a :=
  LinearMap.equivOfSurjective_apply _ _

/-- Ordinary-arrow tails of the differential of a degree −1 chain. -/
def diffTails (u w : Vertex) (m : ℕ) :
    C q K u w (m+(1+1)) 1 →ₗ[K] Tails W u w (m+1) 0 :=
  (tails W u w (m+1) 0).comp (diff W u w (m+2) 0)

theorem diffTails_ker (u w : Vertex) (m : ℕ) :
    LinearMap.ker (tails W u w m 1) ≤ LinearMap.ker (diffTails W u w m) := fun a ha =>
  LinearMap.mem_ker.mpr (reverse_ker W u w m a (LinearMap.mem_ker.mp ha))

/-- A linear section of the reverse-arrow tail map (over a field). -/
def tailsSection (u w : Vertex) (m : ℕ) : Tails W u w m 1 →ₗ[K] C q K u w (m+(1+1)) 1 :=
  Classical.choose ((tails W u w m 1).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (tails_surjective W u w m 1)))

theorem tails_tailsSection (u w : Vertex) (m : ℕ) (t : Tails W u w m 1) :
    tails W u w m 1 (tailsSection W u w m t) = t :=
  LinearMap.congr_fun (Classical.choose_spec ((tails W u w m 1).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (tails_surjective W u w m 1)))) t

/-- The reverse-arrow tails mapped by the actual differential to ordinary-arrow tails:
`⊕_f A_m(t f, w) → ⊕_g A_{m+1}(t g, w)`. It does not depend on the chosen section. -/
def relate (u w : Vertex) (m : ℕ) : Tails W u w m 1 →ₗ[K] Tails W u w (m+1) 0 :=
  (diffTails W u w m).comp (tailsSection W u w m)

@[simp] theorem relate_tails (a : C q K u w (m+(1+1)) 1) :
    relate W u w m (tails W u w m 1 a) = diffTails W u w m a := by
  set x := tailsSection W u w m (tails W u w m 1 a)
  have h : x + (-1 : K) • a ∈ LinearMap.ker (tails W u w m 1) := by
    rw [LinearMap.mem_ker, map_add, map_smul, tails_tailsSection]
    funext g
    simp
  have h' := LinearMap.mem_ker.mp (diffTails_ker W u w m h)
  rw [map_add, map_smul] at h'
  funext g
  have hg := congrFun h' g
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, neg_one_smul, add_neg_eq_zero] at hg
  exact hg

theorem attach_surjective (u w : Vertex) (m : ℕ) :
    Function.Surjective (attach W u w m) := by
  intro y
  obtain ⟨a, rfl⟩ := cls_surjective W u w (m+1) y
  exact ⟨tails W u w m 0 a, attach_tails W a⟩

/-- Blueprint `outgoing_presentation`: over any field, without regularity,
`⊕_f A_m(t f, w) → ⊕_g A_{m+1}(t g, w) → A_{m+2}(u, w) → 0` is exact. -/
theorem outgoing_exact (u w : Vertex) (m : ℕ) :
    Function.Exact (relate W u w m) (attach W u w (m+1)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := tails_surjective W u w (m+1) 0 y
    rw [attach_tails, cls_zero] at hy
    obtain ⟨b, hb, e⟩ := hy
    let b' : C q K u w (m+(1+1)) 1 := ⟨b, by simpa using hb⟩
    refine ⟨tails W u w m 1 b', ?_⟩
    rw [relate_tails]
    change tails W u w (m+1) 0 (diff W u w (m+2) 0 b') = _
    congr 1
    exact Subtype.ext e
  · rintro ⟨t, rfl⟩
    obtain ⟨b, rfl⟩ := tails_surjective W u w m 1 t
    rw [relate_tails]
    change attach W u w (m+1) (tails W u w (m+1) 0 (diff W u w (m+2) 0 b)) = 0
    rw [attach_tails, cls_zero]
    exact ⟨b.val, by simp, rfl⟩

end TriangularGinzburg.DG.Presentation
