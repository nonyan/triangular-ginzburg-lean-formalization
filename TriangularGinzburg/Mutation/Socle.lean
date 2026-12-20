module

public import TriangularGinzburg.Mutation.Rev
public import TriangularGinzburg.Koszul.Socle

/-! Word forms of the socle conditions. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Certificate RewriteSystem Module Reverse

variable {q : ArrowCounts} {K : Type*} [Field K]

/-- No element of `H⁰` is killed by all arrows entering its source. -/
def NLS (W : Potential q K) : Prop :=
  ∀ u w m (x : Fr q K), x ∈ Vw q K u w m →
    (∀ a : OrdArrow q, a.tgt = u → wd [a] * x ∈ Idl W) → x ∈ Idl W

/-- No element of `H⁰` is killed by all arrows leaving its target. -/
def NRS (W : Potential q K) : Prop :=
  ∀ u w m (x : Fr q K), x ∈ Vw q K u w m →
    (∀ a : OrdArrow q, a.src = w → x * wd [a] ∈ Idl W) → x ∈ Idl W

theorem co_wd_mul (a : List (OrdArrow q)) (x : Fr q K) :
    co (wd a * x) = mulLR K a [] (co x) := by
  rw [wd, co_single_mul, one_smul]

theorem left_mem0 {u v w : Vertex} {m : ℕ} (g : Arrow q u v) (hg : g.cost = 0)
    {x : Chains q K v w} (hx : x ∈ piece q K v w m 0) : left g x ∈ piece q K u w (m+1) 0 := by
  have := left_mem g hx
  rw [hg] at this
  simpa [add_comm] using this

theorem nls_of_noLeftSocle {W : Potential q K} (h : NoLeftSocle W) : NLS W := by
  intro u w m x hx hs
  let c := (pieceEquiv u w m).symm ⟨x, hx⟩
  have hc : embedChains u w c.1 = co x := by
    rw [← co_pieceEquiv, LinearEquiv.apply_symm_apply]
  have hb := h u w m c.1 (memC c) (by
    intro v g hg
    have hd : (dual g).cost = 0 := by cases g <;> simp_all [Arrow.cost, dual]
    rw [boundary_iff_mem_jacIdeal W (left_mem0 _ hd (memC c)), embedChains_left_cost0 _ hd, hc]
    have := hs (OrdArrow.ofArrow (dual g) hd) (OrdArrow.ofArrow_tgt _ _)
    rwa [mem_Idl, co_wd_mul] at this)
  rwa [boundary_iff_mem_jacIdeal W (memC c), hc] at hb

theorem noLeftSocle_of_nls {W : Potential q K} (h : NLS W) : NoLeftSocle W := by
  intro u w m x hx hs
  have hy : ofC (embedChains u w x) ∈ Vw q K u w m := embedChains_mem hx
  rw [boundary_iff_mem_jacIdeal W hx]
  refine (mem_Idl (x := ofC (embedChains u w x))).mp (h u w m _ hy ?_)
  intro a ha
  rw [mem_Idl, co_wd_mul]
  change mulLR K [a] [] (embedChains u w x) ∈ jacIdeal W
  cases a with
  | x i =>
    simp only [OrdArrow.tgt] at ha; subst ha
    have : Boundary W (m+1) 0 (left (.x i) x) := hs .A (.x' i) rfl
    rwa [boundary_iff_mem_jacIdeal W (left_mem0 (.x i) rfl hx), embedChains_left_cost0 _ rfl]
      at this
  | y j =>
    simp only [OrdArrow.tgt] at ha; subst ha
    have : Boundary W (m+1) 0 (left (.y j) x) := hs .B (.y' j) rfl
    rwa [boundary_iff_mem_jacIdeal W (left_mem0 (.y j) rfl hx), embedChains_left_cost0 _ rfl]
      at this
  | z k =>
    simp only [OrdArrow.tgt] at ha; subst ha
    have : Boundary W (m+1) 0 (left (.z k) x) := hs .C (.z' k) rfl
    rwa [boundary_iff_mem_jacIdeal W (left_mem0 (.z k) rfl hx), embedChains_left_cost0 _ rfl]
      at this

theorem revA_surj (b : OrdArrow (swap q)) : ∃ a : OrdArrow q, revA a = b := by
  cases b with
  | x j => exact ⟨.y j, rfl⟩
  | y i => exact ⟨.x i, rfl⟩
  | z k => exact ⟨.z k, rfl⟩

/-- Right socle vanishing from left socle vanishing of the opposite potential. -/
theorem nrs_of_nls_op {W : Potential q K} (h : NLS (op W)) : NRS W := by
  intro u w m x hx hs
  rw [← rv_Idl_iff]
  refine h (flip w) (flip u) m (rv x) (rv_mem_Vw hx) fun b hb => ?_
  obtain ⟨a, rfl⟩ := revA_surj (q := q) b
  have := rv_Idl W (hs a (by rw [revA_tgt] at hb; rw [← flip_flip a.src, hb, flip_flip]))
  rwa [rv_mul, rv_wd] at this

end TriangularGinzburg.Mutation
