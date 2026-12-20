module

public import TriangularGinzburg.Koszul.Peel

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Arrow

variable {q : ArrowCounts} {K : Type*} [Field K] {u v w : Vertex}
  {m : ℕ} {W : Potential q K}

/-- Assemble independent prescriptions for the suffix at each first arrow. -/
private theorem assemble (m : ℕ) (n : ℤ)
    (P : ∀ v, Arrow q u v → Chains q K v w → Prop)
    (h : ∀ v (g : Arrow q u v), ∃ b : Chains q K v w,
      left g b ∈ piece q K u w m n ∧ P v g b) :
    ∃ a ∈ piece q K u w m n, ∀ v (g : Arrow q u v), P v g (strip g a) := by
  choose b hb hp using h
  refine ⟨∑ v : Vertex, ∑ g : Arrow q u v, left g (b v g),
    Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun g _ => hb v g, ?_⟩
  intro v g
  rw [map_sum,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · rw [map_sum,Finset.sum_eq_single_of_mem g (Finset.mem_univ _),strip_left]
    · exact hp v g
    intro f _ hf
    exact strip_other g f (fun e => hf (eq_of_heq e).symm) _
  intro i _ hi
  rw [map_sum]
  exact Finset.sum_eq_zero fun f _ => strip_other_vertex g f (Ne.symm hi) _

/-- Install the loop and all reversed-arrow coefficients at once. -/
private theorem loop_lift {x : Chains q K u w} (hx : x ∈ piece q K u w m 0)
    (hs : ∀ v (g : Arrow q u v), g.cost = 1 → Boundary W (m+1) 0 (left (dual g) x)) :
    ∃ a ∈ piece q K u w (m+3) (-2), strip (t u) a = x ∧
      ∀ v (g : Arrow q u v), 0 < g.cost → strip g (d W a) = 0 := by
  let P := fun v (g : Arrow q u v) (b : Chains q K v w) =>
    (g.cost = 1 → d W b = -left (dual g) x) ∧ (v = u → HEq b x)
  have h : ∀ v (g : Arrow q u v), ∃ b : Chains q K v w,
      left g b ∈ piece q K u w (m+3) (-2) ∧ P v g b := by
    intro v g
    by_cases hv : v = u
    · subst v
      cases g
      refine ⟨x,?_,by simp [P,cost]⟩
      simpa [cost,Nat.add_comm] using left_mem (t u) hx
    by_cases hg : g.cost = 1
    · obtain ⟨b,hb,he⟩ := hs v g hg
      refine ⟨-b,?_,fun _ => by rw [map_neg,he], ?_⟩
      · have e := left_mem g (Submodule.neg_mem _ hb)
        rw [hg,show 1 + 1 + (m+1) = m+3 by omega] at e
        exact e
      · intro e
        exact (hv e).elim
    · refine ⟨0,by simp,fun he => (hg he).elim,?_⟩
      intro e
      exact (hv e).elim
  obtain ⟨a,ha,hp⟩ := assemble _ _ P h
  have ht : strip (t u) a = x := eq_of_heq ((hp u (t u)).2 rfl)
  refine ⟨a,ha,ht,?_⟩
  intro v g hg
  by_cases h1 : g.cost = 1
  · rw [strip_reverse_d W g h1,ht,(hp v g).1 h1,sub_self]
  cases g <;> simp [cost] at hg h1
  rw [strip_t_d,ht]
  exact d_zero_degree W (m := m) ⟨x,hx⟩

/-- If a cycle has only ordinary first arrows, use exactness on the tails.
The resulting primitive itself has only ordinary first arrows. -/
private theorem ordinary_lift (hr : GinzburgRegular W)
    {y : Chains q K u w} (hy : y ∈ piece q K u w (m+3) (-1))
    (hd : d W y = 0)
    (hs : ∀ v (g : Arrow q u v), 0 < g.cost → strip g y = 0) :
    ∃ b ∈ piece q K u w (m+3) (-2), d W b = y ∧ strip (t u) b = 0 := by
  let P := fun v (g : Arrow q u v) (b : Chains q K v w) =>
    d W b = strip g y ∧ (0 < g.cost → b = 0)
  have h : ∀ v (g : Arrow q u v), ∃ b : Chains q K v w,
      left g b ∈ piece q K u w (m+3) (-2) ∧ P v g b := by
    intro v g
    by_cases hg : 0 < g.cost
    · exact ⟨0,by simp,by simp [P,hs v g hg]⟩
    have h0 : g.cost = 0 := by omega
    have e := strip_d_of_higher_zero W g y (fun i f hf => hs i f (by omega))
    rw [hd,map_zero,h0,pow_zero,one_smul] at e
    have hm := strip_mem g hy
    rw [h0,show m + 3 - (0 + 1) = m + 2 by omega, Nat.cast_zero, add_zero] at hm
    obtain ⟨b,hb,he⟩ := hr v w (m+2) (-1) (by decide) _ hm e.symm
    refine ⟨b,?_,he,fun hf => (hg hf).elim⟩
    have hmem := left_mem g hb
    rw [h0,show 0 + 1 + (m + 2) = m + 3 by omega, Nat.cast_zero,neg_zero,zero_add] at hmem
    exact hmem
  obtain ⟨b,hb,hp⟩ := assemble _ _ P h
  refine ⟨b,hb,?_,(hp u (t u)).2 (by simp [cost])⟩
  apply strip_ext (d_mem W hb) hy (by omega)
  intro v g
  rw [strip_d_of_higher_zero W g b (fun i f hf => (hp i f).2 (by omega)), (hp v g).1]
  by_cases hg : 0 < g.cost
  · rw [hs v g hg,smul_zero]
  rw [show g.cost = 0 by omega,pow_zero,one_smul]

theorem noLeftSocle_of_regular (hr : GinzburgRegular W) : NoLeftSocle W := by
  intro u w m x hx hs
  obtain ⟨a,ha,ht,hd⟩ := loop_lift (W := W) (m := m) hx hs
  have hda := d_mem W ha
  rw [show (-2:ℤ)+1 = -1 by decide] at hda
  obtain ⟨b,hb,he,hz⟩ := ordinary_lift hr (m := m) (y := d W a) hda (d_squared W a) hd
  obtain ⟨c,hc,e⟩ := hr u w (m+3) (-2) (by decide) (a-b)
    (Submodule.sub_mem _ ha hb) (by rw [map_sub,he,sub_self])
  refine ⟨strip (t u) c,?_,?_⟩
  · simpa [cost] using strip_mem (t u) hc
  · rw [← strip_t_d,e,map_sub,ht,hz,sub_zero]

/-- The Hilbert formula and vanishing of the joint incoming-arrow kernel give
an exact criterion on the actual path differential. -/
theorem regular_iff_dimensions_and_socle (W : Potential q K) :
    GinzburgRegular W ↔ CorrectDimensions W ∧ NoLeftSocle W :=
  ⟨fun h => ⟨fun u v m => (H_eq_finrank h u v m).symm, noLeftSocle_of_regular h⟩,
    fun h => strip_criterion h.1 h.2⟩

end TriangularGinzburg.DG
