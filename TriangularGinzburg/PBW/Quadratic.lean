module

public import TriangularGinzburg.PBW.Direct

@[expose] public section
namespace TriangularGinzburg.DG.PBW

variable {q : ArrowCounts} {K : Type*} [CommRing K] {u v : Vertex}

/-- A unique maximal supported pair in a double sum gives a leading path. -/
theorem double_leads {I J : Type*} [Fintype I] [Fintype J]
    {r : ∀ {s t : Vertex}, Path q s t → ℕ} (f : I → J → K) (p : I → J → Path q u v)
    (inj : ∀ i j i' j', p i j = p i' j' → (i,j) = (i',j'))
    {i : I} {j : J} (hne : f i j ≠ 0)
    (top : ∀ i' j', f i' j' ≠ 0 → (i',j') ≠ (i,j) → r (p i' j') < r (p i j)) :
    Leads r (∑ i', ∑ j', f i' j' • basis (R := K) (p i' j')) (p i j) := by
  classical
  constructor
  · simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simpa [basis] using hne
      · intro b _ hb
        have h : p i b ≠ p i j := fun he => hb (congrArg Prod.snd (inj _ _ _ _ he))
        simp [basis, h]
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      have h : p a b ≠ p i j := fun he => ha (congrArg Prod.fst (inj _ _ _ _ he))
      simp [basis, h]
  · intro t ht hne'
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply] at ht
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have he : p a b = t := by
      by_contra h
      simp [basis,h] at hb
    subst t
    exact top a b (fun h => hb (by rw [h, zero_smul])) (fun h => by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hne' rfl)

variable {B : ℕ} {code : ∀ {u v}, Arrow q u v → ℕ} {W : Potential q K}
    {i : Fin q.a} {j : Fin q.b} {k : Fin q.c}

open Arrow Path

theorem delta_x_leads (hne : W i j k ≠ 0)
    (top : ∀ j' k', W i j' k' ≠ 0 → (j',k') ≠ (j,k) →
      code (.y j') * B + code (.z k') < code (.y j) * B + code (.z k)) :
    Leads (rank B code) (delta W (.x' i) (basis (.nil .A)))
      (.cons (.y j) (.cons (.z k) (.nil .A))) := by
  simp only [delta, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, left_basis]
  refine double_leads (fun j' k' => W i j' k')
    (fun j' k' => .cons (.y j') (.cons (.z k') (.nil .A))) ?_ hne ?_
  · intros _ _ _ _ he; cases he; rfl
  · intro j' k' h hne'
    apply rank_lt_of_value_lt B code
    · rfl
    simpa [value, weight, cost] using top j' k' h hne'

theorem delta_y_leads (hne : W i j k ≠ 0)
    (top : ∀ k' i', W i' j k' ≠ 0 → (k',i') ≠ (k,i) →
      code (.z k') * B + code (.x i') < code (.z k) * B + code (.x i)) :
    Leads (rank B code) (delta W (.y' j) (basis (.nil .B)))
      (.cons (.z k) (.cons (.x i) (.nil .B))) := by
  simp only [delta, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, left_basis]
  refine double_leads (fun k' i' => W i' j k')
    (fun k' i' => .cons (.z k') (.cons (.x i') (.nil .B))) ?_ hne ?_
  · intros _ _ _ _ he; cases he; rfl
  · intro k' i' h hne'
    apply rank_lt_of_value_lt B code
    · rfl
    simpa [value, weight, cost] using top k' i' h hne'

theorem delta_z_leads (hne : W i j k ≠ 0)
    (top : ∀ i' j', W i' j' k ≠ 0 → (i',j') ≠ (i,j) →
      code (.x i') * B + code (.y j') < code (.x i) * B + code (.y j)) :
    Leads (rank B code) (delta W (.z' k) (basis (.nil .C)))
      (.cons (.x i) (.cons (.y j) (.nil .C))) := by
  simp only [delta, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, left_basis]
  refine double_leads (fun i' j' => W i' j' k)
    (fun i' j' => .cons (.x i') (.cons (.y j') (.nil .C))) ?_ hne ?_
  · intros _ _ _ _ he; cases he; rfl
  · intro i' j' h hne'
    apply rank_lt_of_value_lt B code
    · rfl
    simpa [value, weight, cost] using top i' j' h hne'

end TriangularGinzburg.DG.PBW
