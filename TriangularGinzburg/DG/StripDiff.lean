module

public import TriangularGinzburg.DG.Strip
import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG

open Arrow Vertex

variable {q : ArrowCounts} {u v w s : Vertex} {R : Type*} [CommRing R]

/-- Pair ordinary and opposite arrows, fixing the vertex loops. -/
def dual : Arrow q u v → Arrow q v u
  | x i => x' i
  | y j => y' j
  | z k => z' k
  | x' i => x i
  | y' j => y j
  | z' k => z k
  | t v => t v

private abbrev Head (q : ArrowCounts) (u : Vertex) := Σ v, Arrow q u v

private abbrev tag (g : Arrow q u v) : Head q u := ⟨v,g⟩

private theorem cost_of_tag {g : Arrow q u v} {f : Arrow q u s} (e : tag g = tag f) :
    g.cost = f.cost :=
  congrArg (fun h : Head q u => h.2.cost) e

private theorem strip_ne (g : Arrow q u v) (f : Arrow q u s) (h : tag g ≠ tag f)
    (a : Chains q R s w) : strip g (left f a) = 0 := by
  by_cases hv : v = s
  · subst s
    exact strip_other g f (fun he => h (congrArg tag (eq_of_heq he))) a
  · exact strip_other_vertex g f hv a

private theorem strip_empty (g : Arrow q u v) :
    strip g (basis (.nil u) : Chains q R u u) = 0 := by
  apply strip_basis_of_notMem
  rintro ⟨p,hp⟩
  cases hp

private theorem strip_d_left (W : Potential q R) (g : Arrow q u v) (f : Arrow q u s)
    (a : Chains q R s w) :
    strip g (d W (left f a)) =
      strip g (delta W f a) + (-1:R)^g.cost • d W (strip g (left f a)) := by
  rw [d_left,map_add,map_smul]
  by_cases h : tag g = tag f
  · obtain ⟨rfl,hg⟩ := Sigma.mk.inj h
    cases eq_of_heq hg
    rw [strip_left,strip_left]
  · rw [strip_ne g f h,strip_ne g f h,map_zero,smul_zero,smul_zero]

private theorem strip_delta_eq_zero (W : Potential q R) (g : Arrow q u v) (f : Arrow q u s)
    (h : f.cost ≤ g.cost) (a : Chains q R s w) : strip g (delta W f a) = 0 := by
  cases f
  case' t => cases u
  all_goals
    simp only [delta, LinearMap.sum_apply, LinearMap.zero_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_sum, map_smul, map_zero]
    repeat' first
      | apply sub_eq_zero.mpr; apply Eq.trans (b := 0); swap; symm
      | apply Finset.sum_eq_zero; intro i _
      | apply smul_eq_zero_of_right
      | apply strip_ne; intro he; have := cost_of_tag he; simp only [cost] at this h; omega

section

/-- All nondiagonal contributions come from differentiating a first arrow. -/
private theorem strip_d_sum (W : Potential q R) (g : Arrow q u v) (a : Chains q R u w) :
    strip g (d W a) =
      (∑ f : Head q u, strip g (delta W f.2 (strip f.2 a))) +
        (-1:R)^g.cost • d W (strip g a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,ha,hb,Finset.sum_add_distrib,smul_add]
    exact add_add_add_comm _ _ _ _
  | single p r =>
    have e : Finsupp.single p r = r • (basis p : Chains q R u w) := by
      simp [basis, Finsupp.smul_single]
    cases p with
    | nil => simp [e,dPath,strip_empty]
    | cons f p =>
      rw [e, ← left_basis, ← map_smul,strip_d_left]
      congr 1
      rw [Finset.sum_eq_single_of_mem (tag f) (Finset.mem_univ _)]
      · simp only [tag,strip_left]
      · rintro ⟨s,b⟩ _ hn
        rw [strip_ne b f hn,map_zero,map_zero]

theorem strip_d_of_higher_zero (W : Potential q R) (g : Arrow q u v) (a : Chains q R u w)
    (h : ∀ v' (f : Arrow q u v'), g.cost < f.cost → strip f a = 0) :
    strip g (d W a) = (-1:R)^g.cost • d W (strip g a) := by
  rw [strip_d_sum,add_eq_right]
  apply Finset.sum_eq_zero
  rintro ⟨s,f⟩ _
  rcases le_or_gt f.cost g.cost with he | he
  · exact strip_delta_eq_zero W g f he _
  · rw [h s f he,map_zero,map_zero]

theorem strip_t_d (W : Potential q R) (a : Chains q R u w) :
    strip (t u) (d W a) = d W (strip (t u) a) := by
  rw [strip_d_of_higher_zero]
  · simp [cost]
  · intro s f hf
    cases f <;> simp [cost] at hf

private theorem strip_delta_loop (W : Potential q R) (g : Arrow q u v)
    (hg : g.cost = 1) (a : Chains q R u w) :
    strip g (delta W (t u) a) = -left (dual g) a := by
  cases g <;> simp only [cost] at hg
  all_goals try contradiction
  all_goals
    simp only [delta, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      map_sub, map_sum, dual]
    rw [Finset.sum_eq_zero (f := fun _ => _) (by
      intro i _
      apply strip_ne
      intro he
      have := cost_of_tag he
      simp [cost] at this), zero_sub]
    congr 1
  all_goals
    rename_i i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),strip_left]
    intro j _ hn
    apply strip_ne
    simp [tag,Ne.symm hn]

theorem strip_reverse_d (W : Potential q R) (g : Arrow q u v)
    (hg : g.cost = 1) (a : Chains q R u w) :
    strip g (d W a) = -left (dual g) (strip (t u) a) - d W (strip g a) := by
  rw [strip_d_sum, Finset.sum_eq_single_of_mem (tag (t u : Arrow q u u)) (Finset.mem_univ _)]
  · simp only [tag, strip_delta_loop W g hg, hg, pow_one, neg_smul, one_smul, sub_eq_add_neg]
  · rintro ⟨s,f⟩ _ hn
    apply strip_delta_eq_zero
    rw [hg]
    cases f <;> simp [cost,tag] at hn ⊢
end

end TriangularGinzburg.DG
