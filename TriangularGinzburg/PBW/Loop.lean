module

public import TriangularGinzburg.PBW.Order
public import TriangularGinzburg.PBW.Leading

/-! The three loop pivots. Equal codes on an incoming and outgoing pair are allowed. -/

@[expose] public section

namespace TriangularGinzburg.DG.PBW

open Vertex Arrow Path

variable {q : ArrowCounts} {R : Type*} [CommRing R] [Nontrivial R]
  (B : ℕ) (code : ∀ {i j}, Arrow q i j → ℕ) (W : Potential q R)

omit [Nontrivial R] in
private theorem lower_sum {ι : Type} {u : Vertex} (S : Finset ι)
    (f : ι → Path q u u) (p : Path q u u)
    (h : ∀ j ∈ S, rank B code (f j) < rank B code p)
    (s : Path q u u) (hs : (∑ j ∈ S, basis (f j) : Chains q R u u) s ≠ 0) :
    rank B code s < rank B code p := by
  classical
  rw [Finsupp.finsetSum_apply] at hs
  obtain ⟨j,hj,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have e : f j = s := by
    by_contra hn
    simp [basis, hn] at he
  rw [← e]
  exact h j hj

private theorem leads_difference {ι κ : Type} [Fintype ι] [Fintype κ] {u : Vertex}
    (f : ι → Path q u u) (g : κ → Path q u u) (i : ι)
    (hf : ∀ j, j ≠ i → rank B code (f j) < rank B code (f i))
    (hg : ∀ k, rank B code (g k) < rank B code (f i)) :
    Leads (rank B code) ((∑ j, basis (f j)) - ∑ k, basis (g k) : Chains q R u u) (f i) := by
  classical
  rw [sub_eq_add_neg]
  apply Leads.add_of_lower
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    apply Leads.add_of_lower
    · refine ⟨by simp [basis], ?_⟩
      intro p hp hn
      simp [basis, Ne.symm hn] at hp
    · exact lower_sum B code _ f _ (fun j hj => hf j (Finset.mem_erase.mp hj).1)
  · intro s hs
    apply lower_sum (R := R) B code Finset.univ g (f i) (fun k _ => hg k) s
    simpa using hs

private theorem lower_out {a b : ℕ} (h : a < b) : a * 4 + 1 < b * 4 + 1 := by omega

private theorem lower_in {a b : ℕ} (h : a ≤ b) : a * 4 < b * 4 + 1 := by omega

theorem loopA (i : Fin q.a)
    (ho : ∀ j : Fin q.a, j ≠ i →
      code (x j) * B^2 + code (x' j) < code (x i) * B^2 + code (x' i))
    (hi : ∀ k : Fin q.c, code (z' k) * B + code (z k) ≤ code (x i) * B^2 + code (x' i)) :
    Leads (rank B code) (delta W (.t .A) (basis (.nil .A)))
      (.cons (.x i) (.cons (.x' i) (.nil .A))) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, left_basis]
  apply leads_difference B code (fun j => .cons (.x j) (.cons (.x' j) (.nil .A)))
    (fun k => .cons (.z' k) (.cons (.z k) (.nil .A))) i
  · intro j hj
    simpa [rank, value, weight, cost, prefixLen] using lower_out (ho j hj)
  · intro k
    simpa [rank, value, weight, cost, prefixLen] using lower_in (hi k)

theorem loopB (i : Fin q.b)
    (ho : ∀ j : Fin q.b, j ≠ i →
      code (y j) * B^2 + code (y' j) < code (y i) * B^2 + code (y' i))
    (hi : ∀ k : Fin q.a, code (x' k) * B + code (x k) ≤ code (y i) * B^2 + code (y' i)) :
    Leads (rank B code) (delta W (.t .B) (basis (.nil .B)))
      (.cons (.y i) (.cons (.y' i) (.nil .B))) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, left_basis]
  apply leads_difference B code (fun j => .cons (.y j) (.cons (.y' j) (.nil .B)))
    (fun k => .cons (.x' k) (.cons (.x k) (.nil .B))) i
  · intro j hj
    simpa [rank, value, weight, cost, prefixLen] using lower_out (ho j hj)
  · intro k
    simpa [rank, value, weight, cost, prefixLen] using lower_in (hi k)

theorem loopC (i : Fin q.c)
    (ho : ∀ j : Fin q.c, j ≠ i →
      code (z j) * B^2 + code (z' j) < code (z i) * B^2 + code (z' i))
    (hi : ∀ k : Fin q.b, code (y' k) * B + code (y k) ≤ code (z i) * B^2 + code (z' i)) :
    Leads (rank B code) (delta W (.t .C) (basis (.nil .C)))
      (.cons (.z i) (.cons (.z' i) (.nil .C))) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, left_basis]
  apply leads_difference B code (fun j => .cons (.z j) (.cons (.z' j) (.nil .C)))
    (fun k => .cons (.y' k) (.cons (.y k) (.nil .C))) i
  · intro j hj
    simpa [rank, value, weight, cost, prefixLen] using lower_out (ho j hj)
  · intro k
    simpa [rank, value, weight, cost, prefixLen] using lower_in (hi k)

end TriangularGinzburg.DG.PBW
