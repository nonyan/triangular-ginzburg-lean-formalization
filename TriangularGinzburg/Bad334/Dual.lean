module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! The thirty dual tensors of §4.5, expressed in the basis given by
the first five Gale vectors. -/

namespace TriangularGinzburg.Bad334

open Module

/-- Ordered distinct pairs among the first five directions. -/
abbrev OffDiag := {p : Fin 5 × Fin 5 // p.1 ≠ p.2}

/-- Ordered pairs (i,6), (6,j), then the remaining ordered distinct pairs. -/
abbrev Edge := Fin 5 ⊕ Fin 5 ⊕ OffDiag

theorem card_edge : Fintype.card Edge = 30 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
  decide

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Middle-factor valued coordinate matrix of a dual tensor.
The negative signs encode the sixth vector being the negative sum of the others. -/
def dualTensor (z : Edge → V) (e : Edge) (r s : Fin 5) : V :=
  match e with
  | .inl i => if i = r then -z (.inl i) else 0
  | .inr (.inl j) => if j = s then -z (.inr (.inl j)) else 0
  | .inr (.inr p) => if p.val = (r, s) then z (.inr (.inr p)) else 0

/-- Independence needs only the five opposite pairs involving the sixth
direction to be independent. -/
theorem dual_independent (z : Edge → V)
    (opp : ∀ (r : Fin 5) (a b : K),
      a • z (.inl r) + b • z (.inr (.inl r)) = 0 → a = 0 ∧ b = 0)
    (hn : ∀ p : OffDiag, z (.inr (.inr p)) ≠ 0) :
    LinearIndependent K (dualTensor z) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  have coord (r s : Fin 5) :
      -(c (.inl r) • z (.inl r)) + (-(c (.inr (.inl s)) • z (.inr (.inl s))) +
      ∑ p : OffDiag, if p.val = (r, s) then c (.inr (.inr p)) • z (.inr (.inr p)) else 0) = 0 := by
    have hr := congrFun (congrFun h r) s
    simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Pi.smul_apply,
      dualTensor, smul_ite, smul_zero, smul_neg] at hr
    simpa using hr
  have diag (r : Fin 5) : c (.inl r) = 0 ∧ c (.inr (.inl r)) = 0 := by
    apply opp
    have hd := coord r r
    have nd (p : OffDiag) : p.val ≠ (r, r) := by
      rintro he
      exact p.property (by rw [he])
    simp only [ite_eq_right (nd _), Finset.sum_const_zero, add_zero, ← neg_add, neg_eq_zero] at hd
    exact hd
  rintro (r | r | p)
  · exact (diag r).1
  · exact (diag r).2
  · have hp := coord p.val.1 p.val.2
    rw [(diag _).1, (diag _).2, zero_smul, zero_smul, neg_zero, zero_add, zero_add,
      Finset.sum_eq_single p] at hp
    · rw [ite_eq_left rfl] at hp
      exact (smul_eq_zero.mp hp).resolve_right (hn p)
    · intro q _ hq
      exact ite_eq_right (fun hqp => hq (Subtype.ext hqp))
    · simp

/-- Recover the dimension bound on a quotient from the coordinates of
functionals on it. No injectivity requirement on the coordinate map is needed. -/
theorem finrank_ge_thirty {Q : Type*} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (F : Edge → Dual K Q) (eval : Dual K Q →ₗ[K] (Fin 5 → Fin 5 → V))
    (z : Edge → V) (he : ∀ e, eval (F e) = dualTensor z e)
    (opp : ∀ (r : Fin 5) (a b : K),
      a • z (.inl r) + b • z (.inr (.inl r)) = 0 → a = 0 ∧ b = 0)
    (hn : ∀ p : OffDiag, z (.inr (.inr p)) ≠ 0) :
    30 ≤ finrank K Q := by
  have h : LinearIndependent K F := by
    apply LinearIndependent.of_comp eval
    rw [show ⇑eval ∘ F = dualTensor z from funext he]
    exact dual_independent z opp hn
  simpa only [card_edge, Subspace.dual_finrank_eq] using h.fintype_card_le_finrank

/-- Applied to the two partial contractions with common value τ(ξⱼ,ηᵢ). -/
theorem middle_factor {X Y Z : Type*}
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (f : X →ₗ[K] Z) (g : Y →ₗ[K] Z)
    (hx : finrank K X = 3) (hy : finrank K Y = 3) (hz : finrank K Z = 4)
    (hf : f.ker ≠ ⊥) (hg : g.ker ≠ ⊥)
    (common : f.range ⊓ g.range ≠ ⊥) :
    ∃ ζ : Dual K Z, ζ ≠ 0 ∧ (∀ x, ζ (f x) = 0) ∧ (∀ y, ζ (g y) = 0) := by
  have h : (f.range ⊔ g.range).dualAnnihilator ≠ ⊥ := by
    simp only [ne_eq, ← Submodule.finrank_eq_zero] at hf hg common ⊢
    have a := f.finrank_range_add_finrank_ker
    have b := g.finrank_range_add_finrank_ker
    have c := Submodule.finrank_sup_add_finrank_inf_eq f.range g.range
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (f.range ⊔ g.range)
    omega
  obtain ⟨ζ, hζ, hn⟩ := (Submodule.ne_bot_iff _).mp h
  have annih := (Submodule.mem_dualAnnihilator ζ).mp hζ
  exact ⟨ζ, hn, fun x => annih _ (Submodule.mem_sup_left (f.mem_range_self x)),
    fun y => annih _ (Submodule.mem_sup_right (g.mem_range_self y))⟩

end TriangularGinzburg.Bad334
