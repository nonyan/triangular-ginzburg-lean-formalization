module

public import TriangularGinzburg.DG.Weight
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Vertex Arrow

variable {q : ArrowCounts} {u v w : Vertex} {m i : ℕ}

private abbrev Rest (q : ArrowCounts) (u v : Vertex) (m i : ℕ) :=
  {p : Path q u v // p.weight + i = m}

private instance restFin : Fintype (Rest q u v m i) :=
  Set.Finite.fintype ((finite_bounded q u v m).subset
    (show {p : Path q u v | p.weight + i = m} ⊆ _ from fun p h =>
      show p.weight ≤ m by change p.weight + i = m at h; omega))

private def sign (p : Path q u v) : ℤ := (-1 : ℤ)^(-p.degree).toNat

private theorem sign_cons (g : Arrow q u v) (p : Path q v w) :
    sign (.cons g p) = (-1:ℤ)^g.cost * sign p := by
  have := p.degree_nonpos
  unfold sign
  rw [Path.degree, show (-(-(g.cost : ℤ) + p.degree)).toNat =
    g.cost + (-p.degree).toNat by omega, pow_add]

private theorem rest_sum (q : ArrowCounts) (u v : Vertex) (m i : ℕ) :
    ∑ p : Rest q u v m i, sign p.val = if i ≤ m then H q u v (m-i) else 0 := by
  split
  next h =>
    let e : Rest q u v m i ≃ WP q u v (m-i) :=
      { toFun := fun p => ⟨p.val, by have := p.property; omega⟩
        invFun := fun p => ⟨p.val, by have := p.property; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  next h =>
    let _ : IsEmpty (Rest q u v m i) := ⟨fun p => by have := p.property; omega⟩
    exact Fintype.sum_empty _

private abbrev InputA (q : ArrowCounts) (v : Vertex) (m : ℕ) :=
  (Fin q.a × WP q B v m) ⊕ (Fin q.c × Rest q Vertex.C v m 1) ⊕ Rest q A v m 2

private def joinA : InputA q v m → WP q A v (m+1)
  | .inl (i,p) => ⟨.cons (.x i) p.val, by rw [Path.weight, p.property, cost]; omega⟩
  | .inr (.inl (k,p)) => ⟨.cons (.z' k) p.val, by rw [Path.weight, cost]; have := p.property; omega⟩
  | .inr (.inr p) => ⟨.cons (.t A) p.val, by rw [Path.weight, cost]; have := p.property; omega⟩

private theorem bijA : Function.Bijective (joinA (q := q) (v := v) (m := m)) := by
  constructor
  · rintro (⟨i,p⟩|⟨k,p⟩|p) (⟨j,s⟩|⟨l,s⟩|s) h <;>
      simp [joinA, Subtype.mk.injEq, Subtype.val_inj] at h ⊢ <;> exact h
  · rintro ⟨p,hp⟩
    cases p with
    | nil => simp [Path.weight] at hp
    | cons g p =>
      rw [Path.weight] at hp
      cases g with
      | x i => exact ⟨.inl (i,⟨p,by rw [cost] at hp; omega⟩),rfl⟩
      | z' k => exact ⟨.inr (.inl (k,⟨p,by rw [cost] at hp; omega⟩)),rfl⟩
      | t => exact ⟨.inr (.inr ⟨p,by rw [cost] at hp; omega⟩),rfl⟩

theorem firstA (q : ArrowCounts) (v : Vertex) (m : ℕ) :
    H q A v (m+1) = q.a * H q B v m -
      (if 1 ≤ m then q.c * H q Vertex.C v (m-1) else 0) +
      (if 2 ≤ m then H q A v (m-2) else 0) := by
  have e : H q A v (m+1) = ∑ p : InputA q v m, sign (joinA p).val :=
    (Fintype.sum_equiv (Equiv.ofBijective joinA bijA) _ _ fun _ => rfl).symm
  rw [e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [joinA, sign_cons, cost, rest_sum, Finset.sum_neg_distrib]
  change _ = (q.a : ℤ) * (∑ p : WP q B v m, sign p.val) - _ + _
  split <;> ring


private abbrev InputB (q : ArrowCounts) (v : Vertex) (m : ℕ) :=
  (Fin q.b × WP q Vertex.C v m) ⊕ (Fin q.a × Rest q A v m 1) ⊕ Rest q B v m 2

private def joinB : InputB q v m → WP q B v (m+1)
  | .inl (i,p) => ⟨.cons (.y i) p.val, by rw [Path.weight, p.property, cost]; omega⟩
  | .inr (.inl (k,p)) => ⟨.cons (.x' k) p.val, by rw [Path.weight, cost]; have := p.property; omega⟩
  | .inr (.inr p) => ⟨.cons (.t B) p.val, by rw [Path.weight, cost]; have := p.property; omega⟩

private theorem bijB : Function.Bijective (joinB (q := q) (v := v) (m := m)) := by
  constructor
  · rintro (⟨i,p⟩|⟨k,p⟩|p) (⟨j,s⟩|⟨l,s⟩|s) h <;>
      simp [joinB, Subtype.mk.injEq, Subtype.val_inj] at h ⊢ <;> exact h
  · rintro ⟨p,hp⟩
    cases p with
    | nil => simp [Path.weight] at hp
    | cons g p =>
      rw [Path.weight] at hp
      cases g with
      | y i => exact ⟨.inl (i,⟨p,by rw [cost] at hp; omega⟩),rfl⟩
      | x' k => exact ⟨.inr (.inl (k,⟨p,by rw [cost] at hp; omega⟩)),rfl⟩
      | t => exact ⟨.inr (.inr ⟨p,by rw [cost] at hp; omega⟩),rfl⟩

theorem firstB (q : ArrowCounts) (v : Vertex) (m : ℕ) :
    H q B v (m+1) = q.b * H q Vertex.C v m -
      (if 1 ≤ m then q.a * H q A v (m-1) else 0) +
      (if 2 ≤ m then H q B v (m-2) else 0) := by
  have e : H q B v (m+1) = ∑ p : InputB q v m, sign (joinB p).val :=
    (Fintype.sum_equiv (Equiv.ofBijective joinB bijB) _ _ fun _ => rfl).symm
  rw [e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [joinB, sign_cons, cost, rest_sum, Finset.sum_neg_distrib]
  change _ = (q.b : ℤ) * (∑ p : WP q Vertex.C v m, sign p.val) - _ + _
  split <;> ring


private abbrev InputC (q : ArrowCounts) (v : Vertex) (m : ℕ) :=
  (Fin q.c × WP q A v m) ⊕ (Fin q.b × Rest q B v m 1) ⊕ Rest q Vertex.C v m 2

private def joinC : InputC q v m → WP q Vertex.C v (m+1)
  | .inl (i,p) => ⟨.cons (.z i) p.val, by rw [Path.weight, p.property, cost]; omega⟩
  | .inr (.inl (k,p)) => ⟨.cons (.y' k) p.val, by rw [Path.weight, cost]; have := p.property; omega⟩
  | .inr (.inr p) => ⟨.cons (.t Vertex.C) p.val, by rw [Path.weight, cost]; have := p.property; omega⟩

private theorem bijC : Function.Bijective (joinC (q := q) (v := v) (m := m)) := by
  constructor
  · rintro (⟨i,p⟩|⟨k,p⟩|p) (⟨j,s⟩|⟨l,s⟩|s) h <;>
      simp [joinC, Subtype.mk.injEq, Subtype.val_inj] at h ⊢ <;> exact h
  · rintro ⟨p,hp⟩
    cases p with
    | nil => simp [Path.weight] at hp
    | cons g p =>
      rw [Path.weight] at hp
      cases g with
      | z i => exact ⟨.inl (i,⟨p,by rw [cost] at hp; omega⟩),rfl⟩
      | y' k => exact ⟨.inr (.inl (k,⟨p,by rw [cost] at hp; omega⟩)),rfl⟩
      | t => exact ⟨.inr (.inr ⟨p,by rw [cost] at hp; omega⟩),rfl⟩

theorem firstC (q : ArrowCounts) (v : Vertex) (m : ℕ) :
    H q Vertex.C v (m+1) = q.c * H q A v m -
      (if 1 ≤ m then q.b * H q B v (m-1) else 0) +
      (if 2 ≤ m then H q Vertex.C v (m-2) else 0) := by
  have e : H q Vertex.C v (m+1) = ∑ p : InputC q v m, sign (joinC p).val :=
    (Fintype.sum_equiv (Equiv.ofBijective joinC bijC) _ _ fun _ => rfl).symm
  rw [e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [joinC, sign_cons, cost, rest_sum, Finset.sum_neg_distrib]
  change _ = (q.c : ℤ) * (∑ p : WP q A v m, sign p.val) - _ + _
  split <;> ring

end TriangularGinzburg.DG
