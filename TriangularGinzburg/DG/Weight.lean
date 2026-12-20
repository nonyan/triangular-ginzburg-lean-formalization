module

public import TriangularGinzburg.DG.Euler

/-! Signed path counts at fixed endpoints and weight. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG

abbrev WP (q : ArrowCounts) (u v : Vertex) (m : ℕ) :=
  {p : Path q u v // p.weight = m}

instance wpFintype (q : ArrowCounts) (u v : Vertex) (m : ℕ) : Fintype (WP q u v m) :=
  ((finite_bounded q u v m).subset
    (show {p : Path q u v | p.weight = m} ⊆ _ from fun _ hp => hp.le)).fintype

def H (q : ArrowCounts) (u v : Vertex) (m : ℕ) : ℤ :=
  ∑ p : WP q u v m, (-1:ℤ)^(-p.val.degree).toNat

theorem H_zero (q : ArrowCounts) (u v : Vertex) :
    H q u v 0 = if u = v then 1 else 0 := by
  unfold H
  split
  · subst v
    let : Unique (WP q u u 0) :=
      { default := ⟨.nil u, rfl⟩
        uniq := by
          rintro ⟨p,hp⟩
          cases p with
          | nil => rfl
          | cons => rw [Path.weight] at hp; omega }
    rw [Fintype.sum_unique]
    exact pow_zero _
  · rename_i huv
    have : IsEmpty (WP q u v 0) := by
      constructor
      rintro ⟨p,hp⟩
      cases p with
      | nil => exact huv rfl
      | cons => rw [Path.weight] at hp; omega
    exact Fintype.sum_empty _

theorem H_euler (q : ArrowCounts) (u v : Vertex) (m : ℕ) :
    H q u v m = ∑ n ∈ Finset.range (m+1), (-1:ℤ)^n *
      (Nat.card (PathIndex q u v m (-(n:ℤ))) : ℤ) := by
  let deg : WP q u v m → Fin (m+1) := fun p =>
    ⟨(-p.val.degree).toNat, by
      have := weight_degree_bound p.val
      have := p.property
      omega⟩
  unfold H
  rw [← Fintype.sum_fiberwise deg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  let e : {p : WP q u v m // deg p = n} ≃ PathIndex q u v m (-(n.val:ℤ)) :=
    (Equiv.subtypeEquivRight (q := fun p : WP q u v m => p.val.degree = -(n.val:ℤ))
      (fun p => by
        rw [Fin.ext_iff]
        have := p.val.degree_nonpos
        change (-p.val.degree).toNat = n.val ↔ _
        omega)).trans (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun p : Path q u v => p.weight = m) (fun p => p.degree = -(n.val : ℤ)))
  calc
    _ = ∑ _p : {p : WP q u v m // deg p = n}, (-1:ℤ)^n.val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact congrArg (fun k : ℕ => (-1:ℤ)^k) (congrArg Fin.val p.property)
    _ = _ := by
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_comm]

variable {q : ArrowCounts} {K : Type*} [Field K] {W : Potential q K}

theorem H_eq_finrank (h : GinzburgRegular W) (u v : Vertex) (m : ℕ) :
    H q u v m = (Module.finrank K (H0corner K W u v m) : ℤ) :=
  (H_euler q u v m).trans (euler_eq_finrank h u v m)

theorem H_nonneg (h : GinzburgRegular W) (u v : Vertex) (m : ℕ) :
    0 ≤ H q u v m := by
  rw [H_euler]
  exact euler_nonneg h u v m

end TriangularGinzburg.DG
