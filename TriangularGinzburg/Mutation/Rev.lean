module

public import TriangularGinzburg.Mutation.Jac
public import TriangularGinzburg.DG.Reverse

/-! Reversal of words: an anti-isomorphism from the free algebra of `Q(a,b,c)` to that of
`Q(b,a,c)` carrying the Jacobian ideal of `W` to that of `Reverse.op W`.  It turns the
left-handed statements of `Mutation.Jac` into right-handed ones. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Certificate RewriteSystem Module Reverse

variable {q : ArrowCounts} {K : Type*} [Field K]

def revA : OrdArrow q → OrdArrow (swap q)
  | .x i => .y i
  | .y j => .x j
  | .z k => .z k

theorem revA_revA (a : OrdArrow q) : revA (revA a) = a := by cases a <;> rfl

theorem revA_src (a : OrdArrow q) : (revA a).src = flip a.tgt := by cases a <;> rfl
theorem revA_tgt (a : OrdArrow q) : (revA a).tgt = flip a.src := by cases a <;> rfl

def revW (w : List (OrdArrow q)) : List (OrdArrow (swap q)) := (w.map revA).reverse

theorem revW_append (w₁ w₂ : List (OrdArrow q)) : revW (w₁ ++ w₂) = revW w₂ ++ revW w₁ := by
  simp [revW]

theorem revW_revW (w : List (OrdArrow q)) : revW (revW w) = w := by
  simp [revW, List.map_reverse, List.map_map, Function.comp_def, revA_revA]

theorem revW_injective : Function.Injective (revW (q := q)) := by
  intro a b h
  have := congrArg revW h
  rwa [revW_revW, revW_revW] at this

theorem revW_length (w : List (OrdArrow q)) : (revW w).length = w.length := by simp [revW]

theorem flip_flip (u : Vertex) : flip (flip u) = u := by cases u <;> rfl

theorem valid_revW {u v : Vertex} {w : List (OrdArrow q)} :
    ValidWord q u v w → ValidWord (swap q) (flip v) (flip u) (revW w) := by
  induction w generalizing u with
  | nil => intro h; cases h; rfl
  | cons a t ih =>
    rintro ⟨ha, ht⟩
    rw [show a :: t = [a] ++ t from rfl, revW_append]
    refine validWord_append (ih ht) ⟨?_, ?_⟩
    · exact revA_src a
    · rw [revA_tgt, ha]; rfl

/-- Reversal of words, as a linear map. -/
def rv : Fr q K →ₗ[K] Fr (swap q) K := ofC ∘ₗ Finsupp.lmapDomain K K revW ∘ₗ co

theorem rv_wd (w : List (OrdArrow q)) : rv (wd (K := K) w) = wd (revW w) := by
  simp only [rv, LinearMap.coe_comp, Function.comp_apply, co_wd, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

theorem rv_single (m : FreeMonoid (OrdArrow q)) (c : K) :
    rv (MonoidAlgebra.single m c : Fr q K) = c • wd (revW m.toList) := by
  rw [single_eq_smul_wd, map_smul, rv_wd]

theorem rv_mul (x y : Fr q K) : rv (x * y) = rv y * rv x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, mul_add]
  | single m c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, add_mul]
    | single n d =>
      rw [MonoidAlgebra.single_mul_single, rv_single, rv_single, rv_single, smul_mul_smul_comm,
        ← wd_append, ← revW_append, mul_comm c d]
      rfl

theorem rv_ofC_single (w : List (OrdArrow q)) (c : K) :
    rv (ofC (Finsupp.single w c)) = c • wd (K := K) (revW w) := by
  rw [ofCoeff_single, map_smul, rv_wd]

theorem rv_rv (x : Fr q K) : rv (rv x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single m c =>
    rw [rv_single, map_smul, rv_wd, revW_revW, single_eq_smul_wd]

theorem rv_mem_Vw {u v : Vertex} {m : ℕ} {x : Fr q K} (hx : x ∈ Vw q K u v m) :
    rv x ∈ Vw (swap q) K (flip v) (flip u) m := by
  rw [Vw_span] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, ⟨hv, rfl⟩, rfl⟩ := ha
    rw [rv_wd, ← revW_length w]
    exact wd_mem_Vw (valid_revW hv)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem rv_X (i : Fin q.a) : rv (X (K := K) i) = Y (q := swap q) i := rv_wd _
theorem rv_Y (j : Fin q.b) : rv (Y (K := K) j) = X (q := swap q) j := rv_wd _
theorem rv_Z (k : Fin q.c) : rv (Z (K := K) k) = Z (q := swap q) k := rv_wd _

theorem rv_vv (W : Potential q K) (i : Fin q.a) (j : Fin q.b) :
    rv (vv W i j) = vv (op W) j i := by
  simp only [vv, map_sum, map_smul, rv_Z]
  rfl

theorem rv_cycDiffX (W : Potential q K) (i : Fin q.a) :
    rv (ofC (cycDiffX W i)) = ofC (cycDiffY (op W) i) := by
  simp only [cycDiffX, cycDiffY, cycDiffZ, map_sum, map_smul, ofCoeff_single, rv_wd, revW,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, revA, op]
  rw [Finset.sum_comm]

theorem rv_cycDiffY (W : Potential q K) (j : Fin q.b) :
    rv (ofC (cycDiffY W j)) = ofC (cycDiffX (op W) j) := by
  simp only [cycDiffX, cycDiffY, cycDiffZ, map_sum, map_smul, ofCoeff_single, rv_wd, revW,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, revA, op]
  rw [Finset.sum_comm]

theorem rv_cycDiffZ (W : Potential q K) (k : Fin q.c) :
    rv (ofC (cycDiffZ W k)) = ofC (cycDiffZ (op W) k) := by
  simp only [cycDiffX, cycDiffY, cycDiffZ, map_sum, map_smul, ofCoeff_single, rv_wd, revW,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, revA, op]
  rw [Finset.sum_comm]

theorem rv_Idl (W : Potential q K) {x : Fr q K} (hx : x ∈ Idl W) : rv x ∈ Idl (op W) := by
  rw [mem_Idl] at hx
  rw [← ofC_co x]
  generalize co x = z at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩
    · rw [ofCoeff_mulLR, rv_mul, rv_mul, rv_wd, rv_wd, rv_cycDiffX, ← mul_assoc, ← ofCoeff_mulLR]
      exact Submodule.subset_span (Or.inl (Or.inr ⟨i, _, _, rfl⟩))
    · rw [ofCoeff_mulLR, rv_mul, rv_mul, rv_wd, rv_wd, rv_cycDiffY, ← mul_assoc, ← ofCoeff_mulLR]
      exact Submodule.subset_span (Or.inl (Or.inl ⟨j, _, _, rfl⟩))
    · rw [ofCoeff_mulLR, rv_mul, rv_mul, rv_wd, rv_wd, rv_cycDiffZ, ← mul_assoc, ← ofCoeff_mulLR]
      exact Submodule.subset_span (Or.inr ⟨k, _, _, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ ha

theorem rv_Idl_iff (W : Potential q K) {x : Fr q K} : rv x ∈ Idl (op W) ↔ x ∈ Idl W := by
  refine ⟨fun h => ?_, rv_Idl W⟩
  have := rv_Idl (op W) h
  rwa [rv_rv] at this

end TriangularGinzburg.Mutation

namespace TriangularGinzburg.Mutation

open DG Certificate RewriteSystem Module Reverse

variable {q : ArrowCounts} {K : Type*} [Field K]

theorem rv_mem_Vw' {u v : Vertex} {m : ℕ} {x : Fr (swap q) K}
    (hx : x ∈ Vw (swap q) K (flip v) (flip u) m) : (rv x : Fr q K) ∈ Vw q K u v m := by
  have := rv_mem_Vw hx
  rwa [flip_flip, flip_flip] at this

/-- Right presentation at `B`: the relations ending at `B` are `∂_y W`. -/
theorem pres_right (W : Potential q K) {u : Vertex} {n : ℕ} (t : Fin q.a → Fr q K)
    (ht : ∀ i, t i ∈ Vw q K u .A (n+1)) (h : ∑ i, t i * X i ∈ Idl W) :
    ∃ r : Fin q.b → Fr q K, (∀ j, r j ∈ Vw q K u .C n) ∧
      ∀ i, t i - ∑ j, r j * vv W i j ∈ Idl W := by
  cases q
  have h' : ∑ i, Y (q := swap _) (K := K) i * rv (t i) ∈ Idl (op W) := by
    have := rv_Idl W h
    simpa only [map_sum, rv_mul, rv_X] using this
  obtain ⟨p, hp, hpI⟩ := pres_left (op W) (fun i => rv (t i)) (fun i => rv_mem_Vw (ht i)) h'
  refine ⟨fun j => rv (p j), fun j => rv_mem_Vw' (u := u) (v := .C) (hp j), fun i => ?_⟩
  have := rv_Idl (op W) (hpI i)
  simp only [map_sub, map_sum, rv_mul, rv_rv, rv_vv] at this
  exact this

theorem pres_right_zero (W : Potential q K) {u : Vertex} (t : Fin q.a → Fr q K)
    (ht : ∀ i, t i ∈ Vw q K u .A 0) (h : ∑ i, t i * X i ∈ Idl W) : ∀ i, t i = 0 := by
  cases q
  have h' : ∑ i, Y (q := swap _) (K := K) i * rv (t i) ∈ Idl (op W) := by
    have := rv_Idl W h
    simpa only [map_sum, rv_mul, rv_X] using this
  intro i
  have := congrArg rv (pres_left_zero (op W) (fun i => rv (t i)) (fun i => rv_mem_Vw (ht i)) h' i)
  rwa [rv_rv, map_zero] at this

/-- Every element ending at `B` of positive length ends with an `x`. -/
theorem stripX_reconstruct {u : Vertex} {n : ℕ} {h : Fr q K} (hh : h ∈ Vw q K u .B (n+1)) :
    ∃ t : Fin q.a → Fr q K, h = ∑ i, t i * X i ∧ ∀ i, t i ∈ Vw q K u .A n := by
  have hh' : rv h ∈ Vw _ K .B (flip u) (n+1) := rv_mem_Vw hh
  obtain ⟨e, he⟩ := stripY_reconstruct hh'
  refine ⟨fun i => rv (stripY i (rv h)), ?_, fun i => ?_⟩
  swap
  · have h1 : stripY i (rv h) ∈ Vw (swap q) K (flip .A) (flip u) n := he i
    exact rv_mem_Vw' h1
  have := congrArg rv e
  rw [rv_rv, map_sum] at this
  conv_lhs => rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rv_mul, rv_Y]

end TriangularGinzburg.Mutation
