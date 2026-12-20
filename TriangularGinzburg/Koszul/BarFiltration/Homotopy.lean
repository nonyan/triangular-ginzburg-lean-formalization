module

public import TriangularGinzburg.Koszul.BarFiltration.Module

/-! Contracting homotopy on the bar complex of the projective `P_{u₀} = quotMod W u₀ ⊥`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path Certificate Module LinearMap Submodule
open scoped DG

variable {q : ArrowCounts} {K : Type*} [Field K]

section HomotopyAndExactness

variable {W : Potential q K}

/-- Coordinate of a positive-weight element of `P_{u₀} = quotMod W u₀ ⊥` along `g : u₀ → v`. -/
def projCoord : ∀ (u₀ : Vertex) {v : Vertex}, Arrow q u₀ v →
    ModCarrier W u₀ ⊥ →ₗ[K] K
  | .A, _, .x i =>
    (LinearMap.proj i).comp ((Submodule.quotEquivOfEqBot (⊥ : Submodule K (Out1 q .A → K)) rfl).toLinearMap.comp
      ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)))
  | .A, _, .z' k =>
    (LinearMap.proj k).comp ((Submodule.quotEquivOfEqBot _ (products_bot W .A)).toLinearMap.comp
      ((LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))))
  | .A, _, .t .A =>
    (Submodule.quotEquivOfEqBot _ I3_bot).toLinearMap.comp
      ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))
  | .B, _, .y j =>
    (LinearMap.proj j).comp ((Submodule.quotEquivOfEqBot (⊥ : Submodule K (Out1 q .B → K)) rfl).toLinearMap.comp
      ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)))
  | .B, _, .x' i =>
    (LinearMap.proj i).comp ((Submodule.quotEquivOfEqBot _ (products_bot W .B)).toLinearMap.comp
      ((LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))))
  | .B, _, .t .B =>
    (Submodule.quotEquivOfEqBot _ I3_bot).toLinearMap.comp
      ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))
  | .C, _, .z k =>
    (LinearMap.proj k).comp ((Submodule.quotEquivOfEqBot (⊥ : Submodule K (Out1 q .C → K)) rfl).toLinearMap.comp
      ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)))
  | .C, _, .y' j =>
    (LinearMap.proj j).comp ((Submodule.quotEquivOfEqBot _ (products_bot W .C)).toLinearMap.comp
      ((LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))))
  | .C, _, .t .C =>
    (Submodule.quotEquivOfEqBot _ I3_bot).toLinearMap.comp
      ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))

theorem projCoord_fst (u₀ : Vertex) {v : Vertex} (g : Arrow q u₀ v) (c : K) :
    projCoord (W := W) u₀ g (c, 0, 0, 0) = 0 := by
  cases u₀ <;> cases g <;>
    simp [projCoord, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.proj_apply, LinearEquiv.coe_coe, map_zero]

open Classical in
theorem projCoord_act_fst (u₀ : Vertex) {v : Vertex} (f g : Arrow q u₀ v) (c : K) :
    projCoord (W := W) u₀ f ((quotMod W u₀ ⊥).act g (c, 0, 0, 0)) =
      if f = g then c else 0 := by
  cases u₀ <;> cases f <;> cases g
  all_goals
    simp only [projCoord, quotMod_act, actQ, mkAct01, mkAct02, mkAct03, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.proj_apply, Submodule.mkQ_apply,
      Submodule.quotEquivOfEqBot_apply_mk]
    simp [unitVec_apply, eq_comm]

theorem sum_mkAct01_unitVec (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (v : Out1 q u₀ → K) :
    ∑ i, mkAct01 W u₀ U (unitVec K i) (v i, 0, 0, 0) = (0, U.mkQ v, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [Prod.fst_sum]
  · simp only [Prod.fst_sum, Prod.snd_sum, mkAct01_apply]
    rw [← map_sum]
    conv_rhs => rw [vec_eq_sum_unitVec v]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp [Prod.snd_sum]

theorem sum_mkAct02_unitVec (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))
    (v : Out1 q u₀.next.next → K) :
    ∑ k, mkAct02 W u₀ U (unitVec K k) (v k, 0, 0, 0) = (0, 0, (products (mulOp W u₀) U).mkQ v, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [Prod.fst_sum, Prod.snd_sum, mkAct02_apply]
    rw [← map_sum]
    conv_rhs => rw [vec_eq_sum_unitVec v]
  · simp [Prod.snd_sum]

theorem sum_act_projCoord_zero (u₀ v : Vertex) :
    ∑ g : Arrow q u₀ v, (quotMod W u₀ ⊥).act g (projCoord (W := W) u₀ g 0, 0, 0, 0) = 0 := by
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [map_zero]
  exact map_zero _

theorem sum_act_projCoord (u₀ : Vertex) {v : Vertex} {r : ℕ}
    {x : ModCarrier W u₀ ⊥} (hx : x ∈ (quotMod W u₀ ⊥).grade v r) (hr : 0 < r) :
    ∑ g : Arrow q u₀ v, (quotMod W u₀ ⊥).act g (projCoord (W := W) u₀ g x, 0, 0, 0) = x := by
  have hx' := (mem_gradeQ_iff W u₀ ⊥ v r x).1 hx
  rcases x with ⟨c, m₁, m₂, m₃⟩
  obtain ⟨h0, h1, h2, h3⟩ := hx'
  have hc : c = 0 := h0 (fun h => absurd h.1 (by omega))
  subst hc
  by_cases hx0 : ((0 : K), m₁, m₂, m₃) = 0
  · rw [hx0]; exact sum_act_projCoord_zero u₀ v
  rcases r with _ | _ | _ | _ | r
  · omega
  · -- r = 1
    have hv : v = u₀.next := by
      by_contra hv
      exact hx0 (Prod.ext rfl (Prod.ext (h1 (fun h => hv h.2)) (Prod.ext (h2 (fun h => absurd h.1 (by omega)))
        (h3 (fun h => absurd h.1 (by omega))))))
    subst hv
    have e2 : m₂ = 0 := h2 (fun h => absurd h.1 (by omega))
    have e3 : m₃ = 0 := h3 (fun h => absurd h.1 (by omega))
    subst e2 e3
    obtain ⟨v₁, rfl⟩ := (⊥ : Submodule K (Out1 q u₀ → K)).mkQ_surjective m₁
    cases u₀
    · rw [sum_arrow_bij _ bij_x]
      exact sum_mkAct01_unitVec (W := W) .A ⊥ v₁
    · rw [sum_arrow_bij _ bij_y]
      exact sum_mkAct01_unitVec (W := W) .B ⊥ v₁
    · rw [sum_arrow_bij _ bij_z]
      exact sum_mkAct01_unitVec (W := W) .C ⊥ v₁
  · -- r = 2
    have hv : v = u₀.next.next := by
      by_contra hv
      exact hx0 (Prod.ext rfl (Prod.ext (h1 (fun h => absurd h.1 (by omega))) (Prod.ext (h2 (fun h => hv h.2))
        (h3 (fun h => absurd h.1 (by omega))))))
    subst hv
    have e1 : m₁ = 0 := h1 (fun h => absurd h.1 (by omega))
    have e3 : m₃ = 0 := h3 (fun h => absurd h.1 (by omega))
    subst e1 e3
    obtain ⟨v₂, rfl⟩ := (products (mulOp W u₀) ⊥).mkQ_surjective m₂
    cases u₀
    · rw [sum_arrow_bij _ bij_z']
      exact sum_mkAct02_unitVec (W := W) .A ⊥ v₂
    · rw [sum_arrow_bij _ bij_x']
      exact sum_mkAct02_unitVec (W := W) .B ⊥ v₂
    · rw [sum_arrow_bij _ bij_y']
      exact sum_mkAct02_unitVec (W := W) .C ⊥ v₂
  · -- r = 3
    have hv : v = u₀ := by
      by_contra hv
      exact hx0 (Prod.ext rfl (Prod.ext (h1 (fun h => absurd h.1 (by omega))) (Prod.ext (h2 (fun h => absurd h.1 (by omega)))
        (h3 (fun h => hv h.2)))))
    subst v
    have e1 : m₁ = 0 := h1 (fun h => absurd h.1 (by omega))
    have e2 : m₂ = 0 := h2 (fun h => absurd h.1 (by omega))
    subst e1 e2
    obtain ⟨c₃, rfl⟩ := (I3 (⊥ : Submodule K (Out1 q u₀ → K))).mkQ_surjective m₃
    rw [sum_arrow_t]
    cases u₀ <;> rfl
  · exact (hx0 (Prod.ext rfl (Prod.ext (h1 (fun h => absurd h.1 (by omega))) (Prod.ext (h2 (fun h => absurd h.1 (by omega)))
      (h3 (fun h => absurd h.1 (by omega))))))).elim


def projSplit (u₀ : Vertex) {v w : Vertex} (p : Path q v w) :
    ModCarrier W u₀ ⊥ →ₗ[K] AllBar q (ModCarrier W u₀ ⊥) w where
  toFun m := ∑ g : Arrow q u₀ v, Finsupp.single ⟨u₀, .cons g p⟩ (projCoord (W := W) u₀ g m, 0, 0, 0)
  map_add' a b := by
    simp only [map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => by
      rw [← Finsupp.single_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => by
      rw [Finsupp.smul_single]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

def projHomotopy (u₀ v₀ : Vertex) :
    AllBar q (ModCarrier W u₀ ⊥) v₀ →ₗ[K] AllBar q (ModCarrier W u₀ ⊥) v₀ :=
  Finsupp.lsum K fun t => projSplit (W := W) u₀ t.2

theorem projHomotopy_liftBar (u₀ v₀ : Vertex) {v : Vertex}
    (x : ModCarrier W u₀ ⊥) (a : Chains q K v v₀) :
    projHomotopy (W := W) u₀ v₀ (liftBar x a) =
      ∑ g : Arrow q u₀ v, liftBar (projCoord (W := W) u₀ g x, 0, 0, 0) (left g a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v v₀) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, liftBar_basis, projHomotopy, Finsupp.lsum_single, projSplit,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => by
      rw [map_smul, map_smul, left_basis, liftBar_basis]

theorem projHomotopy_liftBar_fst (u₀ v₀ : Vertex) {v : Vertex} (c : K)
    (a : Chains q K v v₀) :
    projHomotopy (W := W) u₀ v₀ (liftBar (c, 0, 0, 0) a) = 0 := by
  rw [projHomotopy_liftBar]
  apply Finset.sum_eq_zero
  intro g _
  rw [projCoord_fst]
  exact liftBar_zero _

theorem projSplit_mem (u₀ v₀ : Vertex) {v : Vertex} {p : Path q v v₀}
    {m n : ℕ} {x : ModCarrier W u₀ ⊥}
    (hl : p.pathLen = n) (hw : p.weight ≤ m)
    (hx : x ∈ (quotMod W u₀ ⊥).grade v (m - p.weight)) :
    projSplit (W := W) u₀ p x ∈ BarPiece (quotMod W u₀ ⊥) v₀ m (n + 1) := by
  rw [projSplit, LinearMap.coe_mk, AddHom.coe_mk]
  apply Submodule.sum_mem
  intro g _
  by_cases hc : projCoord (W := W) u₀ g x = 0
  · rw [hc]
    have : ((0 : K), (0 : Q1 q K u₀ ⊥), (0 : Q2 W u₀ ⊥), (0 : Q3 (⊥ : Submodule K (Out1 q u₀ → K)))) = 0 := rfl
    rw [this, Finsupp.single_zero]
    exact Submodule.zero_mem _
  · have hdeg : m - p.weight = g.cost + 1 := by
      rcases x with ⟨c, m₁, m₂, m₃⟩
      cases u₀ <;> cases g
      all_goals
        rcases hm : m - p.weight with _ | _ | _ | _ | r
        all_goals
          rw [hm] at hx
          simp only [quotMod_grade, gradeQ, Vertex.next, Arrow.cost, projCoord, LinearMap.comp_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
            show Vertex.A ≠ Vertex.B by decide, show Vertex.B ≠ Vertex.A by decide,
            show Vertex.A ≠ Vertex.C by decide, show Vertex.C ≠ Vertex.A by decide,
            show Vertex.B ≠ Vertex.C by decide, show Vertex.C ≠ Vertex.B by decide,
            ↓reduceIte, Submodule.mem_bot, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Prod.mk_eq_zero] at hx hc ⊢
          all_goals
            try (first
              | rfl
              | (simp [hx.1, hx.2.1, hx.2.2, LinearMap.comp_apply, LinearMap.fst_apply,
                  LinearMap.snd_apply, LinearMap.proj_apply, LinearEquiv.coe_coe, map_zero] at hc))
    apply single_mem_barPiece
    · simp [pathLen, hl]
    · simp [Path.weight]; omega
    · have h0 : m - (Path.cons g p).weight = 0 := by simp [Path.weight]; omega
      rw [h0]
      simp [quotMod_grade, gradeQ]

theorem projHomotopy_single (u₀ v₀ : Vertex) {v : Vertex} (p : Path q v v₀)
    (x : ModCarrier W u₀ ⊥) :
    projHomotopy (W := W) u₀ v₀ (Finsupp.single ⟨v, p⟩ x) = projSplit (W := W) u₀ p x := by
  simp [projHomotopy]

theorem projHomotopy_mem (u₀ v₀ : Vertex) {m n : ℕ}
    {z : AllBar q (ModCarrier W u₀ ⊥) v₀} (hz : z ∈ BarPiece (quotMod W u₀ ⊥) v₀ m n) :
    projHomotopy (W := W) u₀ v₀ z ∈ BarPiece (quotMod W u₀ ⊥) v₀ m (n + 1) := by
  classical
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro t ht
  have hne : z t ≠ 0 := Finsupp.mem_support_iff.mp ht
  have hc : t.2.pathLen = n ∧ t.2.weight ≤ m := by
    by_contra h; exact hne ((hz t).2 h)
  rw [projHomotopy_single]
  exact projSplit_mem u₀ v₀ hc.1 hc.2 ((hz t).1 hc)

theorem projHomotopy_dBar_add_single (u₀ v₀ : Vertex) {v : Vertex} (p : Path q v v₀)
    {r : ℕ} {x : ModCarrier W u₀ ⊥} (hx : x ∈ (quotMod W u₀ ⊥).grade v r)
    (hpos : 0 < r ∨ 0 < p.pathLen) :
    dBar (quotMod W u₀ ⊥) (projHomotopy (W := W) u₀ v₀ (Finsupp.single ⟨v, p⟩ x)) +
      projHomotopy (W := W) u₀ v₀ (dBar (quotMod W u₀ ⊥) (Finsupp.single ⟨v, p⟩ x)) =
      Finsupp.single ⟨v, p⟩ x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  rw [projHomotopy_single]
  rcases r with _ | r'
  · -- r = 0, so p.pathLen > 0
    have hl : 0 < p.pathLen := hpos.resolve_left (Nat.lt_irrefl 0)
    have hv : v = u₀ := by
      by_contra hne
      simp [quotMod_grade, gradeQ, hne] at hx
      exact hx0 hx
    subst v
    have hx' : x = (x.1, 0, 0, 0) := by
      simp only [quotMod_grade, gradeQ, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
      exact Prod.ext rfl (Prod.ext hx.1 (Prod.ext hx.2.1 hx.2.2))
    rw [hx']
    cases p with
    | nil => simp [pathLen] at hl
    | cons g p' =>
      have hsp0 : projSplit (W := W) u₀ (.cons g p') (x.1, 0, 0, 0) = 0 := by
        change ∑ f : Arrow q u₀ u₀, _ = 0
        apply Finset.sum_eq_zero; intro f _; rw [projCoord_fst]; exact Finsupp.single_zero _
      rw [hsp0, map_zero, zero_add, dBar_single_cons, map_sub, projHomotopy_liftBar_fst, sub_zero,
        projHomotopy_single]
      change ∑ f : Arrow q u₀ _, _ = _
      rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
      · rw [projCoord_act_fst, ite_eq_left rfl]
      · intro f _ hf
        rw [projCoord_act_fst, ite_eq_right hf]; exact Finsupp.single_zero _
  · -- r = r' + 1 > 0
    have hsum : ∑ g : Arrow q u₀ v, actQ W u₀ ⊥ g (projCoord (W := W) u₀ g x, 0, 0, 0) = x :=
      sum_act_projCoord u₀ hx (Nat.succ_pos r')
    have h1 : dBar (quotMod W u₀ ⊥) (projSplit (W := W) u₀ p x) =
        Finsupp.single ⟨v, p⟩ x -
          ∑ g : Arrow q u₀ v, liftBar ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)
            (dIntPath W (.cons g p)) := by
      change dBar (quotMod W u₀ ⊥) (∑ g : Arrow q u₀ v,
        Finsupp.single (⟨u₀, .cons g p⟩ : Σ w, Path q w v₀)
          ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)) = _
      rw [map_sum]
      have hterm : ∀ g : Arrow q u₀ v,
          dBar (quotMod W u₀ ⊥) (Finsupp.single (⟨u₀, .cons g p⟩ : Σ w, Path q w v₀)
            ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)) =
          Finsupp.single ⟨v, p⟩ (actQ W u₀ ⊥ g (projCoord (W := W) u₀ g x, 0, 0, 0)) -
            liftBar ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)
              (dIntPath W (.cons g p)) :=
        fun g => dBar_single_cons (quotMod W u₀ ⊥) g p (projCoord (W := W) u₀ g x, 0, 0, 0)
      rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_sub_distrib,
        ← Finsupp.single_finset_sum, hsum]
    rw [h1]
    cases p with
    | nil =>
      have hd0 : ∀ g : Arrow q u₀ v₀, dIntPath W (.cons g (.nil v₀)) = 0 := fun g => rfl
      rw [dBar_single_nil, map_zero, add_zero]
      simp only [hd0, liftBar_zero, map_zero, Finset.sum_const_zero, sub_zero]
    | cons h p' =>
      rename_i w
      rw [dBar_single_cons, map_sub, projHomotopy_liftBar, projHomotopy_single]
      have hact : projSplit (W := W) u₀ p' ((quotMod W u₀ ⊥).act h x) =
          ∑ g : Arrow q u₀ v, liftBar ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)
            (∑ f : Arrow q u₀ w, mulArrow W g h f • (basis (.cons f p') : Chains q K u₀ v₀)) := by
        change ∑ f : Arrow q u₀ w, _ = _
        have hcoord (f : Arrow q u₀ w) :
            projCoord (W := W) u₀ f ((quotMod W u₀ ⊥).act h x) =
              ∑ g : Arrow q u₀ v, mulArrow W g h f * projCoord (W := W) u₀ g x := by
          conv_lhs => rw [← hsum]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [show actQ W u₀ ⊥ h (actQ W u₀ ⊥ g (projCoord (W := W) u₀ g x, 0, 0, 0)) =
            _ from (quotMod W u₀ ⊥).act_assoc g h _, map_sum]
          rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
          · rw [map_smul, projCoord_act_fst, ite_eq_left rfl, smul_eq_mul]
          · intro f' _ hf'
            rw [map_smul, projCoord_act_fst, ite_eq_right (Ne.symm hf'), smul_zero]
        simp_rw [hcoord, map_sum, map_smul, liftBar_basis]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp_rw [Finsupp.smul_single]
        rw [← Finsupp.single_finset_sum]
        congr 1
        refine Prod.ext (by simp [Prod.fst_sum, mul_comm])
          (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
            (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) (by simp [Prod.snd_sum])))
      rw [hact]
      have hcombine : (∑ g : Arrow q u₀ v,
          liftBar ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)
            (dIntPath W (.cons g (.cons h p')))) =
          (∑ g : Arrow q u₀ v, liftBar ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)
            (∑ f : Arrow q u₀ w, mulArrow W g h f • (basis (.cons f p') : Chains q K u₀ v₀))) -
          (∑ g : Arrow q u₀ v, liftBar ((projCoord (W := W) u₀ g x, 0, 0, 0) : ModCarrier W u₀ ⊥)
            (left g (dIntPath W (.cons h p')))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => by rw [dIntPath, map_sub]
      rw [hcombine]
      abel

theorem projHomotopy_dBar_add (u₀ v₀ : Vertex) {m p : ℕ}
    (hpos : 0 < m ∨ 0 < p) {z : AllBar q (ModCarrier W u₀ ⊥) v₀}
    (hz : z ∈ BarPiece (quotMod W u₀ ⊥) v₀ m p) :
    dBar (quotMod W u₀ ⊥) (projHomotopy (W := W) u₀ v₀ z) +
      projHomotopy (W := W) u₀ v₀ (dBar (quotMod W u₀ ⊥) z) = z := by
  classical
  conv_lhs => rw [← Finsupp.sum_single z]
  conv_rhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hne : z t ≠ 0 := Finsupp.mem_support_iff.mp ht
  have hc : t.2.pathLen = p ∧ t.2.weight ≤ m := by
    by_contra h; exact hne ((hz t).2 h)
  have hrp : 0 < m - t.2.weight ∨ 0 < t.2.pathLen := by
    rcases hpos with hm | hp
    · by_cases hw : t.2.weight = 0
      · left; omega
      · right
        rcases t with ⟨v, s⟩
        cases s with
        | nil => simp [Path.weight] at hw
        | cons _ _ => simp [pathLen_cons]
    · right; omega
  exact projHomotopy_dBar_add_single u₀ v₀ t.2 ((hz t).1 hc) hrp


end HomotopyAndExactness
end TriangularGinzburg.Koszul
