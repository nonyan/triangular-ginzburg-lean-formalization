module

public import TriangularGinzburg.Koszul.BarComplex
public import TriangularGinzburg.Koszul.Colon
public import TriangularGinzburg.Certificate.Coordinate
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Propositions 5.1–5.2: from a finite Koszul filtration on the finite multiplication
table `F = E^op` to `GinzburgRegular W` via the bar complex and transpose duality. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path Certificate Module LinearMap Submodule
open scoped DG

variable {q : ArrowCounts} {K : Type*} [Field K]

abbrev _root_.TriangularGinzburg.DG.Vertex.next : Vertex → Vertex
  | .A => .B
  | .B => .C
  | .C => .A

abbrev Out1 (q : ArrowCounts) : Vertex → Type
  | .A => Fin q.a
  | .B => Fin q.b
  | .C => Fin q.c

instance out1Fintype (q : ArrowCounts) : (u : Vertex) → Fintype (Out1 q u)
  | .A => inferInstance
  | .B => inferInstance
  | .C => inferInstance

instance out1DecEq (q : ArrowCounts) : (u : Vertex) → DecidableEq (Out1 q u)
  | .A => inferInstance
  | .B => inferInstance
  | .C => inferInstance

/-- Degree `1 × 1 → 2` multiplication in `F = E^op`, indexed cyclically by starting vertex. -/
def mulOp (W : Potential q K) :
    ∀ u : Vertex, (Out1 q u → K) →ₗ[K] (Out1 q u.next → K) →ₗ[K] (Out1 q u.next.next → K)
  | .A => contract W
  | .B => contract (fun j k i => W i j k)
  | .C => contract (fun k i j => W i j k)

/-- Same multiplication at `u.next`, returning directly in `Out1 q u → K` without vertex casts. -/
def mulOpNext (W : Potential q K) :
    ∀ u : Vertex, (Out1 q u.next → K) →ₗ[K] (Out1 q u.next.next → K) →ₗ[K] (Out1 q u → K)
  | .A => contract (fun j k i => W i j k)
  | .B => contract (fun k i j => W i j k)
  | .C => contract W

/-- Dot product evaluation `v ↦ ∑ i, a i * v i`. -/
def dotWith {I : Type*} [Fintype I] (a : I → K) : (I → K) →ₗ[K] K where
  toFun v := ∑ i, a i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem dotWith_unitVec {I : Type*} [Fintype I] [DecidableEq I] (a : I → K) (i : I) :
    dotWith a (unitVec K i) = a i := by
  simp [dotWith, mul_ite]

theorem contract_apply {X Y Z : Type*} [Fintype X] [Fintype Y]
    (T : X → Y → Z → K) (x : X → K) (y : Y → K) (z : Z) :
    contract T x y z = ∑ i, ∑ j, x i * y j * T i j z := rfl

theorem dotWith_mulOp_unitVec (W : Potential q K) (u : Vertex)
    (a : Out1 q u → K) (v : Out1 q u.next → K) (k : Out1 q u.next.next) :
    dotWith a (mulOpNext W u v (unitVec K k)) = mulOp W u a v k := by
  cases u
  · have h1 : ∀ i, ((contract (K := K) (fun j k i => W i j k) v) (unitVec K k) i) =
        ∑ x, v x * W i x k := fun _ => by
      simp only [contract, unitVec, Pi.single, Function.update, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun x _ => ?_
      erw [Finset.sum_eq_single k (fun _ _ hb => by erw [dite_eq_right hb]; erw [Pi.zero_apply, mul_zero, zero_mul]) (fun hk => absurd (Finset.mem_univ k) hk)]
      erw [dite_eq_left rfl]; simp
    have h2 : mulOp W .A a v k = ∑ x, ∑ y, a x * (v y * W x y k) := by simp [mulOp, contract, mul_assoc]
    erw [h2]; dsimp only [dotWith, mulOpNext, DG.Vertex.next, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [h1 i, Finset.mul_sum]
  · have h1 : ∀ i, ((contract (K := K) (fun k i j => W i j k) v) (unitVec K k) i) =
        ∑ x, v x * W k i x := fun _ => by
      simp only [contract, unitVec, Pi.single, Function.update, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun x _ => ?_
      erw [Finset.sum_eq_single k (fun _ _ hb => by erw [dite_eq_right hb]; erw [Pi.zero_apply, mul_zero, zero_mul]) (fun hk => absurd (Finset.mem_univ k) hk)]
      erw [dite_eq_left rfl]; simp
    have h2 : mulOp W .B a v k = ∑ x, ∑ y, a x * (v y * W k x y) := by simp [mulOp, contract, mul_assoc]
    erw [h2]; dsimp only [dotWith, mulOpNext, DG.Vertex.next, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [h1 i, Finset.mul_sum]
  · have h1 : ∀ i, ((contract (K := K) W v) (unitVec K k) i) =
        ∑ x, v x * W x k i := fun _ => by
      simp only [contract, unitVec, Pi.single, Function.update, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun x _ => ?_
      erw [Finset.sum_eq_single k (fun _ _ hb => by erw [dite_eq_right hb]; erw [Pi.zero_apply, mul_zero, zero_mul]) (fun hk => absurd (Finset.mem_univ k) hk)]
      erw [dite_eq_left rfl]; simp
    have h2 : mulOp W .C a v k = ∑ x, ∑ y, a x * (v y * W y k x) := by simp [mulOp, contract, mul_assoc]
    erw [h2]; dsimp only [dotWith, mulOpNext, DG.Vertex.next, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [h1 i, Finset.mul_sum]

/-- Hypotheses of Proposition 5.2 over a field `K`. -/
structure KoszulFiltration (W : Potential q K) where
  pos : q.Positive
  fam : (u : Vertex) → Set (Submodule K (Out1 q u → K))
  bot_mem : ∀ u, ⊥ ∈ fam u
  top_mem : ∀ u, ⊤ ∈ fam u
  gen : ∀ u, products (mulOp W u) ⊤ = ⊤
  step : ∀ u (U : Submodule K (Out1 q u → K)), U ∈ fam u → U ≠ ⊥ →
    ∃ J ∈ fam u, ∃ a : Out1 q u → K, ∃ C ∈ fam u.next,
      a ≠ 0 ∧ U = J ⊔ K ∙ a ∧ Disjoint J (K ∙ a) ∧ C ≠ ⊥ ∧
      C = (products (mulOp W u) J).comap (mulOp W u a) ∧
      products (mulOpNext W u) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤

section ModuleConstruction

variable (W : Potential q K) (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))

abbrev Q1 (q : ArrowCounts) (K : Type*) [Field K] (u₀ : Vertex)
    (U : Submodule K (Out1 q u₀ → K)) :=
  (Out1 q u₀ → K) ⧸ U

abbrev Q2 (W : Potential q K) (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) :=
  (Out1 q u₀.next.next → K) ⧸ products (mulOp W u₀) U

def I3 {q : ArrowCounts} {K : Type*} [Field K] {u₀ : Vertex}
    (U : Submodule K (Out1 q u₀ → K)) : Submodule K K :=
  if U = ⊥ then ⊥ else ⊤

theorem I3_bot {q : ArrowCounts} {K : Type*} [Field K] {u₀ : Vertex} :
    I3 (⊥ : Submodule K (Out1 q u₀ → K)) = ⊥ :=
  if_pos rfl

abbrev Q3 {q : ArrowCounts} {K : Type*} [Field K] {u₀ : Vertex}
    (U : Submodule K (Out1 q u₀ → K)) :=
  K ⧸ I3 U

abbrev ModCarrier (W : Potential q K) (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) :=
  K × Q1 q K u₀ U × Q2 W u₀ U × Q3 U

theorem products_bot (u : Vertex) :
    products (mulOp W u) (⊥ : Submodule K (Out1 q u → K)) = ⊥ := by
  rw [eq_bot_iff]
  apply span_le.mpr
  rintro _ ⟨x, hx, y, rfl⟩
  rw [(Submodule.mem_bot K).mp hx, map_zero, LinearMap.zero_apply]
  exact (Submodule.mem_bot K).mpr rfl

def mulRightQ1 (j : Out1 q u₀.next) : Q1 q K u₀ U →ₗ[K] Q2 W u₀ U :=
  Submodule.liftQ U
    ((products (mulOp W u₀) U).mkQ.comp ((mulOp W u₀).flip (unitVec K j)))
    (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact subset_span ⟨x, hx, unitVec K j, rfl⟩)

def evalQ1 (i : Out1 q u₀) : Q1 q K u₀ U →ₗ[K] Q3 U :=
  Submodule.liftQ U ((I3 U).mkQ.comp (LinearMap.proj i)) (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    unfold I3
    split_ifs with h
    · rw [h, mem_bot] at hx; simp [hx]
    · trivial)

def evalQ2 (k : Out1 q u₀.next.next) : Q2 W u₀ U →ₗ[K] Q3 U :=
  Submodule.liftQ (products (mulOp W u₀) U) ((I3 U).mkQ.comp (LinearMap.proj k)) (by
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    unfold I3
    split_ifs with h
    · rw [h, products_bot, mem_bot] at hy; simp [hy]
    · trivial)

def mkAct01 (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (v : Out1 q u₀ → K) :
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U where
  toFun m := (0, U.mkQ (m.1 • v), 0, 0)
  map_add' a b := Prod.ext (by simp)
    (Prod.ext (by simp [Prod.fst_add, add_smul]) (Prod.ext (by simp) (by simp)))
  map_smul' c a := Prod.ext (by simp)
    (Prod.ext (by simp [Prod.smul_fst, smul_eq_mul, mul_smul]) (Prod.ext (by simp) (by simp)))

@[simp] theorem mkAct01_apply (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (v : Out1 q u₀ → K)
    (m : ModCarrier W u₀ U) :
    mkAct01 (W := W) u₀ U v m = (0, U.mkQ (m.1 • v), 0, 0) := rfl

def mkAct12 (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (f : Q1 q K u₀ U →ₗ[K] Q2 W u₀ U) :
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U where
  toFun m := (0, 0, f m.2.1, 0)
  map_add' a b := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  map_smul' c a := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

@[simp] theorem mkAct12_apply (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))
    (f : Q1 q K u₀ U →ₗ[K] Q2 W u₀ U) (m : ModCarrier W u₀ U) :
    mkAct12 (W := W) u₀ U f m = (0, 0, f m.2.1, 0) := rfl

def mkAct23 (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (f : Q2 W u₀ U →ₗ[K] Q3 U) :
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U where
  toFun m := (0, 0, 0, f m.2.2.1)
  map_add' a b := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  map_smul' c a := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

@[simp] theorem mkAct23_apply (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))
    (f : Q2 W u₀ U →ₗ[K] Q3 U) (m : ModCarrier W u₀ U) :
    mkAct23 (W := W) u₀ U f m = (0, 0, 0, f m.2.2.1) := rfl

def mkAct02 (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (v : Out1 q u₀.next.next → K) :
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U where
  toFun m := (0, 0, (products (mulOp W u₀) U).mkQ (m.1 • v), 0)
  map_add' a b := Prod.ext (by simp) (Prod.ext (by simp)
    (Prod.ext (by simp [Prod.fst_add, add_smul]) (by simp)))
  map_smul' c a := Prod.ext (by simp) (Prod.ext (by simp)
    (Prod.ext (by simp [Prod.smul_fst, smul_eq_mul, mul_smul]) (by simp)))

@[simp] theorem mkAct02_apply (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))
    (v : Out1 q u₀.next.next → K) (m : ModCarrier W u₀ U) :
    mkAct02 (W := W) u₀ U v m = (0, 0, (products (mulOp W u₀) U).mkQ (m.1 • v), 0) := rfl

def mkAct13 (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) (f : Q1 q K u₀ U →ₗ[K] Q3 U) :
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U where
  toFun m := (0, 0, 0, f m.2.1)
  map_add' a b := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  map_smul' c a := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

@[simp] theorem mkAct13_apply (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))
    (f : Q1 q K u₀ U →ₗ[K] Q3 U) (m : ModCarrier W u₀ U) :
    mkAct13 (W := W) u₀ U f m = (0, 0, 0, f m.2.1) := rfl

def mkAct03 (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) :
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U where
  toFun m := (0, 0, 0, (I3 U).mkQ m.1)
  map_add' a b := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  map_smul' c a := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
    (by rw [Prod.smul_fst, map_smul]; rfl)))

@[simp] theorem mkAct03_apply (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))
    (m : ModCarrier W u₀ U) :
    mkAct03 (W := W) u₀ U m = (0, 0, 0, (I3 U).mkQ m.1) := rfl

def actQ : ∀ (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K)) {v w : Vertex}, Arrow q v w →
    ModCarrier W u₀ U →ₗ[K] ModCarrier W u₀ U
  | .A, U, _, _, .x i => mkAct01 (W := W) .A U (unitVec K i)
  | .A, U, _, _, .y j => mkAct12 (W := W) .A U (mulRightQ1 W .A U j)
  | .A, U, _, _, .z k => mkAct23 (W := W) .A U (evalQ2 W .A U k)
  | .A, U, _, _, .z' k => mkAct02 (W := W) .A U (unitVec K k)
  | .A, U, _, _, .x' i => mkAct13 (W := W) .A U (evalQ1 .A U i)
  | .A, _, _, _, .y' _ => 0
  | .A, U, _, _, .t .A => mkAct03 (W := W) .A U
  | .A, _, _, _, .t .B => 0
  | .A, _, _, _, .t .C => 0
  | .B, U, _, _, .y j => mkAct01 (W := W) .B U (unitVec K j)
  | .B, U, _, _, .z k => mkAct12 (W := W) .B U (mulRightQ1 W .B U k)
  | .B, U, _, _, .x i => mkAct23 (W := W) .B U (evalQ2 W .B U i)
  | .B, U, _, _, .x' i => mkAct02 (W := W) .B U (unitVec K i)
  | .B, U, _, _, .y' j => mkAct13 (W := W) .B U (evalQ1 .B U j)
  | .B, _, _, _, .z' _ => 0
  | .B, U, _, _, .t .B => mkAct03 (W := W) .B U
  | .B, _, _, _, .t .A => 0
  | .B, _, _, _, .t .C => 0
  | .C, U, _, _, .z k => mkAct01 (W := W) .C U (unitVec K k)
  | .C, U, _, _, .x i => mkAct12 (W := W) .C U (mulRightQ1 W .C U i)
  | .C, U, _, _, .y j => mkAct23 (W := W) .C U (evalQ2 W .C U j)
  | .C, U, _, _, .y' j => mkAct02 (W := W) .C U (unitVec K j)
  | .C, U, _, _, .z' k => mkAct13 (W := W) .C U (evalQ1 .C U k)
  | .C, _, _, _, .x' _ => 0
  | .C, U, _, _, .t .C => mkAct03 (W := W) .C U
  | .C, _, _, _, .t .A => 0
  | .C, _, _, _, .t .B => 0

def gradeQ (v : Vertex) : ℕ → Submodule K (ModCarrier W u₀ U)
  | 0 => if v = u₀ then
      { carrier := {m | m.2.1 = 0 ∧ m.2.2.1 = 0 ∧ m.2.2.2 = 0}
        zero_mem' := ⟨rfl, rfl, rfl⟩
        add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
        smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ } else ⊥
  | 1 => if v = u₀.next then
      { carrier := {m | m.1 = 0 ∧ m.2.2.1 = 0 ∧ m.2.2.2 = 0}
        zero_mem' := ⟨rfl, rfl, rfl⟩
        add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
        smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ } else ⊥
  | 2 => if v = u₀.next.next then
      { carrier := {m | m.1 = 0 ∧ m.2.1 = 0 ∧ m.2.2.2 = 0}
        zero_mem' := ⟨rfl, rfl, rfl⟩
        add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
        smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ } else ⊥
  | 3 => if v = u₀ then
      { carrier := {m | m.1 = 0 ∧ m.2.1 = 0 ∧ m.2.2.1 = 0}
        zero_mem' := ⟨rfl, rfl, rfl⟩
        add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
        smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ } else ⊥
  | _ + 4 => ⊥

theorem contract_unit_unit {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (T : X → Y → Z → K) (i : X) (j : Y) :
    contract T (unitVec K i) (unitVec K j) = ∑ k : Z, T i j k • unitVec K k := by
  funext k
  simp [contract_unit, unitVec_apply, ite_mul, Finset.sum_apply]

theorem contract_x_unit {X Y Z : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (T : X → Y → Z → K) (x : X → K) (j : Y) (k : Z) :
    contract T x (unitVec K j) k = ∑ i : X, T i j k * x i := by
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, unitVec_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

end ModuleConstruction

end TriangularGinzburg.Koszul
