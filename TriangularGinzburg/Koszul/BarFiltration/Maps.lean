module

public import TriangularGinzburg.Koszul.BarFiltration.Homotopy

/-! Projection and left multiplication maps between the quotient modules `P_{u₀}/I(U)`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path Certificate Module LinearMap Submodule
open scoped DG

variable {q : ArrowCounts} {K : Type*} [Field K]

section Maps

variable {W : Potential q K}

/-- Canonical quotient map `P_{u₀} / I(J) → P_{u₀} / I(U)` when `J ≤ U`. -/
def projMap (u₀ : Vertex) {J U : Submodule K (Out1 q u₀ → K)} (hle : J ≤ U) :
    ModCarrier W u₀ J →ₗ[K] ModCarrier W u₀ U where
  toFun m :=
    (m.1,
     Submodule.mapQ J U LinearMap.id hle m.2.1,
     Submodule.mapQ (products (mulOp W u₀) J) (products (mulOp W u₀) U) LinearMap.id
       (by
         apply span_le.mpr
         rintro _ ⟨x, hx, y, rfl⟩
         exact subset_span ⟨x, hle hx, y, rfl⟩) m.2.2.1,
     Submodule.mapQ (I3 J) (I3 U) LinearMap.id
       (by
         by_cases hJ : J = ⊥ <;> by_cases hU : U = ⊥ <;> simp [I3, hJ, hU]
         exact (hJ (le_bot_iff.mp (hU ▸ hle))).elim) m.2.2.2)
  map_add' _ _ := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  map_smul' _ _ := Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

@[simp] theorem mapQ_mkQ {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M) (q' : Submodule K N) (f : M →ₗ[K] N) (h : p ≤ q'.comap f) (x : M) :
    p.mapQ q' f h (p.mkQ x) = q'.mkQ (f x) := rfl

@[simp] theorem liftQ_mkQ {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M) (f : M →ₗ[K] N) (h : p ≤ LinearMap.ker f) (x : M) :
    p.liftQ f h (p.mkQ x) = f x := rfl

theorem projMap_act (u₀ : Vertex) {J U : Submodule K (Out1 q u₀ → K)} (hle : J ≤ U)
    {v w : Vertex} (g : Arrow q v w) (m : ModCarrier W u₀ J) :
    projMap (W := W) u₀ hle ((quotMod W u₀ J).act g m) =
      (quotMod W u₀ U).act g (projMap (W := W) u₀ hle m) := by
  rcases m with ⟨c, m₁, m₂, m₃⟩
  obtain ⟨v₁, rfl⟩ := J.mkQ_surjective m₁
  obtain ⟨v₂, rfl⟩ := (products (mulOp W u₀) J).mkQ_surjective m₂
  obtain ⟨v₃, rfl⟩ := (I3 J).mkQ_surjective m₃
  cases u₀ <;> cases g
  all_goals try cases v
  all_goals
    simp [projMap, actQ, mulRightQ1, evalQ1, evalQ2,
      Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.liftQ_apply]
    try rfl

theorem projMap_grade (u₀ : Vertex) {J U : Submodule K (Out1 q u₀ → K)} (hle : J ≤ U)
    (v : Vertex) (r : ℕ) {m : ModCarrier W u₀ J} (hm : m ∈ (quotMod W u₀ J).grade v r) :
    projMap (W := W) u₀ hle m ∈ (quotMod W u₀ U).grade v r := by
  rcases r with _ | _ | _ | _ | r <;>
    simp only [quotMod_grade, gradeQ] at hm ⊢
  · split_ifs at hm ⊢
    · exact ⟨by simp [projMap, hm.1], by simp [projMap, hm.2.1], by simp [projMap, hm.2.2]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · split_ifs at hm ⊢
    · exact ⟨by simp [projMap, hm.1], by simp [projMap, hm.2.1], by simp [projMap, hm.2.2]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · split_ifs at hm ⊢
    · exact ⟨by simp [projMap, hm.1], by simp [projMap, hm.2.1], by simp [projMap, hm.2.2]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · split_ifs at hm ⊢
    · exact ⟨by simp [projMap, hm.1], by simp [projMap, hm.2.1], by simp [projMap, hm.2.2]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _

theorem projMap_surj_grade (u₀ : Vertex) {J U : Submodule K (Out1 q u₀ → K)} (hle : J ≤ U)
    (v : Vertex) (r : ℕ) {y : ModCarrier W u₀ U} (hy : y ∈ (quotMod W u₀ U).grade v r) :
    ∃ x ∈ (quotMod W u₀ J).grade v r, projMap (W := W) u₀ hle x = y := by
  rcases y with ⟨c, m₁, m₂, m₃⟩
  obtain ⟨v₁, rfl⟩ := U.mkQ_surjective m₁
  obtain ⟨v₂, rfl⟩ := (products (mulOp W u₀) U).mkQ_surjective m₂
  obtain ⟨v₃, rfl⟩ := (I3 U).mkQ_surjective m₃
  rcases r with _ | _ | _ | _ | r
  · by_cases hv : v = u₀
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨(c, 0, 0, 0), ⟨rfl, rfl, rfl⟩,
        by simp [projMap, hy.1, hy.2.1, hy.2.2]⟩
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hy ⊢
      exact ⟨0, rfl, by rw [map_zero, hy]⟩
  · by_cases hv : v = u₀.next
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨(0, J.mkQ v₁, 0, 0), ⟨rfl, rfl, rfl⟩,
        by simp [projMap, hy.1, hy.2.1, hy.2.2]⟩
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hy ⊢
      exact ⟨0, rfl, by rw [map_zero, hy]⟩
  · by_cases hv : v = u₀.next.next
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨(0, 0, (products (mulOp W u₀) J).mkQ v₂, 0), ⟨rfl, rfl, rfl⟩,
        by simp [projMap, hy.1, hy.2.1, hy.2.2] <;> rfl⟩
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hy ⊢
      exact ⟨0, rfl, by rw [map_zero, hy]⟩
  · by_cases hv : v = u₀
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨(0, 0, 0, (I3 J).mkQ v₃), ⟨rfl, rfl, rfl⟩,
        by
          refine Prod.ext hy.1.symm (Prod.ext hy.2.1.symm (Prod.ext hy.2.2.symm ?_))
          rfl⟩
    · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hy ⊢
      exact ⟨0, rfl, by rw [map_zero, hy]⟩
  · simp only [quotMod_grade, gradeQ, Submodule.mem_bot] at hy ⊢
    exact ⟨0, rfl, by rw [map_zero, hy]⟩

/-- Definitional identification `Q2 W u₀.next C ≃ₗ (Out1 q u₀ → K) ⧸ products (mulOpNext W u₀) C`. -/
def q2NextEquiv (u₀ : Vertex) (C : Submodule K (Out1 q u₀.next → K)) :
    Q2 W u₀.next C ≃ₗ[K] ((Out1 q u₀ → K) ⧸ products (mulOpNext W u₀) C) :=
  match u₀, C with
  | .A, _ => LinearEquiv.refl K _
  | .B, _ => LinearEquiv.refl K _
  | .C, _ => LinearEquiv.refl K _

/-- The degree `2 → 3` component of left multiplication by `a`. -/
def dotQ (u₀ : Vertex) {J : Submodule K (Out1 q u₀ → K)}
    (a : Out1 q u₀ → K) {C : Submodule K (Out1 q u₀.next → K)}
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤) :
    Q2 W u₀.next C →ₗ[K] Q3 J :=
  (Submodule.liftQ (products (mulOpNext W u₀) C) ((I3 J).mkQ.comp (dotWith a)) (by
       intro w hw
       rw [hC2] at hw
       rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero]
       unfold I3
       split_ifs at hw ⊢ with hJ
       · rw [mem_bot]; exact hw
       · trivial)).comp (q2NextEquiv (W := W) u₀ C).toLinearMap

theorem dotQ_symm_mk (u₀ : Vertex) {J : Submodule K (Out1 q u₀ → K)}
    (a : Out1 q u₀ → K) {C : Submodule K (Out1 q u₀.next → K)}
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (w : Out1 q u₀ → K) :
    dotQ (W := W) u₀ a hC2 ((q2NextEquiv (W := W) u₀ C).symm (Submodule.Quotient.mk w)) =
      (I3 J).mkQ (dotWith a w) := by
  simp only [dotQ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem dotQ_mk_A {J : Submodule K (Out1 q .A → K)} (a : Out1 q .A → K)
    {C : Submodule K (Out1 q .B → K)}
    (hC2 : products (mulOpNext W .A) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (v : Out1 q .A → K) :
    dotQ (W := W) .A a hC2 (Submodule.Quotient.mk (p := products (mulOp W .B) C) v) =
      (I3 J).mkQ (dotWith a v) := rfl

@[simp] theorem dotQ_mk_B {J : Submodule K (Out1 q .B → K)} (a : Out1 q .B → K)
    {C : Submodule K (Out1 q .C → K)}
    (hC2 : products (mulOpNext W .B) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (v : Out1 q .B → K) :
    dotQ (W := W) .B a hC2 (Submodule.Quotient.mk (p := products (mulOp W .C) C) v) =
      (I3 J).mkQ (dotWith a v) := rfl

@[simp] theorem dotQ_mk_C {J : Submodule K (Out1 q .C → K)} (a : Out1 q .C → K)
    {C : Submodule K (Out1 q .A → K)}
    (hC2 : products (mulOpNext W .C) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (v : Out1 q .C → K) :
    dotQ (W := W) .C a hC2 (Submodule.Quotient.mk (p := products (mulOp W .A) C) v) =
      (I3 J).mkQ (dotWith a v) := rfl

theorem dotWith_mulOp_A (a : Out1 q .A → K) (v : Out1 q .B → K) (k : Out1 q .C) :
    dotWith a (mulOp W .B v (unitVec K k)) = mulOp W .A a v k :=
  dotWith_mulOp_unitVec W .A a v k

theorem dotWith_mulOp_B (a : Out1 q .B → K) (v : Out1 q .C → K) (k : Out1 q .A) :
    dotWith a (mulOp W .C v (unitVec K k)) = mulOp W .B a v k :=
  dotWith_mulOp_unitVec W .B a v k

theorem dotWith_mulOp_C (a : Out1 q .C → K) (v : Out1 q .A → K) (k : Out1 q .B) :
    dotWith a (mulOp W .A v (unitVec K k)) = mulOp W .C a v k :=
  dotWith_mulOp_unitVec W .C a v k

/-- Left multiplication by `a : Out1 q u₀ → K` from `P_{u₀.next} / I(C)` to `P_{u₀} / I(J)`
(shifting weight by `+1`). -/
def leftMulMap (u₀ : Vertex) {J : Submodule K (Out1 q u₀ → K)}
    (a : Out1 q u₀ → K) {C : Submodule K (Out1 q u₀.next → K)}
    (hC1 : C = (products (mulOp W u₀) J).comap (mulOp W u₀ a))
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤) :
    ModCarrier W u₀.next C →ₗ[K] ModCarrier W u₀ J where
  toFun m :=
    (0,
     J.mkQ (m.1 • a),
     Submodule.liftQ C ((products (mulOp W u₀) J).mkQ.comp (mulOp W u₀ a)) (by
       intro v hv
       rw [hC1] at hv
       simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hv) m.2.1,
     dotQ (W := W) u₀ a hC2 m.2.2.1)
  map_add' _ _ := Prod.ext (by simp) (Prod.ext (by simp [add_smul]) (Prod.ext (by simp) (by simp)))
  map_smul' _ _ := Prod.ext (by simp) (Prod.ext (by simp [mul_smul]) (Prod.ext (by simp) (by simp)))

theorem leftMulMap_act (u₀ : Vertex) {J : Submodule K (Out1 q u₀ → K)}
    (a : Out1 q u₀ → K) {C : Submodule K (Out1 q u₀.next → K)}
    (hC1 : C = (products (mulOp W u₀) J).comap (mulOp W u₀ a))
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    {v w : Vertex} (g : Arrow q v w) (m : ModCarrier W u₀.next C) :
    leftMulMap (W := W) u₀ a hC1 hC2 ((quotMod W u₀.next C).act g m) =
      (quotMod W u₀ J).act g (leftMulMap (W := W) u₀ a hC1 hC2 m) := by
  rcases m with ⟨c, m₁, m₂, m₃⟩
  obtain ⟨v₁, rfl⟩ := C.mkQ_surjective m₁
  obtain ⟨v₂, hv₂⟩ := (products (mulOpNext W u₀) C).mkQ_surjective (q2NextEquiv (W := W) u₀ C m₂)
  have hm₂ : m₂ = (q2NextEquiv (W := W) u₀ C).symm ((products (mulOpNext W u₀) C).mkQ v₂) :=
    (LinearEquiv.eq_symm_apply _).mpr hv₂.symm
  subst hm₂
  cases u₀ <;> cases g
  all_goals try cases v
  all_goals
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [leftMulMap, q2NextEquiv, quotMod_act, actQ, mkAct01, mkAct12, mkAct23, mkAct02,
      mkAct13, mkAct03, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Prod.fst_zero,
      Prod.snd_zero, LinearEquiv.refl_symm, LinearEquiv.refl_apply, LinearEquiv.coe_coe,
      LinearEquiv.refl_toLinearMap, LinearMap.comp_id, LinearMap.comp_apply, mulRightQ1, evalQ1,
      evalQ2, Submodule.mkQ_apply, Submodule.liftQ_apply, map_zero, zero_smul, smul_zero,
      LinearMap.flip_apply, LinearMap.proj_apply, Submodule.Quotient.mk_zero, map_smul,
      LinearMap.smul_apply, dotQ_mk_A, dotQ_mk_B, dotQ_mk_C, dotWith_mulOp_A, dotWith_mulOp_B,
      dotWith_mulOp_C, dotWith_unitVec, Pi.smul_apply, smul_eq_mul]
  all_goals (try first | rw [dotQ_mk_A] | rw [dotQ_mk_B] | rw [dotQ_mk_C])
  all_goals (try first | rw [dotWith_mulOp_A] | rw [dotWith_mulOp_B] | rw [dotWith_mulOp_C] | rw [dotWith_unitVec])
  all_goals rfl

theorem leftMulMap_grade (u₀ : Vertex) {J : Submodule K (Out1 q u₀ → K)}
    (a : Out1 q u₀ → K) {C : Submodule K (Out1 q u₀.next → K)}
    (hC1 : C = (products (mulOp W u₀) J).comap (mulOp W u₀ a))
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (v : Vertex) (r : ℕ) {m : ModCarrier W u₀.next C}
    (hm : m ∈ (quotMod W u₀.next C).grade v r) :
    leftMulMap (W := W) u₀ a hC1 hC2 m ∈ (quotMod W u₀ J).grade v (r + 1) := by
  have h3 : u₀.next.next.next = u₀ := by cases u₀ <;> rfl
  rcases r with _ | _ | _ | _ | r <;>
    simp only [quotMod_grade, gradeQ, h3] at hm ⊢
  · split_ifs at hm ⊢
    · exact ⟨rfl, by simp [leftMulMap, hm.1], by simp [leftMulMap, hm.2.1]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · split_ifs at hm ⊢
    · exact ⟨rfl, by simp [leftMulMap, hm.1], by simp [leftMulMap, hm.2.1]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · split_ifs at hm ⊢
    · exact ⟨rfl, by simp [leftMulMap, hm.1], by simp [leftMulMap, hm.2.1]⟩
    · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _
  · by_cases hv : v = u₀.next
    · simp only [hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq] at hm
      simp [leftMulMap, hm.1, hm.2.1, hm.2.2]
    · simp only [hv, ↓reduceIte, Submodule.mem_bot] at hm
      rw [hm, map_zero]; exact Submodule.zero_mem _
  · rw [show m = 0 from hm, map_zero]; exact Submodule.zero_mem _

theorem smul_mem_of_disjoint {V : Type*} [AddCommGroup V] [Module K V]
    {J : Submodule K V} {a : V} (ha0 : a ≠ 0) (hdisj : Disjoint J (K ∙ a)) {c : K}
    (hc : c • a ∈ J) : c = 0 := by
  by_contra hc0
  have haJ : a ∈ J := by
    have := J.smul_mem c⁻¹ hc
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  exact ha0 (Submodule.disjoint_def.mp hdisj a haJ (mem_span_singleton_self a))

theorem dotWith_surj {I : Type*} [Fintype I] [DecidableEq I] {a : I → K}
    (ha0 : a ≠ 0) (d : K) : ∃ w : I → K, dotWith a w = d := by
  have hex : ∃ i, a i ≠ 0 := by
    by_contra h
    push_neg at h
    exact ha0 (funext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨(d * (a i)⁻¹) • unitVec K i, ?_⟩
  rw [map_smul, dotWith_unitVec, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi, mul_one]

theorem leftMulMap_inj (u₀ : Vertex) {J : Submodule K (Out1 q u₀ → K)}
    {a : Out1 q u₀ → K} {C : Submodule K (Out1 q u₀.next → K)}
    (ha0 : a ≠ 0) (hdisj : Disjoint J (K ∙ a)) (hC_ne : C ≠ ⊥)
    (hC1 : C = (products (mulOp W u₀) J).comap (mulOp W u₀ a))
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤) :
    Function.Injective (leftMulMap (W := W) u₀ a hC1 hC2) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, m₁, m₂, m₃⟩ hm
  obtain ⟨v₁, rfl⟩ := C.mkQ_surjective m₁
  obtain ⟨v₂, hv₂⟩ := (products (mulOpNext W u₀) C).mkQ_surjective (q2NextEquiv (W := W) u₀ C m₂)
  have hm₂ : m₂ = (q2NextEquiv (W := W) u₀ C).symm ((products (mulOpNext W u₀) C).mkQ v₂) :=
    (LinearEquiv.eq_symm_apply _).mpr hv₂.symm
  subst hm₂
  obtain ⟨v₃, rfl⟩ := (I3 C).mkQ_surjective m₃
  simp only [leftMulMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply, dotQ_symm_mk,
    Prod.mk_eq_zero] at hm
  obtain ⟨_, h1, h2, h3⟩ := hm
  have hc : c = 0 := smul_mem_of_disjoint ha0 hdisj ((Submodule.Quotient.mk_eq_zero _).mp (by simpa using h1))
  have hv₁ : C.mkQ v₁ = 0 := by
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, hC1, mem_comap]
    exact (Submodule.Quotient.mk_eq_zero _).mp (by simpa using h2)
  have hv₂0 : (products (mulOpNext W u₀) C).mkQ v₂ = 0 := by
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, hC2]
    split_ifs with hJ
    · have h3' : (I3 J).mkQ (dotWith a v₂) = 0 := by simpa using h3
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, I3, if_pos hJ, mem_bot] at h3'
      exact h3'
    · trivial
  have hv₃ : (I3 C).mkQ v₃ = 0 := by
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, I3, if_neg hC_ne]
    trivial
  simp [hc, hv₁, hv₂0, hv₃]

theorem projMap_ker_grade (u₀ : Vertex) {J U : Submodule K (Out1 q u₀ → K)}
    {a : Out1 q u₀ → K} {C : Submodule K (Out1 q u₀.next → K)}
    (ha0 : a ≠ 0) (hU : U = J ⊔ K ∙ a) (hC1 : C = (products (mulOp W u₀) J).comap (mulOp W u₀ a))
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (v : Vertex) (r : ℕ) {x : ModCarrier W u₀ J} (hx : x ∈ (quotMod W u₀ J).grade v r) :
    projMap (W := W) u₀ (hU ▸ le_sup_left) x = 0 ↔
      ∃ y, (if 1 ≤ r then y ∈ (quotMod W u₀.next C).grade v (r - 1) else y = 0) ∧
        leftMulMap (W := W) u₀ a hC1 hC2 y = x := by
  have hU_ne : U ≠ ⊥ := by
    intro h0
    have haU : a ∈ U := hU ▸ mem_sup_right (mem_span_singleton_self a)
    rw [h0, mem_bot] at haU
    exact ha0 haU
  constructor
  · intro hker
    rcases x with ⟨c, m₁, m₂, m₃⟩
    obtain ⟨v₁, rfl⟩ := J.mkQ_surjective m₁
    obtain ⟨v₂, rfl⟩ := (products (mulOp W u₀) J).mkQ_surjective m₂
    obtain ⟨v₃, rfl⟩ := (I3 J).mkQ_surjective m₃
    rcases r with _ | _ | _ | _ | r
    · by_cases hv : v = u₀
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
        simp only [projMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hker
        refine ⟨0, by simp, ?_⟩
        rw [map_zero]
        exact (Prod.mk.injEq ..).mpr ⟨hker.1.symm, (Prod.mk.injEq ..).mpr ⟨hx.1.symm, (Prod.mk.injEq ..).mpr ⟨hx.2.1.symm, hx.2.2.symm⟩⟩⟩
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hx
        exact ⟨0, by simp, by rw [map_zero, hx]⟩
    · by_cases hv : v = u₀.next
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
        simp only [projMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hker
        have hv1 : v₁ ∈ U := (Submodule.Quotient.mk_eq_zero _).mp (by simpa [Submodule.mapQ_apply] using hker.2.1)
        rw [hU] at hv1
        obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hv1
        obtain ⟨k, rfl⟩ := mem_span_singleton.mp hy
        refine ⟨(k, 0, 0, 0), ?_, ?_⟩
        · simp [quotMod_grade, gradeQ, hv]
        · simp only [leftMulMap, LinearMap.coe_mk, AddHom.coe_mk, map_zero, Prod.mk.injEq,
            hx.1, hx.2.1, hx.2.2, and_true, true_and]
          rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, show k • a - (j + k • a) = -j by abel]
          exact J.neg_mem hj
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hx
        exact ⟨0, by simp, by rw [map_zero, hx]⟩
    · by_cases hv : v = u₀.next.next
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
        simp only [projMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hker
        have hv2 : v₂ ∈ products (mulOp W u₀) U :=
          (Submodule.Quotient.mk_eq_zero _).mp (by simpa [mapQ_mkQ, mkQ_apply] using hker.2.2.1)
        rw [hU, products_insert] at hv2
        obtain ⟨b, hb, y, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv2
        refine ⟨(0, C.mkQ w, 0, 0), ?_, ?_⟩
        · simp [quotMod_grade, gradeQ, hv]
        · simp only [leftMulMap, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, map_zero,
            Submodule.liftQ_apply, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_zero,
            Prod.mk.injEq, hx.1, hx.2.1, hx.2.2, and_true, true_and]
          rw [Submodule.Quotient.eq, show mulOp W u₀ a w - (b + mulOp W u₀ a w) = -b by abel]
          exact (products (mulOp W u₀) J).neg_mem hb
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hx
        exact ⟨0, by simp, by rw [map_zero, hx]⟩
    · by_cases hv : v = u₀
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
        obtain ⟨w, hw⟩ := dotWith_surj ha0 v₃
        refine ⟨(0, 0, (q2NextEquiv (W := W) u₀ C).symm ((products (mulOpNext W u₀) C).mkQ w), 0), ?_, ?_⟩
        · have h3 : u₀.next.next.next = u₀ := by cases u₀ <;> rfl
          simp [quotMod_grade, gradeQ, hv, h3]
        · simp [leftMulMap, hx.1, hx.2.1, hx.2.2, hw, dotQ_symm_mk]
      · simp only [quotMod_grade, gradeQ, hv, ↓reduceIte, Submodule.mem_bot] at hx
        exact ⟨0, by simp, by rw [map_zero, hx]⟩
    · simp only [quotMod_grade, gradeQ, Submodule.mem_bot] at hx
      exact ⟨0, by simp, by rw [map_zero, hx]⟩
  · rintro ⟨y, _, rfl⟩
    rcases y with ⟨c, m₁, m₂, m₃⟩
    obtain ⟨v₁, rfl⟩ := C.mkQ_surjective m₁
    obtain ⟨v₂, hv₂⟩ := (products (mulOpNext W u₀) C).mkQ_surjective (q2NextEquiv (W := W) u₀ C m₂)
    have hm₂ : m₂ = (q2NextEquiv (W := W) u₀ C).symm ((products (mulOpNext W u₀) C).mkQ v₂) :=
      (LinearEquiv.eq_symm_apply _).mpr hv₂.symm
    subst hm₂
    simp only [projMap, leftMulMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
      Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.liftQ_apply,
      LinearMap.id_apply, LinearMap.comp_apply, dotQ_symm_mk,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · exact hU ▸ mem_sup_right (mem_span_singleton.mpr ⟨c, rfl⟩)
    · have hprod : products (mulOp W u₀) U = products (mulOp W u₀) J ⊔ LinearMap.range (mulOp W u₀ a) := by
        rw [hU, products_insert]
      rw [hprod]
      exact mem_sup_right ⟨v₁, rfl⟩
    · unfold I3; rw [ite_eq_right hU_ne]; trivial



theorem projMap_leftMulMap (u₀ : Vertex) {J U : Submodule K (Out1 q u₀ → K)}
    {a : Out1 q u₀ → K} {C : Submodule K (Out1 q u₀.next → K)}
    (ha0 : a ≠ 0) (hU : U = J ⊔ K ∙ a) (hC1 : C = (products (mulOp W u₀) J).comap (mulOp W u₀ a))
    (hC2 : products (mulOpNext W u₀) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (hle : J ≤ U) (y : ModCarrier W u₀.next C) :
    projMap (W := W) u₀ hle (leftMulMap (W := W) u₀ a hC1 hC2 y) = 0 := by
  have hU_ne : U ≠ ⊥ := by
    intro h0
    have haU : a ∈ U := hU ▸ mem_sup_right (mem_span_singleton_self a)
    rw [h0, mem_bot] at haU
    exact ha0 haU
  rcases y with ⟨c, m₁, m₂, m₃⟩
  obtain ⟨v₁, rfl⟩ := C.mkQ_surjective m₁
  obtain ⟨v₂, hv₂⟩ := (products (mulOpNext W u₀) C).mkQ_surjective (q2NextEquiv (W := W) u₀ C m₂)
  have hm₂ : m₂ = (q2NextEquiv (W := W) u₀ C).symm ((products (mulOpNext W u₀) C).mkQ v₂) :=
    (LinearEquiv.eq_symm_apply _).mpr hv₂.symm
  subst hm₂
  simp only [projMap, leftMulMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
    Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.liftQ_apply,
    LinearMap.id_apply, LinearMap.comp_apply, dotQ_symm_mk,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · exact hU ▸ mem_sup_right (mem_span_singleton.mpr ⟨c, rfl⟩)
  · have hprod : products (mulOp W u₀) U =
        products (mulOp W u₀) J ⊔ LinearMap.range (mulOp W u₀ a) := by
      rw [hU, products_insert]
    rw [hprod]
    exact mem_sup_right ⟨v₁, rfl⟩
  · unfold I3; rw [ite_eq_right hU_ne]; trivial

end Maps
end TriangularGinzburg.Koszul
