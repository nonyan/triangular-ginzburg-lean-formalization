module

public import TriangularGinzburg.Koszul.BarFiltration.Defs

/-! The quotient right `F`-modules `P_{u₀} / I_{u₀}(U)`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path Certificate Module LinearMap Submodule
open scoped DG

variable {q : ArrowCounts} {K : Type*} [Field K]

section ModuleConstruction

variable (W : Potential q K) (u₀ : Vertex) (U : Submodule K (Out1 q u₀ → K))

theorem mem_gradeQ_iff (v : Vertex) (r : ℕ) (x : ModCarrier W u₀ U) :
    x ∈ gradeQ W u₀ U v r ↔
      (¬(r = 0 ∧ v = u₀) → x.1 = 0) ∧ (¬(r = 1 ∧ v = u₀.next) → x.2.1 = 0) ∧
      (¬(r = 2 ∧ v = u₀.next.next) → x.2.2.1 = 0) ∧ (¬(r = 3 ∧ v = u₀) → x.2.2.2 = 0) := by
  rcases x with ⟨c, m₁, m₂, m₃⟩
  rcases r with _ | _ | _ | _ | r
  all_goals
    simp only [gradeQ]
    try split_ifs with hv
  all_goals
    first
    | (simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, hv]
       simp)
    | (simp only [Submodule.mem_bot, Prod.mk_eq_zero]
       simp)

theorem mem_gradeQ_of (v : Vertex) (r : ℕ) (x : ModCarrier W u₀ U)
    (h0 : ¬(r = 0 ∧ v = u₀) → x.1 = 0) (h1 : ¬(r = 1 ∧ v = u₀.next) → x.2.1 = 0)
    (h2 : ¬(r = 2 ∧ v = u₀.next.next) → x.2.2.1 = 0) (h3 : ¬(r = 3 ∧ v = u₀) → x.2.2.2 = 0) :
    x ∈ gradeQ W u₀ U v r :=
  (mem_gradeQ_iff W u₀ U v r x).2 ⟨h0, h1, h2, h3⟩

theorem mkAct01_mem (a : Out1 q u₀ → K) {v w : Vertex} {r c : ℕ} {x : ModCarrier W u₀ U}
    (hx : x ∈ gradeQ W u₀ U v r) (h : r = 0 → v = u₀ → r + c + 1 = 1 ∧ w = u₀.next) :
    mkAct01 W u₀ U a x ∈ gradeQ W u₀ U w (r + c + 1) := by
  have hx' := (mem_gradeQ_iff W u₀ U v r x).1 hx
  by_cases hr : r = 0 ∧ v = u₀
  · obtain ⟨h1, h2⟩ := h hr.1 hr.2
    rw [h1, h2]
    exact mem_gradeQ_of W u₀ U _ _ _ (fun _ => rfl) (fun h => absurd ⟨rfl, rfl⟩ h)
      (fun _ => rfl) (fun _ => rfl)
  · have h0 : x.1 = 0 := hx'.1 hr
    have : mkAct01 W u₀ U a x = 0 := by
      show ((0 : K), U.mkQ (x.1 • a), (0 : Q2 W u₀ U), (0 : Q3 U)) = 0
      rw [h0, zero_smul, map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _

theorem mkAct12_mem (f : Q1 q K u₀ U →ₗ[K] Q2 W u₀ U) {v w : Vertex} {r c : ℕ}
    {x : ModCarrier W u₀ U} (hx : x ∈ gradeQ W u₀ U v r)
    (h : r = 1 → v = u₀.next → r + c + 1 = 2 ∧ w = u₀.next.next) :
    mkAct12 W u₀ U f x ∈ gradeQ W u₀ U w (r + c + 1) := by
  have hx' := (mem_gradeQ_iff W u₀ U v r x).1 hx
  by_cases hr : r = 1 ∧ v = u₀.next
  · obtain ⟨h1, h2⟩ := h hr.1 hr.2
    rw [h1, h2]
    exact mem_gradeQ_of W u₀ U _ _ _ (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd ⟨rfl, rfl⟩ h) (fun _ => rfl)
  · have h0 : x.2.1 = 0 := hx'.2.1 hr
    have : mkAct12 W u₀ U f x = 0 := by
      show ((0 : K), (0 : Q1 q K u₀ U), f x.2.1, (0 : Q3 U)) = 0
      rw [h0, map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _

theorem mkAct23_mem (f : Q2 W u₀ U →ₗ[K] Q3 U) {v w : Vertex} {r c : ℕ}
    {x : ModCarrier W u₀ U} (hx : x ∈ gradeQ W u₀ U v r)
    (h : r = 2 → v = u₀.next.next → r + c + 1 = 3 ∧ w = u₀) :
    mkAct23 W u₀ U f x ∈ gradeQ W u₀ U w (r + c + 1) := by
  have hx' := (mem_gradeQ_iff W u₀ U v r x).1 hx
  by_cases hr : r = 2 ∧ v = u₀.next.next
  · obtain ⟨h1, h2⟩ := h hr.1 hr.2
    rw [h1, h2]
    exact mem_gradeQ_of W u₀ U _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd ⟨rfl, rfl⟩ h)
  · have h0 : x.2.2.1 = 0 := hx'.2.2.1 hr
    have : mkAct23 W u₀ U f x = 0 := by
      show ((0 : K), (0 : Q1 q K u₀ U), (0 : Q2 W u₀ U), f x.2.2.1) = 0
      rw [h0, map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _

theorem mkAct02_mem (a : Out1 q u₀.next.next → K) {v w : Vertex} {r c : ℕ}
    {x : ModCarrier W u₀ U} (hx : x ∈ gradeQ W u₀ U v r)
    (h : r = 0 → v = u₀ → r + c + 1 = 2 ∧ w = u₀.next.next) :
    mkAct02 W u₀ U a x ∈ gradeQ W u₀ U w (r + c + 1) := by
  have hx' := (mem_gradeQ_iff W u₀ U v r x).1 hx
  by_cases hr : r = 0 ∧ v = u₀
  · obtain ⟨h1, h2⟩ := h hr.1 hr.2
    rw [h1, h2]
    exact mem_gradeQ_of W u₀ U _ _ _ (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd ⟨rfl, rfl⟩ h) (fun _ => rfl)
  · have h0 : x.1 = 0 := hx'.1 hr
    have : mkAct02 W u₀ U a x = 0 := by
      show ((0 : K), (0 : Q1 q K u₀ U), (products (mulOp W u₀) U).mkQ (x.1 • a), (0 : Q3 U)) = 0
      rw [h0, zero_smul, map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _

theorem mkAct13_mem (f : Q1 q K u₀ U →ₗ[K] Q3 U) {v w : Vertex} {r c : ℕ}
    {x : ModCarrier W u₀ U} (hx : x ∈ gradeQ W u₀ U v r)
    (h : r = 1 → v = u₀.next → r + c + 1 = 3 ∧ w = u₀) :
    mkAct13 W u₀ U f x ∈ gradeQ W u₀ U w (r + c + 1) := by
  have hx' := (mem_gradeQ_iff W u₀ U v r x).1 hx
  by_cases hr : r = 1 ∧ v = u₀.next
  · obtain ⟨h1, h2⟩ := h hr.1 hr.2
    rw [h1, h2]
    exact mem_gradeQ_of W u₀ U _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd ⟨rfl, rfl⟩ h)
  · have h0 : x.2.1 = 0 := hx'.2.1 hr
    have : mkAct13 W u₀ U f x = 0 := by
      show ((0 : K), (0 : Q1 q K u₀ U), (0 : Q2 W u₀ U), f x.2.1) = 0
      rw [h0, map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _

theorem mkAct03_mem {v w : Vertex} {r c : ℕ}
    {x : ModCarrier W u₀ U} (hx : x ∈ gradeQ W u₀ U v r)
    (h : r = 0 → v = u₀ → r + c + 1 = 3 ∧ w = u₀) :
    mkAct03 W u₀ U x ∈ gradeQ W u₀ U w (r + c + 1) := by
  have hx' := (mem_gradeQ_iff W u₀ U v r x).1 hx
  by_cases hr : r = 0 ∧ v = u₀
  · obtain ⟨h1, h2⟩ := h hr.1 hr.2
    rw [h1, h2]
    exact mem_gradeQ_of W u₀ U _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd ⟨rfl, rfl⟩ h)
  · have h0 : x.1 = 0 := hx'.1 hr
    have : mkAct03 W u₀ U x = 0 := by
      show ((0 : K), (0 : Q1 q K u₀ U), (0 : Q2 W u₀ U), (I3 U).mkQ x.1) = 0
      rw [h0, map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _

theorem actQ_mem : ∀ {v w : Vertex} (g : Arrow q v w) (r : ℕ) {x : ModCarrier W u₀ U},
    x ∈ gradeQ W u₀ U v r → actQ W u₀ U g x ∈ gradeQ W u₀ U w (r + g.cost + 1) := by
  intro v w g r x hx
  cases u₀ <;> cases g
  all_goals try cases v
  · exact mkAct01_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct12_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct23_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct13_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · exact mkAct02_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct03_mem W _ U hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · exact mkAct23_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct01_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct12_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct02_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct13_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · exact mkAct03_mem W _ U hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · exact mkAct12_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct23_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct01_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · exact mkAct02_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · exact mkAct13_mem W _ U _ hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · rw [show actQ W _ U _ x = 0 from LinearMap.zero_apply x]; exact Submodule.zero_mem _
  · exact mkAct03_mem W _ U hx (fun h1 _ => by subst h1; exact ⟨rfl, rfl⟩)

theorem mkAct12_mkAct01 (a : Out1 q u₀ → K) (j : Out1 q u₀.next) (x : ModCarrier W u₀ U) :
    mkAct12 W u₀ U (mulRightQ1 W u₀ U j) (mkAct01 W u₀ U a x) =
      mkAct02 W u₀ U (mulOp W u₀ a (unitVec K j)) x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  show (products (mulOp W u₀) U).mkQ (mulOp W u₀ (x.1 • a) (unitVec K j)) =
    (products (mulOp W u₀) U).mkQ (x.1 • mulOp W u₀ a (unitVec K j))
  rw [map_smul, LinearMap.smul_apply]

theorem mkAct13_mkAct01 (a : Out1 q u₀ → K) (i : Out1 q u₀) (x : ModCarrier W u₀ U) :
    mkAct13 W u₀ U (evalQ1 u₀ U i) (mkAct01 W u₀ U a x) = a i • mkAct03 W u₀ U x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show (0 : K) = a i • (0 : K); rw [smul_zero]
  · show (0 : Q1 q K u₀ U) = a i • (0 : Q1 q K u₀ U); rw [smul_zero]
  · show (0 : Q2 W u₀ U) = a i • (0 : Q2 W u₀ U); rw [smul_zero]
  · show (I3 U).mkQ ((x.1 • a) i) = a i • (I3 U).mkQ x.1
    rw [← map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem mkAct23_mkAct12 (f : Q1 q K u₀ U →ₗ[K] Q2 W u₀ U) (g : Q2 W u₀ U →ₗ[K] Q3 U)
    (x : ModCarrier W u₀ U) :
    mkAct23 W u₀ U g (mkAct12 W u₀ U f x) = mkAct13 W u₀ U (g ∘ₗ f) x := rfl

theorem mkAct23_mkAct02 (a : Out1 q u₀.next.next → K) (k : Out1 q u₀.next.next)
    (x : ModCarrier W u₀ U) :
    mkAct23 W u₀ U (evalQ2 W u₀ U k) (mkAct02 W u₀ U a x) = a k • mkAct03 W u₀ U x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show (0 : K) = a k • (0 : K); rw [smul_zero]
  · show (0 : Q1 q K u₀ U) = a k • (0 : Q1 q K u₀ U); rw [smul_zero]
  · show (0 : Q2 W u₀ U) = a k • (0 : Q2 W u₀ U); rw [smul_zero]
  · show (I3 U).mkQ ((x.1 • a) k) = a k • (I3 U).mkQ x.1
    rw [← map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem sum_smul_mkAct02 {ι : Type*} [Fintype ι] (c : ι → K) (a : ι → Out1 q u₀.next.next → K)
    (x : ModCarrier W u₀ U) :
    ∑ i, c i • mkAct02 W u₀ U (a i) x = mkAct02 W u₀ U (∑ i, c i • a i) x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, mkAct02_apply,
      Finset.smul_sum, ← map_smul, ← map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  · simp [Prod.snd_sum]

theorem sum_smul_mkAct13 {ι : Type*} [Fintype ι] (c : ι → K) (f : ι → Q1 q K u₀ U →ₗ[K] Q3 U)
    (x : ModCarrier W u₀ U) :
    ∑ i, c i • mkAct13 W u₀ U (f i) x = mkAct13 W u₀ U (∑ i, c i • f i) x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp [Prod.snd_sum, LinearMap.sum_apply]

theorem vec_eq_sum_unitVec {I : Type*} [Fintype I] [DecidableEq I] (a : I → K) :
    a = ∑ i, a i • unitVec K i := by
  funext j
  simp [Finset.sum_apply, unitVec_apply]

theorem evalQ2_comp_mulRightQ1 (j : Out1 q u₀.next) (k : Out1 q u₀.next.next) :
    evalQ2 W u₀ U k ∘ₗ mulRightQ1 W u₀ U j =
      ∑ i, mulOp W u₀ (unitVec K i) (unitVec K j) k • evalQ1 u₀ U i := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  show (I3 U).mkQ (mulOp W u₀ v (unitVec K j) k) = (∑ i, mulOp W u₀ (unitVec K i) (unitVec K j) k •
    evalQ1 u₀ U i) (U.mkQ v)
  rw [LinearMap.sum_apply]
  conv_lhs => rw [vec_eq_sum_unitVec v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (I3 U).mkQ (v i * _) = _ • (I3 U).mkQ (v i)
  rw [← map_smul, smul_eq_mul, mul_comm]

theorem sum_arrow_bij {u w : Vertex} {ι : Type*} [Fintype ι] (e : ι → Arrow q u w)
    (he : Function.Bijective e) {M : Type*} [AddCommMonoid M] (F : Arrow q u w → M) :
    ∑ f, F f = ∑ i, F (e i) :=
  (Fintype.sum_bijective e he (F ∘ e) F (fun _ => rfl)).symm

theorem sum_arrow_t (v : Vertex) {M : Type*} [AddCommMonoid M] (F : Arrow q v v → M) :
    ∑ f, F f = F (.t v) := by
  rw [sum_arrow_bij (fun _ : Unit => Arrow.t v) ⟨fun _ _ _ => rfl, fun f => by
    cases f <;> first | exact ⟨(), rfl⟩⟩]
  simp

theorem bij_x : Function.Bijective (Arrow.x (q := q)) :=
  ⟨fun _ _ h => by cases h; rfl, fun f => by cases f; exact ⟨_, rfl⟩⟩
theorem bij_y : Function.Bijective (Arrow.y (q := q)) :=
  ⟨fun _ _ h => by cases h; rfl, fun f => by cases f; exact ⟨_, rfl⟩⟩
theorem bij_z : Function.Bijective (Arrow.z (q := q)) :=
  ⟨fun _ _ h => by cases h; rfl, fun f => by cases f; exact ⟨_, rfl⟩⟩
theorem bij_x' : Function.Bijective (Arrow.x' (q := q)) :=
  ⟨fun _ _ h => by cases h; rfl, fun f => by cases f; exact ⟨_, rfl⟩⟩
theorem bij_y' : Function.Bijective (Arrow.y' (q := q)) :=
  ⟨fun _ _ h => by cases h; rfl, fun f => by cases f; exact ⟨_, rfl⟩⟩
theorem bij_z' : Function.Bijective (Arrow.z' (q := q)) :=
  ⟨fun _ _ h => by cases h; rfl, fun f => by cases f; exact ⟨_, rfl⟩⟩

theorem actQ_assoc_A (U : Submodule K (Out1 q .A → K))
    {u v w : Vertex} (g : Arrow q u v) (h : Arrow q v w) (x : ModCarrier W .A U) :
    actQ W .A U h (actQ W .A U g x) = ∑ f : Arrow q u w, mulArrow W g h f • actQ W .A U f x := by
  rcases g with i | j | k | i | j | k | (_ | _ | _) <;>
    rcases h with i' | j' | k' | i' | j' | k' | _
  all_goals try (
    rw [Finset.sum_eq_zero (fun f _ => by
      cases f <;> first
        | (show (0 : K) • _ = 0; exact zero_smul _ _)
        | (show _ • (0 : ModCarrier W .A U →ₗ[K] ModCarrier W .A U) x = 0
           rw [LinearMap.zero_apply, smul_zero]))]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [actQ, mkAct01, mkAct12, mkAct23, mkAct02, mkAct13, mkAct03, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero, zero_smul
        ] <;> done)
  · rw [sum_arrow_bij _ bij_z']
    change mkAct12 W .A U (mulRightQ1 W .A U j') (mkAct01 W .A U (unitVec K i) x) =
      ∑ k, W i j' k • mkAct02 W .A U (unitVec K k) x
    rw [mkAct12_mkAct01, sum_smul_mkAct02]
    refine congrArg (mkAct02 W _ U · x) ?_
    funext l
    simp [mulOp, contract, Finset.sum_apply, unitVec_apply]
  · rw [sum_arrow_t]
    change mkAct13 W .A U (evalQ1 .A U i') (mkAct01 W .A U (unitVec K i) x) =
      (if i = i' then 1 else 0) • mkAct03 W .A U x
    rw [mkAct13_mkAct01, unitVec_apply]
    by_cases hab : i = i'
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · rw [sum_arrow_bij _ bij_x']
    change mkAct23 W .A U (evalQ2 W .A U k') (mkAct12 W .A U (mulRightQ1 W .A U j) x) =
      ∑ i, W i j k' • mkAct13 W .A U (evalQ1 .A U i) x
    rw [mkAct23_mkAct12, sum_smul_mkAct13, evalQ2_comp_mulRightQ1]
    refine congrArg (mkAct13 W _ U · x) ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp [mulOp, contract, unitVec_apply]
  · rw [sum_arrow_t]
    change mkAct23 W .A U (evalQ2 W .A U k') (mkAct02 W .A U (unitVec K k) x) =
      (if k = k' then 1 else 0) • mkAct03 W .A U x
    rw [mkAct23_mkAct02, unitVec_apply]
    by_cases hab : k = k'
    · subst hab; simp
    · simp [hab, Ne.symm hab]

theorem actQ_assoc_B (U : Submodule K (Out1 q .B → K))
    {u v w : Vertex} (g : Arrow q u v) (h : Arrow q v w) (x : ModCarrier W .B U) :
    actQ W .B U h (actQ W .B U g x) = ∑ f : Arrow q u w, mulArrow W g h f • actQ W .B U f x := by
  rcases g with i | j | k | i | j | k | (_ | _ | _) <;>
    rcases h with i' | j' | k' | i' | j' | k' | _
  all_goals try (
    rw [Finset.sum_eq_zero (fun f _ => by
      cases f <;> first
        | (show (0 : K) • _ = 0; exact zero_smul _ _)
        | (show _ • (0 : ModCarrier W .B U →ₗ[K] ModCarrier W .B U) x = 0
           rw [LinearMap.zero_apply, smul_zero]))]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [actQ, mkAct01, mkAct12, mkAct23, mkAct02, mkAct13, mkAct03, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero, zero_smul
        ] <;> done)
  · rw [sum_arrow_bij _ bij_x']
    change mkAct12 W .B U (mulRightQ1 W .B U k') (mkAct01 W .B U (unitVec K j) x) =
      ∑ i, W i j k' • mkAct02 W .B U (unitVec K i) x
    rw [mkAct12_mkAct01, sum_smul_mkAct02]
    refine congrArg (mkAct02 W _ U · x) ?_
    funext l
    simp [mulOp, contract, Finset.sum_apply, unitVec_apply]
  · rw [sum_arrow_t]
    change mkAct13 W .B U (evalQ1 .B U j') (mkAct01 W .B U (unitVec K j) x) =
      (if j = j' then 1 else 0) • mkAct03 W .B U x
    rw [mkAct13_mkAct01, unitVec_apply]
    by_cases hab : j = j'
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · rw [sum_arrow_bij _ bij_y']
    change mkAct23 W .B U (evalQ2 W .B U i') (mkAct12 W .B U (mulRightQ1 W .B U k) x) =
      ∑ j, W i' j k • mkAct13 W .B U (evalQ1 .B U j) x
    rw [mkAct23_mkAct12, sum_smul_mkAct13, evalQ2_comp_mulRightQ1]
    refine congrArg (mkAct13 W _ U · x) ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp [mulOp, contract, unitVec_apply]
  · rw [sum_arrow_t]
    change mkAct23 W .B U (evalQ2 W .B U i') (mkAct02 W .B U (unitVec K i) x) =
      (if i = i' then 1 else 0) • mkAct03 W .B U x
    rw [mkAct23_mkAct02, unitVec_apply]
    by_cases hab : i = i'
    · subst hab; simp
    · simp [hab, Ne.symm hab]

theorem actQ_assoc_C (U : Submodule K (Out1 q .C → K))
    {u v w : Vertex} (g : Arrow q u v) (h : Arrow q v w) (x : ModCarrier W .C U) :
    actQ W .C U h (actQ W .C U g x) = ∑ f : Arrow q u w, mulArrow W g h f • actQ W .C U f x := by
  rcases g with i | j | k | i | j | k | (_ | _ | _) <;>
    rcases h with i' | j' | k' | i' | j' | k' | _
  all_goals try (
    rw [Finset.sum_eq_zero (fun f _ => by
      cases f <;> first
        | (show (0 : K) • _ = 0; exact zero_smul _ _)
        | (show _ • (0 : ModCarrier W .C U →ₗ[K] ModCarrier W .C U) x = 0
           rw [LinearMap.zero_apply, smul_zero]))]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [actQ, mkAct01, mkAct12, mkAct23, mkAct02, mkAct13, mkAct03, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero, zero_smul
        ] <;> done)
  · rw [sum_arrow_bij _ bij_z']
    change mkAct23 W .C U (evalQ2 W .C U j') (mkAct12 W .C U (mulRightQ1 W .C U i) x) =
      ∑ k, W i j' k • mkAct13 W .C U (evalQ1 .C U k) x
    rw [mkAct23_mkAct12, sum_smul_mkAct13, evalQ2_comp_mulRightQ1]
    refine congrArg (mkAct13 W _ U · x) ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp [mulOp, contract, unitVec_apply]
  · rw [sum_arrow_bij _ bij_y']
    change mkAct12 W .C U (mulRightQ1 W .C U i') (mkAct01 W .C U (unitVec K k) x) =
      ∑ j, W i' j k • mkAct02 W .C U (unitVec K j) x
    rw [mkAct12_mkAct01, sum_smul_mkAct02]
    refine congrArg (mkAct02 W _ U · x) ?_
    funext l
    simp [mulOp, contract, Finset.sum_apply, unitVec_apply]
  · rw [sum_arrow_t]
    change mkAct13 W .C U (evalQ1 .C U k') (mkAct01 W .C U (unitVec K k) x) =
      (if k = k' then 1 else 0) • mkAct03 W .C U x
    rw [mkAct13_mkAct01, unitVec_apply]
    by_cases hab : k = k'
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · rw [sum_arrow_t]
    change mkAct23 W .C U (evalQ2 W .C U j') (mkAct02 W .C U (unitVec K j) x) =
      (if j = j' then 1 else 0) • mkAct03 W .C U x
    rw [mkAct23_mkAct02, unitVec_apply]
    by_cases hab : j = j'
    · subst hab; simp
    · simp [hab, Ne.symm hab]

theorem actQ_assoc : ∀ {u v w : Vertex} (g : Arrow q u v) (h : Arrow q v w)
    (x : ModCarrier W u₀ U),
    actQ W u₀ U h (actQ W u₀ U g x) = ∑ f : Arrow q u w, mulArrow W g h f • actQ W u₀ U f x := by
  cases u₀ with
  | A => exact fun g h x => actQ_assoc_A W U g h x
  | B => exact fun g h x => actQ_assoc_B W U g h x
  | C => exact fun g h x => actQ_assoc_C W U g h x

/-- The quotient right `F`-module `P_{u₀} / I_{u₀}(U)`. -/
abbrev quotMod : RightFMod W where
  Carrier := ModCarrier W u₀ U
  grade := gradeQ W u₀ U
  act := actQ W u₀ U
  act_mem := actQ_mem W u₀ U
  act_assoc := actQ_assoc W u₀ U

@[simp] theorem quotMod_act {v w : Vertex} (g : Arrow q v w) :
    (quotMod W u₀ U).act g = actQ W u₀ U g := rfl

@[simp] theorem quotMod_grade (v : Vertex) (r : ℕ) (x : ModCarrier W u₀ U) :
    x ∈ (quotMod W u₀ U).grade v r ↔ x ∈ gradeQ W u₀ U v r := Iff.rfl

end ModuleConstruction

end TriangularGinzburg.Koszul
