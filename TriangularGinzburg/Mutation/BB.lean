module

public import TriangularGinzburg.Mutation.OpPair

/-! The entries of `J(U)` from `B` to `B`: no left socle (BB1) and exactness of the
left complex at `J(U)(A,B)^a` (BB2). -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem Reverse
open scoped Matrix

section Aux
variable {q : ArrowCounts} {K : Type*} [Field K]

theorem Vw_zero_self {u : Vertex} {x : Fr q K} (hx : x ∈ Vw q K u u 0) :
    ∃ r : K, x = r • (1 : Fr q K) := by
  refine ⟨co x [], co_injective ?_⟩
  ext w
  rw [map_smul, ← wd_nil, co_wd, Finsupp.smul_apply]
  by_cases hw : w = []
  · subst hw; simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hw), smul_zero]
    by_contra hne
    obtain ⟨-, hl⟩ := mem_Vw.mp hx w (Finsupp.mem_support_iff.mpr hne)
    exact hw (List.length_eq_zero_iff.mp hl)

theorem wd_ne_zero (w : List (OrdArrow q)) : wd (K := K) w ≠ 0 := by
  intro h
  have := congrArg (fun z => co z w) h
  simp [co_wd] at this

theorem stripX_all {u : Vertex} (hu : u ≠ .B) {L : ℕ} {x : Fr q K} (hx : x ∈ Vw q K u .B L) :
    ∃ F : Fin q.a → Fr q K, x = ∑ i, F i * X i ∧ ∀ i, F i ∈ Vw q K u .A (L - 1) := by
  cases L with
  | zero => exact ⟨0, by rw [Vw_zero_of_ne hu hx]; simp, fun i => Submodule.zero_mem _⟩
  | succ L =>
    obtain ⟨F, e, hF⟩ := stripX_reconstruct hx
    exact ⟨F, e, hF⟩

/-- Left exactness at `J(A,w)` for regular potentials, all lengths. -/
theorem leftB_all {W : Potential q K} (hr : GinzburgRegular W) {w : Vertex} (N : ℕ)
    (p : Fin q.a → Fr q K) (hp : ∀ i, p i ∈ Vw q K .A w N)
    (h : ∀ j, ∑ i, vv W i j * p i ∈ Idl W) :
    ∃ y ∈ Vw q K .B w (N - 1), ∀ i, p i - X i * y ∈ Idl W := by
  cases N with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun i => ?_⟩
    simpa using leftB_exact_zero (cd_of_regular hr) w p hp h i
  | succ N =>
    obtain ⟨y, hy, hyI⟩ := leftB_exact' hr w N p hp h
    exact ⟨y, hy, hyI⟩

/-- Elements from `B` to `B`. -/
theorem decompBB {L : ℕ} {F : Fr q K} (hF : F ∈ Vw q K .B .B L) :
    ∃ (r : K) (g : Fin q.b → Fin q.a → Fr q K), F = r • 1 + ∑ j, Y j * ∑ i, g j i * X i ∧
      (∀ u, r • (1 : Fr q K) ∈ Vw q K u u L) ∧ (∀ j i, g j i ∈ Vw q K .C .A (L - 2)) ∧
      (L < 2 → g = 0) := by
  cases L with
  | zero =>
    obtain ⟨r, rfl⟩ := Vw_zero_self hF
    exact ⟨r, 0, by simp, fun u => Submodule.smul_mem _ _
      (wd_mem_Vw (K := K) (u := u) (v := u) (w := []) rfl), fun j i => Submodule.zero_mem _,
      fun _ => rfl⟩
  | succ L =>
    obtain ⟨s, e, hs⟩ := exists_stripY hF
    cases L with
    | zero =>
      have hs0 : ∀ j, s j = 0 := fun j => Vw_zero_of_ne (by simp) (hs j)
      refine ⟨0, 0, ?_, fun u => by simp, fun j i => Submodule.zero_mem _, fun _ => rfl⟩
      rw [e]; simp [hs0]
    | succ L =>
      have hg : ∀ j, ∃ g : Fin q.a → Fr q K, s j = ∑ i, g i * X i ∧
          ∀ i, g i ∈ Vw q K .C .A (L + 1 - 1) :=
        fun j => stripX_all (by simp) (hs j)
      choose g eg hg using hg
      refine ⟨0, g, ?_, fun u => by simp, fun j i => ?_, fun hL => by omega⟩
      · rw [e, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun j _ => by rw [eg j]
      · have := hg j i
        rwa [show L + 1 - 1 = L + 1 + 1 - 2 by omega] at this

end Aux

variable {a b c d : ℕ} {K : Type*} [Field K]
variable (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K)
variable {W : Potential ⟨a, b, c⟩ K} {S : Matrix (Fin a × Fin b) (Fin d) K}

local notation "XU" => X (q := ArrowCounts.mk a b d) (K := K)
local notation "YU" => Y (q := ArrowCounts.mk a b d) (K := K)
local notation "XW" => X (q := ArrowCounts.mk a b c) (K := K)
local notation "YW" => Y (q := ArrowCounts.mk a b c) (K := K)
local notation "FU" => Fr (ArrowCounts.mk a b d) K
local notation "FW" => Fr (ArrowCounts.mk a b c) K

theorem XYU_mem (i : Fin a) (j : Fin b) : XU i * YU j ∈ Vw ⟨a, b, d⟩ K .A .C (1 + 1) :=
  mul_mem_Vw (X_mem (q := ⟨a, b, d⟩) (K := K) i) (Y_mem (q := ⟨a, b, d⟩) (K := K) j)

theorem XYW_mem (i : Fin a) (j : Fin b) : XW i * YW j ∈ Vw ⟨a, b, c⟩ K .A .C (1 + 1) :=
  mul_mem_Vw (X_mem (q := ⟨a, b, c⟩) (K := K) i) (Y_mem (q := ⟨a, b, c⟩) (K := K) j)

theorem DZsum_mem (W' : Potential ⟨a, b, c⟩ K) (f : Fin c → K) :
    ∑ k, f k • DZ W' k ∈ Idl W' :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (DZ_mem W' k)

section
variable (h : Coordinates (flatten W) P (flatten U)ᵀ S) (hr : GinzburgRegular W)
include h hr

/-- **BB1.** No left socle of `J(U)` from `B` to `B`. -/
theorem BB1 (ha : 0 < a) {n : ℕ} {x : FU} (hx : x ∈ Vw ⟨a, b, d⟩ K .B .B n)
    (hX : ∀ i : Fin a, XU i * x ∈ Idl U) : x ∈ Idl U := by
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := Vw_zero_self hx
    let i0 : Fin a := ⟨0, ha⟩
    have h0 := Idl_short U (by norm_num)
      (mul_mem_Vw (X_mem (q := ⟨a, b, d⟩) (K := K) i0) hx) (hX i0)
    rw [mul_smul_comm, mul_one] at h0
    rcases smul_eq_zero.mp h0 with hr0 | hX0
    · rw [hr0, zero_smul]; exact Submodule.zero_mem _
    · exact absurd hX0 (wd_ne_zero _)
  | succ n =>
  obtain ⟨s, e, hs⟩ := exists_stripY hx
  obtain ⟨t, tdef⟩ : ∃ t : Fin b → Fin b → FU, ∀ j j', t j j' = s j * YU j' := ⟨_, fun _ _ => rfl⟩
  have ht : ∀ j j', t j j' ∈ Vw ⟨a, b, d⟩ K .C .C (n + 1) := fun j j' => by
    rw [tdef]; exact mul_mem_Vw (hs j) (Y_mem (q := ⟨a, b, d⟩) (K := K) j')
  obtain ⟨N, hN⟩ := Phi_mem_ex W Sᵀ (u := .C) (v := .C) (by simp) (by simp) (n + 1)
  obtain ⟨r, rdef⟩ : ∃ r : Fin b → Fin b → FW, ∀ j j', r j j' = Phi W Sᵀ (t j j') :=
    ⟨_, fun _ _ => rfl⟩
  have hrm : ∀ j j', r j j' ∈ Vw ⟨a, b, c⟩ K .C .C N := fun j j' => by
    rw [rdef]; exact hN _ (ht j j')
  have ePsiXY : ∀ (i : Fin a) (j j' : Fin b),
      Phi W Sᵀ (XU i * YU j * t j j') = r j j' * vv W i j := by
    intro i j j'
    rw [Phi_mul W Sᵀ (u := .A) (s := .C) (v := .C) (by simp) (by simp) (by simp) (XYU_mem i j)
      (ht j j'), Phi_XY, rdef]
  -- (a)
  have hRa : ∀ (j' : Fin b) (i : Fin a), ∑ j, r j j' * vv W i j ∈ Idl W := by
    intro j' i
    have h1 := Phi_Idl W Sᵀ (coord_symm U P h) (Idl_mul_right U (YU j') (hX i))
    have e1 : XU i * x * YU j' = ∑ j, XU i * YU j * t j j' := by
      rw [e]; simp only [tdef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [e1, map_sum] at h1
    simpa only [ePsiXY] using h1
  -- (b)
  have hT : ∀ j' : Fin b, ∃ T : Fin a → FW, (∀ i, T i ∈ Vw ⟨a, b, c⟩ K .C .A (N - 2)) ∧
      ∀ j, r j j' - ∑ i, T i * (XW i * YW j) ∈ Idl W :=
    fun j' => rightB_all hr (w := .C) (by simp) N (fun j => r j j') (fun j => hrm j j') (hRa j')
  choose T hTm hTI using hT
  -- (c)
  have hc : ∀ (i : Fin a) (j : Fin b), ∑ j', XW i * YW j' * r j j' ∈ Idl W := by
    intro i j
    have h1 := Phi_Idl W Sᵀ (coord_symm U P h) (Idl_mul_left U (s j) (relX_mem U i))
    rw [Finset.mul_sum, map_sum] at h1
    have e1 : ∀ j', Phi W Sᵀ (s j * (YU j' * vv U i j')) =
        XW i * YW j' * r j j' - (∑ k, Pᵀ (i, j') k • DZ W k) * r j j' := by
      intro j'
      rw [← mul_assoc, ← tdef, Phi_mul W Sᵀ (u := .C) (s := .C) (v := .A) (by simp) (by simp)
        (by simp) (ht j j') (vv_mem U i j'), Psi_vv U P h, sub_mul, rdef]
    simp only [e1, Finset.sum_sub_distrib] at h1
    have h2 : ∑ j', (∑ k, Pᵀ (i, j') k • DZ W k) * r j j' ∈ Idl W :=
      Submodule.sum_mem _ fun j' _ => Idl_mul_right _ _ (DZsum_mem W _)
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this
  -- (d)
  have hd : ∀ (i : Fin a) (j : Fin b),
      ∑ j', XW i * YW j' * ∑ i'', T j' i'' * (XW i'' * YW j) ∈ Idl W := by
    intro i j
    have h2 : ∑ j', XW i * YW j' * (r j j' - ∑ i'', T j' i'' * (XW i'' * YW j)) ∈ Idl W :=
      Submodule.sum_mem _ fun j' _ => Idl_mul_left _ _ (hTI j' j)
    have := Submodule.sub_mem _ (hc i j) h2
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
  -- (e)
  obtain ⟨G, Gdef⟩ : ∃ G : FW, G = ∑ j', YW j' * ∑ i'', T j' i'' * XW i'' := ⟨_, rfl⟩
  have hGm : G ∈ Vw ⟨a, b, c⟩ K .B .B (1 + (N - 2 + 1)) := by
    rw [Gdef]
    exact Submodule.sum_mem _ fun j' _ => mul_mem_Vw (Y_mem (q := ⟨a, b, c⟩) (K := K) j')
      (Submodule.sum_mem _ fun i'' _ => mul_mem_Vw (hTm j' i'') (X_mem (q := ⟨a, b, c⟩) (K := K) i''))
  have hXG : ∀ i : Fin a, XW i * G ∈ Idl W := by
    intro i
    refine nrs_of_regular hr .A .B _ _ (mul_mem_Vw (X_mem (q := ⟨a, b, c⟩) (K := K) i) hGm)
      fun ar har => ?_
    cases ar with
    | y j =>
      have := hd i j
      convert this using 1
      change XW i * G * YW j = _
      rw [Gdef]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    | x _ => exact absurd har (by simp [OrdArrow.src])
    | z _ => exact absurd har (by simp [OrdArrow.src])
  have hGI : G ∈ Idl W := by
    refine nls_of_regular hr .B .B _ G hGm fun ar har => ?_
    cases ar with
    | x i => exact hXG i
    | y _ => exact absurd har (by simp [OrdArrow.tgt])
    | z _ => exact absurd har (by simp [OrdArrow.tgt])
  -- (f)
  obtain ⟨E, hEm, hEI⟩ := presL_all W (w := .B) (N - 2 + 1)
    (fun j' => ∑ i'', T j' i'' * XW i'')
    (fun j' => Submodule.sum_mem _ fun i'' _ =>
      mul_mem_Vw (hTm j' i'') (X_mem (q := ⟨a, b, c⟩) (K := K) i''))
    (by rw [← Gdef]; exact hGI)
  -- (g)
  have hF : ∀ i, ∃ F : Fin a → FW, E i = ∑ i', F i' * XW i' ∧
      ∀ i', F i' ∈ Vw ⟨a, b, c⟩ K .A .A (N - 2 + 1 - 1 - 1) :=
    fun i => stripX_all (by simp) (hEm i)
  choose F eF hFm using hF
  -- (h)
  have hr2 : ∀ j j', r j j' - ∑ i, ∑ i', vv W i j' * (F i i' * (XW i' * YW j)) ∈ Idl W := by
    intro j j'
    have h1 := hTI j' j
    have h2 := Idl_mul_right W (YW j) (hEI j')
    have := Submodule.add_mem _ h1 h2
    convert this using 1
    simp only [eF, Finset.mul_sum, Finset.sum_mul, mul_assoc, sub_mul]
    abel
  -- (i)
  have hPhiF : ∀ (i i' : Fin a) (j j' : Fin b),
      Phi U P (vv W i j' * (F i i' * (XW i' * YW j))) =
        vv U i' j * Phi U P (F i i') * (XU i * YU j') -
          vv U i' j * Phi U P (F i i') * ∑ l, S (i, j') l • DZ U l := by
    intro i i' j j'
    have hFXY : F i i' * (XW i' * YW j) ∈ Vw ⟨a, b, c⟩ K .A .C (N - 2 + 1 - 1 - 1 + (1 + 1)) :=
      mul_mem_Vw (hFm i i') (XYW_mem i' j)
    rw [Phi_mul U P (u := .C) (s := .A) (v := .C) (by simp) (by simp) (by simp) (vv_mem W i j')
      hFXY, Phi_mul U P (u := .A) (s := .A) (v := .C) (by simp) (by simp) (by simp) (hFm i i')
      (XYW_mem i' j), Phi_XY, Phi_vv, KL U P h, mul_sub]
  obtain ⟨σ, σdef⟩ : ∃ σ : Fin b → FU, ∀ j, σ j = ∑ i, ∑ i', vv U i' j * Phi U P (F i i') * XU i :=
    ⟨_, fun _ => rfl⟩
  have hσ : ∀ j j', t j j' - σ j * YU j' ∈ Idl U := by
    intro j j'
    have h1 := PhiPsi U P h (u := .C) (v := .C) (by simp) (by simp) (ht j j')
    have h2 := Phi_Idl U P h (hr2 j j')
    rw [map_sub, map_sum] at h2
    simp only [map_sum, hPhiF, Finset.sum_sub_distrib] at h2
    have h3 : ∑ i, ∑ i', vv U i' j * Phi U P (F i i') * ∑ l, S (i, j') l • DZ U l ∈ Idl U :=
      Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun i' _ =>
        Idl_mul_left _ _ (DZsum_mem U _)
    have := Submodule.sub_mem _ (Submodule.sub_mem _ h2 h3) h1
    convert this using 1
    rw [← rdef, σdef]
    simp only [Finset.sum_mul, mul_assoc]
    abel
  -- (j)
  have hsσ : ∀ j, s j - proj .C .B n (σ j) ∈ Idl U := by
    intro j
    refine R1 h hr (u := .C) (by simp) (Submodule.sub_mem _ (hs j) (proj_mem _ _ _ _))
      fun j' => ?_
    have := fixR U (c := YU j') (Y_mem (q := ⟨a, b, d⟩) (K := K) j') (ht j j') (hσ j j')
    rwa [tdef, ← sub_mul] at this
  -- (k)
  have hY : ∑ j, YU j * σ j ∈ Idl U := by
    have : ∑ j, YU j * σ j =
        ∑ i, ∑ i', (∑ j, YU j * vv U i' j) * (Phi U P (F i i') * XU i) := by
      simp only [σdef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun i' _ =>
      Idl_mul_right _ _ (relX_mem U i')
  have hYp : ∑ j, YU j * proj .C .B n (σ j) ∈ Idl U := by
    have := proj_Idl U .B .B (1 + n) hY
    rw [map_sum] at this
    simpa only [proj_mul_left (Y_mem (q := ⟨a, b, d⟩) (K := K) _)] using this
  have hfin : ∑ j, YU j * (s j - proj .C .B n (σ j)) ∈ Idl U :=
    Submodule.sum_mem _ fun j _ => Idl_mul_left _ _ (hsσ j)
  have := Submodule.add_mem _ hfin hYp
  rw [e]
  convert this using 1
  simp only [mul_sub, Finset.sum_sub_distrib, sub_add_cancel]


/-- **BB2.** Left exactness of `J(U)` at `(A,B)`: a relation through `B`. -/
theorem BB2 {n : ℕ} (p : Fin a → FU) (hp : ∀ i, p i ∈ Vw ⟨a, b, d⟩ K .A .B n)
    (hI : ∀ j : Fin b, ∑ i, vv U i j * p i ∈ Idl U) :
    ∃ y, (∃ L, y ∈ Vw ⟨a, b, d⟩ K .B .B L) ∧ ∀ i, p i - XU i * y ∈ Idl U := by
  cases n with
  | zero =>
    refine ⟨0, ⟨0, Submodule.zero_mem _⟩, fun i => ?_⟩
    rw [Vw_zero_of_ne (by simp) (hp i)]; simp
  | succ m =>
  have hpY : ∀ i j', p i * YU j' ∈ Vw ⟨a, b, d⟩ K .A .C (m + 1 + 1) := fun i j' =>
    mul_mem_Vw (hp i) (Y_mem (q := ⟨a, b, d⟩) (K := K) j')
  obtain ⟨N, hN⟩ := Phi_mem_ex W Sᵀ (u := .A) (v := .C) (by simp) (by simp) (m + 1 + 1)
  obtain ⟨r, rdef⟩ : ∃ r : Fin a → Fin b → FW, ∀ i j', r i j' = Phi W Sᵀ (p i * YU j') :=
    ⟨_, fun _ _ => rfl⟩
  have hrm : ∀ i j', r i j' ∈ Vw ⟨a, b, c⟩ K .C .A N := fun i j' => by
    rw [rdef]; exact hN _ (hpY i j')
  -- (1) right relation
  have h1 : ∀ (j' : Fin b) (j : Fin b), ∑ i, r i j' * XW i * YW j ∈ Idl W := by
    intro j' j
    have h0 := Phi_Idl W Sᵀ (coord_symm U P h) (Idl_mul_right U (YU j') (hI j))
    rw [Finset.sum_mul, map_sum] at h0
    have e1 : ∀ i, Phi W Sᵀ (vv U i j * p i * YU j') =
        r i j' * XW i * YW j - r i j' * ∑ k, Pᵀ (i, j) k • DZ W k := by
      intro i
      rw [mul_assoc, Phi_mul W Sᵀ (u := .C) (s := .A) (v := .C) (by simp) (by simp) (by simp)
        (vv_mem U i j) (hpY i j'), Psi_vv U P h, ← rdef, mul_sub, mul_assoc]
    simp only [e1, Finset.sum_sub_distrib] at h0
    have h2 : ∑ i, r i j' * ∑ k, Pᵀ (i, j) k • DZ W k ∈ Idl W :=
      Submodule.sum_mem _ fun i _ => Idl_mul_left _ _ (DZsum_mem W _)
    have := Submodule.add_mem _ h0 h2
    rwa [sub_add_cancel] at this
  have hG : ∀ j', ∑ i, r i j' * XW i ∈ Idl W := by
    intro j'
    refine nrs_of_regular hr .C .B _ _ (Submodule.sum_mem _ fun i _ =>
      mul_mem_Vw (hrm i j') (X_mem (q := ⟨a, b, c⟩) (K := K) i)) fun ar har => ?_
    cases ar with
    | y j =>
      have := h1 j' j
      convert this using 1
      change (∑ i, r i j' * XW i) * YW j = _
      rw [Finset.sum_mul]
    | x _ => exact absurd har (by simp [OrdArrow.src])
    | z _ => exact absurd har (by simp [OrdArrow.src])
  -- (2) left relation
  have h3 : ∀ (i i'' : Fin a), ∑ j', XW i'' * YW j' * r i j' ∈ Idl W := by
    intro i i''
    have h0 := Phi_Idl W Sᵀ (coord_symm U P h) (Idl_mul_left U (p i) (relX_mem U i''))
    rw [Finset.mul_sum, map_sum] at h0
    have e1 : ∀ j', Phi W Sᵀ (p i * (YU j' * vv U i'' j')) =
        XW i'' * YW j' * r i j' - (∑ k, Pᵀ (i'', j') k • DZ W k) * r i j' := by
      intro j'
      rw [← mul_assoc, Phi_mul W Sᵀ (u := .A) (s := .C) (v := .A) (by simp) (by simp)
        (by simp) (hpY i j') (vv_mem U i'' j'), Psi_vv U P h, sub_mul, ← rdef]
    simp only [e1, Finset.sum_sub_distrib] at h0
    have h2 : ∑ j', (∑ k, Pᵀ (i'', j') k • DZ W k) * r i j' ∈ Idl W :=
      Submodule.sum_mem _ fun j' _ => Idl_mul_right _ _ (DZsum_mem W _)
    have := Submodule.add_mem _ h0 h2
    rwa [sub_add_cancel] at this
  have hH : ∀ i, ∑ j', YW j' * r i j' ∈ Idl W := by
    intro i
    refine nls_of_regular hr .B .A _ _ (Submodule.sum_mem _ fun j' _ =>
      mul_mem_Vw (Y_mem (q := ⟨a, b, c⟩) (K := K) j') (hrm i j')) fun ar har => ?_
    cases ar with
    | x i'' =>
      have := h3 i i''
      convert this using 1
      change XW i'' * ∑ j', YW j' * r i j' = _
      simp only [Finset.mul_sum, mul_assoc]
    | y _ => exact absurd har (by simp [OrdArrow.tgt])
    | z _ => exact absurd har (by simp [OrdArrow.tgt])
  have he : ∀ i, ∃ e : Fin a → FW, (∀ i'', e i'' ∈ Vw ⟨a, b, c⟩ K .A .A (N - 1)) ∧
      ∀ j', r i j' - ∑ i'', vv W i'' j' * e i'' ∈ Idl W :=
    fun i => presL_all W (w := .A) N (fun j' => r i j') (fun j' => hrm i j') (hH i)
  choose e hem heI using he
  -- (3) left exactness for W at B
  obtain ⟨F, hF, hFI⟩ := leftB_all hr (w := .B) (N - 1 + 1)
    (fun i'' => ∑ i, e i i'' * XW i)
    (fun i'' => Submodule.sum_mem _ fun i _ =>
      mul_mem_Vw (hem i i'') (X_mem (q := ⟨a, b, c⟩) (K := K) i))
    (fun j' => by
      have h0 : ∑ i, (r i j' - ∑ i'', vv W i'' j' * e i i'') * XW i ∈ Idl W :=
        Submodule.sum_mem _ fun i _ => Idl_mul_right _ _ (heI i j')
      have := Submodule.sub_mem _ (hG j') h0
      convert this using 1
      simp only [sub_mul, Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm)
  have hF' : F ∈ Vw ⟨a, b, c⟩ K .B .B (N - 1) := by
    rwa [show N - 1 + 1 - 1 = N - 1 by omega] at hF
  -- (4) decompose `F`
  obtain ⟨lam, g, eF, hlam, hg, hg0⟩ := decompBB hF'
  -- (5) right presentation
  have hc : ∀ i'' : Fin a, ∃ cc : Fin b → FW, (∀ j, cc j ∈ Vw ⟨a, b, c⟩ K .A .C (N - 1 - 1)) ∧
      ∀ i, (e i i'' - (if i = i'' then lam • (1 : FW) else 0) -
        ∑ j, XW i'' * YW j * g j i) - ∑ j, cc j * vv W i j ∈ Idl W := by
    intro i''
    refine presR_all W (u := .A) (N - 1) _ (fun i => ?_) ?_
    · refine Submodule.sub_mem _ (Submodule.sub_mem _ (hem i i'') ?_) ?_
      · split_ifs
        · exact hlam .A
        · exact Submodule.zero_mem _
      · refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hL : N - 1 < 2
        · rw [hg0 hL]; simp
        · have := mul_mem_Vw (XYW_mem i'' j) (hg j i)
          rwa [show 1 + 1 + (N - 1 - 2) = N - 1 by omega] at this
    · have := hFI i''
      convert this using 1
      rw [eF]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add, Finset.mul_sum, mul_assoc,
        smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      rw [sub_sub, Finset.sum_comm]
  choose cc hcm hcI using hc
  -- (6) transfer back with `Φ`
  obtain ⟨y, ydef⟩ : ∃ y : FU, y = lam • (1 : FU) +
      ∑ i'', ∑ j, YU j * (Phi U P (cc i'' j) * XU i'') := ⟨_, rfl⟩
  have hPhiQ : ∀ i i'', Phi U P ((e i i'' - (if i = i'' then lam • (1 : FW) else 0) -
      ∑ j, XW i'' * YW j * g j i) - ∑ j, cc i'' j * vv W i j) =
      Phi U P (e i i'') - (if i = i'' then lam • (1 : FU) else 0) -
        ∑ j, Phi U P (g j i) * vv U i'' j -
        ∑ j, XU i * YU j * Phi U P (cc i'' j) +
        ∑ j, (∑ l, S (i, j) l • DZ U l) * Phi U P (cc i'' j) := by
    intro i i''
    have eg : ∀ j, Phi U P (XW i'' * YW j * g j i) = Phi U P (g j i) * vv U i'' j := by
      intro j
      rw [Phi_mul U P (u := .A) (s := .C) (v := .A) (by simp) (by simp) (by simp)
        (XYW_mem i'' j) (hg j i), Phi_XY]
    have ec : ∀ j, Phi U P (cc i'' j * vv W i j) =
        XU i * YU j * Phi U P (cc i'' j) - (∑ l, S (i, j) l • DZ U l) * Phi U P (cc i'' j) := by
      intro j
      rw [Phi_mul U P (u := .A) (s := .C) (v := .A) (by simp) (by simp) (by simp)
        (hcm i'' j) (vv_mem W i j), Phi_vv, KL U P h, sub_mul]
    have ei : Phi U P (if i = i'' then lam • (1 : FW) else 0) =
        if i = i'' then lam • (1 : FU) else 0 := by
      split_ifs <;> simp [Phi_one]
    simp only [map_sub, map_sum, eg, ec, ei, Finset.sum_sub_distrib]
    abel
  have hpp : ∀ i, ∑ i'', Phi U P (e i i'') * XU i'' - XU i * y ∈ Idl U := by
    intro i
    have hQ : ∑ i'', (Phi U P (e i i'') - (if i = i'' then lam • (1 : FU) else 0) -
        ∑ j, Phi U P (g j i) * vv U i'' j -
        ∑ j, XU i * YU j * Phi U P (cc i'' j) +
        ∑ j, (∑ l, S (i, j) l • DZ U l) * Phi U P (cc i'' j)) * XU i'' ∈ Idl U :=
      Submodule.sum_mem _ fun i'' _ => by
        rw [← hPhiQ]; exact Idl_mul_right _ _ (Phi_Idl U P h (hcI i'' i))
    have hGg : ∑ i'', ∑ j, Phi U P (g j i) * (vv U i'' j * XU i'') ∈ Idl U := by
      rw [Finset.sum_comm]
      exact Submodule.sum_mem _ fun j _ => by
        rw [← Finset.mul_sum]; exact Idl_mul_left _ _ (relY_mem U j)
    have hD : ∑ i'', ∑ j, (∑ l, S (i, j) l • DZ U l) * (Phi U P (cc i'' j) * XU i'') ∈
        Idl U :=
      Submodule.sum_mem _ fun i'' _ => Submodule.sum_mem _ fun j _ =>
        Idl_mul_right _ _ (DZsum_mem U _)
    have := Submodule.sub_mem _ (Submodule.add_mem _ hQ hGg) hD
    convert this using 1
    simp only [ydef, sub_mul, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_add, Finset.mul_sum, mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    abel
  -- (7) back to `p`
  have hpY' : ∀ i j', p i * YU j' - XU i * (y * YU j') ∈ Idl U := by
    intro i j'
    have hA := PhiPsi U P h (u := .A) (v := .C) (by simp) (by simp) (hpY i j')
    rw [← rdef] at hA
    have hB := Phi_Idl U P h (heI i j')
    have eB : ∀ i'', Phi U P (vv W i'' j' * e i i'') =
        Phi U P (e i i'') * (XU i'' * YU j') -
          Phi U P (e i i'') * ∑ l, S (i'', j') l • DZ U l := by
      intro i''
      rw [Phi_mul U P (u := .C) (s := .A) (v := .A) (by simp) (by simp) (by simp)
        (vv_mem W i'' j') (hem i i''), Phi_vv, KL U P h, mul_sub]
    simp only [map_sub, map_sum, eB, Finset.sum_sub_distrib] at hB
    have hD : ∑ i'', Phi U P (e i i'') * ∑ l, S (i'', j') l • DZ U l ∈ Idl U :=
      Submodule.sum_mem _ fun i'' _ => Idl_mul_left _ _ (DZsum_mem U _)
    have hP := Idl_mul_right U (YU j') (hpp i)
    have := Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hB hA) hD) hP
    convert this using 1
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    abel
  refine ⟨proj .B .B m y, ⟨m, proj_mem _ _ _ _⟩, fun i => ?_⟩
  have hXy : XU i * proj .B .B m y ∈ Vw ⟨a, b, d⟩ K .A .B (m + 1) := by
    have := mul_mem_Vw (X_mem (q := ⟨a, b, d⟩) (K := K) i) (proj_mem (q := ⟨a, b, d⟩) (K := K) .B .B m y)
    rwa [Nat.add_comm] at this
  refine R1 h hr (u := .A) (by simp) (Submodule.sub_mem _ (hp i) hXy) fun j' => ?_
  have hpY1 : p i * YU j' ∈ Vw ⟨a, b, d⟩ K .A .C (1 + (m + 1)) := by
    rw [Nat.add_comm]; exact hpY i j'
  have := fixL U (X_mem (q := ⟨a, b, d⟩) (K := K) i) hpY1 (hpY' i j')
  rw [proj_mul_right (Y_mem (q := ⟨a, b, d⟩) (K := K) j')] at this
  rwa [sub_mul, mul_assoc]

end

end TriangularGinzburg.Mutation
