module

public import TriangularGinzburg.Mutation.BB
public import TriangularGinzburg.Mutation.Hilbert

/-! # Dimensions of the mutated Jacobian algebra

From exactness of the left complex at `B` we compute the dimensions of the row `B` of
`J(U)`; the column `B` is obtained from the opposite pair, and the corners from the corner
isomorphism. Together with the socle statements this proves that mutation preserves
Ginzburg regularity over a field. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem Reverse

/-! ### Dimension count along exact sequences -/

section Lin
variable {K : Type*} [Field K]
variable {S₀ S₁ S₂ S₃ : Type*} [AddCommGroup S₀] [Module K S₀]
    [AddCommGroup S₁] [Module K S₁] [AddCommGroup S₂] [Module K S₂] [AddCommGroup S₃] [Module K S₃]
    [FiniteDimensional K S₀] [FiniteDimensional K S₁] [FiniteDimensional K S₂]
    [FiniteDimensional K S₃]

theorem finrank_exact4 (f : S₀ →ₗ[K] S₁) (g : S₁ →ₗ[K] S₂) (h : S₂ →ₗ[K] S₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) :
    finrank K S₁ + finrank K S₃ = finrank K S₂ + finrank K S₀ := by
  have e1 := g.finrank_range_add_finrank_ker
  have e2 := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh, finrank_top, hgh.linearMap_ker_eq] at e2
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf] at e1
  omega

theorem finrank_exact3 (g : S₁ →ₗ[K] S₂) (h : S₂ →ₗ[K] S₃)
    (hg : Function.Injective g) (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    finrank K S₁ + finrank K S₃ = finrank K S₂ := by
  have e2 := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh, finrank_top, hgh.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hg] at e2
  omega

end Lin

variable {K : Type*} [Field K] {q : ArrowCounts}

/-- Length zero: `J(u,v)₀` is spanned by the trivial path. -/
theorem finrank_Jc_zero (V : Potential q K) (u v : Vertex) :
    (finrank K (Jc V u v 0) : ℤ) = H q u v 0 := by
  rw [H_zero]
  have hbot : (Idl V).comap (Vw q K u v 0).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ hI
    have : x = 0 := Idl_short V (by norm_num) hx hI
    subst this
    exact (Submodule.mem_bot K).mpr rfl
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq]
  split_ifs with huv
  · subst huv
    have e : Vw q K u u 0 = K ∙ (1 : Fr q K) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨r, rfl⟩ := Vw_zero_self hx
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact wd_mem_Vw (K := K) (u := u) (v := u) (w := []) rfl
    rw [e, finrank_span_singleton one_ne_zero]
    simp
  · have e : Vw q K u v 0 = ⊥ :=
      eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (Vw_zero_of_ne huv hx)
    rw [e, finrank_bot]
    simp

/-! ### The left complex at `B` -/

section RowB
variable {V : Potential q K} (v : Vertex)
  (hinj : ∀ n x, x ∈ Vw q K .B v n → (∀ i, X i * x ∈ Idl V) → x ∈ Idl V)
  (hex : ∀ n (p : Fin q.a → Fr q K), (∀ i, p i ∈ Vw q K .A v n) →
    (∀ j, ∑ i, vv V i j * p i ∈ Idl V) →
    ∃ y, (∃ L, y ∈ Vw q K .B v L) ∧ ∀ i, p i - X i * y ∈ Idl V)

theorem rowB_one :
    finrank K (Jc V .B v 1) = q.b * finrank K (Jc V .C v 0) := by
  have hV3 := LY_V (K := K) (q := q) v 0
  have hh := jmap (I := piV q.b (Idl V)) (I' := Idl V) LY hV3 (LY_I V v)
  have hhs : Function.Surjective (jmap (I := piV q.b (Idl V)) (I' := Idl V) LY hV3 (LY_I V v)) :=
    jmap_surjective _ _ _ (LY_surj v 0)
  have hhi : Function.Injective (jmap (I := piV q.b (Idl V)) (I' := Idl V) LY hV3 (LY_I V v)) :=
    jmap_injective _ _ _ fun s hs hY => by
      rw [LY_apply] at hY
      have := pres_left_zero V s (fun j => mem_piV.mp hs j) hY
      exact mem_piV.mpr fun j => by rw [this j]; exact Submodule.zero_mem _
  have := (LinearEquiv.ofBijective _ ⟨hhi, hhs⟩).finrank_eq
  rw [finrank_SQ_pi] at this
  exact this.symm

include hex in
theorem rowB_two :
    finrank K (Jc V .B v 2) + q.a * finrank K (Jc V .A v 0) =
      q.b * finrank K (Jc V .C v 1) := by
  have eC : Vw q K .C v (1 + 0) = Vw q K .C v 1 := vw_eq (by omega)
  have eB : Vw q K .B v (1 + 1) = Vw q K .B v 2 := vw_eq (by omega)
  have hV2 := Lal_V V v 0
  rw [eC] at hV2
  have hV3 := LY_V (K := K) (q := q) v 1
  rw [eB] at hV3
  let g := jmap (I := piV q.a (Idl V)) (I' := piV q.b (Idl V)) (Lal V) hV2 (Lal_I V v)
  let hh := jmap (I := piV q.b (Idl V)) (I' := Idl V) LY hV3 (LY_I V v)
  have hhs : Function.Surjective hh := jmap_surjective _ _ _ (LY_surj v 1)
  have hgh : Function.Exact g hh :=
    jmap_exact _ _ _ _ _ _ (fun x _ => LY_Lal V x) (leftB_exact_CB v 0)
  have hg : Function.Injective g := jmap_injective _ _ _ fun p hp hL => by
    obtain ⟨y, ⟨L, hy⟩, hpy⟩ := hex 0 p (fun i => mem_piV.mp hp i)
      (fun j => by have := mem_piV.mp hL j; rwa [Lal_apply] at this)
    exact mem_piV.mpr fun i =>
      fixL0 V (X_mem (q := q) (K := K) i) hy (mem_piV.mp hp i) (hpy i)
  have := finrank_exact3 g hh hg hgh hhs
  rw [finrank_SQ_pi, finrank_SQ_pi] at this
  try simp only [Jc] at *
  omega

include hinj hex in
theorem rowB_succ (n : ℕ) :
    q.a * finrank K (Jc V .A v (n + 1)) + finrank K (Jc V .B v (n + 3)) =
      q.b * finrank K (Jc V .C v (n + 2)) + finrank K (Jc V .B v n) := by
  have eA : Vw q K .A v (1 + n) = Vw q K .A v (n+1) := vw_eq (by omega)
  have eC : Vw q K .C v (1 + (n+1)) = Vw q K .C v (n+2) := vw_eq (by omega)
  have eB : Vw q K .B v (1 + (n+2)) = Vw q K .B v (n+3) := vw_eq (by omega)
  have hV1 := LX_V (K := K) (q := q) v n
  rw [eA] at hV1
  have hV2 := Lal_V V v (n+1)
  rw [eC] at hV2
  have hV3 := LY_V (K := K) (q := q) v (n+2)
  rw [eB] at hV3
  let f := jmap (V := Vw q K .B v n) (I := Idl V) (I' := piV q.a (Idl V)) LX hV1
    (LX_I V v)
  let g := jmap (I := piV q.a (Idl V)) (I' := piV q.b (Idl V)) (Lal V) hV2 (Lal_I V v)
  let hh := jmap (I := piV q.b (Idl V)) (I' := Idl V) LY hV3 (LY_I V v)
  have hf : Function.Injective f := jmap_injective _ _ _ fun x hx hX =>
    hinj n x hx fun i => mem_piV.mp hX i
  have hhs : Function.Surjective hh := jmap_surjective _ _ _ (LY_surj v (n+2))
  have hgh : Function.Exact g hh :=
    jmap_exact _ _ _ _ _ _ (fun x _ => LY_Lal V x) (leftB_exact_CB v (n+1))
  have hfg : Function.Exact f g :=
    jmap_exact _ _ _ _ _ _ (fun x _ => Lal_LX V x) fun p hp hL => by
      obtain ⟨y, -, hpy⟩ := hex (n + 1) p (fun i => mem_piV.mp hp i)
        (fun j => by have := mem_piV.mp hL j; rwa [Lal_apply] at this)
      refine ⟨proj .B v n y, proj_mem _ _ _ _, mem_piV.mpr fun i => ?_⟩
      have hpi : p i ∈ Vw q K .A v (1 + n) := by rw [Nat.add_comm]; exact mem_piV.mp hp i
      exact fixL V (X_mem (q := q) (K := K) i) hpi (hpy i)
  have := finrank_exact4 f g hh hf hfg hgh hhs
  rw [finrank_SQ_pi, finrank_SQ_pi] at this
  try simp only [Jc] at *
  omega

end RowB

/-! ### The mutation pair -/

section Pair
open Matrix
open scoped Matrix
variable {a b c d : ℕ}
variable (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K)
variable {W : Potential ⟨a, b, c⟩ K} {S : Matrix (Fin a × Fin b) (Fin d) K}

theorem coord_card (h : Coordinates (flatten W) P (flatten U)ᵀ S) : c + d = a * b := by
  obtain ⟨hPM, hPS, hQM, hQS, hMS⟩ := h
  let F : ((Fin c → K) × (Fin d → K)) →ₗ[K] (Fin a × Fin b → K) :=
    (flatten W).mulVecLin.coprod S.mulVecLin
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h1 := congrArg (P *ᵥ ·) hxy
      have h2 := congrArg ((flatten U)ᵀ *ᵥ ·) hxy
      simp only [F, LinearMap.coprod_apply, Matrix.mulVecLin_apply, mulVec_add, mulVec_mulVec,
        hPM, hPS, hQM, hQS, one_mulVec, zero_mulVec, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2
    · intro z
      refine ⟨(P *ᵥ z, (flatten U)ᵀ *ᵥ z), ?_⟩
      simp only [F, LinearMap.coprod_apply, Matrix.mulVecLin_apply, mulVec_mulVec, ← add_mulVec,
        hMS, one_mulVec]
  have := (LinearEquiv.ofBijective F hF).finrank_eq
  simpa [Module.finrank_prod, Module.finrank_fin_fun, Fintype.card_prod] using this

section
variable (h : Coordinates (flatten W) P (flatten U)ᵀ S) (hr : GinzburgRegular W)
include h

theorem H_pair (u v : Vertex) (m : ℕ) :
    H ⟨a, b, d⟩ u v m = H ⟨a, b, a * b - c⟩ u v m := by
  have : d = a * b - c := by have := coord_card U P h; omega
  subst this; rfl

include hr

theorem dimU_corner {u v : Vertex} (hu : u ≠ .B) (hv : v ≠ .B) (m : ℕ) :
    (finrank K (Jc U u v m) : ℤ) = H ⟨a, b, d⟩ u v m := by
  have hc : c ≤ a * b := by have := coord_card U P h; omega
  have hW := finrank_Jc_H (cd_of_regular hr)
  rw [H_pair U P h]
  cases u <;> cases v <;> simp at hu hv
  · rw [corner_finrank (U := U) (P := P) h (u := .A) (v := .A) (m := m) (m' := m) (by simp)
      (by simp) (by simp [Mutation.dl]), hW]
    exact (H_mutation_AA ⟨a, b, c⟩ hc m).symm
  · cases m with
    | zero => rw [finrank_Jc_zero, H_zero, H_zero]
    | succ k =>
      rw [corner_finrank (U := U) (P := P) h (u := .C) (v := .A) (m := k) (m' := k + 1)
        (by simp) (by simp) (by simp [Mutation.dl]), hW]
      exact (H_mutation_AC ⟨a, b, c⟩ hc k).symm
  · rw [corner_finrank (U := U) (P := P) h (u := .A) (v := .C) (m := m + 1) (m' := m)
      (by simp) (by simp) (by simp [Mutation.dl]), hW]
    exact (H_mutation_CA ⟨a, b, c⟩ hc m).symm
  · rw [corner_finrank (U := U) (P := P) h (u := .C) (v := .C) (m := m) (m' := m) (by simp)
      (by simp) (by simp [Mutation.dl]), hW]
    exact (H_mutation_CC ⟨a, b, c⟩ hc m).symm

/-- Induction along the left complex at `B`, given its exactness. -/
theorem rowB_induct {q : ArrowCounts} {V : Potential q K} (v : Vertex)
    (hinj : ∀ n x, x ∈ Vw q K .B v n → (∀ i, X i * x ∈ Idl V) → x ∈ Idl V)
    (hex : ∀ n (p : Fin q.a → Fr q K), (∀ i, p i ∈ Vw q K .A v n) →
      (∀ j, ∑ i, vv V i j * p i ∈ Idl V) →
      ∃ y, (∃ L, y ∈ Vw q K .B v L) ∧ ∀ i, p i - X i * y ∈ Idl V)
    (hA : ∀ m, (finrank K (Jc V .A v m) : ℤ) = H q .A v m)
    (hC : ∀ m, (finrank K (Jc V .C v m) : ℤ) = H q .C v m) :
    ∀ m, (finrank K (Jc V .B v m) : ℤ) = H q .B v m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 => exact finrank_Jc_zero V _ _
  | 1 =>
    have e := rowB_one (V := V) v
    have f := firstB q v 0
    simp at f
    rw [f]; push_cast [e]; rw [hC]
  | 2 =>
    have e := rowB_two (V := V) v hex
    have f := firstB q v 1
    simp only [le_refl, ite_true, show ¬ 2 ≤ 1 by omega, ite_false, add_zero] at f
    have e' : (finrank K (Jc V .B v 2) : ℤ) + q.a * finrank K (Jc V .A v 0) =
        q.b * finrank K (Jc V .C v 1) := by exact_mod_cast e
    rw [f, hA, hC] at *
    linarith
  | n + 3 =>
    have e := rowB_succ (V := V) v hinj hex n
    have f := firstB q v (n + 2)
    simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ite_true,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at f
    have e' : (q.a : ℤ) * finrank K (Jc V .A v (n + 1)) + finrank K (Jc V .B v (n + 3)) =
        q.b * finrank K (Jc V .C v (n + 2)) + finrank K (Jc V .B v n) := by exact_mod_cast e
    rw [hA, hC, ih n (by omega)] at e'
    rw [show n + 3 = n + 2 + 1 by rfl, f]
    linarith

theorem dimU_rowB {v : Vertex} (hv : v ≠ .B) (m : ℕ) :
    (finrank K (Jc U .B v m) : ℤ) = H ⟨a, b, d⟩ .B v m :=
  rowB_induct U P h hr v (fun _ _ hx hX => T1 U P h hr hv hx hX)
    (fun _ p hp hI => T2 U P h hr hv p hp hI)
    (dimU_corner U P h hr (by simp) hv) (dimU_corner U P h hr (by simp) hv) m


/-- The column `B` of `J(U)`, from the row `B` of the opposite pair. -/
theorem dimU_colB {u : Vertex} (hu : u ≠ .B) (m : ℕ) :
    (finrank K (Jc U u .B m) : ℤ) = H ⟨a, b, d⟩ u .B m := by
  have hop := dimU_rowB (a := b) (b := a) (c := c) (d := d) (op U) _ (coord_op h)
    (regular_op (q := ⟨a, b, c⟩) (W := W) hr) (v := flip u) (by cases u <;> simp_all) m
  rw [finrank_Jc] at hop
  have e2 : finrank K (H0corner K U u .B m) =
      finrank K (H0corner K (op (q := ⟨a, b, d⟩) U) .B (flip u) m) := by
    rw [finrank_H0corner_op, flip_flip]
  rw [finrank_Jc, e2, ← H_swap_eq ⟨a, b, d⟩ u .B m]
  exact hop

theorem dimU_BB (ha : 0 < a) (m : ℕ) :
    (finrank K (Jc U .B .B m) : ℤ) = H ⟨a, b, d⟩ .B .B m :=
  rowB_induct U P h hr .B (fun _ _ hx hX => BB1 U P h hr ha hx hX)
    (fun _ p hp hI => BB2 U P h hr p hp hI)
    (dimU_colB U P h hr (by simp)) (dimU_colB U P h hr (by simp)) m

theorem correctDimensions_U (ha : 0 < a) : CorrectDimensions U := by
  intro u v m
  rw [← finrank_Jc]
  by_cases hu : u = .B
  · subst hu
    by_cases hv : v = .B
    · subst hv; exact dimU_BB U P h hr ha m
    · exact dimU_rowB U P h hr hv m
  · by_cases hv : v = .B
    · subst hv; exact dimU_colB U P h hr hu m
    · exact dimU_corner U P h hr hu hv m

theorem nls_U (ha : 0 < a) : NLS U := by
  intro u w m x hx hs
  cases u with
  | A =>
    have hZ : ∀ y, y ∈ Vw ⟨a, b, d⟩ K .A .C (m + 1) → (∀ l, wd [.z l] * y ∈ Idl U) → y ∈ Idl U :=
      fun y hy hZ => L3A U P h hr (w := .C) (by simp) hy hZ
    by_cases hw : w = .B
    · subst hw
      refine R1 h hr (u := .A) (by simp) hx fun j => ?_
      refine hZ _ (mul_mem_Vw hx (Y_mem (q := ⟨a, b, d⟩) (K := K) j)) fun l => ?_
      rw [← mul_assoc]; exact Idl_mul_right _ _ (hs (.z l) rfl)
    · exact L3A U P h hr hw hx fun l => hs (.z l) rfl
  | B =>
    by_cases hw : w = .B
    · subst hw; exact BB1 U P h hr ha hx fun i => hs (.x i) rfl
    · exact T1 U P h hr hw hx fun i => hs (.x i) rfl
  | C =>
    by_cases hw : w = .B
    · subst hw
      refine R1 h hr (u := .C) (by simp) hx fun j => ?_
      refine L3C U P h hr (w := .C) (by simp) (mul_mem_Vw hx (Y_mem (q := ⟨a, b, d⟩) (K := K) j))
        fun j' => ?_
      rw [← mul_assoc]; exact Idl_mul_right _ _ (hs (.y j') rfl)
    · exact L3C U P h hr hw hx fun j => hs (.y j) rfl

/-- **Mutation preserves Ginzburg regularity** (over a field). -/
theorem mutation_regular (ha : 0 < a) : GinzburgRegular U :=
  (regular_iff_dimensions_and_socle U).mpr
    ⟨correctDimensions_U U P h hr ha, noLeftSocle_of_nls (nls_U U P h hr ha)⟩

end

theorem regular_of_quotientTensor {W : Potential ⟨a, b, c⟩ K} {U : Potential ⟨a, b, d⟩ K}
    (ha : 0 < a) (hW : GinzburgRegular W) (hq : QuotientTensor W U) : GinzburgRegular U := by
  obtain ⟨P, S, h⟩ := hq
  exact mutation_regular U P h hW ha

end Pair

end TriangularGinzburg.Mutation
