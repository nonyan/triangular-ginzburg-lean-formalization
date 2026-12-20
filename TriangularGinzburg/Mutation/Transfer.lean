module

public import TriangularGinzburg.Mutation.Corner
public import TriangularGinzburg.Mutation.RightB

/-! Transport of exactness and socle facts from `J(W)` to `J(U)` through the
corner maps, for targets `w` in the corner `{A, C}`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem Reverse
open scoped Matrix

section General
variable {q : ArrowCounts} {K : Type*} [Field K]

theorem Vw_zero_of_ne {u v : Vertex} (h : u ≠ v) {x : Fr q K} (hx : x ∈ Vw q K u v 0) :
    x = 0 := by
  apply co_injective
  rw [map_zero]
  ext w
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  obtain ⟨hv, hl⟩ := mem_Vw.mp hx w (Finsupp.mem_support_iff.mpr hne)
  rw [List.length_eq_zero_iff] at hl
  subst hl
  exact h hv

theorem fixL (W : Potential q K) {u' u v : Vertex} {ℓ n : ℕ} {c p y : Fr q K}
    (hc : c ∈ Vw q K u' u ℓ) (hp : p ∈ Vw q K u' v (ℓ + n)) (hI : p - c * y ∈ Idl W) :
    p - c * proj u v n y ∈ Idl W := by
  have := proj_Idl W u' v (ℓ + n) hI
  rwa [map_sub, proj_of_mem hp, proj_mul_left hc] at this

theorem fixL0 (W : Potential q K) {u' u v : Vertex} {ℓ L : ℕ} {c p y : Fr q K}
    (hc : c ∈ Vw q K u' u (ℓ + 1)) (hy : y ∈ Vw q K u v L) (hp : p ∈ Vw q K u' v 0)
    (hI : p - c * y ∈ Idl W) : p ∈ Idl W := by
  have := proj_Idl W u' v 0 hI
  rwa [map_sub, proj_of_mem hp, proj_eq_zero_of_length (mul_mem_Vw hc hy) (by omega),
    sub_zero] at this

theorem fixR (W : Potential q K) {u v' v : Vertex} {ℓ n : ℕ} {c p y : Fr q K}
    (hc : c ∈ Vw q K v' v ℓ) (hp : p ∈ Vw q K u v (n + ℓ)) (hI : p - y * c ∈ Idl W) :
    p - proj u v' n y * c ∈ Idl W := by
  have := proj_Idl W u v (n + ℓ) hI
  rwa [map_sub, proj_of_mem hp, proj_mul_right hc] at this

theorem fixR0 (W : Potential q K) {u v' v : Vertex} {ℓ L : ℕ} {c p y : Fr q K}
    (hc : c ∈ Vw q K v' v (ℓ + 1)) (hy : y ∈ Vw q K u v' L) (hp : p ∈ Vw q K u v 0)
    (hI : p - y * c ∈ Idl W) : p ∈ Idl W := by
  have := proj_Idl W u v 0 hI
  rwa [map_sub, proj_of_mem hp, proj_eq_zero_of_length (mul_mem_Vw hy hc) (by omega),
    sub_zero] at this

theorem exists_stripY {w : Vertex} {n : ℕ} {x : Fr q K} (hx : x ∈ Vw q K .B w (n+1)) :
    ∃ s : Fin q.b → Fr q K, x = ∑ j, Y j * s j ∧ ∀ j, s j ∈ Vw q K .C w n :=
  ⟨fun j => stripY j x, stripY_reconstruct hx⟩

/-- Right presentation at `B`, all lengths. -/
theorem presR_all (W : Potential q K) {u : Vertex} (N : ℕ) (g : Fin q.a → Fr q K)
    (hg : ∀ i, g i ∈ Vw q K u .A N) (h : ∑ i, g i * X i ∈ Idl W) :
    ∃ c : Fin q.b → Fr q K, (∀ j, c j ∈ Vw q K u .C (N - 1)) ∧
      ∀ i, g i - ∑ j, c j * vv W i j ∈ Idl W := by
  cases N with
  | zero =>
    refine ⟨0, fun j => Submodule.zero_mem _, fun i => ?_⟩
    rw [pres_right_zero W g hg h i]
    simp
  | succ N =>
    obtain ⟨c, hc, hcI⟩ := pres_right W g hg h
    exact ⟨c, hc, hcI⟩

/-- Left presentation at `B`, all lengths. -/
theorem presL_all (W : Potential q K) {w : Vertex} (N : ℕ) (s : Fin q.b → Fr q K)
    (hs : ∀ j, s j ∈ Vw q K .C w N) (h : ∑ j, Y j * s j ∈ Idl W) :
    ∃ p : Fin q.a → Fr q K, (∀ i, p i ∈ Vw q K .A w (N - 1)) ∧
      ∀ j, s j - ∑ i, vv W i j * p i ∈ Idl W := by
  cases N with
  | zero =>
    refine ⟨0, fun i => Submodule.zero_mem _, fun j => ?_⟩
    rw [pres_left_zero W s hs h j]
    simp
  | succ N =>
    obtain ⟨p, hp, hpI⟩ := pres_left W s hs h
    exact ⟨p, hp, hpI⟩

/-- The right complex at `B` for a regular potential and `w ≠ B`, all lengths. -/
theorem rightB_all {W : Potential q K} (hr : GinzburgRegular W) {w : Vertex} (hw : w ≠ .B)
    (N : ℕ) (r : Fin q.b → Fr q K) (hrN : ∀ j, r j ∈ Vw q K w .C N)
    (h : ∀ i, ∑ j, r j * vv W i j ∈ Idl W) :
    ∃ t : Fin q.a → Fr q K, (∀ i, t i ∈ Vw q K w .A (N - 2)) ∧
      ∀ j, r j - ∑ i, t i * (X i * Y j) ∈ Idl W := by
  cases N with
  | zero =>
    refine ⟨0, fun i => Submodule.zero_mem _, fun j => ?_⟩
    simpa using rightB_exact_zero hr w r hrN h j
  | succ M =>
    obtain ⟨t₀, ht₀, ht₀I⟩ := rightB_exact hr w M r hrN h
    cases M with
    | zero =>
      refine ⟨0, fun i => Submodule.zero_mem _, fun j => ?_⟩
      have := ht₀I j
      rw [Vw_zero_of_ne hw ht₀, zero_mul, sub_zero] at this
      simpa using this
    | succ M =>
      obtain ⟨t, et, ht⟩ := stripX_reconstruct ht₀
      refine ⟨t, ht, fun j => ?_⟩
      have := ht₀I j
      rwa [et, Finset.sum_mul, Finset.sum_congr rfl fun i _ => mul_assoc (t i) (X i) (Y j)]
        at this

end General

variable {a b c d : ℕ} {K : Type*} [Field K]
variable (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K)
variable {W : Potential ⟨a, b, c⟩ K} {S : Matrix (Fin a × Fin b) (Fin d) K}

local notation "XU" => X (q := ArrowCounts.mk a b d) (K := K)
local notation "YU" => Y (q := ArrowCounts.mk a b d) (K := K)
local notation "XW" => X (q := ArrowCounts.mk a b c) (K := K)
local notation "YW" => Y (q := ArrowCounts.mk a b c) (K := K)

theorem PhiPsi (h : Coordinates (flatten W) P (flatten U)ᵀ S) {u v : Vertex} (hu : u ≠ .B)
    (hv : v ≠ .B) {m : ℕ} {x : Fr ⟨a, b, d⟩ K} (hx : x ∈ Vw _ K u v m) :
    Phi U P (Phi W Sᵀ x) - x ∈ Idl U := by
  have := PsiPhi W Sᵀ (coord_symm U P h) hu hv hx
  simpa using this

theorem Phi_mem_ex {u v : Vertex} (hu : u ≠ .B) (hv : v ≠ .B) (m : ℕ) :
    ∃ N : ℕ, ∀ x ∈ Vw ⟨a, b, c⟩ K u v m, Phi U P x ∈ Vw ⟨a, b, d⟩ K v u N := by
  by_cases hm : 0 ≤ (m : ℤ) + dl u v
  · exact ⟨((m : ℤ) + dl u v).toNat, fun x hx => Phi_mem U P hu hv (by omega) hx⟩
  · refine ⟨0, fun x hx => ?_⟩
    have : u = .A ∧ v = .C ∧ m = 0 := by
      cases u <;> cases v <;> simp_all [dl] <;> omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    rw [Vw_zero_of_ne (by simp) hx, map_zero]
    exact Submodule.zero_mem _

theorem Phi_vv (W' : Potential ⟨a, b, c⟩ K) (i : Fin a) (j : Fin b) :
    Phi U P (vv W' i j) = ∑ k, W' i j k • zImg (d := d) P k := by
  simp only [vv, map_sum, map_smul, Phi_Z]

section
variable (h : Coordinates (flatten W) P (flatten U)ᵀ S) (hr : GinzburgRegular W)
include h hr

/-- **T1.** No left socle of `J(U)` at `B` for targets in the corner. -/
theorem T1 {w : Vertex} (hw : w ≠ .B) {n : ℕ} {x : Fr ⟨a, b, d⟩ K}
    (hx : x ∈ Vw _ K .B w n) (hX : ∀ i : Fin a, XU i * x ∈ Idl U) : x ∈ Idl U := by
  cases n with
  | zero => rw [Vw_zero_of_ne (Ne.symm hw) hx]; exact Submodule.zero_mem _
  | succ n =>
  obtain ⟨s, e, hs⟩ := exists_stripY hx
  obtain ⟨N, hN⟩ := Phi_mem_ex W Sᵀ (u := .C) (v := w) (by simp) hw n
  have hrI : ∀ i : Fin a, ∑ j : Fin b, Phi W Sᵀ (s j) * vv W i j ∈ Idl W := by
    intro i
    have h1 := Phi_Idl W Sᵀ (coord_symm U P h) (hX i)
    rw [e, Finset.mul_sum, map_sum] at h1
    have e1 : ∀ j : Fin b, Phi W Sᵀ (XU i * (YU j * s j)) = Phi W Sᵀ (s j) * vv W i j := by
      intro j
      have hxy : X (q := ⟨a, b, d⟩) (K := K) i * Y (q := ⟨a, b, d⟩) (K := K) j ∈ Vw _ K .A .C (1 + 1) :=
        mul_mem_Vw (X_mem (q := ⟨a, b, d⟩) (K := K) i) (Y_mem (q := ⟨a, b, d⟩) (K := K) j)
      rw [← mul_assoc, Phi_mul W Sᵀ (u := .A) (s := .C) (v := w) (by simp) (by simp) hw
        hxy (hs j), Phi_XY]
    simp only [e1] at h1
    exact h1
  have hrN : ∀ j : Fin b, Phi W Sᵀ (s j) ∈ Vw ⟨a, b, c⟩ K w .C N := by
    intro j
    have := hN (s j) (hs j)
    exact this
  obtain ⟨t, ht, htI⟩ := rightB_all hr hw N (fun (j : Fin b) => Phi W Sᵀ (s j)) hrN hrI
  have hsI : ∀ j : Fin b, s j - ∑ i : Fin a, vv U i j * Phi U P (t i) ∈ Idl U := by
    intro j
    have h1 := PhiPsi U P h (u := .C) (v := w) (by simp) hw (hs j)
    have h2 := Phi_Idl U P h (htI j)
    rw [map_sub, map_sum] at h2
    have e2 : ∀ i : Fin a, Phi U P (t i * (XW i * YW j)) = vv U i j * Phi U P (t i) := fun (i : Fin a) => by
      rw [Phi_mul U P (u := w) (s := .A) (v := .C) hw (by simp) (by simp) (ht i)
        (mul_mem_Vw (X_mem (q := ⟨a, b, c⟩) (K := K) i) (Y_mem (q := ⟨a, b, c⟩) (K := K) j)), Phi_XY]
    simp only [e2] at h2
    have := Submodule.sub_mem _ h2 h1
    convert this using 1
    abel
  have hA : ∑ j : Fin b, YU j * (s j - ∑ i : Fin a, vv U i j * Phi U P (t i)) ∈ Idl U :=
    Submodule.sum_mem _ fun (j : Fin b) _ => Idl_mul_left _ _ (hsI j)
  have hB : ∑ i : Fin a, (∑ j : Fin b, Y j * vv U i j) * Phi U P (t i) ∈ Idl U :=
    Submodule.sum_mem _ fun (i : Fin a) _ => Idl_mul_right _ _ (relX_mem U i)
  have h3 : ∑ j : Fin b, YU j * (s j - ∑ i : Fin a, vv U i j * Phi U P (t i)) +
      ∑ i : Fin a, (∑ j : Fin b, YU j * vv U i j) * Phi U P (t i) = ∑ j : Fin b, YU j * s j := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (f := fun i j => Y j * (vv U i j * Phi U P (t i)))]
    abel
  rw [e, ← h3]
  exact Submodule.add_mem _ hA hB

/-- **T2.** Exactness of the left complex of `J(U)` at `J(A,w)^a`, `w` in the corner,
up to lengths. -/
theorem T2 {w : Vertex} (hw : w ≠ .B) {n : ℕ} (p : Fin a → Fr ⟨a, b, d⟩ K)
    (hp : ∀ i : Fin a, p i ∈ Vw _ K .A w n) (hI : ∀ j : Fin b, ∑ i : Fin a, vv U i j * p i ∈ Idl U) :
    ∃ y : Fr ⟨a, b, d⟩ K, (∃ L, y ∈ Vw _ K .B w L) ∧ ∀ i : Fin a, p i - XU i * y ∈ Idl U := by
  obtain ⟨N, hN⟩ := Phi_mem_ex W Sᵀ (u := .A) (v := w) (by simp) hw n
  let g : Fin a → Fr ⟨a, b, c⟩ K := fun (i : Fin a) => Phi W Sᵀ (p i)
  have hgN : ∀ i : Fin a, g i ∈ Vw _ K w .A N := fun (i : Fin a) => hN _ (hp i)
  -- `∑ᵢ gᵢ xᵢ yⱼ ∈ I`
  have hD : ∀ j : Fin b, ∑ i : Fin a, g i * (XW i * YW j) ∈ Idl W := by
    intro j
    have h1 := Phi_Idl W Sᵀ (coord_symm U P h) (hI j)
    rw [map_sum] at h1
    have e1 : ∀ i : Fin a, Phi W Sᵀ (vv U i j * p i) =
        g i * (XW i * YW j) - g i * ∑ k, Pᵀ (i, j) k • DZ W k := fun (i : Fin a) => by
      change _ = Phi W Sᵀ (p i) * _ - Phi W Sᵀ (p i) * _
      rw [Phi_mul W Sᵀ (u := .C) (s := .A) (v := w) (by simp) (by simp) hw (vv_mem U i j) (hp i),
        Psi_vv U P h, mul_sub]
    simp only [e1, Finset.sum_sub_distrib] at h1
    have h2 : ∑ i : Fin a, g i * ∑ k, Pᵀ (i, j) k • DZ W k ∈ Idl W :=
      Submodule.sum_mem _ fun (i : Fin a) _ => Idl_mul_left _ _
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (DZ_mem W k))
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this
  have hGm : ∑ i : Fin a, g i * XW i ∈ Vw ⟨a, b, c⟩ K w .B (N + 1) :=
    Submodule.sum_mem _ fun (i : Fin a) _ => mul_mem_Vw (hgN i) (X_mem (q := ⟨a, b, c⟩) (K := K) i)
  have hG : ∑ i : Fin a, g i * XW i ∈ Idl W := by
    refine nrs_of_regular hr w .B (N + 1) _ hGm fun e he => ?_
    cases e with
    | y j =>
      have := hD j
      rwa [Finset.sum_mul, Finset.sum_congr rfl fun (i : Fin a) _ => mul_assoc (g i) (XW i) (YW j)]
    | x _ => exact absurd he (by simp [OrdArrow.src])
    | z _ => exact absurd he (by simp [OrdArrow.src])
  obtain ⟨cc, hcc, hccI⟩ := presR_all W N g hgN hG
  obtain ⟨M, hM⟩ := Phi_mem_ex U P (u := w) (v := .C) hw (by simp) (N - 1)
  refine ⟨∑ j : Fin b, YU j * Phi U P (cc j), ⟨1 + M, Submodule.sum_mem _ fun (j : Fin b) _ =>
    mul_mem_Vw (Y_mem (q := ⟨a, b, d⟩) (K := K) j) (hM _ (hcc j))⟩, fun (i : Fin a) => ?_⟩
  have h1 := PhiPsi U P h (u := .A) (v := w) (by simp) hw (hp i)
  have h2 := Phi_Idl U P h (hccI i)
  rw [map_sub, map_sum] at h2
  have e2 : ∀ j : Fin b, Phi U P (cc j * vv W i j) =
      XU i * YU j * Phi U P (cc j) - (∑ l, S (i, j) l • DZ U l) * Phi U P (cc j) := fun (j : Fin b) => by
    rw [Phi_mul U P (u := w) (s := .C) (v := .A) hw (by simp) (by simp) (hcc j) (vv_mem W i j),
      Phi_vv, KL U P h, sub_mul]
  simp only [e2, Finset.sum_sub_distrib] at h2
  have h3 : ∑ j : Fin b, (∑ l, S (i, j) l • DZ U l) * Phi U P (cc j) ∈ Idl U :=
    Submodule.sum_mem _ fun (j : Fin b) _ => Idl_mul_right _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (DZ_mem U l))
  have := Submodule.sub_mem _ (Submodule.sub_mem _ h2 h3) h1
  convert this using 1
  simp only [Finset.mul_sum, mul_assoc, g]
  abel

end

end TriangularGinzburg.Mutation
