module

public import TriangularGinzburg.Bad334.Linear
import Mathlib.Tactic.Ring

@[expose] public section

/-! Explicit solutions of the four incidence equations of §4.2 and their surjective differentials. -/

namespace TriangularGinzburg.Bad334

open Matrix LinearMap Module

variable {K : Type*} [Field K]

abbrev GaleIndex := Fin 3 ⊕ Fin 3

def xi (M : Matrix (Fin 3) (Fin 3) K) : GaleIndex → Fin 3 → K
  | .inl i => fun a => if a = i then 1 else 0
  | .inr j => fun a => M a j

def eta (M : Matrix (Fin 3) (Fin 3) K) : GaleIndex → Fin 3 → K
  | .inl i => fun b => -M i b
  | .inr j => fun b => if b = j then 1 else 0

def point (M : Matrix (Fin 3) (Fin 3) K) (s : GaleIndex) (a b : Fin 3) : K :=
  xi M s a * eta M s b

def sliceIndex : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Four checkerboard slices, using row and column zero as anchors. -/
def baseTensor (M : Matrix (Fin 3) (Fin 3) K) (a b : Fin 3) (k : Fin 4) : K :=
  let p := sliceIndex.symm k
  ((if a = p.1.succ then 1 else 0) - (if a = 0 then 1 else 0)) *
    ((if b = p.2.succ then 1 else 0) - (if b = 0 then 1 else 0)) / M a b

def testSlices (M : Matrix (Fin 3) (Fin 3) K) (T : Fin 3 → Fin 3 → K) (k : Fin 4) : K :=
  ∑ a, ∑ b, baseTensor M a b k * T a b

def baseTau (W : Fin 3 → Fin 3 → Fin 4 → K) (x y : Fin 3 → K) (k : Fin 4) : K :=
  ∑ a, ∑ b, W a b k * x a * y b

variable {M : Matrix (Fin 3) (Fin 3) K}

theorem testSlices_eval (T : Fin 3 → Fin 3 → K) (i j : Fin 2) :
    testSlices M T (sliceIndex (i,j)) =
      T i.succ j.succ / M i.succ j.succ - T i.succ 0 / M i.succ 0 -
      (T 0 j.succ / M 0 j.succ - T 0 0 / M 0 0) := by
  simp only [testSlices, baseTensor, Equiv.symm_apply_apply, div_eq_mul_inv, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem testSlices_zero_iff (hm : ∀ i j, M i j ≠ 0) (T : Fin 3 → Fin 3 → K) :
    testSlices M T = 0 ↔ T ∈ range (gale M) := by
  constructor
  · intro ht
    refine ⟨(fun i => -(T i 0 / M i 0), fun j => T 0 j / M 0 j - T 0 0 / M 0 0), ?_⟩
    funext i j
    change M i j * (T 0 j / M 0 j - T 0 0 / M 0 0 - -(T i 0 / M i 0)) = T i j
    rw [mul_comm, ← eq_div_iff (hm i j), sub_neg_eq_add]
    induction i using Fin.cases with
    | zero => ring
    | succ i =>
      induction j using Fin.cases with
      | zero => ring
      | succ j =>
        have h := congrFun ht (sliceIndex (i,j))
        rw [testSlices_eval, Pi.zero_apply, sub_eq_zero] at h
        rw [← h, sub_add_cancel]
  · rintro ⟨x, rfl⟩
    funext k
    obtain ⟨⟨i,j⟩, rfl⟩ := sliceIndex.surjective k
    have he (a b : Fin 3) : gale M x a b / M a b = x.2 b - x.1 a := by
      change M a b * (x.2 b - x.1 a) / M a b = _
      rw [mul_comm, mul_div_cancel_right₀ _ (hm a b)]
    rw [testSlices_eval, he, he, he, he, Pi.zero_apply]
    ring

theorem point_in_gale (M : Matrix (Fin 3) (Fin 3) K) (s : GaleIndex) :
    point M s ∈ range (gale M) := by
  rcases s with i | j
  · refine ⟨(xi M (.inl i),0), ?_⟩
    funext a b
    change M a b * (0 - xi M (.inl i) a) = xi M (.inl i) a * -M i b
    by_cases ha : a = i <;> simp [xi, ha]
  · refine ⟨(0,eta M (.inr j)), ?_⟩
    funext a b
    change M a b * (eta M (.inr j) b - 0) = M a j * eta M (.inr j) b
    by_cases hb : b = j <;> simp [eta, hb]

theorem tau_base_zero (hm : ∀ i j, M i j ≠ 0) (s : GaleIndex) :
    baseTau (baseTensor M) (xi M s) (eta M s) = 0 := by
  have h := (testSlices_zero_iff hm _).mpr (point_in_gale M s)
  funext k
  simpa only [baseTau, testSlices, point, mul_assoc] using congrFun h k


def mix (M : Matrix (Fin 3) (Fin 3) K) (c : Fin 4 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun a b => ∑ k, c k * baseTensor M a b k

theorem mix_corner (c : Fin 4 → K) (i j : Fin 2) :
    mix M c i.succ j.succ = c (sliceIndex (i,j)) / M i.succ j.succ := by
  have he (k : Fin 4) : c k * baseTensor M i.succ j.succ k =
      if k = sliceIndex (i,j) then c k / M i.succ j.succ else 0 := by
    obtain ⟨⟨p,q⟩, rfl⟩ := sliceIndex.surjective k
    by_cases hi : p = i <;> by_cases hj : q = j <;>
      simp [baseTensor, hi, hj, eq_comm (a := i), eq_comm (a := j), div_eq_mul_inv]
  simp [mix, he]

theorem mix_injective (hm : ∀ i j, M i j ≠ 0) : Function.Injective (mix M) := by
  intro c d h
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := sliceIndex.surjective k
  have h' := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A i.succ j.succ) h
  simp only [mix_corner, div_left_inj' (hm _ _)] at h'
  exact h'

theorem mix_orthogonal (hm : ∀ i j, M i j ≠ 0) (c : Fin 4 → K) :
    galeOrthogonal M (mix M c) := by
  intro T ht
  have ht' := (testSlices_zero_iff hm T).mpr ht
  calc
    _ = ∑ k, c k * testSlices M T k := by
      simp only [mix, of_apply, testSlices, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun k a => ∑ b, c k * (baseTensor M a b k * T a b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = 0 := by simp [ht']

theorem mix_range (hm : ∀ i j, M i j ≠ 0) (B : Matrix (Fin 3) (Fin 3) K) :
    galeOrthogonal M B ↔ ∃ c, mix M c = B := by
  constructor
  · intro hb
    let c (k : Fin 4) :=
      let p := sliceIndex.symm k
      B p.1.succ p.2.succ * M p.1.succ p.2.succ
    let D := mix M c - B
    have hd : galeOrthogonal M D := by
      intro T ht
      simp only [D, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, mix_orthogonal hm c T ht,
        hb T ht, sub_zero]
    obtain ⟨hr,hc⟩ := (galeOrthogonal_iff M D).mp hd
    have he (i j : Fin 2) : D i.succ j.succ = 0 := by
      simp only [D, Matrix.sub_apply, mix_corner, c, Equiv.symm_apply_apply, mul_div_cancel_right₀ _ (hm _ _),
        sub_self]
    have he' (i : Fin 2) (j : Fin 3) : D i.succ j = 0 := by
      induction j using Fin.cases with
      | succ j => exact he i j
      | zero =>
        have h := hr i.succ
        rw [Fin.sum_univ_succ] at h
        simpa only [he, mul_zero, Finset.sum_const_zero, add_zero, mul_eq_zero, or_iff_right (hm _ _)] using h
    refine ⟨c, sub_eq_zero.mp ?_⟩
    change D = 0
    ext i j
    induction i using Fin.cases with
    | succ i => exact he' i j
    | zero =>
      have h := hc j
      rw [Fin.sum_univ_succ] at h
      simpa only [he', mul_zero, Finset.sum_const_zero, add_zero, mul_eq_zero, or_iff_right (hm _ _),
        Matrix.zero_apply] using h
  · rintro ⟨c,rfl⟩
    exact mix_orthogonal hm c


/-- Differential with respect to the two vector arguments only. -/
def pairDerivative (W : Fin 3 → Fin 3 → Fin 4 → K) (x y : Fin 3 → K) :
    ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] (Fin 4 → K) where
  toFun z := baseTau W z.1 y + baseTau W x z.2
  map_add' := by
    intro z w
    funext k
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, baseTau, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c z
    funext k
    simp only [Pi.add_apply, Prod.smul_fst, Prod.smul_snd, baseTau, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring

theorem pairDerivative_ker (hm : ∀ i j, M i j ≠ 0) (x y : Fin 3 → K)
    (z : (Fin 3 → K) × (Fin 3 → K)) :
    z ∈ ker (pairDerivative (baseTensor M) x y) ↔
      (fun i j => z.1 i * y j + x i * z.2 j) ∈ range (gale M) := by
  rw [mem_ker, ← testSlices_zero_iff hm]
  have h : pairDerivative (baseTensor M) x y z =
      testSlices M (fun i j => z.1 i * y j + x i * z.2 j) := by
    funext k
    change baseTau (baseTensor M) z.1 y k + baseTau (baseTensor M) x z.2 k = _
    simp only [baseTau, testSlices, mul_add, Finset.sum_add_distrib, mul_assoc]
  rw [h]

theorem other_rows (i : Fin 3) : ∃ k l : Fin 3, i ≠ k ∧ i ≠ l ∧ k ≠ l := by
  exact (show ∀ i : Fin 3, ∃ k l : Fin 3, i ≠ k ∧ i ≠ l ∧ k ≠ l by decide) i

theorem row_factors (hm : ∀ i j, M i j ≠ 0) (hn : (M.map Inv.inv).det ≠ 0)
    (i : Fin 3) (u v : Fin 3 → K)
    (ht : (fun a b => u a * M i b + (if a = i then 1 else 0) * v b) ∈ range (gale M)) :
    ∃ c d : K, (∀ a, u a = c * (if a = i then 1 else 0)) ∧ (∀ b, v b = d * M i b) := by
  obtain ⟨k,l,hik,hil,hkl⟩ := other_rows i
  obtain ⟨t, h⟩ := tangent_row M hm i k l hik hil hkl
    (ratio_independence M hm hn i k l hik hil hkl) _ ht
    ⟨u k, fun b => by simp [hik.symm]⟩ ⟨u l, fun b => by simp [hil.symm]⟩
  refine ⟨u i, t - u i, ?_, ?_⟩
  · intro a
    by_cases ha : a = i
    · simp [ha]
    · have he := h a 0
      simp only [ite_eq_right ha, zero_mul, add_zero] at he
      rw [ite_eq_right ha, mul_zero]
      exact (mul_eq_zero.mp he).resolve_right (hm i 0)
  · intro b
    have he := h i b
    simp only [ite_true, one_mul] at he
    rw [sub_mul, ← he, add_sub_cancel_left]

theorem trans_gale {T : Fin 3 → Fin 3 → K} (ht : T ∈ range (gale M)) :
    (fun i j => T j i) ∈ range (gale Mᵀ) := by
  obtain ⟨z,rfl⟩ := ht
  refine ⟨(-z.2, -z.1), ?_⟩
  funext i j
  change M j i * (-z.1 j - -z.2 i) = M j i * (z.2 i - z.1 j)
  ring


def pairScale (x y : Fin 3 → K) :
    (K × K) →ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) where
  toFun t := (t.1 • x, t.2 • y)
  map_add' := by intros; simp [add_smul]
  map_smul' := by intros; simp [mul_smul]

theorem ker_le_pairScale (hm : ∀ i j, M i j ≠ 0) (hn : (M.map Inv.inv).det ≠ 0) (s : GaleIndex) :
    ker (pairDerivative (baseTensor M) (xi M s) (eta M s)) ≤ range (pairScale (xi M s) (eta M s)) := by
  intro z hz
  rw [pairDerivative_ker hm] at hz
  rcases s with i | j
  · obtain ⟨c,d,hc,hd⟩ := row_factors hm hn i (-z.1) z.2 (by
      simpa only [xi, eta, mul_neg, Pi.neg_apply, neg_mul] using hz)
    refine ⟨(-c,-d), Prod.ext (funext fun a => ?_) (funext fun b => ?_)⟩
    · change -c * (if a = i then 1 else 0) = z.1 a
      rw [neg_mul, ← hc, Pi.neg_apply, neg_neg]
    · change -d * -M i b = z.2 b
      rw [neg_mul_neg, hd]
  · have hmt : ∀ a b, Mᵀ a b ≠ 0 := fun a b => hm b a
    obtain ⟨c,d,hc,hd⟩ := row_factors hmt (reciprocal_transpose M hn) j z.2 z.1 (by
      have he := trans_gale (M := M) hz
      simpa only [xi, eta, transpose_apply, mul_comm, add_comm] using he)
    exact ⟨(d,c), Prod.ext (funext fun a => (hd a).symm) (funext fun b => (hc b).symm)⟩

theorem pairDerivative_surjective (hm : ∀ i j, M i j ≠ 0)
    (hn : (M.map Inv.inv).det ≠ 0) (s : GaleIndex) :
    Function.Surjective (pairDerivative (baseTensor M) (xi M s) (eta M s)) := by
  let f := pairDerivative (baseTensor M) (xi M s) (eta M s)
  have h := (Submodule.finrank_mono (ker_le_pairScale hm hn s)).trans
    (pairScale (xi M s) (eta M s)).finrank_range_le
  have he := f.finrank_range_add_finrank_ker
  have hl := f.range.finrank_le
  rw [finrank_prod, finrank_self] at h
  change finrank K (ker f) ≤ 1 + 1 at h
  rw [← range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  change finrank K (range f) = _
  rw [finrank_prod, finrank_pi, Fintype.card_fin] at he
  rw [finrank_pi, Fintype.card_fin] at hl ⊢
  omega

/-- Direct input to coefficientwise lifting, with no differential notation. -/
theorem base_lift_input (hm : ∀ i j, M i j ≠ 0)
    (hn : (M.map Inv.inv).det ≠ 0) (s : GaleIndex) :
    (∀ k, ∑ i, ∑ j, baseTensor M i j k * xi M s i * eta M s j = 0) ∧
    Function.Surjective (fun d : (Fin 3 → K) × (Fin 3 → K) =>
      fun k => ∑ i, ∑ j, baseTensor M i j k * (d.1 i * eta M s j + xi M s i * d.2 j)) := by
  refine ⟨fun k => congrFun (tau_base_zero hm s) k, ?_⟩
  intro t
  obtain ⟨d, rfl⟩ := pairDerivative_surjective hm hn s t
  refine ⟨d, ?_⟩
  funext k
  change _ = baseTau (baseTensor M) d.1 (eta M s) k + baseTau (baseTensor M) (xi M s) d.2 k
  simp only [baseTau, mul_add, Finset.sum_add_distrib, mul_assoc]

theorem base_rank_two (hm : ∀ i j, M i j ≠ 0) (ha : allMinors M)
    (z : Fin 4 → K) (hz : z ≠ 0) :
    2 ≤ (∑ k, z k • Matrix.of fun i j => baseTensor M i j k).rank := by
  have he : (∑ k, z k • Matrix.of fun i j => baseTensor M i j k) = mix M z := by
    ext i j
    simp [Matrix.sum_apply, mix]
  rw [he]
  apply rank_one_exclusion ha (mix_orthogonal hm z)
  intro h
  exact hz (mix_injective hm (h.trans (by ext i j; simp [mix])))

theorem xi_ne_zero (hm : ∀ i j, M i j ≠ 0) (s : GaleIndex) : xi M s ≠ 0 := by
  intro he
  rcases s with i | j
  · simpa [xi] using congrFun he i
  · exact hm 0 j (congrFun he 0)

theorem eta_ne_zero (hm : ∀ i j, M i j ≠ 0) (s : GaleIndex) : eta M s ≠ 0 := by
  intro he
  rcases s with i | j
  · exact hm i 0 (neg_eq_zero.mp (congrFun he 0))
  · simpa [eta] using congrFun he j

theorem point_combination (M : Matrix (Fin 3) (Fin 3) K) (f : GaleIndex → K) :
    ∑ s, f s • point M s = gale M (fun i => f (.inl i), fun j => f (.inr j)) := by
  funext a b
  rw [Fintype.sum_sum_type]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, point, xi, eta,
    ite_mul, mul_ite, zero_mul, mul_zero, mul_one, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  change _ = M a b * (f (.inr b) - f (.inl a))
  ring

theorem point_relation (hm : ∀ i j, M i j ≠ 0) (f : GaleIndex → K)
    (h : ∑ s, f s • point M s = 0) (s t : GaleIndex) : f s = f t := by
  rw [point_combination, ← mem_ker, gale_ker M hm] at h
  obtain ⟨c,hc⟩ := h
  have hconst (i : GaleIndex) : c = f i := by
    rcases i with a | b
    · exact congrFun (congrArg Prod.fst hc) a
    · exact congrFun (congrArg Prod.snd hc) b
  exact (hconst s).symm.trans (hconst t)

theorem point_independent (hm : ∀ i j, M i j ≠ 0) (s : GaleIndex) :
    LinearIndependent K (fun i : {i : GaleIndex // i ≠ s} => point M i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let f (j : GaleIndex) := if h : j ≠ s then c ⟨j,h⟩ else 0
  have hf : ∑ j, f j • point M j = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s]
    have hh (j : {i : GaleIndex // i ≠ s}) : f j.val = c j := dite_eq_left j.property
    have hs : f s = 0 := dite_eq_right (not_not.mpr rfl)
    simpa only [hs, zero_smul, zero_add, hh] using hc
  simpa [f, i.property] using point_relation hm f hf i.val s

theorem base_cross_ne (hm : ∀ i j, M i j ≠ 0) (hn : (M.map Inv.inv).det ≠ 0)
    (s t : GaleIndex) (hst : s ≠ t) : baseTau (baseTensor M) (xi M s) (eta M t) ≠ 0 := by
  intro h
  have ht : (xi M s,0) ∈ ker (pairDerivative (baseTensor M) (xi M t) (eta M t)) := by
    rw [mem_ker]
    change baseTau _ (xi M s) (eta M t) + baseTau _ (xi M t) 0 = 0
    rw [h, zero_add]
    funext k
    simp [baseTau]
  have hs : (0,eta M t) ∈ ker (pairDerivative (baseTensor M) (xi M s) (eta M s)) := by
    rw [mem_ker]
    change baseTau _ 0 (eta M s) + baseTau _ (xi M s) (eta M t) = 0
    rw [h, add_zero]
    funext k
    simp [baseTau]
  obtain ⟨c,hc⟩ := ker_le_pairScale hm hn t ht
  obtain ⟨d,hd⟩ := ker_le_pairScale hm hn s hs
  have hx : c.1 • xi M t = xi M s := congrArg Prod.fst hc
  have hy : d.2 • eta M s = eta M t := congrArg Prod.snd hd
  let f (i : GaleIndex) := (if i = s then d.2 else 0) - (if i = t then c.1 else 0)
  have hf : ∑ i, f i • point M i = 0 := by
    simp only [f, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_eq_zero]
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, point, ← hx, ← hy]
    ring
  obtain ⟨r,hrs,hrt⟩ :=
    (show ∀ u v : GaleIndex, ∃ w : GaleIndex, w ≠ u ∧ w ≠ v by decide) s t
  have he : c.1 = 0 := by
    simpa [f, hst.symm, hrs, hrt] using point_relation hm f hf t r
  rw [he, zero_smul] at hx
  exact xi_ne_zero hm s hx.symm

end TriangularGinzburg.Bad334
