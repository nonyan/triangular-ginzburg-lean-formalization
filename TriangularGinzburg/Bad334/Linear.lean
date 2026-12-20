module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Linear algebra for §§4.2–4.5 and 4.7 of the pinned source. -/

namespace TriangularGinzburg.Bad334

open Module LinearMap

variable {K : Type*} [Field K]

/-- Linear combination of the six rank-one matrices, with coefficients grouped
by the two halves of the Gale pair. -/
def gale (M : Fin 3 → Fin 3 → K) :
    ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] (Fin 3 → Fin 3 → K) where
  toFun x i j := M i j * (x.2 j - x.1 i)
  map_add' := by
    intro x y
    funext i j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    funext i j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Simultaneous translation of the two coefficient triples. -/
def translation (K : Type*) [Field K] : K →ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) where
  toFun t := (fun _ => t, fun _ => t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (M : Fin 3 → Fin 3 → K) (hM : ∀ i j, M i j ≠ 0)

include hM in
theorem gale_ker : ker (gale M) = range (translation K) := by
  ext x
  rw [mem_ker, mem_range]
  constructor
  · intro hx
    have eq (i j : Fin 3) : x.2 j = x.1 i := by
      have h : M i j * (x.2 j - x.1 i) = 0 := congrFun (congrFun hx i) j
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hM i j))
    refine ⟨x.1 0, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
    · exact (eq 0 0).symm.trans (eq i 0)
    · exact (eq 0 j).symm
  · rintro ⟨t, rfl⟩
    funext i j
    change M i j * (t - t) = 0
    simp

include hM in
theorem gale_finrank : finrank K (range (gale M)) = 5 := by
  have hinj : Function.Injective (translation K) :=
    fun _ _ h => congrFun (congrArg Prod.fst h) 0
  have h := (gale M).finrank_range_add_finrank_ker
  rw [gale_ker M hM, finrank_range_of_inj hinj, finrank_self, finrank_prod,
    finrank_pi, Fintype.card_fin] at h
  omega

/-- Restriction of the Gale span to the first row and the rest of the first column. -/
def chart : range (gale M) →ₗ[K] ((Fin 3 → K) × (Fin 2 → K)) where
  toFun x := (x.val 0, fun i => x.val i.succ 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hM in
theorem chart_bijective : Function.Bijective (chart M) := by
  have hinj : Function.Injective (chart M) := by
    rw [← ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨_, x, rfl⟩ hx
    rw [mem_ker] at hx
    have row (j : Fin 3) : x.2 j = x.1 0 := by
      have h : M 0 j * (x.2 j - x.1 0) = 0 := congrFun (congrArg Prod.fst hx) j
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hM 0 j))
    have col (i : Fin 3) : x.2 0 = x.1 i := by
      induction i using Fin.cases with
      | zero => exact row 0
      | succ i =>
        have h : M i.succ 0 * (x.2 0 - x.1 i.succ) = 0 := congrFun (congrArg Prod.snd hx) i
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hM i.succ 0))
    apply Subtype.ext
    funext i j
    change M i j * (x.2 j - x.1 i) = 0
    rw [row j, ← col i, row 0, sub_self, mul_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := chart M) (by rw [gale_finrank M hM, finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin,
      Fintype.card_fin])).mp hinj⟩

/-- Euler obstruction in the weight-five corner. The estimate needs only
the first chain identity, even before imposing the second one. -/
theorem euler_obstruction {A B C D : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : C →ₗ[K] D)
    (ha : finrank K A = 8) (hb : finrank K B = 163)
    (hc : finrank K C = 450) (hd : finrank K D = 324)
    (hf : Function.Injective f) (hgf : g.comp f = 0)
    (hq : 30 ≤ finrank K (D ⧸ range h)) :
    finrank K (range g) < finrank K (ker h) := by
  have hs : range f ≤ ker g := range_le_ker_iff.mpr hgf
  have hl := Submodule.finrank_mono hs
  rw [finrank_range_of_inj hf] at hl
  have h₁ := g.finrank_range_add_finrank_ker
  have h₂ := h.finrank_range_add_finrank_ker
  have h₃ := (range h).finrank_quotient_add_finrank
  omega

include hM in
/-- Lemma 4.3, row directions. The hypotheses express the ratio-vector
independence and the two row proportionalities in the tangent space. -/
theorem tangent_row (i k l : Fin 3) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (hind : ∀ a b c : K, (∀ j, a + b * (M i j / M k j) + c * (M i j / M l j) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0)
    (T : Fin 3 → Fin 3 → K) (ht : T ∈ range (gale M))
    (hk : ∃ b : K, ∀ j, T k j = b * M i j)
    (hl : ∃ c : K, ∀ j, T l j = c * M i j) :
    ∃ t : K, ∀ r j, T r j = if r = i then t * M i j else 0 := by
  obtain ⟨x, rfl⟩ := ht
  obtain ⟨b, hb⟩ := hk
  obtain ⟨c, hc⟩ := hl
  have ratio (r : Fin 3) (t : K) (h : ∀ j, gale M x r j = t * M i j) (j : Fin 3) :
      t * (M i j / M r j) = x.2 j - x.1 r := by
    rw [← mul_div_assoc, ← h j]
    change M r j * (x.2 j - x.1 r) / M r j = _
    rw [mul_comm, mul_div_cancel_right₀ _ (hM r j)]
  obtain ⟨_, hb0, hc0⟩ := hind (x.1 k - x.1 l) b (-c) (fun j => by
    rw [neg_mul, ratio k b hb j, ratio l c hc j]
    ring)
  have hconst (j : Fin 3) : x.2 j = x.1 k := by
    have h := ratio k b hb j
    rw [hb0, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  refine ⟨x.1 k - x.1 i, fun r j => ?_⟩
  split
  · rename_i hr
    subst r
    change M i j * (x.2 j - x.1 i) = _
    rw [hconst, mul_comm]
  · have hr : r = k ∨ r = l := by omega
    rcases hr with rfl | rfl
    · rw [hb, hb0, zero_mul]
    · rw [hc, neg_eq_zero.mp hc0, zero_mul]

section RankOne

open Matrix

/-- Annihilation for the coefficientwise pairing of matrices with the Gale span. -/
def galeOrthogonal (A B : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ T ∈ range (gale A), ∑ i, ∑ j, T i j * B i j = 0

theorem gale_pairing (A B : Matrix (Fin 3) (Fin 3) K) (u v : Fin 3 → K) :
    (∑ i, ∑ j, gale A (u,v) i j * B i j) =
    (∑ j, v j * ∑ i, A i j * B i j) - ∑ i, u i * ∑ j, A i j * B i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => v j * (A i j * B i j)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A i j * (v j - u i) * B i j = _
  ring

theorem galeOrthogonal_iff (A B : Matrix (Fin 3) (Fin 3) K) :
    galeOrthogonal A B ↔
    (∀ i, ∑ j, A i j * B i j = 0) ∧ (∀ j, ∑ i, A i j * B i j = 0) := by
  constructor
  · intro h
    have hp (u v : Fin 3 → K) := (gale_pairing A B u v).symm.trans
      (h _ ((gale A).mem_range_self (u,v)))
    constructor
    · intro i
      simpa [ite_mul] using hp (fun r => if r = i then 1 else 0) 0
    · intro j
      simpa [ite_mul] using hp 0 (fun c => if c = j then 1 else 0)
  · rintro ⟨hr, hc⟩ _ ⟨⟨u,v⟩, rfl⟩
    rw [gale_pairing]
    simp [hc, hr]

variable {ι κ : Type*}

/-- Nonvanishing of every square minor, including all orderings of both index sets. -/
def allMinors (A : Matrix ι κ K) : Prop :=
  ∀ (n : ℕ) (r : Fin n ↪ ι) (c : Fin n ↪ κ), (A.submatrix r c).det ≠ 0

theorem allMinors.transpose {A : Matrix ι κ K} (h : allMinors A) : allMinors Aᵀ := by
  intro n r c
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  exact h n c r

variable [Fintype ι] [Fintype κ]

/-- A support whose cardinality does not exceed the number of available
row equations can be eliminated by a single square minor. -/
theorem vanish_on_support [DecidableEq K] {A : Matrix ι κ K} (h : allMinors A)
    (a : ι → K) (b : κ → K)
    (hle : Fintype.card {j // b j ≠ 0} ≤ Fintype.card {i // a i ≠ 0})
    (hr : ∀ i, ∑ j, A i j * (a i * b j) = 0) : b = 0 := by
  let n := Fintype.card {j // b j ≠ 0}
  let e := (Fintype.equivFin {j // b j ≠ 0}).symm
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le hle
  let r : Fin n ↪ ι := (e.toEmbedding.trans s).trans (Function.Embedding.subtype _)
  let c : Fin n ↪ κ := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hrs (i : Fin n) : a (r i) ≠ 0 := (s (e i)).property
  have hcs (j : κ) (hj : b j ≠ 0) : j ∈ Set.range c := by
    obtain ⟨l, hl⟩ := e.surjective ⟨j,hj⟩
    exact ⟨l, congrArg Subtype.val hl⟩
  have hm : (A.submatrix r c).mulVec (b ∘ c) = 0 := by
    funext i
    change ∑ l, A (r i) (c l) * b (c l) = 0
    rw [Fintype.sum_of_injective c c.injective _ (fun j => A (r i) j * b j)
      (fun j hj => by rw [not_ne_iff.mp (mt (hcs j) hj), mul_zero]) (fun _ => rfl)]
    apply (mul_eq_zero.mp ?_).resolve_left (hrs i)
    rw [Finset.mul_sum]
    simpa only [mul_left_comm (a (r i))] using hr (r i)
  have he := Matrix.mulVec_injective_of_det_ne_zero (h n r c)
    (hm.trans (Matrix.mulVec_zero _).symm)
  funext j
  by_contra hj
  obtain ⟨l, rfl⟩ := hcs j hj
  exact hj (congrFun he l)

theorem vecMulVec_zero_of_sums {A : Matrix ι κ K} (h : allMinors A)
    (a : ι → K) (b : κ → K)
    (hr : ∀ i, ∑ j, A i j * (a i * b j) = 0)
    (hc : ∀ j, ∑ i, A i j * (a i * b j) = 0) : vecMulVec a b = 0 := by
  classical
  rcases le_total (Fintype.card {j // b j ≠ 0}) (Fintype.card {i // a i ≠ 0}) with hle | hle
  · rw [vanish_on_support h a b hle hr]
    ext
    simp [vecMulVec_apply]
  · have ha := vanish_on_support h.transpose b a hle (by
      intro j
      simpa only [Matrix.transpose_apply, mul_comm (b j)] using hc j)
    rw [ha]
    ext
    simp

omit [Fintype ι] in
/-- Express a rank-one matrix as an outer product by choosing a generator of
its column space. -/
theorem exists_vecMulVec_of_rank_one {B : Matrix ι κ K} (h : B.rank = 1) :
    ∃ (a : ι → K) (b : κ → K), B = vecMulVec a b := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨a, _, ha⟩ := finrank_eq_one_iff'.mp h
  have cols (j : κ) : ∃ c : K, c • a.val = B.col j := by
    obtain ⟨c, hc⟩ := ha ⟨B.col j, Submodule.subset_span (Set.mem_range_self j)⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose b hb using cols
  refine ⟨a.val, b, ?_⟩
  ext i j
  rw [vecMulVec_apply, mul_comm]
  exact (congrFun (hb j) i).symm

theorem eq_zero_of_rank_zero {B : Matrix ι κ K} (hz : B.rank = 0) : B = 0 := by
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hz
  ext i j
  have hc : B.col j ∈ Submodule.span K (Set.range B.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [hz, Submodule.mem_bot] at hc
  exact congrFun hc i

/-- The support argument works for arbitrary finite rectangular matrices. -/
theorem rank_ge_two_of_sums {A B : Matrix ι κ K} (h : allMinors A) (hn : B ≠ 0)
    (hr : ∀ i, ∑ j, A i j * B i j = 0)
    (hc : ∀ j, ∑ i, A i j * B i j = 0) : 2 ≤ B.rank := by
  by_contra! hlt
  rcases (show B.rank = 0 ∨ B.rank = 1 by omega) with hz | ho
  · exact hn (eq_zero_of_rank_zero hz)
  · obtain ⟨a, b, rfl⟩ := exists_vecMulVec_of_rank_one ho
    exact hn (vecMulVec_zero_of_sums h a b hr hc)

/-- Lemma 4.2 for the explicit Gale family. -/
theorem rank_one_exclusion {A B : Matrix (Fin 3) (Fin 3) K} (h : allMinors A)
    (hb : galeOrthogonal A B) (hn : B ≠ 0) : 2 ≤ B.rank :=
  rank_ge_two_of_sums h hn ((galeOrthogonal_iff A B).mp hb).1
    ((galeOrthogonal_iff A B).mp hb).2

end RankOne
section Change

open Matrix

theorem pairing_trace (T B : Matrix (Fin 3) (Fin 3) K) :
    (∑ i, ∑ j, T i j * B i j) = Matrix.trace (T * Bᵀ) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem pairing_change (A C T B : Matrix (Fin 3) (Fin 3) K) :
    (∑ i, ∑ j, T i j * (Aᵀ * B * C) i j) = ∑ i, ∑ j, (A * T * Cᵀ) i j * B i j := by
  rw [pairing_trace, pairing_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.mul_assoc]

/-- §4.4. The rank bound survives simultaneous basis changes in both factors. -/
theorem rank_one_change {M A C B : Matrix (Fin 3) (Fin 3) K} (h : allMinors M)
    (ha : A.det ≠ 0) (hc : C.det ≠ 0)
    (hb : ∀ T ∈ range (gale M), ∑ i, ∑ j, (A * Matrix.of T * Cᵀ) i j * B i j = 0)
    (hn : B ≠ 0) : 2 ≤ B.rank := by
  have ho : galeOrthogonal M (Aᵀ * B * C) := by
    intro T ht
    exact (pairing_change A C (Matrix.of T) B).trans (hb T ht)
  have hr : (Aᵀ * B * C).rank = B.rank := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hc,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by rwa [Matrix.det_transpose])]
  have hne : Aᵀ * B * C ≠ 0 := by
    intro he
    rw [he, Matrix.rank_zero] at hr
    exact hn (eq_zero_of_rank_zero hr.symm)
  exact hr ▸ rank_one_exclusion h ho hne

/-- §4.5. Nonzero directions killing independent vectors are independent if
the contraction map has no nonzero input of rank at most one. -/
theorem opposite_pair {Z : Type*} [AddCommGroup Z] [Module K Z]
    (m : Z →ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hr : ∀ z, z ≠ 0 → 2 ≤ (m z).rank)
    (x y : Z) (hx : x ≠ 0) (hy : y ≠ 0)
    (η : Fin 2 → Fin 3 → K) (hi : LinearIndependent K η)
    (hu : m x *ᵥ η 0 = 0) (hv : m y *ᵥ η 1 = 0)
    (a b : K) (hab : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have he : a • x = -(b • y) := eq_neg_of_add_eq_zero_left hab
  have hk (i : Fin 2) : η i ∈ (m (a • x)).mulVecLin.ker := by
    rw [mem_ker, Matrix.mulVecLin_apply]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [map_smul, Matrix.smul_mulVec, hu, smul_zero]
    · rw [he, map_neg, map_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, hv, smul_zero, neg_zero]
  have hn : a • x = 0 := by
    by_contra h
    have hr' := hr _ h
    let f : Fin 2 → (m (a • x)).mulVecLin.ker := fun i => ⟨η i, hk i⟩
    have hf : LinearIndependent K f :=
      LinearIndependent.of_comp (m (a • x)).mulVecLin.ker.subtype hi
    have hk' := hf.fintype_card_le_finrank
    rw [Fintype.card_fin] at hk'
    have hd := (m (a • x)).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at hd
    unfold Matrix.rank at hr'
    omega
  rw [hn, zero_add] at hab
  exact ⟨(smul_eq_zero.mp hn).resolve_right hx, (smul_eq_zero.mp hab).resolve_right hy⟩

end Change
section Reciprocal

open Matrix

/-- A single determinant supplies the six ratio-vector tests of §4.3.
Here the inverse is taken *entrywise*. -/
theorem ratio_independence (A : Matrix (Fin 3) (Fin 3) K)
    (ha : ∀ i j, A i j ≠ 0) (hn : (A.map Inv.inv).det ≠ 0)
    (i k l : Fin 3) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (a b c : K) (h : ∀ j, a + b * (A i j / A k j) + c * (A i j / A l j) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let f : Fin 3 → K := fun r =>
    (if r = i then a else 0) + (if r = k then b else 0) + (if r = l then c else 0)
  have hf : (A.map Inv.inv)ᵀ *ᵥ f = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      f, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.zero_apply]
    apply (mul_eq_zero.mp ?_).resolve_left (ha i j)
    calc
      _ = a * (A i j * (A i j)⁻¹) + b * (A i j / A k j) + c * (A i j / A l j) := by
        simp only [div_eq_mul_inv]
        ring
      _ = 0 := by rw [mul_inv_cancel₀ (ha i j), mul_one, h]
  have hz : f = 0 := Matrix.mulVec_injective_of_det_ne_zero
    (by rwa [Matrix.det_transpose] : (A.map Inv.inv)ᵀ.det ≠ 0)
    (hf.trans (Matrix.mulVec_zero _).symm)
  refine ⟨?_, ?_, ?_⟩
  · simpa [f, hik, hil] using congrFun hz i
  · simpa [f, hik.symm, hkl] using congrFun hz k
  · simpa [f, hil.symm, hkl.symm] using congrFun hz l

theorem reciprocal_transpose (A : Matrix (Fin 3) (Fin 3) K)
    (hn : (A.map Inv.inv).det ≠ 0) : (Aᵀ.map Inv.inv).det ≠ 0 := by
  change (A.map Inv.inv)ᵀ.det ≠ 0
  rwa [Matrix.det_transpose]

end Reciprocal
section Good
open Matrix

theorem exists_distinct_squares (K : Type*) [Field K] [Infinite K] :
    ∃ x : Fin 3 → K, (∀ i, x i ≠ 0) ∧ Function.Injective (fun i => x i ^ 2) := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({0, 1, -1, a, -a} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have ha1 : a ^ 2 ≠ 1 ^ 2 := mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ha.2)
  have hb1 : b ^ 2 ≠ 1 ^ 2 :=
    mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨hb.2.1, hb.2.2.1⟩)
  have hba : b ^ 2 ≠ a ^ 2 := mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr hb.2.2.2)
  refine ⟨![1, a, b], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact one_ne_zero
    · exact ha.1
    · exact hb.1
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ha1 hij)
      | exact False.elim (ha1 hij.symm)
      | exact False.elim (hb1 hij)
      | exact False.elim (hb1 hij.symm)
      | exact False.elim (hba hij)
      | exact False.elim (hba hij.symm)

theorem two_powers (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a ^ 2 ≠ b ^ 2)
    (i j : Fin 3) (hij : i ≠ j) :
    a ^ i.val * b ^ j.val - a ^ j.val * b ^ i.val ≠ 0 := by
  have hne : a ≠ b := fun h => hs (by rw [h])
  fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
  all_goals simp only [pow_zero, pow_one, one_mul, mul_one]
  · exact sub_ne_zero.mpr hne.symm
  · exact sub_ne_zero.mpr hs.symm
  · exact sub_ne_zero.mpr hne
  · convert mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hne.symm) using 1
    ring
  · exact sub_ne_zero.mpr hs
  · convert mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hne) using 1
    ring

/-- A base point for §4.4 over every infinite field. Taking entrywise
inverses preserves Vandermonde form, so both determinants are nonzero. -/
theorem good_vandermonde (K : Type*) [Field K] [Infinite K] :
    ∃ A : Matrix (Fin 3) (Fin 3) K, allMinors A ∧
      (∀ i j, A i j ≠ 0) ∧ (A.map Inv.inv).det ≠ 0 := by
  obtain ⟨x, hx, hs⟩ := exists_distinct_squares K
  have hi : Function.Injective x := fun _ _ h => hs (congrArg (· ^ 2) h)
  have hn (i j : Fin 3) : vandermonde x i j ≠ 0 := by
    rw [vandermonde_apply]
    exact pow_ne_zero _ (hx i)
  refine ⟨vandermonde x, ?_, hn, ?_⟩
  · intro n r c
    have hle := Fintype.card_le_of_embedding r
    simp only [Fintype.card_fin] at hle
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Matrix.det_fin_zero]
      exact one_ne_zero
    · rw [Matrix.det_fin_one]
      exact hn _ _
    · rw [Matrix.det_fin_two]
      exact two_powers _ _ (hx (r 0)) (hx (r 1))
        (hs.ne (r.injective.ne (by decide))) (c 0) (c 1) (c.injective.ne (by decide))
    · let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
      let f := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
      change (Matrix.reindex e.symm f.symm (vandermonde x)).det ≠ 0
      rw [Matrix.det_reindex]
      apply mul_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
      exact (Units.isUnit _ |>.map (Int.castRingHom K)).ne_zero
  · have he : (vandermonde x).map Inv.inv = vandermonde (fun i => (x i)⁻¹) := by
      ext i j
      simp [vandermonde_apply, inv_pow]
    rw [he, Matrix.det_vandermonde_ne_zero_iff]
    exact fun _ _ h => hi (inv_injective h)

end Good
end TriangularGinzburg.Bad334
