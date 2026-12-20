module

public import TriangularGinzburg.Certificate.Seed345Data
public import TriangularGinzburg.Koszul.BarFiltration
public import TriangularGinzburg.Certificate.Rank

/-! Soundness lemmas for the list-based unit-minor checker of Theorem 8.1 (`Seed345Data`):
a passing check yields ranks, row-space inclusions and products over every field. -/

@[expose] public section

namespace TriangularGinzburg.Certificate

open DG Koszul Module Submodule Matrix

section Soundness345

variable (K : Type*) [Field K]

noncomputable def toMat (m n : ℕ) (A : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => getEntry A i.val j.val

noncomputable def rowSpaceList (n : ℕ) (A : List (List ℤ)) : Submodule K (Fin n → K) :=
  rowSpace K (toMat A.length n A)

noncomputable def toVec (n : ℕ) (v : List ℤ) : Fin n → K :=
  fun i => (v.getD i.val 0 : K)

theorem foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) (init : α) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i.val := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc, add_assoc]
    rfl

theorem getD_of_lt {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) (d : α) :
    l.getD i d = l[i]'hi := by
  simp [hi]

theorem getD_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ)
    (hi : i < l.length) (d : β) :
    (l.map f).getD i d = f (l[i]'hi) := by
  simp [hi]

theorem getD_map_range {β : Type*} (f : ℕ → β) (n i : ℕ) (hi : i < n) (d : β) :
    ((List.range n).map f).getD i d = f i := by
  simp [hi]

theorem getEntry_matMulList (A B : List (List ℤ)) (ncols i j : ℕ)
    (hi : i < A.length) (hj : j < ncols) :
    getEntry (matMulList A B ncols) i j =
      ∑ t : Fin B.length, getEntry A i t.val * getEntry B t.val j := by
  unfold matMulList
  rw [getEntry, getD_map _ _ _ hi, getD_map_range _ _ _ hj, foldl_add_eq_sum, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [getEntry, getD_of_lt A i hi]

theorem getEntry_subMatList (A : List (List ℤ)) (rs cs : List ℕ) (i j : ℕ)
    (hi : i < rs.length) (hj : j < cs.length) :
    getEntry (subMatList A rs cs) i j = getEntry A (rs[i]'hi) (cs[j]'hj) := by
  unfold subMatList
  rw [getEntry, getD_map _ _ _ hi, getD_map _ _ _ hj]

theorem getEntry_idMatList (r i j : ℕ) (hi : i < r) (hj : j < r) :
    getEntry (idMatList r) i j = if i = j then 1 else 0 := by
  unfold idMatList
  rw [getEntry, getD_map_range _ _ _ hi, getD_map_range _ _ _ hj]
  simp only [beq_iff_eq]

theorem matEq_sound {A B : List (List ℤ)} {m n : ℕ}
    (h : matEq A B m n = true) :
    A.length = m ∧ B.length = m ∧ toMat m n A = toMat m n B := by
  simp only [matEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hA, hB⟩, hent⟩ := h
  refine ⟨hA, hB, ?_⟩
  ext i j
  exact hent i.val i.isLt j.val j.isLt

theorem toMat_mul {A B : List (List ℤ)} {m k n : ℕ}
    (hA : A.length = m) (hB : B.length = k) :
    toMat m n (matMulList A B n) = toMat m k A * toMat k n B := by
  ext i j
  simp only [toMat, Matrix.of_apply, Matrix.mul_apply]
  rw [getEntry_matMulList A B n i.val j.val (hA.symm ▸ i.isLt) j.isLt]
  subst hB
  rfl

theorem rowSpace_le_of_factor {m p n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin p) (Fin n) ℤ)
    (L : Matrix (Fin p) (Fin r) ℤ) (rows : Fin r → Fin m)
    (h : L * A.submatrix rows id = B) :
    rowSpace K B ≤ rowSpace K A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hrow : (B.map (Int.castRingHom K)).row i =
      ∑ t : Fin r, (L i t : K) • (A.map (Int.castRingHom K)).row (rows t) := by
    funext j
    simp only [Matrix.row_apply, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun t _ => by simp
  rw [hrow]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨rows t, rfl⟩)

theorem checkMinor_sound {A : List (List ℤ)} {ncols : ℕ} {w : MinorWitness}
    (h : checkMinor A ncols w = true) :
    finrank K (rowSpaceList K ncols A) = w.r := by
  unfold checkMinor at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hrl⟩, hcl⟩, hVl⟩, _⟩, hrb⟩, hcb⟩, hid⟩, hfac⟩ := h
  rw [rowSpaceList, rowSpace_finrank]
  by_cases hr0 : w.r = 0
  · rw [hr0] at hfac ⊢
    simp only [↓reduceIte, List.all_eq_true, beq_iff_eq] at hfac
    have hzero : toMat A.length ncols A = 0 := by
      ext i j
      simp only [toMat, Matrix.of_apply, Matrix.zero_apply, getEntry]
      have hrow := hfac (A[i.val]'i.isLt) (List.getElem_mem i.isLt)
      rw [getD_of_lt A i.val i.isLt]
      rcases hget : (A[i.val]'i.isLt)[j.val]? with _ | v
      · simp [List.getD_eq_getElem?_getD, hget]
      · simp [List.getD_eq_getElem?_getD, hget, hrow v (List.mem_of_getElem? hget)]
    rw [hzero, Matrix.map_zero _ (map_zero _), Matrix.rank_zero]
  · simp only [hr0, ↓reduceIte] at hfac
    let rows : Fin w.r → Fin A.length := fun i =>
      ⟨w.rows[i.val]'(hrl.symm ▸ i.isLt), hrb _ (List.getElem_mem _)⟩
    let cols : Fin w.r → Fin ncols := fun j =>
      ⟨w.cols[j.val]'(hcl.symm ▸ j.isLt), hcb _ (List.getElem_mem _)⟩
    let Amat := toMat A.length ncols A
    let Vmat := toMat w.r w.r w.V
    have hsub : toMat w.r w.r (subMatList A w.rows w.cols) = Amat.submatrix rows cols := by
      ext i j
      simp only [toMat, Matrix.of_apply, Matrix.submatrix_apply, Amat, rows, cols]
      exact getEntry_subMatList A w.rows w.cols i.val j.val (hrl.symm ▸ i.isLt) (hcl.symm ▸ j.isLt)
    have hidM : toMat w.r w.r (idMatList w.r) = 1 := by
      ext i j
      simp only [toMat, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
      exact getEntry_idMatList w.r i.val j.val i.isLt j.isLt
    have hinv : Amat.submatrix rows cols * Vmat = 1 := by
      have hm := (matEq_sound hid).2.2
      rw [toMat_mul (by simp [subMatList, hrl]) hVl, hsub, hidM] at hm
      exact hm
    let Llist := matMulList (subMatList A (List.range A.length) w.cols) w.V w.r
    let Rlist := subMatList A w.rows (List.range ncols)
    have hLlen : Llist.length = A.length := by simp [Llist, matMulList, subMatList]
    have hRlen : Rlist.length = w.r := by simp [Rlist, subMatList, hrl]
    have hPQ : toMat A.length w.r Llist * toMat w.r ncols Rlist = Amat := by
      have hm := (matEq_sound hfac).2.2
      rwa [toMat_mul hLlen hRlen] at hm
    exact rank_of_products K (toMat A.length w.r Llist) (toMat w.r ncols Rlist) hPQ rows cols Vmat hinv

theorem checkSubMinor_sound {B A : List (List ℤ)} {ncols : ℕ} {w : MinorWitness}
    (hA : checkMinor A ncols w = true) (hB : checkSubMinor B A ncols w = true) :
    rowSpaceList K ncols B ≤ rowSpaceList K ncols A := by
  unfold checkMinor at hA
  unfold checkSubMinor at hB
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hA hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hrl⟩, hcl⟩, hVl⟩, _⟩, hrb⟩, _⟩, _⟩, _⟩ := hA
  obtain ⟨_, hfac⟩ := hB
  by_cases hr0 : w.r = 0
  · rw [hr0] at hfac
    simp only [↓reduceIte, List.all_eq_true, beq_iff_eq] at hfac
    have hzero : toMat B.length ncols B = 0 := by
      ext i j
      simp only [toMat, Matrix.of_apply, Matrix.zero_apply, getEntry]
      have hrow := hfac (B[i.val]'i.isLt) (List.getElem_mem i.isLt)
      rw [getD_of_lt B i.val i.isLt]
      rcases hget : (B[i.val]'i.isLt)[j.val]? with _ | v
      · simp [List.getD_eq_getElem?_getD, hget]
      · simp [List.getD_eq_getElem?_getD, hget, hrow v (List.mem_of_getElem? hget)]
    rw [rowSpaceList, rowSpace, hzero, Matrix.map_zero _ (map_zero _)]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.zero_mem _
  · simp only [hr0, ↓reduceIte] at hfac
    let rows : Fin w.r → Fin A.length := fun i =>
      ⟨w.rows[i.val]'(hrl.symm ▸ i.isLt), hrb _ (List.getElem_mem _)⟩
    let Llist := matMulList (subMatList B (List.range B.length) w.cols) w.V w.r
    let Rlist := subMatList A w.rows (List.range ncols)
    have hLlen : Llist.length = B.length := by simp [Llist, matMulList, subMatList]
    have hRlen : Rlist.length = w.r := by simp [Rlist, subMatList, hrl]
    have hR : toMat w.r ncols Rlist = (toMat A.length ncols A).submatrix rows id := by
      ext i j
      simp only [toMat, Matrix.of_apply, Matrix.submatrix_apply, id_eq, rows, Rlist]
      rw [getEntry_subMatList A w.rows (List.range ncols) i.val j.val
        (hrl.symm ▸ i.isLt) (by simp)]
      simp
    have hPQ : toMat B.length w.r Llist * (toMat A.length ncols A).submatrix rows id =
        toMat B.length ncols B := by
      have hm := (matEq_sound hfac).2.2
      rwa [toMat_mul hLlen hRlen, hR] at hm
    exact rowSpace_le_of_factor K _ _ _ rows hPQ

theorem rowSpaceList_id (n : ℕ) : rowSpaceList K n (idMatList n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin n, v i • unitVec K i := by
    funext j; simp [Finset.sum_apply, unitVec_apply, mul_ite]
  rw [hv]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have hlen : (idMatList n).length = n := by simp [idMatList]
  have hrow : ((toMat (idMatList n).length n (idMatList n)).map (Int.castRingHom K)).row
      ⟨i.val, hlen.symm ▸ i.isLt⟩ = unitVec K i := by
    funext j
    simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply, unitVec_apply,
      Fin.ext_iff]
    rw [getEntry_idMatList n i.val j.val i.isLt j.isLt]
    by_cases h : i.val = j.val <;> simp [h, eq_comm]
  rw [← hrow]
  exact Submodule.subset_span ⟨_, rfl⟩

theorem rowSpaceList_nil (n : ℕ) : rowSpaceList K n [] = ⊥ := by
  rw [eq_bot_iff]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _⟩
  exact Fin.elim0 i

theorem getEntry_append_left (A B : List (List ℤ)) (i j : ℕ) (hi : i < A.length) :
    getEntry (A ++ B) i j = getEntry A i j := by
  simp only [getEntry, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getEntry_append_right (A B : List (List ℤ)) (i j : ℕ) :
    getEntry (A ++ B) (A.length + i) j = getEntry B i j := by
  simp only [getEntry, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem rowSpaceList_singleton (n : ℕ) (a : List ℤ) :
    rowSpaceList K n [a] = K ∙ toVec K n a := by
  unfold rowSpaceList rowSpace
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val = 0 := by simp
    funext j
    simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply, toVec, hi, getEntry,
      eq_intCast]
    rfl
  · rintro rfl
    refine ⟨⟨0, by simp⟩, ?_⟩
    funext j
    simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply, toVec, getEntry,
      eq_intCast]
    rfl

theorem rowSpaceList_append (n : ℕ) (A B : List (List ℤ)) :
    rowSpaceList K n (A ++ B) = rowSpaceList K n A ⊔ rowSpaceList K n B := by
  unfold rowSpaceList rowSpace
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < A.length
    · left
      refine ⟨⟨i.val, hi⟩, ?_⟩
      funext j
      simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply,
        getEntry_append_left A B _ _ hi]
    · right
      have hlt : i.val - A.length < B.length := by
        have := i.isLt; have h3 : (A ++ B).length = A.length + B.length := List.length_append
        omega
      refine ⟨⟨i.val - A.length, hlt⟩, ?_⟩
      funext j
      have he : i.val = A.length + (i.val - A.length) := by omega
      simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply]
      have h2 := getEntry_append_right A B (i.val - A.length) j.val
      rw [← he] at h2
      rw [h2]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨i.val, by rw [List.length_append]; omega⟩, ?_⟩
      funext j
      simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply,
        getEntry_append_left A B _ _ i.isLt]
    · refine ⟨⟨A.length + i.val, by rw [List.length_append]; omega⟩, ?_⟩
      funext j
      simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply,
        getEntry_append_right]

theorem checkDotZero_sound {A : List (List ℤ)} {a : List ℤ} {d0 : ℕ}
    (h : checkDotZero A a d0 = true) :
    rowSpaceList K d0 A ≤ LinearMap.ker (dotWith (toVec K d0 a)) := by
  simp only [checkDotZero, List.all_eq_true, beq_iff_eq] at h
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, dotWith]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.row_apply, Matrix.map_apply, toMat,
    Matrix.of_apply, toVec, eq_intCast]
  have hi := h (A[i.val]'i.isLt) (List.getElem_mem i.isLt)
  rw [foldl_add_eq_sum, zero_add] at hi
  have hcast : ((∑ t : Fin d0, (A[i.val]'i.isLt).getD t.val 0 * a.getD t.val 0 : ℤ) : K) = 0 := by
    rw [hi, Int.cast_zero]
  rw [← hcast, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [getEntry, getD_of_lt A i.val i.isLt, Int.cast_mul, mul_comm]

end Soundness345

end TriangularGinzburg.Certificate
