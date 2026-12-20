module

public import TriangularGinzburg.Certificate.Seed345Sound

/-! Products in the 345 multiplication table: the list rows `prodRows345` span the
degree-two products of a row space, for any field `K`. -/

@[expose] public section

namespace TriangularGinzburg.Certificate

open DG Koszul Module Submodule Matrix

section Prod345

variable (K : Type*) [Field K]

/-- The list table `mulMat345 side` computes the bilinear map `T` on unit vectors. -/
def MulSpec (side : ℕ)
    (T : (Fin (dim345 side) → K) →ₗ[K] (Fin (dim345 ((side + 1) % 3)) → K) →ₗ[K]
      (Fin (dim345 ((side + 2) % 3)) → K)) : Prop :=
  ∀ (v : List ℤ) (j : Fin (dim345 ((side + 1) % 3))) (k : Fin (dim345 ((side + 2) % 3))),
    (getEntry (mulMat345 side v) j.val k.val : K) = T (toVec K _ v) (unitVec K j) k

theorem contract_unitVec_right {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (T : X → Y → Z → K) (x : X → K) (j : Y) (z : Z) :
    contract T x (unitVec K j) z = ∑ i, x i * T i j z := by
  rw [contract_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [unitVec_apply, mul_ite, ite_mul]

theorem mulSpec_A_aux (v : List ℤ) (j : Fin 4) (k : Fin 5) :
    (getEntry (mulMat345 0 v) j.val k.val : K) =
      ∑ x : Fin 3, toVec K 3 v x * ((W345 x j k : ℤ) : K) := by
  simp only [mulMat345, dim345, Nat.reduceAdd, Nat.reduceMod]
  rw [getEntry, getD_map_range _ _ _ j.isLt, getD_map_range _ _ _ k.isLt, foldl_add_eq_sum,
    zero_add, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [w345Nat, toVec]

theorem mulSpec_B_aux (v : List ℤ) (j : Fin 5) (k : Fin 3) :
    (getEntry (mulMat345 1 v) j.val k.val : K) =
      ∑ x : Fin 4, toVec K 4 v x * ((W345 k x j : ℤ) : K) := by
  simp only [mulMat345, dim345, Nat.reduceAdd, Nat.reduceMod]
  rw [getEntry, getD_map_range _ _ _ j.isLt, getD_map_range _ _ _ k.isLt, foldl_add_eq_sum,
    zero_add, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [w345Nat, toVec]

theorem mulSpec_C_aux (v : List ℤ) (j : Fin 3) (k : Fin 4) :
    (getEntry (mulMat345 2 v) j.val k.val : K) =
      ∑ x : Fin 5, toVec K 5 v x * ((W345 j k x : ℤ) : K) := by
  simp only [mulMat345, dim345, Nat.reduceAdd, Nat.reduceMod]
  rw [getEntry, getD_map_range _ _ _ j.isLt, getD_map_range _ _ _ k.isLt, foldl_add_eq_sum,
    zero_add, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [w345Nat, toVec]

theorem mulSpec_A : MulSpec K 0 (mulOp (specialize K W345) .A) := by
  intro v j k
  rw [mulSpec_A_aux K v j k]
  exact (contract_unitVec_right K (specialize K W345) (toVec K 3 v) (j : Fin 4) (k : Fin 5)).symm

theorem mulSpec_B : MulSpec K 1 (mulOp (specialize K W345) .B) := by
  intro v j k
  rw [mulSpec_B_aux K v j k]
  exact (contract_unitVec_right K (fun j k i => specialize K W345 i j k) (toVec K 4 v) (j : Fin 5) (k : Fin 3)).symm

theorem mulSpec_C : MulSpec K 2 (mulOp (specialize K W345) .C) := by
  intro v j k
  rw [mulSpec_C_aux K v j k]
  exact (contract_unitVec_right K (fun k i j => specialize K W345 i j k) (toVec K 5 v) (j : Fin 3) (k : Fin 4)).symm

theorem dim345_pos (n : ℕ) : 0 < dim345 n := by
  unfold dim345; split <;> omega

theorem prodRows345_cons (side : ℕ) (row : List ℤ) (tl : List (List ℤ)) :
    prodRows345 side (row :: tl) = mulMat345 side row ++ prodRows345 side tl := by
  simp [prodRows345, List.flatMap_cons]

theorem mulMat345_length (side : ℕ) (v : List ℤ) :
    (mulMat345 side v).length = dim345 ((side + 1) % 3) := by
  simp [mulMat345]

theorem prodRows345_length (side : ℕ) (A : List (List ℤ)) :
    (prodRows345 side A).length = A.length * dim345 ((side + 1) % 3) := by
  induction A with
  | nil => simp [prodRows345]
  | cons row tl ih =>
    rw [prodRows345_cons, List.length_append, ih, mulMat345_length, List.length_cons,
      Nat.add_mul, Nat.one_mul, add_comm]

theorem getD_append_left' {α : Type*} (l l' : List α) (i : ℕ) (h : i < l.length) (d : α) :
    (l ++ l').getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type*} (l l' : List α) (i : ℕ) (d : α) :
    (l ++ l').getD (l.length + i) d = l'.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_prodRows345 (side : ℕ) (A : List (List ℤ)) (i j : ℕ) (hi : i < A.length)
    (hj : j < dim345 ((side + 1) % 3)) :
    (prodRows345 side A).getD (i * dim345 ((side + 1) % 3) + j) [] =
      (mulMat345 side (A.getD i [])).getD j [] := by
  induction A generalizing i with
  | nil => simp at hi
  | cons row tl ih =>
    rw [prodRows345_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add,
        getD_append_left' _ _ _ (by rw [mulMat345_length]; exact hj)]
      simp
    | succ i =>
      have he : (i + 1) * dim345 ((side + 1) % 3) + j =
          (mulMat345 side row).length + (i * dim345 ((side + 1) % 3) + j) := by
        rw [mulMat345_length]; ring
      rw [he, getD_append_right', ih i (by simpa using hi)]
      simp

variable {K}

theorem toVec_getD_row (A : List (List ℤ)) (n : ℕ) (i : Fin A.length) :
    toVec K n (A.getD i.val []) = ((toMat A.length n A).map (Int.castRingHom K)).row i := by
  funext t
  simp only [toVec, Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply, eq_intCast,
    getEntry]

theorem prodRows_row {side : ℕ}
    {T : (Fin (dim345 side) → K) →ₗ[K] (Fin (dim345 ((side + 1) % 3)) → K) →ₗ[K]
      (Fin (dim345 ((side + 2) % 3)) → K)} (hT : MulSpec K side T)
    (A : List (List ℤ)) (i : Fin A.length) (j : Fin (dim345 ((side + 1) % 3)))
    (h : i.val * dim345 ((side + 1) % 3) + j.val < (prodRows345 side A).length) :
    ((toMat (prodRows345 side A).length (dim345 ((side + 2) % 3)) (prodRows345 side A)).map
        (Int.castRingHom K)).row ⟨i.val * dim345 ((side + 1) % 3) + j.val, h⟩ =
      T (((toMat A.length (dim345 side) A).map (Int.castRingHom K)).row i) (unitVec K j) := by
  funext k
  simp only [Matrix.row_apply, Matrix.map_apply, toMat, Matrix.of_apply, eq_intCast]
  rw [getEntry, getD_prodRows345 side A i j i.isLt j.isLt]
  rw [show ((mulMat345 side (A.getD i [])).getD j []).getD k 0 =
      getEntry (mulMat345 side (A.getD i [])) j k from rfl, hT, toVec_getD_row]
  rfl

theorem rowSpace_prodRows {side : ℕ}
    {T : (Fin (dim345 side) → K) →ₗ[K] (Fin (dim345 ((side + 1) % 3)) → K) →ₗ[K]
      (Fin (dim345 ((side + 2) % 3)) → K)} (hT : MulSpec K side T) (A : List (List ℤ)) :
    rowSpaceList K (dim345 ((side + 2) % 3)) (prodRows345 side A) =
      products T (rowSpaceList K (dim345 side) A) := by
  have hd1 := dim345_pos ((side + 1) % 3)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨idx, rfl⟩
    have hlt : idx.val < A.length * dim345 ((side + 1) % 3) := by
      rw [← prodRows345_length side A]; exact idx.isLt
    have hi : idx.val / dim345 ((side + 1) % 3) < A.length :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj : idx.val % dim345 ((side + 1) % 3) < dim345 ((side + 1) % 3) := Nat.mod_lt _ hd1
    have hdm := Nat.div_add_mod idx.val (dim345 ((side + 1) % 3))
    have hlt' : (idx.val / dim345 ((side + 1) % 3)) * dim345 ((side + 1) % 3) +
        idx.val % dim345 ((side + 1) % 3) < (prodRows345 side A).length := by
      rw [mul_comm]; omega
    have hidx : idx = ⟨_, hlt'⟩ := by ext; dsimp only; rw [mul_comm]; omega
    rw [hidx, prodRows_row hT A ⟨_, hi⟩ ⟨_, hj⟩]
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨_, rfl⟩, _, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, rfl⟩
    have hy : y = ∑ j : Fin (dim345 ((side + 1) % 3)), y j • unitVec K j := by
      funext t; simp [Finset.sum_apply, unitVec_apply, mul_ite]
    rw [hy, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      have hlt : i.val * dim345 ((side + 1) % 3) + j.val < (prodRows345 side A).length := by
        rw [prodRows345_length]
        have := Nat.mul_le_mul_right (dim345 ((side + 1) % 3)) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at this; omega
      rw [← prodRows_row hT A i j hlt]
      exact Submodule.subset_span ⟨_, rfl⟩
    · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · intro z₁ z₂ _ _ h₁ h₂
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
    · intro c z₁ _ h₁
      rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h₁

theorem rowSpace_Ca {side : ℕ}
    {T : (Fin (dim345 side) → K) →ₗ[K] (Fin (dim345 ((side + 1) % 3)) → K) →ₗ[K]
      (Fin (dim345 ((side + 2) % 3)) → K)} (hT : MulSpec K side T)
    (C : List (List ℤ)) (a : List ℤ) :
    ∀ v ∈ rowSpaceList K (dim345 ((side + 1) % 3)) C,
      T (toVec K (dim345 side) a) v ∈
        rowSpaceList K (dim345 ((side + 2) % 3))
          (matMulList C (mulMat345 side a) (dim345 ((side + 2) % 3))) := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    have hlen : (matMulList C (mulMat345 side a) (dim345 ((side + 2) % 3))).length =
        C.length := by simp [matMulList]
    have hrow : T (toVec K (dim345 side) a)
        (((toMat C.length (dim345 ((side + 1) % 3)) C).map (Int.castRingHom K)).row i) =
        ((toMat (matMulList C (mulMat345 side a) (dim345 ((side + 2) % 3))).length
          (dim345 ((side + 2) % 3))
          (matMulList C (mulMat345 side a) (dim345 ((side + 2) % 3)))).map
            (Int.castRingHom K)).row ⟨i.val, hlen.symm ▸ i.isLt⟩ := by
      have hv_eq : ((toMat C.length (dim345 ((side + 1) % 3)) C).map (Int.castRingHom K)).row i =
          ∑ j : Fin (dim345 ((side + 1) % 3)), (getEntry C i.val j.val : K) • unitVec K j := by
        funext t
        simp [Matrix.row_apply, toMat, Finset.sum_apply, unitVec_apply, mul_ite]
      rw [hv_eq, map_sum]
      funext k
      rw [Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.map_apply,
        toMat, Matrix.of_apply, eq_intCast]
      rw [getEntry_matMulList C (mulMat345 side a) _ i.val k.val i.isLt k.isLt, Int.cast_sum]
      have hml := mulMat345_length side a
      refine (Fintype.sum_equiv (finCongr hml.symm) _ _ fun j => ?_)
      simp only [finCongr_apply, Fin.val_cast, Int.cast_mul]
      rw [hT]
    rw [hrow]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

end Prod345

end TriangularGinzburg.Certificate
