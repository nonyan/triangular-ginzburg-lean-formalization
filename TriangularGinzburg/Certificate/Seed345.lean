module

public import TriangularGinzburg.Certificate.Seed345Prod
public import TriangularGinzburg.Witness

/-! Theorem 8.1: the explicit 15-term integral potential on `(3, 4, 5)` from
`certificates/345_signed.json` is Ginzburg-regular over every field, verified by
kernel `decide +kernel` on all 31 filtration steps and unit-minor integer factorizations
(`Seed345Data`), whose soundness is proved in `Seed345Sound` and `Seed345Prod`. -/

@[expose] public section

namespace TriangularGinzburg.Certificate

open DG Koszul Module Submodule Matrix

theorem dim345_zero : dim345 0 = 3 := rfl
theorem dim345_one : dim345 1 = 4 := rfl
theorem dim345_two : dim345 2 = 5 := rfl

section Filtration345

variable (K : Type*) [Field K]

/-- The family of row spaces of the certificate's subspaces, indexed by vertex. -/
def fam345 (edges : List Edge345) : (u : Vertex) → Set (Submodule K (Out1 ⟨3, 4, 5⟩ u → K))
  | .A => {U | U = ⊥ ∨ ∃ e ∈ edges, e.side = 0 ∧ U = rowSpaceList K 3 e.U}
  | .B => {U | U = ⊥ ∨ ∃ e ∈ edges, e.side = 1 ∧ U = rowSpaceList K 4 e.U}
  | .C => {U | U = ⊥ ∨ ∃ e ∈ edges, e.side = 2 ∧ U = rowSpaceList K 5 e.U}

theorem rowSpace_prod_A (A : List (List ℤ)) :
    rowSpaceList K 5 (prodRows345 0 A) =
      products (mulOp (specialize K W345) .A) (rowSpaceList K 3 A) :=
  rowSpace_prodRows (mulSpec_A K) A

theorem rowSpace_next_A (A : List (List ℤ)) :
    rowSpaceList K 3 (prodRows345 1 A) =
      products (mulOpNext (specialize K W345) .A) (rowSpaceList K 4 A) :=
  rowSpace_prodRows (mulSpec_B K) A

theorem rowSpace_Ca_A (C : List (List ℤ)) (a : List ℤ) :
    ∀ v ∈ rowSpaceList K 4 C,
      mulOp (specialize K W345) .A (toVec K 3 a) v ∈
        rowSpaceList K 5 (matMulList C (mulMat345 0 a) 5) :=
  rowSpace_Ca (mulSpec_A K) C a

theorem rowSpace_prod_B (A : List (List ℤ)) :
    rowSpaceList K 3 (prodRows345 1 A) =
      products (mulOp (specialize K W345) .B) (rowSpaceList K 4 A) :=
  rowSpace_prodRows (mulSpec_B K) A

theorem rowSpace_next_B (A : List (List ℤ)) :
    rowSpaceList K 4 (prodRows345 2 A) =
      products (mulOpNext (specialize K W345) .B) (rowSpaceList K 5 A) :=
  rowSpace_prodRows (mulSpec_C K) A

theorem rowSpace_Ca_B (C : List (List ℤ)) (a : List ℤ) :
    ∀ v ∈ rowSpaceList K 5 C,
      mulOp (specialize K W345) .B (toVec K 4 a) v ∈
        rowSpaceList K 3 (matMulList C (mulMat345 1 a) 3) :=
  rowSpace_Ca (mulSpec_B K) C a

theorem rowSpace_prod_C (A : List (List ℤ)) :
    rowSpaceList K 4 (prodRows345 2 A) =
      products (mulOp (specialize K W345) .C) (rowSpaceList K 5 A) :=
  rowSpace_prodRows (mulSpec_C K) A

theorem rowSpace_next_C (A : List (List ℤ)) :
    rowSpaceList K 5 (prodRows345 0 A) =
      products (mulOpNext (specialize K W345) .C) (rowSpaceList K 3 A) :=
  rowSpace_prodRows (mulSpec_A K) A

theorem rowSpace_Ca_C (C : List (List ℤ)) (a : List ℤ) :
    ∀ v ∈ rowSpaceList K 3 C,
      mulOp (specialize K W345) .C (toVec K 5 a) v ∈
        rowSpaceList K 4 (matMulList C (mulMat345 2 a) 4) :=
  rowSpace_Ca (mulSpec_C K) C a

theorem step345_A (edges : List Edge345) (e : Edge345)
    (hchk : checkEdge345 edges e = true) (hside : e.side = 0) :
    ∃ J : Submodule K (Fin 3 → K), J ∈ fam345 K edges .A ∧
      ∃ a : Fin 3 → K, ∃ C : Submodule K (Fin 4 → K), C ∈ fam345 K edges .B ∧
      a ≠ 0 ∧ rowSpaceList K 3 e.U = J ⊔ K ∙ a ∧ Disjoint J (K ∙ a) ∧ C ≠ ⊥ ∧
      C = (products (mulOp (specialize K W345) .A) J).comap (mulOp (specialize K W345) .A a) ∧
      products (mulOpNext (specialize K W345) .A) C =
        if J = ⊥ then LinearMap.ker (dotWith a) else ⊤ := by
  unfold checkEdge345 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    List.any_eq_true, List.isEmpty_iff, bne_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, haIdx⟩, haUnit⟩, hJmem⟩, hCmem⟩,
    hwU⟩, hwJ⟩, hwC⟩, hwJa⟩, hwPJ⟩, hwPU⟩, hwPC⟩, _⟩, _⟩, hrCpos⟩, hdimCol⟩, hdimPC⟩,
    hsubJU⟩, hsubaU⟩, hsubUJa⟩, hsubCa⟩, hdot⟩ := hchk
  simp only [hside, dim345_zero, dim345_one, dim345_two, Nat.reduceAdd, Nat.reduceMod]
    at haIdx hJmem hCmem hwU hwJ hwC hwJa hwPJ hwPU hwPC hdimCol hdimPC hsubJU hsubaU hsubUJa
      hsubCa hdot
  have hfrU : finrank K (rowSpaceList K 3 e.U) = e.wU.r := checkMinor_sound K hwU
  have hfrJ : finrank K (rowSpaceList K 3 e.J) = e.wJ.r := checkMinor_sound K hwJ
  have hfrC : finrank K (rowSpaceList K 4 e.C) = e.wC.r := checkMinor_sound K hwC
  have hfrPJ : finrank K (products (mulOp (specialize K W345) .A) (rowSpaceList K 3 e.J)) = e.wPJ.r := by
    rw [← rowSpace_prod_A]; exact checkMinor_sound K hwPJ
  have hfrPU : finrank K (products (mulOp (specialize K W345) .A) (rowSpaceList K 3 e.U)) = e.wPU.r := by
    rw [← rowSpace_prod_A]; exact checkMinor_sound K hwPU
  have hfrPC : finrank K (products (mulOpNext (specialize K W345) .A) (rowSpaceList K 4 e.C)) =
      e.wPC.r := by
    rw [← rowSpace_next_A]; exact checkMinor_sound K hwPC
  have ha_ne : toVec K 3 e.a ≠ 0 := by
    intro h0
    have hv := congrFun h0 ⟨e.aIdx, haIdx⟩
    simp only [toVec, Pi.zero_apply] at hv
    rcases haUnit with h1 | h1
    · rw [h1, Int.cast_one] at hv; exact one_ne_zero hv
    · rw [h1, Int.cast_neg, Int.cast_one, neg_eq_zero] at hv; exact one_ne_zero hv
  have hJ_le : rowSpaceList K 3 e.J ≤ rowSpaceList K 3 e.U :=
    checkSubMinor_sound K hwU hsubJU
  have ha_le : K ∙ toVec K 3 e.a ≤ rowSpaceList K 3 e.U := by
    rw [← rowSpaceList_singleton]; exact checkSubMinor_sound K hwU hsubaU
  have hU_le : rowSpaceList K 3 e.U ≤ rowSpaceList K 3 e.J ⊔ K ∙ toVec K 3 e.a := by
    have h1 := checkSubMinor_sound K hwJa hsubUJa
    rwa [rowSpaceList_append, rowSpaceList_singleton] at h1
  have hU_eq : rowSpaceList K 3 e.U = rowSpaceList K 3 e.J ⊔ K ∙ toVec K 3 e.a :=
    le_antisymm hU_le (sup_le hJ_le ha_le)
  have hdisj : Disjoint (rowSpaceList K 3 e.J) (K ∙ toVec K 3 e.a) := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpaceList K 3 e.J) (K ∙ toVec K 3 e.a)
    rw [← hU_eq, hfrU, hfrJ, finrank_span_singleton ha_ne] at hadd
    omega
  have hC_ne : rowSpaceList K 4 e.C ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfrC; omega
  have hdim : finrank K (rowSpaceList K 4 e.C) +
      finrank K (products (mulOp (specialize K W345) .A)
        (rowSpaceList K 3 e.J ⊔ K ∙ toVec K 3 e.a)) =
      finrank K (Fin 4 → K) + finrank K (products (mulOp (specialize K W345) .A)
        (rowSpaceList K 3 e.J)) := by
    rw [← hU_eq, hfrC, hfrPU, hfrPJ, Module.finrank_fin_fun]
    exact hdimCol
  have hC_col : rowSpaceList K 4 e.C =
      (products (mulOp (specialize K W345) .A) (rowSpaceList K 3 e.J)).comap
        (mulOp (specialize K W345) .A (toVec K 3 e.a)) := by
    refine colon_degree_one (mulOp (specialize K W345) .A) (rowSpaceList K 3 e.J)
      (toVec K 3 e.a) (rowSpaceList K 4 e.C) ?_ hdim
    intro v hv
    rw [← rowSpace_prod_A]
    exact checkSubMinor_sound K hwPJ hsubCa (rowSpace_Ca_A K e.C e.a v hv)
  have hJ_fam : rowSpaceList K 3 e.J ∈ fam345 K edges .A := by
    rcases hJmem with hJ | ⟨f, hf, hfs, hfU⟩
    · rw [hJ]; exact Or.inl (rowSpaceList_nil K _)
    · exact Or.inr ⟨f, hf, hfs, by rw [hfU]⟩
  have hC_fam : rowSpaceList K 4 e.C ∈ fam345 K edges .B := by
    obtain ⟨f, hf, hfs, hfU⟩ := hCmem
    exact Or.inr ⟨f, hf, hfs, by rw [hfU]⟩
  refine ⟨rowSpaceList K 3 e.J, hJ_fam, toVec K 3 e.a, rowSpaceList K 4 e.C, hC_fam,
    ha_ne, hU_eq, hdisj, hC_ne, hC_col, ?_⟩
  by_cases hJ0 : e.wJ.r = 0
  · have hJbot : rowSpaceList K 3 e.J = ⊥ := Submodule.finrank_eq_zero.mp (hfrJ.trans hJ0)
    simp only [hJbot, ↓reduceIte]
    have hdot0 := hdot.resolve_left (not_not.mpr hJ0)
    have hle : products (mulOpNext (specialize K W345) .A) (rowSpaceList K 4 e.C) ≤
        LinearMap.ker (dotWith (toVec K 3 e.a)) := by
      rw [← rowSpace_next_A]
      exact checkDotZero_sound K hdot0
    have hsurj : LinearMap.range (dotWith (toVec K 3 e.a)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      obtain ⟨k, hk⟩ : ∃ k, toVec K 3 e.a k ≠ 0 := by
        by_contra hall'
        exact ha_ne (funext fun k => not_not.mp fun h => hall' ⟨k, h⟩)
      exact ⟨(c * (toVec K 3 e.a k)⁻¹) • unitVec K k, by
        rw [map_smul, dotWith_unitVec, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hk, mul_one]⟩
    have hker_dim : finrank K (LinearMap.ker (dotWith (toVec K 3 e.a))) + 1 = 3 := by
      have h := (dotWith (toVec K 3 e.a)).finrank_range_add_finrank_ker
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    simp only [hJ0, ↓reduceIte] at hdimPC
    have hfin : finrank K (products (mulOpNext (specialize K W345) .A) (rowSpaceList K 4 e.C)) =
        finrank K (LinearMap.ker (dotWith (toVec K 3 e.a))) := by
      rw [hfrPC, hdimPC]; omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  · have hJne : rowSpaceList K 3 e.J ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hfrJ; exact hJ0 hfrJ.symm
    simp only [hJne, ↓reduceIte]
    simp only [hJ0, ↓reduceIte] at hdimPC
    have hfin : finrank K (products (mulOpNext (specialize K W345) .A) (rowSpaceList K 4 e.C)) =
        finrank K (Fin 3 → K) := by
      rw [hfrPC, hdimPC, Module.finrank_fin_fun]
    exact Submodule.eq_top_of_finrank_eq hfin

theorem step345_B (edges : List Edge345) (e : Edge345)
    (hchk : checkEdge345 edges e = true) (hside : e.side = 1) :
    ∃ J : Submodule K (Fin 4 → K), J ∈ fam345 K edges .B ∧
      ∃ a : Fin 4 → K, ∃ C : Submodule K (Fin 5 → K), C ∈ fam345 K edges .C ∧
      a ≠ 0 ∧ rowSpaceList K 4 e.U = J ⊔ K ∙ a ∧ Disjoint J (K ∙ a) ∧ C ≠ ⊥ ∧
      C = (products (mulOp (specialize K W345) .B) J).comap (mulOp (specialize K W345) .B a) ∧
      products (mulOpNext (specialize K W345) .B) C =
        if J = ⊥ then LinearMap.ker (dotWith a) else ⊤ := by
  unfold checkEdge345 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    List.any_eq_true, List.isEmpty_iff, bne_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, haIdx⟩, haUnit⟩, hJmem⟩, hCmem⟩,
    hwU⟩, hwJ⟩, hwC⟩, hwJa⟩, hwPJ⟩, hwPU⟩, hwPC⟩, _⟩, _⟩, hrCpos⟩, hdimCol⟩, hdimPC⟩,
    hsubJU⟩, hsubaU⟩, hsubUJa⟩, hsubCa⟩, hdot⟩ := hchk
  simp only [hside, dim345_zero, dim345_one, dim345_two, Nat.reduceAdd, Nat.reduceMod]
    at haIdx hJmem hCmem hwU hwJ hwC hwJa hwPJ hwPU hwPC hdimCol hdimPC hsubJU hsubaU hsubUJa
      hsubCa hdot
  have hfrU : finrank K (rowSpaceList K 4 e.U) = e.wU.r := checkMinor_sound K hwU
  have hfrJ : finrank K (rowSpaceList K 4 e.J) = e.wJ.r := checkMinor_sound K hwJ
  have hfrC : finrank K (rowSpaceList K 5 e.C) = e.wC.r := checkMinor_sound K hwC
  have hfrPJ : finrank K (products (mulOp (specialize K W345) .B) (rowSpaceList K 4 e.J)) = e.wPJ.r := by
    rw [← rowSpace_prod_B]; exact checkMinor_sound K hwPJ
  have hfrPU : finrank K (products (mulOp (specialize K W345) .B) (rowSpaceList K 4 e.U)) = e.wPU.r := by
    rw [← rowSpace_prod_B]; exact checkMinor_sound K hwPU
  have hfrPC : finrank K (products (mulOpNext (specialize K W345) .B) (rowSpaceList K 5 e.C)) =
      e.wPC.r := by
    rw [← rowSpace_next_B]; exact checkMinor_sound K hwPC
  have ha_ne : toVec K 4 e.a ≠ 0 := by
    intro h0
    have hv := congrFun h0 ⟨e.aIdx, haIdx⟩
    simp only [toVec, Pi.zero_apply] at hv
    rcases haUnit with h1 | h1
    · rw [h1, Int.cast_one] at hv; exact one_ne_zero hv
    · rw [h1, Int.cast_neg, Int.cast_one, neg_eq_zero] at hv; exact one_ne_zero hv
  have hJ_le : rowSpaceList K 4 e.J ≤ rowSpaceList K 4 e.U :=
    checkSubMinor_sound K hwU hsubJU
  have ha_le : K ∙ toVec K 4 e.a ≤ rowSpaceList K 4 e.U := by
    rw [← rowSpaceList_singleton]; exact checkSubMinor_sound K hwU hsubaU
  have hU_le : rowSpaceList K 4 e.U ≤ rowSpaceList K 4 e.J ⊔ K ∙ toVec K 4 e.a := by
    have h1 := checkSubMinor_sound K hwJa hsubUJa
    rwa [rowSpaceList_append, rowSpaceList_singleton] at h1
  have hU_eq : rowSpaceList K 4 e.U = rowSpaceList K 4 e.J ⊔ K ∙ toVec K 4 e.a :=
    le_antisymm hU_le (sup_le hJ_le ha_le)
  have hdisj : Disjoint (rowSpaceList K 4 e.J) (K ∙ toVec K 4 e.a) := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpaceList K 4 e.J) (K ∙ toVec K 4 e.a)
    rw [← hU_eq, hfrU, hfrJ, finrank_span_singleton ha_ne] at hadd
    omega
  have hC_ne : rowSpaceList K 5 e.C ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfrC; omega
  have hdim : finrank K (rowSpaceList K 5 e.C) +
      finrank K (products (mulOp (specialize K W345) .B)
        (rowSpaceList K 4 e.J ⊔ K ∙ toVec K 4 e.a)) =
      finrank K (Fin 5 → K) + finrank K (products (mulOp (specialize K W345) .B)
        (rowSpaceList K 4 e.J)) := by
    rw [← hU_eq, hfrC, hfrPU, hfrPJ, Module.finrank_fin_fun]
    exact hdimCol
  have hC_col : rowSpaceList K 5 e.C =
      (products (mulOp (specialize K W345) .B) (rowSpaceList K 4 e.J)).comap
        (mulOp (specialize K W345) .B (toVec K 4 e.a)) := by
    refine colon_degree_one (mulOp (specialize K W345) .B) (rowSpaceList K 4 e.J)
      (toVec K 4 e.a) (rowSpaceList K 5 e.C) ?_ hdim
    intro v hv
    rw [← rowSpace_prod_B]
    exact checkSubMinor_sound K hwPJ hsubCa (rowSpace_Ca_B K e.C e.a v hv)
  have hJ_fam : rowSpaceList K 4 e.J ∈ fam345 K edges .B := by
    rcases hJmem with hJ | ⟨f, hf, hfs, hfU⟩
    · rw [hJ]; exact Or.inl (rowSpaceList_nil K _)
    · exact Or.inr ⟨f, hf, hfs, by rw [hfU]⟩
  have hC_fam : rowSpaceList K 5 e.C ∈ fam345 K edges .C := by
    obtain ⟨f, hf, hfs, hfU⟩ := hCmem
    exact Or.inr ⟨f, hf, hfs, by rw [hfU]⟩
  refine ⟨rowSpaceList K 4 e.J, hJ_fam, toVec K 4 e.a, rowSpaceList K 5 e.C, hC_fam,
    ha_ne, hU_eq, hdisj, hC_ne, hC_col, ?_⟩
  by_cases hJ0 : e.wJ.r = 0
  · have hJbot : rowSpaceList K 4 e.J = ⊥ := Submodule.finrank_eq_zero.mp (hfrJ.trans hJ0)
    simp only [hJbot, ↓reduceIte]
    have hdot0 := hdot.resolve_left (not_not.mpr hJ0)
    have hle : products (mulOpNext (specialize K W345) .B) (rowSpaceList K 5 e.C) ≤
        LinearMap.ker (dotWith (toVec K 4 e.a)) := by
      rw [← rowSpace_next_B]
      exact checkDotZero_sound K hdot0
    have hsurj : LinearMap.range (dotWith (toVec K 4 e.a)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      obtain ⟨k, hk⟩ : ∃ k, toVec K 4 e.a k ≠ 0 := by
        by_contra hall'
        exact ha_ne (funext fun k => not_not.mp fun h => hall' ⟨k, h⟩)
      exact ⟨(c * (toVec K 4 e.a k)⁻¹) • unitVec K k, by
        rw [map_smul, dotWith_unitVec, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hk, mul_one]⟩
    have hker_dim : finrank K (LinearMap.ker (dotWith (toVec K 4 e.a))) + 1 = 4 := by
      have h := (dotWith (toVec K 4 e.a)).finrank_range_add_finrank_ker
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    simp only [hJ0, ↓reduceIte] at hdimPC
    have hfin : finrank K (products (mulOpNext (specialize K W345) .B) (rowSpaceList K 5 e.C)) =
        finrank K (LinearMap.ker (dotWith (toVec K 4 e.a))) := by
      rw [hfrPC, hdimPC]; omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  · have hJne : rowSpaceList K 4 e.J ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hfrJ; exact hJ0 hfrJ.symm
    simp only [hJne, ↓reduceIte]
    simp only [hJ0, ↓reduceIte] at hdimPC
    have hfin : finrank K (products (mulOpNext (specialize K W345) .B) (rowSpaceList K 5 e.C)) =
        finrank K (Fin 4 → K) := by
      rw [hfrPC, hdimPC, Module.finrank_fin_fun]
    exact Submodule.eq_top_of_finrank_eq hfin

theorem step345_C (edges : List Edge345) (e : Edge345)
    (hchk : checkEdge345 edges e = true) (hside : e.side = 2) :
    ∃ J : Submodule K (Fin 5 → K), J ∈ fam345 K edges .C ∧
      ∃ a : Fin 5 → K, ∃ C : Submodule K (Fin 3 → K), C ∈ fam345 K edges .A ∧
      a ≠ 0 ∧ rowSpaceList K 5 e.U = J ⊔ K ∙ a ∧ Disjoint J (K ∙ a) ∧ C ≠ ⊥ ∧
      C = (products (mulOp (specialize K W345) .C) J).comap (mulOp (specialize K W345) .C a) ∧
      products (mulOpNext (specialize K W345) .C) C =
        if J = ⊥ then LinearMap.ker (dotWith a) else ⊤ := by
  unfold checkEdge345 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    List.any_eq_true, List.isEmpty_iff, bne_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, haIdx⟩, haUnit⟩, hJmem⟩, hCmem⟩,
    hwU⟩, hwJ⟩, hwC⟩, hwJa⟩, hwPJ⟩, hwPU⟩, hwPC⟩, _⟩, _⟩, hrCpos⟩, hdimCol⟩, hdimPC⟩,
    hsubJU⟩, hsubaU⟩, hsubUJa⟩, hsubCa⟩, hdot⟩ := hchk
  simp only [hside, dim345_zero, dim345_one, dim345_two, Nat.reduceAdd, Nat.reduceMod]
    at haIdx hJmem hCmem hwU hwJ hwC hwJa hwPJ hwPU hwPC hdimCol hdimPC hsubJU hsubaU hsubUJa
      hsubCa hdot
  have hfrU : finrank K (rowSpaceList K 5 e.U) = e.wU.r := checkMinor_sound K hwU
  have hfrJ : finrank K (rowSpaceList K 5 e.J) = e.wJ.r := checkMinor_sound K hwJ
  have hfrC : finrank K (rowSpaceList K 3 e.C) = e.wC.r := checkMinor_sound K hwC
  have hfrPJ : finrank K (products (mulOp (specialize K W345) .C) (rowSpaceList K 5 e.J)) = e.wPJ.r := by
    rw [← rowSpace_prod_C]; exact checkMinor_sound K hwPJ
  have hfrPU : finrank K (products (mulOp (specialize K W345) .C) (rowSpaceList K 5 e.U)) = e.wPU.r := by
    rw [← rowSpace_prod_C]; exact checkMinor_sound K hwPU
  have hfrPC : finrank K (products (mulOpNext (specialize K W345) .C) (rowSpaceList K 3 e.C)) =
      e.wPC.r := by
    rw [← rowSpace_next_C]; exact checkMinor_sound K hwPC
  have ha_ne : toVec K 5 e.a ≠ 0 := by
    intro h0
    have hv := congrFun h0 ⟨e.aIdx, haIdx⟩
    simp only [toVec, Pi.zero_apply] at hv
    rcases haUnit with h1 | h1
    · rw [h1, Int.cast_one] at hv; exact one_ne_zero hv
    · rw [h1, Int.cast_neg, Int.cast_one, neg_eq_zero] at hv; exact one_ne_zero hv
  have hJ_le : rowSpaceList K 5 e.J ≤ rowSpaceList K 5 e.U :=
    checkSubMinor_sound K hwU hsubJU
  have ha_le : K ∙ toVec K 5 e.a ≤ rowSpaceList K 5 e.U := by
    rw [← rowSpaceList_singleton]; exact checkSubMinor_sound K hwU hsubaU
  have hU_le : rowSpaceList K 5 e.U ≤ rowSpaceList K 5 e.J ⊔ K ∙ toVec K 5 e.a := by
    have h1 := checkSubMinor_sound K hwJa hsubUJa
    rwa [rowSpaceList_append, rowSpaceList_singleton] at h1
  have hU_eq : rowSpaceList K 5 e.U = rowSpaceList K 5 e.J ⊔ K ∙ toVec K 5 e.a :=
    le_antisymm hU_le (sup_le hJ_le ha_le)
  have hdisj : Disjoint (rowSpaceList K 5 e.J) (K ∙ toVec K 5 e.a) := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpaceList K 5 e.J) (K ∙ toVec K 5 e.a)
    rw [← hU_eq, hfrU, hfrJ, finrank_span_singleton ha_ne] at hadd
    omega
  have hC_ne : rowSpaceList K 3 e.C ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfrC; omega
  have hdim : finrank K (rowSpaceList K 3 e.C) +
      finrank K (products (mulOp (specialize K W345) .C)
        (rowSpaceList K 5 e.J ⊔ K ∙ toVec K 5 e.a)) =
      finrank K (Fin 3 → K) + finrank K (products (mulOp (specialize K W345) .C)
        (rowSpaceList K 5 e.J)) := by
    rw [← hU_eq, hfrC, hfrPU, hfrPJ, Module.finrank_fin_fun]
    exact hdimCol
  have hC_col : rowSpaceList K 3 e.C =
      (products (mulOp (specialize K W345) .C) (rowSpaceList K 5 e.J)).comap
        (mulOp (specialize K W345) .C (toVec K 5 e.a)) := by
    refine colon_degree_one (mulOp (specialize K W345) .C) (rowSpaceList K 5 e.J)
      (toVec K 5 e.a) (rowSpaceList K 3 e.C) ?_ hdim
    intro v hv
    rw [← rowSpace_prod_C]
    exact checkSubMinor_sound K hwPJ hsubCa (rowSpace_Ca_C K e.C e.a v hv)
  have hJ_fam : rowSpaceList K 5 e.J ∈ fam345 K edges .C := by
    rcases hJmem with hJ | ⟨f, hf, hfs, hfU⟩
    · rw [hJ]; exact Or.inl (rowSpaceList_nil K _)
    · exact Or.inr ⟨f, hf, hfs, by rw [hfU]⟩
  have hC_fam : rowSpaceList K 3 e.C ∈ fam345 K edges .A := by
    obtain ⟨f, hf, hfs, hfU⟩ := hCmem
    exact Or.inr ⟨f, hf, hfs, by rw [hfU]⟩
  refine ⟨rowSpaceList K 5 e.J, hJ_fam, toVec K 5 e.a, rowSpaceList K 3 e.C, hC_fam,
    ha_ne, hU_eq, hdisj, hC_ne, hC_col, ?_⟩
  by_cases hJ0 : e.wJ.r = 0
  · have hJbot : rowSpaceList K 5 e.J = ⊥ := Submodule.finrank_eq_zero.mp (hfrJ.trans hJ0)
    simp only [hJbot, ↓reduceIte]
    have hdot0 := hdot.resolve_left (not_not.mpr hJ0)
    have hle : products (mulOpNext (specialize K W345) .C) (rowSpaceList K 3 e.C) ≤
        LinearMap.ker (dotWith (toVec K 5 e.a)) := by
      rw [← rowSpace_next_C]
      exact checkDotZero_sound K hdot0
    have hsurj : LinearMap.range (dotWith (toVec K 5 e.a)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      obtain ⟨k, hk⟩ : ∃ k, toVec K 5 e.a k ≠ 0 := by
        by_contra hall'
        exact ha_ne (funext fun k => not_not.mp fun h => hall' ⟨k, h⟩)
      exact ⟨(c * (toVec K 5 e.a k)⁻¹) • unitVec K k, by
        rw [map_smul, dotWith_unitVec, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hk, mul_one]⟩
    have hker_dim : finrank K (LinearMap.ker (dotWith (toVec K 5 e.a))) + 1 = 5 := by
      have h := (dotWith (toVec K 5 e.a)).finrank_range_add_finrank_ker
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    simp only [hJ0, ↓reduceIte] at hdimPC
    have hfin : finrank K (products (mulOpNext (specialize K W345) .C) (rowSpaceList K 3 e.C)) =
        finrank K (LinearMap.ker (dotWith (toVec K 5 e.a))) := by
      rw [hfrPC, hdimPC]; omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  · have hJne : rowSpaceList K 5 e.J ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hfrJ; exact hJ0 hfrJ.symm
    simp only [hJne, ↓reduceIte]
    simp only [hJ0, ↓reduceIte] at hdimPC
    have hfin : finrank K (products (mulOpNext (specialize K W345) .C) (rowSpaceList K 3 e.C)) =
        finrank K (Fin 5 → K) := by
      rw [hfrPC, hdimPC, Module.finrank_fin_fun]
    exact Submodule.eq_top_of_finrank_eq hfin

/-- Soundness of `checkAll345`: builds a `KoszulFiltration (specialize K W345)` over any field `K`. -/
noncomputable def koszulFiltration345 (edges : List Edge345) (hall : checkAll345 edges = true) :
    KoszulFiltration (specialize K W345) := by
  unfold checkAll345 at hall
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hgen0, hgen1⟩, hgen2⟩, htop0⟩, htop1⟩, htop2⟩, hedges⟩ := hall
  have hgA : finrank K (products (mulOp (specialize K W345) .A) (⊤ : Submodule K (Fin 3 → K))) =
      finrank K (Fin 5 → K) := by
    rw [← rowSpaceList_id K 3, ← rowSpace_prod_A, checkMinor_sound K hgen0,
      Module.finrank_fin_fun]
    rfl
  have hgB : finrank K (products (mulOp (specialize K W345) .B) (⊤ : Submodule K (Fin 4 → K))) =
      finrank K (Fin 3 → K) := by
    rw [← rowSpaceList_id K 4, ← rowSpace_prod_B, checkMinor_sound K hgen1,
      Module.finrank_fin_fun]
    rfl
  have hgC : finrank K (products (mulOp (specialize K W345) .C) (⊤ : Submodule K (Fin 5 → K))) =
      finrank K (Fin 4 → K) := by
    rw [← rowSpaceList_id K 5, ← rowSpace_prod_C, checkMinor_sound K hgen2,
      Module.finrank_fin_fun]
    rfl
  refine
    { pos := ⟨by decide, by decide, by decide⟩
      fam := fam345 K edges
      bot_mem := fun u => by cases u <;> exact Or.inl rfl
      top_mem := fun u => by
        cases u
        · obtain ⟨e, he, hside, hU⟩ := htop0
          exact Or.inr ⟨e, he, hside, by rw [hU]; exact (rowSpaceList_id K 3).symm⟩
        · obtain ⟨e, he, hside, hU⟩ := htop1
          exact Or.inr ⟨e, he, hside, by rw [hU]; exact (rowSpaceList_id K 4).symm⟩
        · obtain ⟨e, he, hside, hU⟩ := htop2
          exact Or.inr ⟨e, he, hside, by rw [hU]; exact (rowSpaceList_id K 5).symm⟩
      gen := fun u => by
        cases u
        · exact Submodule.eq_top_of_finrank_eq hgA
        · exact Submodule.eq_top_of_finrank_eq hgB
        · exact Submodule.eq_top_of_finrank_eq hgC
      step := ?_ }
  intro u U hU hUne
  cases u
  · rcases hU with rfl | ⟨e, he, hside, rfl⟩
    · exact (hUne rfl).elim
    · exact step345_A K edges e (hedges e he) hside
  · rcases hU with rfl | ⟨e, he, hside, rfl⟩
    · exact (hUne rfl).elim
    · exact step345_B K edges e (hedges e he) hside
  · rcases hU with rfl | ⟨e, he, hside, rfl⟩
    · exact (hUne rfl).elim
    · exact step345_C K edges e (hedges e he) hside

end Filtration345

/-- Theorem 8.1: the 15-term integral potential on `(3, 4, 5)` is Ginzburg-regular over every field. -/
theorem seed_345 : ∃ W : Potential ⟨3, 4, 5⟩ ℤ, GoodFibers W :=
  ⟨W345, fun K _ => (koszulFiltration345 K edges345 checkAll345_valid).regular⟩

end TriangularGinzburg.Certificate
