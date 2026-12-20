module

public import TriangularGinzburg.PBW.System
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-! Concrete PBW seed families (§§6.3–6.4) and full coverage of Theorem 6.2 (§6.5). -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG.PBW

open Vertex

/-- The three-arrow seed `U_n` (§6.3) for `n ≥ 3`. -/
def threeArrowSystem (n : ℕ) (hn : 3 ≤ n) : PBWSystem ⟨3, n, n⟩ :=
  let h0 : 0 < n := by omega
  let h1 : 1 < n := by omega
  let h2 : 2 < n := by omega
  let hn1 : n - 1 < n := by omega
  let hn2 : n - 2 < n := by omega
  let hn3 : n - 3 < n := by omega
  let h03 : 0 < 3 := by omega
  let h13 : 1 < 3 := by omega
  let h23 : 2 < 3 := by omega
  { supp i j k :=
      (i.val = 0 ∧ j.val = 1 ∧ k.val = n - 1) ∨
      (i.val = 0 ∧ 2 ≤ j.val ∧ k.val + 1 = j.val) ∨
      (i.val = 1 ∧ j.val = 2 ∧ k.val = 0) ∨
      (i.val = 1 ∧ j.val = 0 ∧ k.val = n - 1) ∨
      (i.val = 2 ∧ j.val = 0 ∧ k.val = n - 2) ∨
      (i.val = 2 ∧ j.val = 1 ∧ k.val = n - 3) ∨
      (i.val = 2 ∧ 3 ≤ j.val ∧ k.val + 3 = j.val)
    B := n + 1
    hB := Nat.succ_pos n
    cx i := n - i.val
    cy j := n - j.val
    cz k := n - k.val
    cx_lt i := by omega
    cy_lt j := by omega
    cz_lt k := by omega
    lx i :=
      if i.val = 0 then (⟨1, h1⟩, ⟨n - 1, hn1⟩)
      else if i.val = 1 then (⟨0, h0⟩, ⟨n - 1, hn1⟩)
      else (⟨0, h0⟩, ⟨n - 2, hn2⟩)
    ly j :=
      if j.val = 0 then (⟨n - 2, hn2⟩, ⟨2, h23⟩)
      else if j.val = 1 then (⟨n - 3, hn3⟩, ⟨2, h23⟩)
      else if j.val = 2 then (⟨0, h0⟩, ⟨1, h13⟩)
      else (⟨j.val - 3, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, ⟨2, h23⟩)
    lz k :=
      if k.val = 0 then (⟨1, h13⟩, ⟨2, h2⟩)
      else if h : k.val + 1 < n then (⟨0, h03⟩, ⟨k.val + 1, h⟩)
      else (⟨0, h03⟩, ⟨1, h1⟩)
    supp_lx := fun (i : Fin 3) => by
      dsimp only
      split_ifs with h0' h1'
      · exact Or.inl ⟨h0', rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩))))
    supp_ly := fun (j : Fin n) => by
      dsimp only
      split_ifs with h0' h1' h2'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h0', rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1', rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2', rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by dsimp; omega⟩)))))
    supp_lz := fun (k : Fin n) => by
      dsimp only
      split_ifs with h0' h1'
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h0'⟩))
      · exact Or.inr (Or.inl ⟨rfl, by dsimp only; omega, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, by omega⟩
    top_lx := fun (i : Fin 3) (j : Fin n) (k : Fin n) hs hne => by
      dsimp only [Lex2] at hne ⊢
      rcases hs with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · simp only [hi, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hj, hk]
      · simp only [hi, ↓reduceIte]
        left; omega
      · simp only [hi, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        left; omega
      · simp only [hi, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hj, hk]
      · simp only [hi, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hj, hk]
      · simp only [hi, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        left; omega
      · simp only [hi, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        left; omega
    top_ly := fun (i : Fin 3) (j : Fin n) (k : Fin n) hs hne => by
      dsimp only [Lex2] at hne ⊢
      rcases hs with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · simp only [hj, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        left; omega
      · split_ifs with h0' h1' h2'
        · omega
        · omega
        · left; dsimp only; omega
        · left; have hj_lt : j.val < n := j.isLt; dsimp only; omega
      · simp only [hj, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hk]
      · simp only [hj, ↓reduceIte]
        left; omega
      · simp only [hj, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hk]
      · simp only [hj, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hk]
      · split_ifs at hne ⊢ with h0' h1' h2'
        · omega
        · omega
        · omega
        · exfalso; apply hne; ext <;> simp [hi]; omega
    top_lz := fun (i : Fin 3) (j : Fin n) (k : Fin n) hs hne => by
      dsimp only [Lex2] at hne ⊢
      rcases hs with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · split_ifs at hne ⊢ with h0' h1'
        · omega
        · omega
        · exfalso; apply hne; ext <;> simp [hi, hj]
      · split_ifs at hne ⊢ with h0' h1'
        · omega
        · exfalso; apply hne; ext <;> simp [hi]; omega
        · have hj_lt : j.val < n := j.isLt; omega
      · simp only [hk, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hj]
      · split_ifs with h0' h1'
        · omega
        · omega
        · left; dsimp only; omega
      · split_ifs with h0' h1'
        · omega
        · left; dsimp only; omega
        · omega
      · split_ifs with h0' h1'
        · left; dsimp only; omega
        · left; dsimp only; omega
        · omega
      · split_ifs with h0' h1'
        · left; dsimp only; omega
        · left; dsimp only; omega
        · omega
    lx_inj := fun (i₁ i₂ : Fin 3) h => by
      dsimp only at h
      split_ifs at h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h <;> ext <;> omega
    ly_inj := fun (j₁ j₂ : Fin n) h => by
      dsimp only at h
      split_ifs at h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h <;> ext <;> omega
    lz_inj := fun (k₁ k₂ : Fin n) h => by
      dsimp only at h
      split_ifs at h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h <;> ext <;> omega
    px := ⟨0, h03⟩
    py := ⟨0, h0⟩
    pz := ⟨0, h0⟩
    px_top := fun (i : Fin 3) hi => by
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      dsimp only; omega
    py_top := fun (j : Fin n) hj => by
      have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      dsimp only; omega
    pz_top := fun (k : Fin n) hk => by
      have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      dsimp only; omega
    px_unused := fun (j : Fin n) => by
      dsimp only
      split_ifs <;> simp [Fin.ext_iff]
    py_unused := fun (k : Fin n) => by
      dsimp only
      split_ifs <;> simp [Fin.ext_iff]
    pz_unused := fun (i : Fin 3) => by
      dsimp only
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    overlapA := fun (k : Fin n) (i : Fin 3) h => by
      dsimp only at h ⊢
      split_ifs at h ⊢ <;> simp only [Fin.ext_iff] at h ⊢ <;> exact ⟨by omega, by omega⟩
    overlapB := fun (i : Fin 3) (j : Fin n) h => by
      dsimp only at h ⊢
      split_ifs at h ⊢ <;> simp only [Fin.ext_iff] at h ⊢ <;> exact ⟨by omega, by omega⟩
    overlapC := fun (j k : Fin n) h => by
      dsimp only at h ⊢
      split_ifs at h ⊢ <;> simp only [Fin.ext_iff] at h ⊢ <;> exact ⟨by omega, by omega⟩ }

section Rectangle

def reqCells (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) : Finset (Fin p × Fin q) :=
  (Finset.univ.image fun j : Fin q => (⟨0, by omega⟩, j)) ∪
  (Finset.univ.image fun i : Fin (p - 2) => (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)) ∪
  {(⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩)}

theorem card_reqCells (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (reqCells p q hp hq).card = p + q - 1 := by
  let A : Finset (Fin p × Fin q) := Finset.univ.image fun j : Fin q => (⟨0, by omega⟩, j)
  let B : Finset (Fin p × Fin q) :=
    Finset.univ.image fun i : Fin (p - 2) => (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)
  let C : Finset (Fin p × Fin q) := {(⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩)}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and] at hxA hxB
    obtain ⟨j, rfl⟩ := hxA
    obtain ⟨i, hi⟩ := hxB
    have := congrArg (fun t : Fin p × Fin q => t.1.val) hi
    dsimp at this; omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_right]
    intro x hxC hxAB
    simp only [C, Finset.mem_singleton] at hxC
    subst hxC
    simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hxAB
    rcases hxAB with ⟨j, hj⟩ | ⟨i, hi⟩
    · have := congrArg (fun t : Fin p × Fin q => t.1.val) hj
      dsimp at this; omega
    · have := congrArg (fun t : Fin p × Fin q => t.2.val) hi
      dsimp at this; omega
  have hA : A.card = q := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).2), Finset.card_univ,
      Fintype.card_fin]
  have hB : B.card = p - 2 := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by
      have := congrArg (fun t : Fin p × Fin q => t.1.val) h; dsimp at this; ext; omega),
      Finset.card_univ, Fintype.card_fin]
  change ((A ∪ B) ∪ C).card = p + q - 1
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB,
    Finset.card_singleton]
  omega

theorem exists_rect_cells (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hlo : p + q - 1 ≤ d) (hhi : d ≤ p * q) :
    ∃ (cell : Fin d → Fin p × Fin q),
      Function.Injective cell ∧
      (∀ j : Fin q, ∃ r, cell r = (⟨0, by omega⟩, j)) ∧
      (∀ i : Fin (p - 2), ∃ r, cell r = (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)) ∧
      (∃ r, cell r = (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩)) := by
  have hcard : d ≤ Fintype.card (Fin p × Fin q) := by
    simp [Fintype.card_prod, hhi]
  have hle : (reqCells p q hp hq).card ≤ d := by
    rw [card_reqCells p q hp hq]; exact hlo
  obtain ⟨D, hsub, hD⟩ := Finset.exists_superset_card_eq hle hcard
  let e : Fin d ≃ {x // x ∈ D} := (Fintype.equivFinOfCardEq (by simp [hD])).symm
  refine ⟨fun r => (e r).val, fun r₁ r₂ h => e.injective (Subtype.ext h), ?_, ?_, ?_⟩
  · intro j
    have hm : (⟨0, by omega⟩, j) ∈ D :=
      hsub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
    exact ⟨e.symm ⟨_, hm⟩, by simp [e]⟩
  · intro i
    have hm : (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩) ∈ D :=
      hsub (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    exact ⟨e.symm ⟨_, hm⟩, by simp [e]⟩
  · have hm : (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩) ∈ D :=
      hsub (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    exact ⟨e.symm ⟨_, hm⟩, by simp [e]⟩

/-- The rectangle seed `W_D` (§6.4) parametrized directly by `(p, q, d)` for `⟨p+2, q+2, d+2⟩`. -/
def rectangleSystemAux (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hdlo : p + q - 1 ≤ d) (hdhi : d ≤ p * q) : PBWSystem ⟨p + 2, q + 2, d + 2⟩ := by
  let hEx := exists_rect_cells p q d hp hq hdlo hdhi
  let cell : Fin d → Fin p × Fin q := hEx.choose
  have hcell_inj : Function.Injective cell := hEx.choose_spec.1
  have hrow0 : ∀ j : Fin q, ∃ r, cell r = (⟨0, by omega⟩, j) := hEx.choose_spec.2.1
  have hcol0 : ∀ i : Fin (p - 2), ∃ r, cell r = (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩) :=
    hEx.choose_spec.2.2.1
  have hcorner : ∃ r, cell r = (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩) :=
    hEx.choose_spec.2.2.2
  let zRow (j : Fin q) : Fin (d + 2) := ⟨(hrow0 j).choose.val + 2, by omega⟩
  let zCol (i : Fin (p - 2)) : Fin (d + 2) := ⟨(hcol0 i).choose.val + 2, by omega⟩
  let zCorner : Fin (d + 2) := ⟨hcorner.choose.val + 2, by omega⟩
  let zCol0 (i : ℕ) (hi : i < p - 1) : Fin (d + 2) :=
    if h0 : i = 0 then zRow ⟨0, by omega⟩
    else zCol ⟨i - 1, by omega⟩
  have hzCol0_spec (i : ℕ) (hi : i < p - 1) :
      2 ≤ (zCol0 i hi).val ∧
      cell ⟨(zCol0 i hi).val - 2, by omega⟩ = (⟨i, by omega⟩, ⟨0, by omega⟩) := by
    dsimp only [zCol0]
    split_ifs with h0
    · subst h0
      refine ⟨by simp [zRow], ?_⟩
      simpa [zRow] using (hrow0 ⟨0, by omega⟩).choose_spec
    · refine ⟨by simp [zCol], ?_⟩
      have hs := (hcol0 ⟨i - 1, by omega⟩).choose_spec
      simpa [zCol, show i - 1 + 1 = i by omega] using hs
  have hzRow_spec (j : Fin q) :
      2 ≤ (zRow j).val ∧ cell ⟨(zRow j).val - 2, by omega⟩ = (⟨0, by omega⟩, j) :=
    ⟨by simp [zRow], by simpa [zRow] using (hrow0 j).choose_spec⟩
  have hzCorner_spec :
      2 ≤ zCorner.val ∧
      cell ⟨zCorner.val - 2, by omega⟩ = (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩) :=
    ⟨by simp [zCorner], by simpa [zCorner] using hcorner.choose_spec⟩
  let B : ℕ := p * q + 4 + (p + 2) + (q + 2)
  let cx : Fin (p + 2) → ℕ := fun i => p + 2 - i.val
  let cy : Fin (q + 2) → ℕ := fun j => q + 2 - j.val
  let cz : Fin (d + 2) → ℕ := fun k =>
    if k.val = 0 then p * q + 3
    else if k.val = 1 then p * q + 1
    else
      let xy := cell ⟨k.val - 2, by omega⟩
      if xy.1.val + 1 = p ∧ xy.2.val + 1 = q then p * q + 2
      else xy.2.val * p + xy.1.val
  have hcz_cell (k : Fin (d + 2)) (hk : 2 ≤ k.val) :
      cz k = if (cell ⟨k.val - 2, by omega⟩).1.val + 1 = p ∧
          (cell ⟨k.val - 2, by omega⟩).2.val + 1 = q
        then p * q + 2
        else (cell ⟨k.val - 2, by omega⟩).2.val * p + (cell ⟨k.val - 2, by omega⟩).1.val := by
    dsimp only [cz]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hcz_lt_pq (x : Fin p) (y : Fin q) : y.val * p + x.val < p * q := by
    have h1 : (y.val + 1) * p ≤ q * p := Nat.mul_le_mul_right p y.isLt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q p] at h1
    omega
  have hcz_col_lt {x₁ x₂ : Fin p} {y₁ y₂ : Fin q} (hy : y₁.val < y₂.val) :
      y₁.val * p + x₁.val < y₂.val * p + x₂.val := by
    have h1 : (y₁.val + 1) * p ≤ y₂.val * p := Nat.mul_le_mul_right p hy
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  let supp : Fin (p + 2) → Fin (q + 2) → Fin (d + 2) → Prop := fun i j k =>
    (∃ hk : 2 ≤ k.val,
      i.val = (cell ⟨k.val - 2, by omega⟩).1.val ∧
      j.val = (cell ⟨k.val - 2, by omega⟩).2.val + 2) ∨
    (i.val = 0 ∧ j.val = 1 ∧ k.val = 1) ∨
    (i.val = p ∧ j.val = q + 1 ∧ k.val = 0) ∨
    (1 ≤ i.val ∧ i.val < p ∧ j.val = 0 ∧
      ∃ hk : 2 ≤ k.val,
        (cell ⟨k.val - 2, by omega⟩).1.val + 1 = i.val ∧
        (cell ⟨k.val - 2, by omega⟩).2.val = 0) ∨
    (i.val = p ∧ j.val = 0 ∧ k.val = 1) ∨
    (i.val = p + 1 ∧ j.val = 0 ∧
      ∃ hk : 2 ≤ k.val,
        (cell ⟨k.val - 2, by omega⟩).1.val + 1 = p ∧
        (cell ⟨k.val - 2, by omega⟩).2.val + 1 = q) ∨
    (i.val = p + 1 ∧ j.val = 1 ∧ k.val = 0) ∨
    (i.val = p + 1 ∧ 2 ≤ j.val ∧ j.val < q + 1 ∧
      ∃ hk : 2 ≤ k.val,
        (cell ⟨k.val - 2, by omega⟩).1.val = 0 ∧
        (cell ⟨k.val - 2, by omega⟩).2.val + 1 = j.val)
  let lx : Fin (p + 2) → Fin (q + 2) × Fin (d + 2) := fun i =>
    if i.val = 0 then (⟨1, by omega⟩, ⟨1, by omega⟩)
    else if hlt : i.val < p then (⟨0, by omega⟩, zCol0 (i.val - 1) (by omega))
    else if i.val = p then (⟨0, by omega⟩, ⟨1, by omega⟩)
    else (⟨0, by omega⟩, zCorner)
  let ly : Fin (q + 2) → Fin (d + 2) × Fin (p + 2) := fun j =>
    if j.val = 0 then (zCorner, ⟨p + 1, by omega⟩)
    else if j.val = 1 then (⟨0, by omega⟩, ⟨p + 1, by omega⟩)
    else if hlt : j.val < q + 1 then (zRow ⟨j.val - 1, by omega⟩, ⟨p + 1, by omega⟩)
    else (⟨0, by omega⟩, ⟨p, by omega⟩)
  let lz : Fin (d + 2) → Fin (p + 2) × Fin (q + 2) := fun k =>
    if k.val = 0 then (⟨p, by omega⟩, ⟨q + 1, by omega⟩)
    else if k.val = 1 then (⟨0, by omega⟩, ⟨1, by omega⟩)
    else
      let xy := cell ⟨k.val - 2, by omega⟩
      (⟨xy.1.val, by omega⟩, ⟨xy.2.val + 2, by omega⟩)
  exact {
    supp := supp
    B := B
    hB := by dsimp [B]; omega
    cx := cx
    cy := cy
    cz := cz
    cx_lt := fun (i : Fin (p + 2)) => by dsimp [cx, B]; omega
    cy_lt := fun (j : Fin (q + 2)) => by dsimp [cy, B]; omega
    cz_lt := fun (k : Fin (d + 2)) => by
      dsimp only [cz, B]
      split_ifs
      · omega
      · omega
      · omega
      · have := hcz_lt_pq (cell ⟨k.val - 2, by omega⟩).1 (cell ⟨k.val - 2, by omega⟩).2
        omega
    lx := lx
    ly := ly
    lz := lz
    supp_lx := fun (i : Fin (p + 2)) => by
      dsimp only [lx, supp]
      split_ifs with h0 hlt hp'
      · exact Or.inr (Or.inl ⟨h0, rfl, rfl⟩)
      · obtain ⟨hk, hspec⟩ := hzCol0_spec (i.val - 1) (by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hlt, rfl, hk,
          by simp [hspec]; omega, by simp [hspec]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp', rfl, rfl⟩))))
      · obtain ⟨hk, hspec⟩ := hzCorner_spec
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hk,
          by simp [hspec]; omega, by simp [hspec]; omega⟩)))))
    supp_ly := fun (j : Fin (q + 2)) => by
      dsimp only [ly, supp]
      split_ifs with h0 h1 hlt
      · obtain ⟨hk, hspec⟩ := hzCorner_spec
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h0, hk,
          by simp [hspec]; omega, by simp [hspec]; omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, rfl⟩))))))
      · obtain ⟨hk, hspec⟩ := hzRow_spec ⟨j.val - 1, by omega⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, hlt, hk,
          by simp [hspec], by simp [hspec]; omega⟩))))))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩))
    supp_lz := fun (k : Fin (d + 2)) => by
      dsimp only [lz, supp]
      split_ifs with h0 h1
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h0⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl, h1⟩)
      · exact Or.inl ⟨by omega, rfl, rfl⟩
    top_lx := fun (i : Fin (p + 2)) (j : Fin (q + 2)) (k : Fin (d + 2)) hs hne => by
      dsimp only [Lex2, lx, cy] at hne ⊢
      rcases hs with ⟨hk, hi, hj⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨h1, hlt, hj, hk, hc1, hc2⟩ |
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk, hc1, hc2⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj1, hj2, hk, hc1, hc2⟩
      · have hc1 := (cell ⟨k.val - 2, by omega⟩).1.isLt
        split_ifs with h0 hlt hp'
        · left; dsimp only; omega
        · left; dsimp only; omega
        · left; dsimp only; omega
        · omega
      · simp only [hi, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hj, hk]
      · split_ifs with h0 hlt
        · omega
        · omega
        · left; dsimp only; omega
      · split_ifs at hne ⊢ with h0
        · omega
        · exfalso; apply hne; ext
          · simp [hj]
          · obtain ⟨hk', hspec⟩ := hzCol0_spec (i.val - 1) (by omega)
            have heq : (⟨k.val - 2, by omega⟩ : Fin d) =
                ⟨(zCol0 (i.val - 1) (by omega)).val - 2, by omega⟩ :=
              hcell_inj (by rw [hspec]; ext <;> dsimp only <;> omega)
            have := congrArg Fin.val heq
            dsimp only at this ⊢; omega
      · split_ifs at hne ⊢ with h0 hlt
        · omega
        · omega
        · exfalso; apply hne; ext <;> simp [hj, hk]
      · split_ifs at hne ⊢ with h0 hlt hp'
        · omega
        · omega
        · omega
        · exfalso; apply hne; ext
          · simp [hj]
          · obtain ⟨hk', hspec⟩ := hzCorner_spec
            have heq : (⟨k.val - 2, by omega⟩ : Fin d) =
                ⟨zCorner.val - 2, by omega⟩ :=
              hcell_inj (by rw [hspec]; ext <;> dsimp only <;> omega)
            have := congrArg Fin.val heq
            dsimp only at this ⊢; omega
      · split_ifs with h0 hlt hp'
        · omega
        · omega
        · omega
        · left; dsimp only; omega
      · split_ifs with h0 hlt hp'
        · omega
        · omega
        · omega
        · left; dsimp only; omega
    top_ly := fun (i : Fin (p + 2)) (j : Fin (q + 2)) (k : Fin (d + 2)) hs hne => by
      have hcz0 : cz ⟨0, by omega⟩ = p * q + 3 := rfl
      have hcz1 : cz ⟨1, by omega⟩ = p * q + 1 := by dsimp only [cz]; simp
      dsimp only [Lex2, ly] at hne ⊢
      rcases hs with ⟨hk, hi, hj⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨h1, hlt, hj, hk, hc1, hc2⟩ |
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk, hc1, hc2⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj1, hj2, hk, hc1, hc2⟩
      · split_ifs with h0 h1 hlt
        · omega
        · omega
        · left
          obtain ⟨hk', hspec⟩ := hzRow_spec ⟨j.val - 1, by omega⟩
          dsimp only
          rw [hcz_cell k hk, hcz_cell _ hk', hspec]
          dsimp only
          have hnc1 : ¬ ((cell ⟨k.val - 2, by omega⟩).1.val + 1 = p ∧
              (cell ⟨k.val - 2, by omega⟩).2.val + 1 = q) := by omega
          have hnc2 : ¬ ((0 : ℕ) + 1 = p ∧ j.val - 1 + 1 = q) := by omega
          rw [ite_eq_right hnc1, ite_eq_right hnc2]
          exact hcz_col_lt (x₁ := (cell ⟨k.val - 2, by omega⟩).1) (x₂ := ⟨0, by omega⟩)
            (y₁ := (cell ⟨k.val - 2, by omega⟩).2) (y₂ := ⟨j.val - 1, by omega⟩) (by dsimp only; omega)
        · left
          dsimp only
          rw [hcz_cell k hk, hcz0]
          split_ifs
          · omega
          · have := hcz_lt_pq (cell ⟨k.val - 2, by omega⟩).1 (cell ⟨k.val - 2, by omega⟩).2
            omega
      · simp only [hj, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        left
        have hk1 : k = ⟨1, by omega⟩ := Fin.ext hk
        rw [hk1, hcz1, hcz0]; omega
      · split_ifs at hne ⊢ with h0 h1 hlt
        · omega
        · omega
        · omega
        · exfalso; apply hne; ext <;> simp [hi, hk]
      · simp only [hj, ↓reduceIte]
        left
        obtain ⟨hk', hspec⟩ := hzCorner_spec
        rw [hcz_cell k hk, hcz_cell _ hk', hspec]
        dsimp only
        have hnc : ¬ ((cell ⟨k.val - 2, by omega⟩).1.val + 1 = p ∧
            (cell ⟨k.val - 2, by omega⟩).2.val + 1 = q) := by omega
        rw [ite_eq_right hnc, ite_eq_left ⟨by omega, by omega⟩]
        have := hcz_lt_pq (cell ⟨k.val - 2, by omega⟩).1 (cell ⟨k.val - 2, by omega⟩).2
        omega
      · simp only [hj, ↓reduceIte]
        left
        obtain ⟨hk', hspec⟩ := hzCorner_spec
        have hk1 : k = ⟨1, by omega⟩ := Fin.ext hk
        rw [hk1, hcz1, hcz_cell _ hk', hspec]
        dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩]
        omega
      · simp only [hj, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext
        · obtain ⟨hk', hspec⟩ := hzCorner_spec
          have heq : (⟨k.val - 2, by omega⟩ : Fin d) = ⟨zCorner.val - 2, by omega⟩ :=
            hcell_inj (by rw [hspec]; ext <;> dsimp only <;> omega)
          have := congrArg Fin.val heq; dsimp only at this ⊢; omega
        · simp [hi]
      · simp only [hj, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hk]
      · split_ifs at hne ⊢ with h0 h1
        · omega
        · omega
        · exfalso; apply hne; ext
          · obtain ⟨hk', hspec⟩ := hzRow_spec ⟨j.val - 1, by omega⟩
            have heq : (⟨k.val - 2, by omega⟩ : Fin d) =
                ⟨(zRow ⟨j.val - 1, by omega⟩).val - 2, by omega⟩ :=
              hcell_inj (by rw [hspec]; ext <;> dsimp only <;> omega)
            have := congrArg Fin.val heq; dsimp only at this ⊢; omega
          · simp [hi]
    top_lz := fun (i : Fin (p + 2)) (j : Fin (q + 2)) (k : Fin (d + 2)) hs hne => by
      dsimp only [Lex2, lz, cx] at hne ⊢
      rcases hs with ⟨hk, hi, hj⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨h1, hlt, hj, hk, hc1, hc2⟩ |
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk, hc1, hc2⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj1, hj2, hk, hc1, hc2⟩
      · split_ifs at hne ⊢ with h0 h1
        · omega
        · omega
        · exfalso; apply hne; ext <;> simp [hi, hj]
      · simp only [hk, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hj]
      · simp only [hk, ↓reduceIte] at hne ⊢
        exfalso; apply hne; ext <;> simp [hi, hj]
      · split_ifs with h0 h1
        · omega
        · omega
        · left; dsimp only; omega
      · simp only [hk, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        left; omega
      · split_ifs with h0 h1
        · omega
        · omega
        · left; dsimp only; omega
      · simp only [hk, ↓reduceIte]
        left; omega
      · split_ifs with h0 h1
        · omega
        · omega
        · left; dsimp only; omega
    lx_inj := fun (i₁ i₂ : Fin (p + 2)) h => by
      dsimp only [lx] at h
      split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
      · ext; omega
      · obtain ⟨hk, _⟩ := hzCol0_spec (i₂.val - 1) (by omega); omega
      · omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · obtain ⟨hk, _⟩ := hzCol0_spec (i₁.val - 1) (by omega); omega
      · obtain ⟨hk1, hs1⟩ := hzCol0_spec (i₁.val - 1) (by omega)
        obtain ⟨hk2, hs2⟩ := hzCol0_spec (i₂.val - 1) (by omega)
        have heq : cell ⟨(zCol0 (i₁.val - 1) (by omega)).val - 2, by omega⟩ =
            cell ⟨(zCol0 (i₂.val - 1) (by omega)).val - 2, by omega⟩ := by
          congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.1.val) heq
        dsimp only at this; ext; omega
      · obtain ⟨hk, _⟩ := hzCol0_spec (i₁.val - 1) (by omega); omega
      · obtain ⟨hk1, hs1⟩ := hzCol0_spec (i₁.val - 1) (by omega)
        obtain ⟨hk2, hs2⟩ := hzCorner_spec
        have heq : cell ⟨(zCol0 (i₁.val - 1) (by omega)).val - 2, by omega⟩ =
            cell ⟨zCorner.val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.2.val) heq
        dsimp only at this; omega
      · omega
      · obtain ⟨hk, _⟩ := hzCol0_spec (i₂.val - 1) (by omega); omega
      · ext; omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · obtain ⟨hk1, hs1⟩ := hzCorner_spec
        obtain ⟨hk2, hs2⟩ := hzCol0_spec (i₂.val - 1) (by omega)
        have heq : cell ⟨zCorner.val - 2, by omega⟩ =
            cell ⟨(zCol0 (i₂.val - 1) (by omega)).val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.2.val) heq
        dsimp only at this; omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · ext; omega
    ly_inj := fun (j₁ j₂ : Fin (q + 2)) h => by
      dsimp only [ly] at h
      split_ifs at h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h
      · ext; omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · obtain ⟨hk1, hs1⟩ := hzCorner_spec
        obtain ⟨hk2, hs2⟩ := hzRow_spec ⟨j₂.val - 1, by omega⟩
        have heq : cell ⟨zCorner.val - 2, by omega⟩ =
            cell ⟨(zRow ⟨j₂.val - 1, by omega⟩).val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.1.val) heq
        dsimp only at this; omega
      · omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · ext; omega
      · obtain ⟨hk, _⟩ := hzRow_spec ⟨j₂.val - 1, by omega⟩; omega
      · omega
      · obtain ⟨hk1, hs1⟩ := hzRow_spec ⟨j₁.val - 1, by omega⟩
        obtain ⟨hk2, hs2⟩ := hzCorner_spec
        have heq : cell ⟨(zRow ⟨j₁.val - 1, by omega⟩).val - 2, by omega⟩ =
            cell ⟨zCorner.val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.1.val) heq
        dsimp only at this; omega
      · obtain ⟨hk, _⟩ := hzRow_spec ⟨j₁.val - 1, by omega⟩; omega
      · obtain ⟨hk1, hs1⟩ := hzRow_spec ⟨j₁.val - 1, by omega⟩
        obtain ⟨hk2, hs2⟩ := hzRow_spec ⟨j₂.val - 1, by omega⟩
        have heq : cell ⟨(zRow ⟨j₁.val - 1, by omega⟩).val - 2, by omega⟩ =
            cell ⟨(zRow ⟨j₂.val - 1, by omega⟩).val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.2.val) heq
        dsimp only at this; ext; omega
      · omega
      · omega
      · omega
      · omega
      · ext; omega
    lz_inj := fun (k₁ k₂ : Fin (d + 2)) h => by
      dsimp only [lz] at h
      split_ifs at h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h
      · ext; omega
      · omega
      · have := (cell ⟨k₂.val - 2, by omega⟩).1.isLt; omega
      · omega
      · ext; omega
      · omega
      · have := (cell ⟨k₁.val - 2, by omega⟩).1.isLt; omega
      · omega
      · have heq : (⟨k₁.val - 2, by omega⟩ : Fin d) = ⟨k₂.val - 2, by omega⟩ :=
          hcell_inj (by ext <;> omega)
        have := congrArg Fin.val heq; dsimp only at this; ext; omega
    px := (⟨0, by omega⟩ : Fin (p + 2))
    py := (⟨0, by omega⟩ : Fin (q + 2))
    pz := (⟨0, by omega⟩ : Fin (d + 2))
    px_top := fun (i : Fin (p + 2)) hi => by
      have : i.val ≠ 0 := fun h => hi (Fin.ext h); dsimp only [cx]; omega
    py_top := fun (j : Fin (q + 2)) hj => by
      have : j.val ≠ 0 := fun h => hj (Fin.ext h); dsimp only [cy]; omega
    pz_top := fun (k : Fin (d + 2)) hk => by
      have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
      dsimp only [cz]
      rw [ite_eq_right hne, ite_eq_left rfl]
      split_ifs
      · omega
      · omega
      · have := hcz_lt_pq (cell ⟨k.val - 2, by omega⟩).1 (cell ⟨k.val - 2, by omega⟩).2
        omega
    px_unused := fun (j : Fin (q + 2)) => by
      dsimp only [ly]
      split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
    py_unused := fun (k : Fin (d + 2)) => by
      dsimp only [lz]
      split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
    pz_unused := fun (i : Fin (p + 2)) => by
      dsimp only [lx]
      split_ifs
      · simp
      · obtain ⟨hk, _⟩ := hzCol0_spec (i.val - 1) (by omega)
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      · simp
      · obtain ⟨hk, _⟩ := hzCorner_spec
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    overlapA := fun (k : Fin (d + 2)) (i : Fin (p + 2)) h => by
      dsimp only [lz, lx] at h ⊢
      split_ifs at h ⊢ <;> simp only [Fin.ext_iff] at h ⊢ <;> exact ⟨by omega, by omega⟩
    overlapB := fun (i : Fin (p + 2)) (j : Fin (q + 2)) h => by
      dsimp only [lx, ly] at h ⊢
      split_ifs at h ⊢ <;> simp only [Fin.ext_iff] at h ⊢
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · omega
      · obtain ⟨hk, _⟩ := hzRow_spec ⟨j.val - 1, by omega⟩; omega
      · omega
      · obtain ⟨hk1, hs1⟩ := hzCol0_spec (i.val - 1) (by omega)
        obtain ⟨hk2, hs2⟩ := hzCorner_spec
        have heq : cell ⟨(zCol0 (i.val - 1) (by omega)).val - 2, by omega⟩ =
            cell ⟨zCorner.val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.2.val) heq
        dsimp only at this; omega
      · obtain ⟨hk, _⟩ := hzCol0_spec (i.val - 1) (by omega); omega
      · obtain ⟨hk1, hs1⟩ := hzCol0_spec (i.val - 1) (by omega)
        obtain ⟨hk2, hs2⟩ := hzRow_spec ⟨j.val - 1, by omega⟩
        have heq : cell ⟨(zCol0 (i.val - 1) (by omega)).val - 2, by omega⟩ =
            cell ⟨(zRow ⟨j.val - 1, by omega⟩).val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.2.val) heq
        dsimp only at this; omega
      · obtain ⟨hk, _⟩ := hzCol0_spec (i.val - 1) (by omega); omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · omega
      · obtain ⟨hk, _⟩ := hzRow_spec ⟨j.val - 1, by omega⟩; omega
      · omega
      · exact ⟨by omega, by omega⟩
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
      · obtain ⟨hk1, hs1⟩ := hzCorner_spec
        obtain ⟨hk2, hs2⟩ := hzRow_spec ⟨j.val - 1, by omega⟩
        have heq : cell ⟨zCorner.val - 2, by omega⟩ =
            cell ⟨(zRow ⟨j.val - 1, by omega⟩).val - 2, by omega⟩ := by congr 1; ext; dsimp only; omega
        rw [hs1, hs2] at heq
        have := congrArg (fun t : Fin p × Fin q => t.1.val) heq
        dsimp only at this; omega
      · obtain ⟨hk, _⟩ := hzCorner_spec; omega
    overlapC := fun (j : Fin (q + 2)) (k : Fin (d + 2)) h => by
      dsimp only [ly, lz] at h ⊢
      split_ifs at h ⊢ <;> simp only [Fin.ext_iff] at h ⊢
      · omega
      · omega
      · have := (cell ⟨k.val - 2, by omega⟩).1.isLt; omega
      · omega
      · omega
      · have := (cell ⟨k.val - 2, by omega⟩).1.isLt; omega
      · omega
      · omega
      · have := (cell ⟨k.val - 2, by omega⟩).1.isLt; omega
      · exact ⟨by omega, by omega⟩
      · omega
      · have := (cell ⟨k.val - 2, by omega⟩).1.isLt; omega
  }

def rectangleSystem (a b c : ℕ) (ha : 4 ≤ a) (hab : a ≤ b)
    (hlo : a + b - 3 ≤ c) (hhi : c ≤ (a - 2) * (b - 2) + 2) : PBWSystem ⟨a, b, c⟩ := by
  have heq : (⟨(a - 2) + 2, (b - 2) + 2, (c - 2) + 2⟩ : ArrowCounts) = ⟨a, b, c⟩ := by
    congr <;> omega
  exact heq ▸ rectangleSystemAux (a - 2) (b - 2) (c - 2) (by omega) (by omega) (by omega) (by omega)

end Rectangle

/-- Theorem 6.2: every PBW-range triple admits a single integral potential
that is Ginzburg-regular over every field. -/
theorem general_pbw (q : ArrowCounts) (h : CoverPlan.Fits q .pbw) :
    ∃ W : Potential q ℤ, GoodFibers W := by
  obtain ⟨seed, k, hseed, rfl⟩ := pbw_seed_cases q h
  rcases hseed with ⟨ha, hb, hc⟩ | ⟨ha, hab, hlo, hhi⟩
  · rcases seed with ⟨a, b, c⟩
    dsimp only at ha hb hc
    cases ha
    cases hc
    let S := (threeArrowSystem b hb).extendN k
    exact ⟨S.potential, S.goodFibers⟩
  · rcases seed with ⟨a, b, c⟩
    dsimp only at ha hab hlo hhi
    let S := (rectangleSystem a b c ha hab hlo hhi).extendN k
    exact ⟨S.potential, S.goodFibers⟩

end TriangularGinzburg.DG.PBW
