module

public import TriangularGinzburg.Certificate.RewritingGinzburg
public import TriangularGinzburg.Koszul.Presentation
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.FreeMonoid.Basic

/-! Word-level Jacobian algebra used in the corner proof of mutation preservation.

The ambient ring is the monoid algebra of the free monoid on ordinary arrows; its
elements are finite linear combinations of words (valid or not).  The pull-back of
`Certificate.jacIdeal` is a two-sided ideal, and the quotient of the span of valid
words of fixed endpoints and length is identified with the actual `H0corner`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Certificate RewriteSystem Module

variable {q : ArrowCounts} {K : Type*} [Field K]

/-- Free algebra on the ordinary arrows of `Q(a,b,c)`. -/
abbrev Fr (q : ArrowCounts) (K : Type*) [Field K] :=
  MonoidAlgebra K (FreeMonoid (OrdArrow q))

/-- Coefficients of an element, as a function on lists. -/
def co : Fr q K →ₗ[K] (List (OrdArrow q) →₀ K) :=
  (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem co_injective : Function.Injective (co (q := q) (K := K)) :=
  MonoidAlgebra.coeff_injective

/-- The basis word. -/
def wd (w : List (OrdArrow q)) : Fr q K := MonoidAlgebra.single (FreeMonoid.ofList w) 1

theorem co_wd (w : List (OrdArrow q)) : co (wd (K := K) w) = Finsupp.single w 1 := rfl

theorem wd_append (w₁ w₂ : List (OrdArrow q)) :
    wd (K := K) (w₁ ++ w₂) = wd w₁ * wd w₂ := by
  rw [wd, wd, wd, MonoidAlgebra.single_mul_single, one_mul]
  rfl

theorem wd_nil : wd (q := q) (K := K) [] = 1 := rfl

theorem co_single_mul (w : List (OrdArrow q)) (r : K) (x : Fr q K) :
    co (MonoidAlgebra.single (FreeMonoid.ofList w) r * x) = r • mulLR K w [] (co x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add, smul_add]
  | single m c =>
    rw [MonoidAlgebra.single_mul_single]
    change Finsupp.single (w ++ m.toList) (r * c) =
      r • mulLR K w [] (Finsupp.single m.toList c)
    rw [mulLR_single, List.append_nil, Finsupp.smul_single, smul_eq_mul]

theorem co_mul_single (w : List (OrdArrow q)) (r : K) (x : Fr q K) :
    co (x * MonoidAlgebra.single (FreeMonoid.ofList w) r) = r • mulLR K [] w (co x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add, smul_add]
  | single m c =>
    rw [MonoidAlgebra.single_mul_single]
    change Finsupp.single (m.toList ++ w) (c * r) =
      r • mulLR K [] w (Finsupp.single m.toList c)
    rw [mulLR_single, List.nil_append, Finsupp.smul_single, smul_eq_mul, mul_comm]

/-! ### The Jacobian ideal -/

/-- The Jacobian ideal, pulled back to the free algebra. -/
def Idl (W : Potential q K) : Submodule K (Fr q K) := (jacIdeal W).comap co

theorem mem_Idl {W : Potential q K} {x : Fr q K} : x ∈ Idl W ↔ co x ∈ jacIdeal W := Iff.rfl

theorem Idl_mul_left (W : Potential q K) (a : Fr q K) {x : Fr q K} (hx : x ∈ Idl W) :
    a * x ∈ Idl W := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | single m r =>
    rw [mem_Idl]
    change co (MonoidAlgebra.single (FreeMonoid.ofList m.toList) r * x) ∈ _
    rw [co_single_mul]
    exact Submodule.smul_mem _ _ (mulLR_mem_jacIdeal W _ _ hx)

theorem Idl_mul_right (W : Potential q K) (a : Fr q K) {x : Fr q K} (hx : x ∈ Idl W) :
    x * a ∈ Idl W := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | single m r =>
    rw [mem_Idl]
    change co (x * MonoidAlgebra.single (FreeMonoid.ofList m.toList) r) ∈ _
    rw [co_mul_single]
    exact Submodule.smul_mem _ _ (mulLR_mem_jacIdeal W _ _ hx)

/-! ### Graded pieces -/

/-- Words of fixed endpoints and length. -/
def VW (q : ArrowCounts) (u v : Vertex) (m : ℕ) : Set (List (OrdArrow q)) :=
  {w | ValidWord q u v w ∧ w.length = m}

/-- Linear combinations of valid words from `u` to `v` of length `m`. -/
def Vw (q : ArrowCounts) (K : Type*) [Field K] (u v : Vertex) (m : ℕ) : Submodule K (Fr q K) :=
  (Finsupp.supported K K (VW q u v m)).comap co

theorem mem_Vw {u v : Vertex} {m : ℕ} {x : Fr q K} :
    x ∈ Vw q K u v m ↔ ∀ w ∈ (co x).support, ValidWord q u v w ∧ w.length = m :=
  Finsupp.mem_supported K _

theorem wd_mem_Vw {u v : Vertex} {w : List (OrdArrow q)} (hw : ValidWord q u v w) :
    wd (K := K) w ∈ Vw q K u v w.length := by
  rw [mem_Vw, co_wd]
  intro t ht
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]
  exact ⟨hw, rfl⟩

theorem Vw_span (u v : Vertex) (m : ℕ) :
    Vw q K u v m = Submodule.span K (wd '' VW q u v m) := by
  apply le_antisymm
  · intro x hx
    have hx' := (mem_Vw.mp hx)
    have : x = ∑ w ∈ (co x).support, (co x) w • wd w := by
      apply co_injective
      rw [map_sum]
      conv_lhs => rw [← Finsupp.sum_single (co x)]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, co_wd, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.sum_mem _ fun w hw =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hx' w hw, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨w, ⟨hv, rfl⟩, rfl⟩
    exact wd_mem_Vw hv

theorem mul_mem_Vw {u s v : Vertex} {m n : ℕ} {x y : Fr q K}
    (hx : x ∈ Vw q K u s m) (hy : y ∈ Vw q K s v n) : x * y ∈ Vw q K u v (m + n) := by
  rw [Vw_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w₁, ⟨h1, rfl⟩, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w₂, ⟨h2, rfl⟩, rfl⟩ := hb
      rw [← wd_append, ← List.length_append]
      exact wd_mem_Vw (validWord_append h1 h2)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha


/-! ### Comparison with the actual `H⁰` -/

theorem embedChains_mem {u v : Vertex} {m : ℕ} {x : Chains q K u v} (hx : x ∈ piece q K u v m 0) :
    embedChains u v x ∈ Finsupp.supported K K (VW q u v m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, ⟨hw, hd⟩, rfl⟩ := hy
    rw [embedChains_basis p hd]
    intro t ht
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]
    exact ⟨pathToWord_valid p hd, by rw [pathToWord_length, hw]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem memC {u v : Vertex} {m : ℕ} (x : C q K u v m 0) : x.1 ∈ piece q K u v m 0 := by
  have := x.2
  simp only [CharP.cast_eq_zero, neg_zero] at this
  exact this

theorem projChains_memC (u v : Vertex) (m : ℕ) (z : List (OrdArrow q) →₀ K) :
    projChains (K := K) u v m z ∈ piece q K u v m (-((0 : ℕ) : ℤ)) := by
  simp only [CharP.cast_eq_zero, neg_zero]
  exact projChains_mem z

/-- Degree-zero chains of weight `m` are the valid words of length `m`. -/
def pieceEquiv (u v : Vertex) (m : ℕ) : C q K u v m 0 ≃ₗ[K] Vw q K u v m where
  toFun x := ⟨MonoidAlgebra.ofCoeff (embedChains u v x.1), embedChains_mem (memC x)⟩
  invFun y := ⟨projChains u v m (co y.1), projChains_memC u v m (co y.1)⟩
  map_add' x y := by ext1; simp only [Submodule.coe_add, map_add]; rfl
  map_smul' c x := by ext1; simp only [SetLike.val_smul, map_smul]; rfl
  left_inv x := by
    ext1
    exact projChains_embedChains (memC x)
  right_inv y := by
    ext1
    apply co_injective
    change embedChains u v (projChains u v m (co y.1)) = co y.1
    exact embedChains_projChains (mem_Vw.mp y.2)

theorem co_pieceEquiv (u v : Vertex) (m : ℕ) (x : C q K u v m 0) :
    co (pieceEquiv u v m x).1 = embedChains u v x.1 := rfl

/-- Subquotient `V / (V ∩ I)`. -/
abbrev SQ {E : Type*} [AddCommGroup E] [Module K E] (V I : Submodule K E) :=
  V ⧸ I.comap V.subtype

/-- The word-level component of the Jacobian algebra. -/
abbrev Jc (W : Potential q K) (u v : Vertex) (m : ℕ) := SQ (Vw q K u v m) (Idl W)

/-- The word-level component agrees with the actual `H⁰` of the Ginzburg complex. -/
def jcEquiv (W : Potential q K) (u v : Vertex) (m : ℕ) : Jc W u v m ≃ₗ[K] H0corner K W u v m :=
  Submodule.Quotient.equiv _ _ ((pieceEquiv u v m).symm ≪≫ₗ coord K q u v m 0) (by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap] at hx
      have h0 : Presentation.cls W u v m ((pieceEquiv u v m).symm x) = 0 := by
        rw [Presentation.cls_zero, boundary_iff_mem_jacIdeal W (memC _), ← co_pieceEquiv, LinearEquiv.apply_symm_apply]
        exact hx
      rw [Presentation.cls, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    · intro hy
      refine ⟨pieceEquiv u v m ((coord K q u v m 0).symm y), ?_, by simp⟩
      rw [Submodule.mem_comap, Submodule.subtype_apply, mem_Idl, co_pieceEquiv]
      have h0 : Presentation.cls W u v m ((coord K q u v m 0).symm y) = 0 := by
        rw [Presentation.cls, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        simpa using hy
      rw [Presentation.cls_zero, boundary_iff_mem_jacIdeal W (memC _)] at h0
      exact h0)

theorem finrank_Jc (W : Potential q K) (u v : Vertex) (m : ℕ) :
    finrank K (Jc W u v m) = finrank K (H0corner K W u v m) :=
  (jcEquiv W u v m).finrank_eq


/-! ### Homogeneous projections -/

section Proj
open Classical

/-- Keep the valid words from `u` to `v` of length `m`. -/
def proj (u v : Vertex) (m : ℕ) : Fr q K →ₗ[K] Fr q K :=
  (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    (Finsupp.supported K K (VW q u v m)).subtype ∘ₗ Finsupp.restrictDom K K (VW q u v m) ∘ₗ co

theorem co_proj (u v : Vertex) (m : ℕ) (x : Fr q K) :
    co (proj u v m x) = (co x).filter (· ∈ VW q u v m) := by
  classical
  simp only [proj, co, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rfl

theorem proj_wd (u v : Vertex) (m : ℕ) (w : List (OrdArrow q)) :
    proj u v m (wd (K := K) w) = if w ∈ VW q u v m then wd w else 0 := by
  apply co_injective
  rw [co_proj, co_wd]
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos _ h, co_wd]
  · rw [Finsupp.filter_single_of_neg _ h, map_zero]

theorem proj_mem (u v : Vertex) (m : ℕ) (x : Fr q K) : proj u v m x ∈ Vw q K u v m := by
  rw [mem_Vw, co_proj]
  intro w hw
  rw [Finsupp.support_filter, Finset.mem_filter] at hw
  exact hw.2

theorem proj_of_mem {u v : Vertex} {m : ℕ} {x : Fr q K} (hx : x ∈ Vw q K u v m) :
    proj u v m x = x := by
  apply co_injective
  rw [co_proj, Finsupp.filter_eq_self_iff]
  intro w hw
  exact mem_Vw.mp hx w (Finsupp.mem_support_iff.mpr hw)

/-- Words differing only in a middle segment with the same endpoint behaviour. -/
theorem validWord_mid_iff {u v : Vertex} (p s t t' : List (OrdArrow q))
    (h : ∀ a b, ValidWord q a b t ↔ ValidWord q a b t') :
    ValidWord q u v (p ++ t ++ s) ↔ ValidWord q u v (p ++ t' ++ s) := by
  simp only [List.append_assoc, validWord_append_iff]
  constructor
  · rintro ⟨s₁, h1, s₂, h2, h3⟩; exact ⟨s₁, h1, s₂, (h _ _).mp h2, h3⟩
  · rintro ⟨s₁, h1, s₂, h2, h3⟩; exact ⟨s₁, h1, s₂, (h _ _).mpr h2, h3⟩

theorem filter_mulLR_uniform (S : Set (List (OrdArrow q))) {ι : Type*} (T : Finset ι)
    (c : ι → K) (t : ι → List (OrdArrow q)) (p s : List (OrdArrow q))
    (h : ∀ i j, p ++ t i ++ s ∈ S ↔ p ++ t j ++ s ∈ S) [DecidablePred (· ∈ S)] :
    (mulLR K p s (∑ i ∈ T, c i • Finsupp.single (t i) 1)).filter (· ∈ S) = 0 ∨
    (mulLR K p s (∑ i ∈ T, c i • Finsupp.single (t i) 1)).filter (· ∈ S) =
      mulLR K p s (∑ i ∈ T, c i • Finsupp.single (t i) 1) := by
  simp only [map_sum, map_smul, mulLR_single, Finsupp.filter_sum, Finsupp.filter_smul]
  by_cases hS : ∃ i ∈ T, p ++ t i ++ s ∈ S
  · right
    obtain ⟨i₀, -, hi₀⟩ := hS
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.filter_single_of_pos _ ((h i i₀).mpr hi₀)]
  · left
    push Not at hS
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finsupp.filter_single_of_neg _ (hS i hi), smul_zero]

theorem cycDiffX_eq (W : Potential q K) (i : Fin q.a) :
    cycDiffX W i = ∑ jk : Fin q.b × Fin q.c, W i jk.1 jk.2 • Finsupp.single [.y jk.1, .z jk.2] 1 := by
  rw [cycDiffX, ← Finset.univ_product_univ, Finset.sum_product]

theorem cycDiffY_eq (W : Potential q K) (j : Fin q.b) :
    cycDiffY W j = ∑ ki : Fin q.c × Fin q.a, W ki.2 j ki.1 • Finsupp.single [.z ki.1, .x ki.2] 1 := by
  rw [cycDiffY, ← Finset.univ_product_univ, Finset.sum_product]

theorem cycDiffZ_eq (W : Potential q K) (k : Fin q.c) :
    cycDiffZ W k = ∑ ij : Fin q.a × Fin q.b, W ij.1 ij.2 k • Finsupp.single [.x ij.1, .y ij.2] 1 := by
  rw [cycDiffZ, ← Finset.univ_product_univ, Finset.sum_product]

theorem VW_mid_iff {u v : Vertex} {m : ℕ} (p s t t' : List (OrdArrow q))
    (h : ∀ a b, ValidWord q a b t ↔ ValidWord q a b t') (hl : t.length = t'.length) :
    p ++ t ++ s ∈ VW q u v m ↔ p ++ t' ++ s ∈ VW q u v m := by
  simp only [VW, Set.mem_ofPred_eq, List.length_append, hl, validWord_mid_iff p s t t' h]

theorem jacIdeal_filter (W : Potential q K) (u v : Vertex) (m : ℕ) {x : List (OrdArrow q) →₀ K}
    (hx : x ∈ jacIdeal W) :
    x.filter (· ∈ VW q u v m) ∈ jacIdeal W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩
    · have hm : mulLR K p s (cycDiffX W i) ∈ jacIdeal W :=
        Submodule.subset_span (Or.inl (Or.inl ⟨i, p, s, rfl⟩))
      rw [cycDiffX_eq] at hm ⊢
      rcases filter_mulLR_uniform (VW q u v m) Finset.univ
        (fun jk : Fin q.b × Fin q.c => W i jk.1 jk.2) (fun jk => [OrdArrow.y jk.1, .z jk.2]) p s (fun a b =>
        VW_mid_iff p s _ _ (fun _ _ => by simp [ValidWord, OrdArrow.src, OrdArrow.tgt]) rfl)
        with h | h <;> rw [h]
      · exact Submodule.zero_mem _
      · exact hm
    · have hm : mulLR K p s (cycDiffY W j) ∈ jacIdeal W :=
        Submodule.subset_span (Or.inl (Or.inr ⟨j, p, s, rfl⟩))
      rw [cycDiffY_eq] at hm ⊢
      rcases filter_mulLR_uniform (VW q u v m) Finset.univ
        (fun ki : Fin q.c × Fin q.a => W ki.2 j ki.1) (fun ki => [OrdArrow.z ki.1, .x ki.2]) p s (fun a b =>
        VW_mid_iff p s _ _ (fun _ _ => by simp [ValidWord, OrdArrow.src, OrdArrow.tgt]) rfl)
        with h | h <;> rw [h]
      · exact Submodule.zero_mem _
      · exact hm
    · have hm : mulLR K p s (cycDiffZ W k) ∈ jacIdeal W :=
        Submodule.subset_span (Or.inr ⟨k, p, s, rfl⟩)
      rw [cycDiffZ_eq] at hm ⊢
      rcases filter_mulLR_uniform (VW q u v m) Finset.univ
        (fun ij : Fin q.a × Fin q.b => W ij.1 ij.2 k) (fun ij => [OrdArrow.x ij.1, .y ij.2]) p s (fun a b =>
        VW_mid_iff p s _ _ (fun _ _ => by simp [ValidWord, OrdArrow.src, OrdArrow.tgt]) rfl)
        with h | h <;> rw [h]
      · exact Submodule.zero_mem _
      · exact hm
  | zero => rw [Finsupp.filter_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [Finsupp.filter_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Finsupp.filter_smul]; exact Submodule.smul_mem _ _ ha

theorem proj_Idl (W : Potential q K) (u v : Vertex) (m : ℕ) {x : Fr q K} (hx : x ∈ Idl W) :
    proj u v m x ∈ Idl W := by
  rw [mem_Idl, co_proj]
  exact jacIdeal_filter W u v m hx


theorem mem_VW_append_left {u' u v : Vertex} {m : ℕ} {w₁ t : List (OrdArrow q)}
    (h1 : ValidWord q u' u w₁) : w₁ ++ t ∈ VW q u' v (w₁.length + m) ↔ t ∈ VW q u v m := by
  simp only [VW, Set.mem_ofPred_eq, List.length_append, validWord_append_iff]
  constructor
  · rintro ⟨⟨s, hs, ht⟩, hl⟩
    rw [validWord_unique_tgt hs h1] at ht
    exact ⟨ht, by omega⟩
  · rintro ⟨ht, hl⟩
    exact ⟨⟨u, h1, ht⟩, by omega⟩

theorem mem_VW_append_right {u v' v : Vertex} {m : ℕ} {w₂ t : List (OrdArrow q)}
    (h2 : ValidWord q v' v w₂) : t ++ w₂ ∈ VW q u v (m + w₂.length) ↔ t ∈ VW q u v' m := by
  simp only [VW, Set.mem_ofPred_eq, List.length_append, validWord_append_iff]
  constructor
  · rintro ⟨⟨s, hs, ht⟩, hl⟩
    rcases w₂ with _ | ⟨a, w₂⟩
    · cases h2; cases ht; exact ⟨hs, by simpa using hl⟩
    · rw [validWord_unique_src (List.cons_ne_nil _ _) ht h2] at hs
      exact ⟨hs, by omega⟩
  · rintro ⟨ht, hl⟩
    exact ⟨⟨v', ht, h2⟩, by omega⟩

theorem single_eq_smul_wd (m : FreeMonoid (OrdArrow q)) (r : K) :
    MonoidAlgebra.single m r = r • wd (K := K) m.toList := by
  rw [wd, MonoidAlgebra.smul_single', mul_one]; rfl

theorem proj_mul_left {u' u v : Vertex} {ℓ m : ℕ} {c : Fr q K} (hc : c ∈ Vw q K u' u ℓ)
    (x : Fr q K) : proj u' v (ℓ + m) (c * x) = c * proj u v m x := by
  rw [Vw_span] at hc
  induction hc using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w₁, ⟨h1, rfl⟩, rfl⟩ := ha
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | single t r =>
      rw [single_eq_smul_wd, mul_smul_comm, map_smul, map_smul, mul_smul_comm, ← wd_append,
        proj_wd, proj_wd]
      by_cases ht : t.toList ∈ VW q u v m
      · rw [if_pos ((mem_VW_append_left h1).mpr ht), if_pos ht, wd_append]
      · rw [if_neg (fun h => ht ((mem_VW_append_left h1).mp h)), if_neg ht, mul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_mul]
  | smul r a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_mul_assoc]

theorem proj_mul_right {u v' v : Vertex} {ℓ m : ℕ} {c : Fr q K} (hc : c ∈ Vw q K v' v ℓ)
    (x : Fr q K) : proj u v (m + ℓ) (x * c) = proj u v' m x * c := by
  rw [Vw_span] at hc
  induction hc using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w₂, ⟨h2, rfl⟩, rfl⟩ := ha
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    | single t r =>
      rw [single_eq_smul_wd, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ← wd_append,
        proj_wd, proj_wd]
      by_cases ht : t.toList ∈ VW q u v' m
      · rw [if_pos ((mem_VW_append_right h2).mpr ht), if_pos ht, wd_append]
      · rw [if_neg (fun h => ht ((mem_VW_append_right h2).mp h)), if_neg ht, zero_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, mul_add]
  | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, mul_smul_comm]

theorem proj_eq_zero_of_length {u v u' v' : Vertex} {m m' : ℕ} {x : Fr q K}
    (hx : x ∈ Vw q K u' v' m') (h : m ≠ m') : proj u v m x = 0 := by
  apply co_injective
  rw [co_proj, map_zero, Finsupp.filter_eq_zero_iff]
  intro w hw
  by_contra hne
  exact h (hw.2.symm.trans (mem_Vw.mp hx w (Finsupp.mem_support_iff.mpr hne)).2)

end Proj

/-! ### Arrows, relations and the left presentation at `B` -/

/-- Elements from coefficient functions on lists. -/
def ofC : (List (OrdArrow q) →₀ K) →ₗ[K] Fr q K := (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap

@[simp] theorem co_ofC (z : List (OrdArrow q) →₀ K) : co (ofC z) = z := rfl
@[simp] theorem ofC_co (x : Fr q K) : ofC (co x) = x := rfl

theorem mem_Idl_ofC {W : Potential q K} {z : List (OrdArrow q) →₀ K} :
    ofC z ∈ Idl W ↔ z ∈ jacIdeal W := Iff.rfl

/-- Single arrows. -/
abbrev X (i : Fin q.a) : Fr q K := wd [.x i]
abbrev Y (j : Fin q.b) : Fr q K := wd [.y j]
abbrev Z (k : Fin q.c) : Fr q K := wd [.z k]

/-- `v i j = ∑ₖ W i j k zₖ`, the coefficient of `yⱼ` in `∂_{xᵢ} W`. -/
def vv (W : Potential q K) (i : Fin q.a) (j : Fin q.b) : Fr q K := ∑ k, W i j k • Z k

theorem ofCoeff_mulLR (p s : List (OrdArrow q)) (z : List (OrdArrow q) →₀ K) :
    ofC (mulLR K p s z) = wd p * ofC z * wd s := by
  apply co_injective
  rw [wd, wd, co_mul_single, co_single_mul, one_smul, one_smul, mulLR_comp, co_ofC, co_ofC]
  rfl

theorem ofCoeff_single (w : List (OrdArrow q)) (c : K) :
    ofC (Finsupp.single w c) = c • wd (K := K) w := by
  rw [wd, MonoidAlgebra.smul_single', mul_one]; rfl

theorem ofCoeff_cycDiffX (W : Potential q K) (i : Fin q.a) :
    ofC (cycDiffX W i) = ∑ j, Y j * vv W i j := by
  simp only [cycDiffX, map_sum, map_smul, ofCoeff_single,
    vv, Finset.mul_sum, mul_smul_comm, smul_smul, mul_one, ← wd_append, List.singleton_append]

theorem ofCoeff_cycDiffY (W : Potential q K) (j : Fin q.b) :
    ofC (cycDiffY W j) = ∑ k, ∑ i, W i j k • (Z (K := K) k * X i) := by
  simp only [cycDiffY, map_sum, map_smul, ofCoeff_single,
    smul_smul, mul_one, ← wd_append, List.singleton_append]

theorem ofCoeff_cycDiffZ (W : Potential q K) (k : Fin q.c) :
    ofC (cycDiffZ W k) = ∑ i, ∑ j, W i j k • (X (K := K) i * Y j) := by
  simp only [cycDiffZ, map_sum, map_smul, ofCoeff_single,
    smul_smul, mul_one, ← wd_append, List.singleton_append]

/-- Remove a leading `yⱼ`. -/
def stripYfun (j : Fin q.b) : List (OrdArrow q) → (List (OrdArrow q) →₀ K)
  | .y j' :: t => if j' = j then Finsupp.single t 1 else 0
  | _ => 0

def stripY (j : Fin q.b) : Fr q K →ₗ[K] Fr q K :=
  ofC ∘ₗ Finsupp.linearCombination K (stripYfun j) ∘ₗ co

theorem stripY_single (j : Fin q.b) (w : FreeMonoid (OrdArrow q)) (c : K) :
    stripY j (MonoidAlgebra.single w c : Fr q K) = c • ofC (stripYfun j w.toList) := by
  simp only [stripY, LinearMap.coe_comp, Function.comp_apply]
  change ofC (Finsupp.linearCombination K (stripYfun j) (Finsupp.single w.toList c)) = _
  rw [Finsupp.linearCombination_single, map_smul]

theorem stripY_arrow_mul (j : Fin q.b) (a : OrdArrow q) (x : Fr q K) :
    stripY j (wd [a] * x) = if a = .y j then x else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy]; split_ifs <;> simp
  | single t c =>
    rw [wd, MonoidAlgebra.single_mul_single, one_mul, stripY_single]
    change c • ofC (stripYfun j (a :: t.toList)) = _
    cases a with
    | y j' =>
      simp only [stripYfun, OrdArrow.y.injEq]
      split_ifs <;> simp [ofCoeff_single, single_eq_smul_wd]
    | x i => simp [stripYfun]
    | z k => simp [stripYfun]

theorem stripY_Y_mul (j j' : Fin q.b) (x : Fr q K) :
    stripY j (Y j' * x) = if j' = j then x else 0 := by
  rw [stripY_arrow_mul]; simp

theorem stripY_Idl (W : Potential q K) {g : Fr q K} (hg : g ∈ Idl W) :
    ∃ p : Fin q.a → Fr q K, ∀ j, stripY j g - ∑ i, vv W i j * p i ∈ Idl W := by
  rw [mem_Idl] at hg
  have key : ∀ z ∈ jacIdeal W, ∃ p : Fin q.a → Fr q K, ∀ j,
      stripY j (ofC z) - ∑ i, vv W i j * p i ∈ Idl W := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyI : ofC y ∈ Idl W := Submodule.subset_span hy
      rcases hy with (⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩
      all_goals
        rw [ofCoeff_mulLR] at hyI ⊢
        rcases p with _ | ⟨a, p⟩
      · refine ⟨Pi.single i (wd s), fun j => ?_⟩
        rw [wd_nil, one_mul, ofCoeff_cycDiffX, Finset.sum_mul, map_sum]
        simp only [mul_assoc, stripY_Y_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp [Pi.single_apply]
      · refine ⟨0, fun j' => ?_⟩
        rw [show a :: p = [a] ++ p from rfl, wd_append, mul_assoc, mul_assoc, stripY_arrow_mul]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
        split_ifs
        · rw [← mul_assoc]
          have := hyI
          rw [show a :: p = [a] ++ p from rfl, wd_append, mul_assoc, mul_assoc] at this
          exact (by
            rw [mem_Idl, ← mem_Idl]
            exact (by
              have h2 : wd p * ofC (cycDiffX W i) * wd s ∈ Idl W := by
                rw [← ofCoeff_mulLR]
                exact Submodule.subset_span (Or.inl (Or.inl ⟨i, p, s, rfl⟩))
              simpa [mul_assoc] using h2))
        · exact Submodule.zero_mem _
      · refine ⟨0, fun j' => ?_⟩
        rw [wd_nil, one_mul, ofCoeff_cycDiffY, Finset.sum_mul, map_sum]
        simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, mul_assoc, stripY_arrow_mul]
        simp
      · refine ⟨0, fun j' => ?_⟩
        rw [show a :: p = [a] ++ p from rfl, wd_append, mul_assoc, mul_assoc, stripY_arrow_mul]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
        split_ifs
        · have h2 : wd p * ofC (cycDiffY W j) * wd s ∈ Idl W := by
            rw [← ofCoeff_mulLR]
            exact Submodule.subset_span (Or.inl (Or.inr ⟨j, p, s, rfl⟩))
          simpa [mul_assoc] using h2
        · exact Submodule.zero_mem _
      · refine ⟨0, fun j' => ?_⟩
        rw [wd_nil, one_mul, ofCoeff_cycDiffZ, Finset.sum_mul, map_sum]
        simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, mul_assoc, stripY_arrow_mul]
        simp
      · refine ⟨0, fun j' => ?_⟩
        rw [show a :: p = [a] ++ p from rfl, wd_append, mul_assoc, mul_assoc, stripY_arrow_mul]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
        split_ifs
        · have h2 : wd p * ofC (cycDiffZ W k) * wd s ∈ Idl W := by
            rw [← ofCoeff_mulLR]
            exact Submodule.subset_span (Or.inr ⟨k, p, s, rfl⟩)
          simpa [mul_assoc] using h2
        · exact Submodule.zero_mem _
    | zero => exact ⟨0, fun j => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨r, hr⟩ := hb
      refine ⟨p + r, fun j => ?_⟩
      have := Submodule.add_mem _ (hp j) (hr j)
      rw [map_add, map_add]
      convert this using 1
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      abel
    | smul c a _ ha =>
      obtain ⟨p, hp⟩ := ha
      refine ⟨c • p, fun j => ?_⟩
      have := Submodule.smul_mem _ c (hp j)
      rw [map_smul, map_smul]
      convert this using 1
      simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum, smul_sub]
  simpa using key _ hg

end TriangularGinzburg.Mutation

namespace TriangularGinzburg.Mutation

open DG Certificate RewriteSystem Module

variable {q : ArrowCounts} {K : Type*} [Field K]

theorem X_mem (i : Fin q.a) : X (K := K) i ∈ Vw q K .A .B 1 :=
  wd_mem_Vw (u := .A) (v := .B) ⟨rfl, rfl⟩
theorem Y_mem (j : Fin q.b) : Y (K := K) j ∈ Vw q K .B .C 1 :=
  wd_mem_Vw (u := .B) (v := .C) ⟨rfl, rfl⟩
theorem Z_mem (k : Fin q.c) : Z (K := K) k ∈ Vw q K .C .A 1 :=
  wd_mem_Vw (u := .C) (v := .A) ⟨rfl, rfl⟩

theorem vv_mem (W : Potential q K) (i : Fin q.a) (j : Fin q.b) : vv W i j ∈ Vw q K .C .A 1 :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Z_mem k)

/-- Every word of the Jacobian ideal has length at least two. -/
theorem Idl_length (W : Potential q K) {x : Fr q K} (hx : x ∈ Idl W) :
    ∀ w ∈ (co x).support, 2 ≤ w.length := by
  rw [mem_Idl] at hx
  suffices key : ∀ z ∈ jacIdeal W, ∀ w ∈ z.support, 2 ≤ w.length from key _ hx
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    intro w hw
    rcases hy with (⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩
    all_goals
      first
        | rw [cycDiffX_eq] at hw | rw [cycDiffY_eq] at hw | rw [cycDiffZ_eq] at hw
      simp only [map_sum, map_smul, mulLR_single] at hw
      obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hw)
      have := Finsupp.support_smul ht
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset this)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | zero => simp
  | add a b _ _ ha hb =>
    intro w hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact ha w h
    · exact hb w h
  | smul c a _ ha => intro w hw; exact ha w (Finsupp.support_smul hw)

theorem Idl_short (W : Potential q K) {x : Fr q K} {u v : Vertex} {m : ℕ} (hm : m < 2)
    (hx : x ∈ Vw q K u v m) (hI : x ∈ Idl W) : x = 0 := by
  apply co_injective
  rw [map_zero]
  ext w
  by_contra hne
  have h1 := Idl_length W hI w (Finsupp.mem_support_iff.mpr hne)
  have h2 := (mem_Vw.mp hx w (Finsupp.mem_support_iff.mpr hne)).2
  omega

/-- Every element starting at `B` of positive length begins with a `y`. -/
theorem stripY_reconstruct {w : Vertex} {n : ℕ} {h : Fr q K} (hh : h ∈ Vw q K .B w (n+1)) :
    h = ∑ j, Y j * stripY j h ∧ ∀ j, stripY j h ∈ Vw q K .C w n := by
  rw [Vw_span] at hh
  induction hh using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨t, ⟨hv, hl⟩, rfl⟩ := ha
    rcases t with _ | ⟨b, t⟩
    · simp at hl
    · obtain ⟨hb, ht⟩ := hv
      cases b with
      | y j₀ =>
        rw [show OrdArrow.y j₀ :: t = [OrdArrow.y j₀] ++ t from rfl, wd_append]
        simp only [stripY_arrow_mul, OrdArrow.y.injEq]
        refine ⟨by simp, fun j => ?_⟩
        split_ifs
        · have := wd_mem_Vw (K := K) ht
          simp only [List.length_cons] at hl
          rwa [show t.length = n by omega] at this
        · exact Submodule.zero_mem _
      | x i => simp [OrdArrow.src] at hb
      | z k => simp [OrdArrow.src] at hb
  | zero => simp
  | add a b _ _ ha hb =>
    refine ⟨?_, fun j => ?_⟩
    · conv_lhs => rw [ha.1, hb.1]
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    · rw [map_add]; exact Submodule.add_mem _ (ha.2 j) (hb.2 j)
  | smul c a _ ha =>
    refine ⟨?_, fun j => ?_⟩
    · conv_lhs => rw [ha.1]
      simp only [map_smul, mul_smul_comm, Finset.smul_sum]
    · rw [map_smul]; exact Submodule.smul_mem _ _ (ha.2 j)

/-- Left presentation at `B`: the relations starting at `B` are `∂ₓ W`. -/
theorem pres_left (W : Potential q K) {w : Vertex} {n : ℕ} (s : Fin q.b → Fr q K)
    (hs : ∀ j, s j ∈ Vw q K .C w (n+1)) (h : ∑ j, Y j * s j ∈ Idl W) :
    ∃ p : Fin q.a → Fr q K, (∀ i, p i ∈ Vw q K .A w n) ∧
      ∀ j, s j - ∑ i, vv W i j * p i ∈ Idl W := by
  obtain ⟨p, hp⟩ := stripY_Idl W h
  refine ⟨fun i => proj .A w n (p i), fun i => proj_mem _ _ _ _, fun j => ?_⟩
  have e : stripY j (∑ j', Y j' * s j') = s j := by
    simp [map_sum, stripY_Y_mul]
  have := proj_Idl W .C w (1 + n) (hp j)
  have hm : ∀ i, proj .C w (n+1) (vv W i j * p i) = vv W i j * proj .A w n (p i) := fun i => by
    rw [add_comm n 1]; exact proj_mul_left (vv_mem W i j) (p i)
  rw [e, map_sub, map_sum, add_comm 1 n, proj_of_mem (hs j)] at this
  simpa only [hm] using this

theorem pres_left_zero (W : Potential q K) {w : Vertex} (s : Fin q.b → Fr q K)
    (hs : ∀ j, s j ∈ Vw q K .C w 0) (h : ∑ j, Y j * s j ∈ Idl W) : ∀ j, s j = 0 := by
  have hz := Idl_short W (by norm_num) (Submodule.sum_mem _ fun j _ =>
    mul_mem_Vw (Y_mem j) (hs j)) h
  intro j
  have e : stripY j (∑ j', Y j' * s j') = s j := by
    simp [map_sum, stripY_Y_mul]
  rw [← e, hz, map_zero]

end TriangularGinzburg.Mutation
