module

public import TriangularGinzburg.DG.Finite
public import TriangularGinzburg.DG.Grading

/-! A sufficient criterion for exactness by triangular cancellation directly
on the signed paths of the Ginzburg differential. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.PBW

open DG

variable {q : ArrowCounts} {K : Type*} [Field K]
variable (W : Potential q K) (U : ∀ {u v}, Path q u v → Prop)
    (r s : ∀ {u v}, Path q u v → ℕ) (pivot : ∀ {u v}, Path q u v → Path q u v)

/-- The subspace spanned by selected paths in one component. -/
def selected (K : Type*) [Field K] (U : ∀ {u v}, Path q u v → Prop)
    (u v : Vertex) (m : ℕ) (n : ℤ) : Submodule K (Chains q K u v) :=
  Finsupp.supported K K {p : Path q u v | p.weight = m ∧ p.degree = n ∧ U p}

theorem selected_le_piece (u v : Vertex) (m : ℕ) (n : ℤ) :
    selected K U u v m n ≤ piece q K u v m n := by
  intro a ha
  rw [piece]
  unfold basis
  rw [← Finsupp.supported_eq_span_single]
  apply (Finsupp.mem_supported K _).mpr
  intro p hp
  have ht := (Finsupp.mem_supported K _).mp ha hp
  exact ⟨ht.1, ht.2.1⟩

def Cover : Prop :=
  ∀ {u v} (p : Path q u v), p.degree < 0 → U p ∨
    ∃ b : Path q u v, b.weight = p.weight ∧ b.degree = p.degree - 1 ∧ U b ∧
      dPath W b p ≠ 0 ∧ ∀ t, dPath W b t ≠ 0 → t ≠ p → r t < r p

/-- The lead terms for injectivity can use a different ranking than the cover. -/
def Leading : Prop :=
  ∀ {u v} (b : Path q u v), b.degree < 0 → U b →
    dPath W b (pivot b) ≠ 0 ∧ ∀ t, dPath W b t ≠ 0 → t ≠ pivot b → s t < s (pivot b)

def Distinct : Prop :=
  ∀ {u v} (b c : Path q u v), b.degree < 0 → U b → U c →
    c.weight = b.weight → c.degree = b.degree → pivot b = pivot c → b = c

private theorem mem_of_support {u v : Vertex} (a : Chains q K u v)
    (S : Submodule K (Chains q K u v)) (h : ∀ p, a p ≠ 0 → basis p ∈ S) : a ∈ S := by
  rw [← Finsupp.sum_single a]
  apply S.sum_mem
  intro p hp
  simpa only [basis, Finsupp.smul_single, smul_eq_mul, mul_one] using
    S.smul_mem (a p) (h p (Finsupp.mem_support_iff.mp hp))

theorem eliminate (cover : Cover W U r) (u v : Vertex) (m : ℕ) (n : ℤ) (hn : n < 0) :
    piece q K u v m n ≤ selected K U u v m n ⊔ (selected K U u v m (n-1)).map (d W) := by
  let S := selected K U u v m n ⊔ (selected K U u v m (n-1)).map (d W)
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, rfl⟩
  change p.weight = m ∧ p.degree = n at hp
  change basis p ∈ S
  induction p using (measure (fun p : Path q u v => r p)).wf.induction with
  | h p ih =>
    rcases cover p (hp.2.trans_lt hn) with hu | ⟨b,hw,hd,hb,hc,hlt⟩
    · apply Submodule.mem_sup_left
      rw [selected, Finsupp.supported_eq_span_single]
      exact Submodule.subset_span ⟨p, ⟨hp.1,hp.2,hu⟩, rfl⟩
    have hwb := hw.trans hp.1
    have hdb : b.degree = n - 1 := by rw [hd,hp.2]
    have hmem : dPath W b ∈ S := by
      apply Submodule.mem_sup_right
      refine Submodule.mem_map.mpr ⟨basis b, ?_, d_basis W b⟩
      rw [selected, Finsupp.supported_eq_span_single]
      exact Submodule.subset_span ⟨b, ⟨hwb,hdb,hb⟩, rfl⟩
    have hpiece := dPath_mem W b
    rw [hwb, hdb, sub_add_cancel, piece] at hpiece
    unfold basis at hpiece
    rw [← Finsupp.supported_eq_span_single] at hpiece
    have htail : dPath W b - dPath W b p • basis p ∈ S := by
      apply mem_of_support
      intro t ht
      have hne : t ≠ p := by
        rintro rfl
        exact ht (by simp [basis])
      have ht' : dPath W b t ≠ 0 := by
        simpa only [basis, Finsupp.sub_apply, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hne, smul_zero, sub_zero] using ht
      exact ih t (hlt t ht' hne)
        ((Finsupp.mem_supported K _).mp hpiece (Finsupp.mem_support_iff.mpr ht'))
    apply (S.smul_mem_iff hc).mp
    simpa only [sub_sub_cancel] using S.sub_mem hmem htail

theorem regular_of_elimination (cover : Cover W U r)
    (inj : ∀ (u v : Vertex) (m : ℕ) (n : ℤ), n < 0 →
      Set.InjOn (d W) (selected K U u v m n : Set (Chains q K u v))) :
    GinzburgRegular W := by
  intro u v m n hn a ha hz
  obtain ⟨x,hx,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (eliminate W U r cover u v m n hn ha)
  rw [map_add, d_squared, add_zero] at hz
  have hzero := (Set.injOn_iff_map_eq_zero _ _).mp (inj u v m n hn) x hx hz
  exact ⟨b, selected_le_piece U u v m (n-1) hb, by rw [hzero, zero_add]⟩

theorem injOn_of_pivots (lead : Leading W U s pivot) (uniq : Distinct U pivot)
    (u v : Vertex) (m : ℕ) (n : ℤ) (hn : n < 0) :
    Set.InjOn (d W) (selected K U u v m n : Set (Chains q K u v)) := by
  rw [Set.injOn_iff_map_eq_zero]
  intro a ha hz
  by_contra hne
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image a.support (fun t => s (pivot t))
    (Finsupp.support_nonempty_iff.mpr hne)
  have hmem (t : Path q u v) (ht : t ∈ a.support) : t.weight = m ∧ t.degree = n ∧ U t :=
    (Finsupp.mem_supported K _).mp ha ht
  obtain ⟨hwb,hdb,hub⟩ := hmem b hb
  have hcoeff := DFunLike.congr_fun hz (pivot b)
  rw [d, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum_eq_single b] at hcoeff
  · rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hcoeff
    exact (mul_ne_zero (Finsupp.mem_support_iff.mp hb)
      (lead b (hdb.trans_lt hn) hub).1) hcoeff
  · intro c hc hcb
    have hca := Finsupp.mem_support_iff.mpr hc
    obtain ⟨hwc,hdc,huc⟩ := hmem c hca
    have he : dPath W c (pivot b) = 0 := by
      by_contra h
      have hdiff : pivot b ≠ pivot c := fun hp =>
        hcb (uniq b c (hdb.trans_lt hn) hub huc (hwc.trans hwb.symm) (hdc.trans hdb.symm) hp).symm
      exact (not_lt_of_ge (hmax c hca)) ((lead c (hdc.trans_lt hn) huc).2 _ h hdiff)
    rw [Finsupp.smul_apply, he, smul_zero]
  · intro _
    rw [zero_smul, Finsupp.zero_apply]

theorem regular_of_pivots (cover : Cover W U r) (lead : Leading W U s pivot)
    (uniq : Distinct U pivot) : GinzburgRegular W :=
  regular_of_elimination W U r cover (injOn_of_pivots W U s pivot lead uniq)


/-- A relation suffices: the leading path need not be given by a total function. -/
theorem regular_of_pairs
    (R : ∀ {u v}, Path q u v → Path q u v → Prop)
    (cover : ∀ {u v} (p : Path q u v), p.degree < 0 → (∃ t, R p t) ∨ ∃ b, R b p)
    (grading : ∀ {u v} {b p : Path q u v}, R b p →
      b.weight = p.weight ∧ b.degree = p.degree - 1)
    (unique : ∀ {u v} {b c p : Path q u v}, R b p → R c p → b = c)
    (lead : ∀ {u v} {b p : Path q u v}, R b p →
      dPath W b p ≠ 0 ∧ ∀ t, dPath W b t ≠ 0 → t ≠ p → r t < r p) :
    GinzburgRegular W := by
  classical
  let A {u v} (b : Path q u v) := ∃ p, R b p
  let f {u v} (b : Path q u v) := if h : A b then Classical.choose h else b
  have pair {u v} (b : Path q u v) (hb : A b) : R b (f b) := by
    unfold f
    rw [dite_eq_left hb]
    exact Classical.choose_spec hb
  apply regular_of_pivots W A r r f
  · intro u v p hn
    rcases cover p hn with ha | ⟨b,hb⟩
    · exact Or.inl ha
    · exact Or.inr ⟨b, (grading hb).1, (grading hb).2, ⟨p,hb⟩, lead hb⟩
  · intro u v b _ hb
    exact lead (pair b hb)
  · intro u v b c _ hb hc _ _ he
    change f b = f c at he
    apply unique (pair b hb)
    rw [he]
    exact pair c hc

end TriangularGinzburg.PBW
