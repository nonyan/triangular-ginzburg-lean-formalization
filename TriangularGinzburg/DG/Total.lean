module

public import TriangularGinzburg.DG.Grading

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG

variable {q : ArrowCounts} {u v : Vertex} {m : ℕ} {n : ℤ} {R : Type*} [CommRing R]

/-- Entire cohomological component of the uncompleted path algebra at two endpoints. -/
def graded (q : ArrowCounts) (R : Type*) [CommRing R] (u v : Vertex) (n : ℤ) :
    Submodule R (Chains q R u v) :=
  Submodule.span R (basis '' {p : Path q u v | p.degree = n})

theorem piece_le_graded : piece q R u v m n ≤ graded q R u v n := by
  apply Submodule.span_mono
  rintro _ ⟨p, ⟨_, h⟩, rfl⟩
  exact ⟨p, h, rfl⟩

def project (m : ℕ) : Chains q R u v →ₗ[R] Chains q R u v :=
  Finsupp.linearCombination R fun p => if p.weight = m then basis p else 0

@[simp] theorem project_basis (k : ℕ) (p : Path q u v) :
    project k (basis p : Chains q R u v) = if p.weight = k then basis p else 0 := by
  simp [project, basis, Finsupp.linearCombination_single]

theorem project_mem (k : ℕ) {a : Chains q R u v} (ha : a ∈ graded q R u v n) :
    project k a ∈ piece q R u v k n := by
  suffices graded q R u v n ≤ (piece q R u v k n).comap (project k) from this ha
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, rfl⟩
  change project k (basis p) ∈ piece q R u v k n
  rw [project_basis]
  split
  · exact basis_mem _ ‹_› hp
  · exact Submodule.zero_mem _

theorem project_piece (k : ℕ) {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    project k a = if m = k then a else 0 := by
  unfold piece at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, ⟨rfl, _⟩, rfl⟩ := h
    exact project_basis _ _
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]; split <;> simp
  | smul _ _ _ hx => rw [map_smul, hx]; split <;> simp

theorem project_d (W : Potential q R) (k : ℕ) (a : Chains q R u v) :
    project k (d W a) = d W (project k a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, map_smul, project_basis, d_basis,
      project_piece k (dPath_mem W p)]
    split <;> simp

theorem sum_project (a : Chains q R u v) :
    ∃ b : ℕ, ∀ l ≥ b, (∑ m ∈ Finset.range l, project m a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨max i j, fun l hl => ?_⟩
    simp only [map_add, Finset.sum_add_distrib, hi l (le_trans (le_max_left _ _) hl),
      hj l (le_trans (le_max_right _ _) hl)]
  | single p r =>
    refine ⟨p.weight + 1, fun l hl => ?_⟩
    have hw : p.weight < l := hl
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp [hw]

/-- No auxiliary weight restriction. -/
def TotalRegular (W : Potential q R) : Prop :=
  ∀ (u v : Vertex) (n : ℤ), n < 0 →
    ∀ a ∈ graded q R u v n, d W a = 0 →
      ∃ b ∈ graded q R u v (n - 1), d W b = a

theorem regular_iff_total (W : Potential q R) : GinzburgRegular W ↔ TotalRegular W := by
  constructor
  · intro h u v n hn a ha hz
    obtain ⟨l, hl⟩ := sum_project a
    have pre (m : ℕ) := h u v m n hn _ (project_mem m ha)
      (by rw [← project_d, hz, map_zero])
    choose b hb hd using pre
    refine ⟨∑ m ∈ Finset.range l, b m,
      Submodule.sum_mem _ fun m _ => piece_le_graded (hb m), ?_⟩
    simp only [map_sum, hd, hl l le_rfl]
  · intro h u v m n hn a ha hz
    obtain ⟨b, hb, hd⟩ := h u v n hn a (piece_le_graded ha) hz
    exact ⟨project m b, project_mem m hb, by rw [← project_d, hd, project_piece m ha, ite_eq_left rfl]⟩

end TriangularGinzburg.DG
