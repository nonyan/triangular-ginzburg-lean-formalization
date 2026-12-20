module

public import TriangularGinzburg.DG.Grading

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul
open DG DG.Vertex DG.Arrow

variable {q : ArrowCounts} {u v w : Vertex} {R : Type*} [CommRing R]

/-- Sign exponent with an additional cut at the end, harmless at fixed weight. -/
def exponent (i : ℕ) {u v : Vertex} : Path q u v → ℕ
  | .nil _ => 0
  | .cons g p => (i + g.cost) + exponent (i + g.cost + 1) p

def twist (i : ℕ) : Chains q R u v →ₗ[R] Chains q R u v :=
  Finsupp.linearCombination R fun p => (-1 : R)^exponent i p • basis p

@[simp] theorem twist_basis (i : ℕ) (p : Path q u v) :
    twist i (basis p : Chains q R u v) = (-1 : R)^exponent i p • basis p := by
  simp [basis, twist, Finsupp.linearCombination_single]

theorem twist_left (i : ℕ) (g : Arrow q u v) (a : Chains q R v w) :
    twist i (left g a) = (-1 : R)^(i + g.cost) • left g (twist (i + g.cost + 1) a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, smul_add]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, map_smul]
    rw [smul_comm ((-1 : R)^(i + g.cost)) r]
    simp only [left_basis, twist_basis, exponent, pow_add, mul_smul, map_smul]

/-- Transpose of positive multiplication in F. Both evaluation products are positive. -/
def split (W : Potential q R) : Arrow q u v → (Chains q R v w →ₗ[R] Chains q R u w)
  | t A => (∑ i : Fin q.a, (left (x i)).comp (left (x' i))) +
      ∑ k : Fin q.c, (left (z' k)).comp (left (z k))
  | t B => (∑ j : Fin q.b, (left (y j)).comp (left (y' j))) +
      ∑ i : Fin q.a, (left (x' i)).comp (left (x i))
  | t C => (∑ k : Fin q.c, (left (z k)).comp (left (z' k))) +
      ∑ j : Fin q.b, (left (y' j)).comp (left (y j))
  | g => delta W g

def barPath (W : Potential q R) {u v : Vertex} : Path q u v → Chains q R u v
  | .nil _ => 0
  | .cons g p => split W g (basis p) - left g (barPath W p)

def bar (W : Potential q R) : Chains q R u v →ₗ[R] Chains q R u v :=
  Finsupp.linearCombination R (barPath W)

@[simp] theorem bar_basis (W : Potential q R) (p : Path q u v) :
    bar W (basis p) = barPath W p := by
  simp [basis, bar, Finsupp.linearCombination_single]

private theorem sign_cancel (i : ℕ) (a : Chains q R u v) :
    (-1 : R)^i • (-1 : R)^i • a = a := by
  rw [← mul_smul, ← mul_pow]
  simp

theorem twist_delta (i : ℕ) (W : Potential q R) (g : Arrow q u v) (a : Chains q R v w) :
    twist i (delta W g a) = (-1 : R)^g.cost • split W g (twist (i + g.cost + 1) a) := by
  cases g with
  | t =>
    cases u <;> simp [delta, split, cost, LinearMap.sum_apply, twist_left, pow_add,
      sign_cancel, neg_smul]
  | _ => simp [split, delta, cost, LinearMap.sum_apply, twist_left, pow_add,
      sign_cancel, neg_smul]

theorem twist_d_basis (W : Potential q R) (p : Path q u v) (i : ℕ) :
    twist i (d W (basis p)) = (-1 : R)^i • bar W (twist i (basis p)) := by
  induction p generalizing i with
  | nil => simp [dPath, barPath]
  | cons g p ih =>
    rw [← left_basis, d_left, map_add, twist_delta, map_smul, twist_left, ih, map_smul,
        twist_left, map_smul, twist_basis]
    rw [pow_add (-1 : R) (i + g.cost) 1]
    simp only [map_smul, left_basis, bar_basis, barPath, pow_one,
      mul_smul, sign_cancel, neg_one_smul, smul_neg]
    rw [pow_add, mul_smul, sign_cancel]
    simp [sub_eq_add_neg]

theorem twist_d (W : Potential q R) (a : Chains q R u v) :
    twist 0 (d W a) = bar W (twist 0 a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    simp only [he, map_smul, twist_d_basis, pow_zero, one_smul]

@[simp] theorem twist_twice (i : ℕ) (a : Chains q R u v) : twist i (twist i a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R u v) := by
      simp [basis, Finsupp.smul_single]
    simp only [he, map_smul, twist_basis, sign_cancel]


theorem twist_mem {m : ℕ} {n : ℤ} {a : Chains q R u v} (ha : a ∈ piece q R u v m n) :
    twist 0 a ∈ piece q R u v m n := by
  refine on_piece _ _ ?_ ha
  intro p hw hd
  rw [twist_basis]
  exact Submodule.smul_mem _ _ (basis_mem p hw hd)

theorem twist_bar (W : Potential q R) (a : Chains q R u v) :
    twist 0 (bar W a) = d W (twist 0 a) := by
  rw [← twist_twice 0 (d W (twist 0 a)), twist_d, twist_twice]

theorem bar_squared (W : Potential q R) (a : Chains q R u v) :
    bar W (bar W a) = 0 := by
  rw [← twist_twice 0 (bar W (bar W a)), twist_bar, twist_bar, d_squared, map_zero]

/-- The concrete dual reduced bar differential compares directly with the
Ginzburg differential, without a field assumption or a restriction on weight. -/
theorem regular_iff_bar (W : Potential q R) :
    GinzburgRegular W ↔
      ∀ (u v : Vertex) (m : ℕ) (n : ℤ), n < 0 →
        ∀ a ∈ piece q R u v m n, bar W a = 0 →
          ∃ b ∈ piece q R u v m (n - 1), bar W b = a := by
  constructor
  · intro h u v m n hn a ha hz
    obtain ⟨b, hb, he⟩ := h u v m n hn _ (twist_mem ha) (by rw [← twist_bar, hz, map_zero])
    exact ⟨twist 0 b, twist_mem hb, by rw [← twist_d, he, twist_twice]⟩
  · intro h u v m n hn a ha hz
    obtain ⟨b, hb, he⟩ := h u v m n hn _ (twist_mem ha) (by rw [← twist_d, hz, map_zero])
    exact ⟨twist 0 b, twist_mem hb, by rw [← twist_bar, he, twist_twice]⟩

end TriangularGinzburg.Koszul
