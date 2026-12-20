module

public import TriangularGinzburg.DG.Grading

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG

variable (R : Type*) [CommRing R] {q : ArrowCounts} {u v w : Vertex}

/-- Extension of coefficients on the path basis, before tensoring with R. -/
def cast : Chains q ℤ u v →ₗ[ℤ] Chains q R u v :=
  Finsupp.linearCombination ℤ basis

@[simp] theorem cast_basis (p : Path q u v) : cast R (basis p) = basis p := by
  simp [cast, basis, Finsupp.linearCombination_single]

theorem cast_single (p : Path q u v) (z : ℤ) :
    cast R (Finsupp.single p z) = Finsupp.single p (z : R) := by
  rw [cast, Finsupp.linearCombination_single, ← Int.cast_smul_eq_zsmul R, basis,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem cast_mem {m : ℕ} {n : ℤ} {a : Chains q ℤ u v} (ha : a ∈ piece q ℤ u v m n) :
    cast R a ∈ piece q R u v m n := by
  refine on_piece (cast R) ((piece q R u v m n).restrictScalars ℤ) ?_ ha
  intro p hw hd
  rw [cast_basis]
  exact basis_mem p hw hd

theorem cast_left (g : Arrow q u v) (a : Chains q ℤ v w) :
    cast R (left g a) = left g (cast R a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q ℤ v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    simp

theorem cast_delta (W : Potential q ℤ) (g : Arrow q u v) (a : Chains q ℤ v w) :
    cast R (delta W g a) = delta (fun i j k => (W i j k : R)) g (cast R a) := by
  cases g
  case' t => cases u
  all_goals simp [delta, LinearMap.sum_apply, cast_left, Int.cast_smul_eq_zsmul]

theorem cast_dPath (W : Potential q ℤ) (p : Path q u v) :
    cast R (dPath W p) = dPath (fun i j k => (W i j k : R)) p := by
  induction p with
  | nil => simp [dPath]
  | cons g p ih =>
    rw [dPath, dPath, map_add, cast_delta, cast_basis, map_zsmul, cast_left, ih,
      ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem cast_d (W : Potential q ℤ) (a : Chains q ℤ u v) :
    cast R (d W a) = d (fun i j k => (W i j k : R)) (cast R a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q ℤ u v) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    simp [cast_dPath]

end TriangularGinzburg.DG
