module

public import TriangularGinzburg.Bad334.Corner

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334
open DG DG.Arrow

def loopFirst (j : Fin 4) : Path counts .A .C :=
  .cons (t .A) (.cons (z' j) (.nil .C))

def loopLast (j : Fin 4) : Path counts .A .C :=
  .cons (z' j) (.cons (t .C) (.nil .C))

def firstTest (j : Fin 4) : Path counts .A .C :=
  .cons (x 0) (.cons (x' 0) (.cons (z' j) (.nil .C)))

def lastTest (j : Fin 4) : Path counts .A .C :=
  .cons (z' j) (.cons (y' 0) (.cons (y 0) (.nil .C)))

theorem top_cases {p : Path counts .A .C} (hw : p.weight = 5) (hd : p.degree = -3) :
    (∃ j, p = loopFirst j) ∨ (∃ j, p = loopLast j) := by
  cases p with
  | cons g p =>
    rw [Path.weight] at hw
    rw [Path.degree] at hd
    cases p with
    | nil => cases g; simp [cost, Path.weight] at hw
    | cons h p =>
      rw [Path.weight] at hw
      rw [Path.degree] at hd
      cases p with
      | nil =>
        cases g <;> cases h
        · contradiction
        · right; exact ⟨_, rfl⟩
        · left; exact ⟨_, rfl⟩
      | cons f p =>
        rw [Path.weight] at hw
        rw [Path.degree] at hd
        have := weight_degree_bound p
        omega

theorem empty_above_top (n : ℕ) (hn : 4 ≤ n) :
    IsEmpty (PathIndex counts .A .C 5 (-(n : ℤ))) := by
  constructor
  rintro ⟨p,hw,hd⟩
  cases p with
  | cons g p =>
    rw [Path.weight] at hw
    rw [Path.degree] at hd
    cases p with
    | nil => cases g; simp [cost, Path.weight] at hw
    | cons h p =>
      rw [Path.weight] at hw
      rw [Path.degree] at hd
      have := weight_degree_bound p
      omega

theorem above_top (K : Type*) [Field K] : Module.finrank K (P K counts .A .C 5 4) = 0 := by
  let _ := empty_above_top 4 le_rfl
  simp [finrank_P]

variable {K : Type*} [Field K] (W : Potential counts K)

private theorem first_coeff (i j : Fin 4) :
    d W (basis (loopFirst i)) (firstTest j) = (basis (loopFirst i) : Chains counts K .A .C) (loopFirst j) ∧
    d W (basis (loopFirst i)) (lastTest j) = (basis (loopFirst i) : Chains counts K .A .C) (loopLast j) := by
  classical
  rw [d_basis]
  simp [loopFirst, firstTest, lastTest, loopLast, dPath, cost, delta, LinearMap.sum_apply]
  simp [basis, Finsupp.single_apply, ite_and]

private theorem last_coeff (i j : Fin 4) :
    d W (basis (loopLast i)) (firstTest j) = (basis (loopLast i) : Chains counts K .A .C) (loopFirst j) ∧
    d W (basis (loopLast i)) (lastTest j) = (basis (loopLast i) : Chains counts K .A .C) (loopLast j) := by
  classical
  rw [d_basis]
  simp [loopFirst, firstTest, lastTest, loopLast, dPath, cost, delta, LinearMap.sum_apply]
  simp [basis, Finsupp.single_apply, ite_and]

theorem top_coeff {a : Chains counts K .A .C} (ha : a ∈ piece counts K .A .C 5 (-3))
    (j : Fin 4) :
    d W a (firstTest j) = a (loopFirst j) ∧ d W a (lastTest j) = a (loopLast j) := by
  unfold piece at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,⟨hw,hd⟩,rfl⟩ := h
    rcases top_cases hw hd with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact first_coeff W i j
    · exact last_coeff W i j
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]
  | smul c a _ ha => simp [ha.1, ha.2]

theorem top_injective : Function.Injective (D K W .A .C 5 2) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let a := (coord K counts .A .C 5 3).symm x
  have hd : d W a.val = 0 := by
    have h : diff W .A .C 5 2 a = 0 := by
      apply (coord K counts .A .C 5 2).injective
      rw [map_zero]
      exact hx
    exact congrArg Subtype.val h
  rw [← (coord K counts .A .C 5 3).apply_symm_apply x]
  change coord K counts .A .C 5 3 a = 0
  funext p
  change a.val p.val = 0
  rcases top_cases p.property.1 p.property.2 with ⟨i,h⟩ | ⟨i,h⟩
  · rw [h, ← (top_coeff W a.property i).1, hd]; rfl
  · rw [h, ← (top_coeff W a.property i).2, hd]; rfl

end TriangularGinzburg.Bad334
