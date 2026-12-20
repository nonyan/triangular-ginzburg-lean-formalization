module

public import TriangularGinzburg.Bad334.Corner

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334
open DG DG.Arrow

abbrev Word := Fin 3 × Fin 3 × Fin 4 × Fin 3 × Fin 3

def xyzxy (i j : Fin 3) (k : Fin 4) (r s : Fin 3) : Path counts .A .C :=
  .cons (x i) (.cons (y j) (.cons (z k) (.cons (x r) (.cons (y s) (.nil .C)))))

def rel₁ (l k : Fin 4) (r s : Fin 3) : Path counts .A .C :=
  .cons (z' l) (.cons (z k) (.cons (x r) (.cons (y s) (.nil .C))))

def rel₂ (i l r s : Fin 3) : Path counts .A .C :=
  .cons (x i) (.cons (x' l) (.cons (x r) (.cons (y s) (.nil .C))))

def rel₃ (i j l s : Fin 3) : Path counts .A .C :=
  .cons (x i) (.cons (y j) (.cons (y' l) (.cons (y s) (.nil .C))))

def rel₄ (i j : Fin 3) (k l : Fin 4) : Path counts .A .C :=
  .cons (x i) (.cons (y j) (.cons (z k) (.cons (z' l) (.nil .C))))

private theorem empty_tail {p : Path counts .C .C} (h : p.weight = 0) : p = .nil .C := by
  cases p with
  | nil => rfl
  | cons => rw [Path.weight] at h; omega

private theorem stepA {m : ℕ} {n : ℤ} {p : Path counts .A .C}
    (hw : p.weight = m+1) (hd : p.degree = n) (hn : -1 ≤ n) :
    (∃ (i : Fin 3) (t : Path counts .B .C), p = .cons (.x i) t ∧
      t.weight = m ∧ t.degree = n) ∨
    (∃ (i : Fin 4) (t : Path counts .C .C), p = .cons (.z' i) t ∧
      t.weight + 1 = m ∧ t.degree = 0 ∧ n = -1) := by
  cases p with
  | cons g p =>
    rw [Path.weight] at hw
    rw [Path.degree] at hd
    have := p.degree_nonpos
    cases g with
    | x i =>
      rw [cost] at hw hd
      exact Or.inl ⟨i, p, rfl, by omega, by omega⟩
    | z' i =>
      rw [cost] at hw hd
      exact Or.inr ⟨i, p, rfl, by omega, by omega, by omega⟩
    | t => rw [cost] at hd; omega

private theorem ordinaryA {m : ℕ} {p : Path counts .A .C}
    (hw : p.weight = m+1) (hd : p.degree = 0) :
    ∃ (i : Fin 3) (t : Path counts .B .C), p = .cons (.x i) t ∧
      t.weight = m ∧ t.degree = 0 := by
  rcases stepA hw hd (by decide) with h | ⟨_, _, _, _, _, h⟩
  · exact h
  · contradiction

private theorem stepB {m : ℕ} {n : ℤ} {p : Path counts .B .C}
    (hw : p.weight = m+1) (hd : p.degree = n) (hn : -1 ≤ n) :
    (∃ (i : Fin 3) (t : Path counts .C .C), p = .cons (.y i) t ∧
      t.weight = m ∧ t.degree = n) ∨
    (∃ (i : Fin 3) (t : Path counts .A .C), p = .cons (.x' i) t ∧
      t.weight + 1 = m ∧ t.degree = 0 ∧ n = -1) := by
  cases p with
  | cons g p =>
    rw [Path.weight] at hw
    rw [Path.degree] at hd
    have := p.degree_nonpos
    cases g with
    | y i =>
      rw [cost] at hw hd
      exact Or.inl ⟨i, p, rfl, by omega, by omega⟩
    | x' i =>
      rw [cost] at hw hd
      exact Or.inr ⟨i, p, rfl, by omega, by omega, by omega⟩
    | t => rw [cost] at hd; omega

private theorem ordinaryB {m : ℕ} {p : Path counts .B .C}
    (hw : p.weight = m+1) (hd : p.degree = 0) :
    ∃ (i : Fin 3) (t : Path counts .C .C), p = .cons (.y i) t ∧
      t.weight = m ∧ t.degree = 0 := by
  rcases stepB hw hd (by decide) with h | ⟨_, _, _, _, _, h⟩
  · exact h
  · contradiction

private theorem stepC {m : ℕ} {n : ℤ} {p : Path counts .C .C}
    (hw : p.weight = m+1) (hd : p.degree = n) (hn : -1 ≤ n) :
    (∃ (i : Fin 4) (t : Path counts .A .C), p = .cons (.z i) t ∧
      t.weight = m ∧ t.degree = n) ∨
    (∃ (i : Fin 3) (t : Path counts .B .C), p = .cons (.y' i) t ∧
      t.weight + 1 = m ∧ t.degree = 0 ∧ n = -1) := by
  cases p with
  | nil => simp [Path.weight] at hw
  | cons g p =>
    rw [Path.weight] at hw
    rw [Path.degree] at hd
    have := p.degree_nonpos
    cases g with
    | z i =>
      rw [cost] at hw hd
      exact Or.inl ⟨i, p, rfl, by omega, by omega⟩
    | y' i =>
      rw [cost] at hw hd
      exact Or.inr ⟨i, p, rfl, by omega, by omega, by omega⟩
    | t => rw [cost] at hd; omega

private theorem ordinaryC {m : ℕ} {p : Path counts .C .C}
    (hw : p.weight = m+1) (hd : p.degree = 0) :
    ∃ (i : Fin 4) (t : Path counts .A .C), p = .cons (.z i) t ∧
      t.weight = m ∧ t.degree = 0 := by
  rcases stepC hw hd (by decide) with h | ⟨_, _, _, _, _, h⟩
  · exact h
  · contradiction

def wordPath : Word → PathIndex counts .A .C 5 0
  | (i,j,k,r,s) => ⟨xyzxy i j k r s, rfl, rfl⟩

theorem word_bijective : Function.Bijective wordPath := by
  constructor
  · rintro ⟨i,j,k,r,s⟩ ⟨i',j',k',r',s'⟩ h
    simp [wordPath, xyzxy] at h ⊢
    exact h
  · rintro ⟨p, hw, hd⟩
    obtain ⟨i,p,rfl,hw,hd⟩ := ordinaryA hw hd
    obtain ⟨j,p,rfl,hw,hd⟩ := ordinaryB hw hd
    obtain ⟨k,p,rfl,hw,hd⟩ := ordinaryC hw hd
    obtain ⟨r,p,rfl,hw,hd⟩ := ordinaryA hw hd
    obtain ⟨s,p,rfl,hw,_⟩ := ordinaryB hw hd
    obtain rfl := empty_tail hw
    exact ⟨(i,j,k,r,s), rfl⟩

def wordEquiv : PathIndex counts .A .C 5 0 ≃ Word :=
  (Equiv.ofBijective wordPath word_bijective).symm

@[simp] theorem wordEquiv_wordPath (t : Word) : wordEquiv (wordPath t) = t :=
  (Equiv.ofBijective wordPath word_bijective).symm_apply_apply t

theorem relation_cases {P : Path counts .A .C → Prop}
    (h₁ : ∀ l k r s, P (rel₁ l k r s)) (h₂ : ∀ i l r s, P (rel₂ i l r s))
    (h₃ : ∀ i j l s, P (rel₃ i j l s)) (h₄ : ∀ i j k l, P (rel₄ i j k l))
    {p : Path counts .A .C} (hw : p.weight = 5) (hd : p.degree = -1) : P p := by
  rcases stepA hw hd le_rfl with ⟨i,p,rfl,hw,hd⟩ | ⟨l,p,rfl,hw,hd,_⟩
  · rcases stepB hw hd le_rfl with ⟨j,p,rfl,hw,hd⟩ | ⟨l,p,rfl,hw,hd,_⟩
    · rcases stepC hw hd le_rfl with ⟨k,p,rfl,hw,hd⟩ | ⟨l,p,rfl,hw,hd,_⟩
      · rcases stepA hw hd le_rfl with ⟨r,p,rfl,hw,hd⟩ | ⟨l,p,rfl,hw,_,_⟩
        · rcases stepB hw hd le_rfl with ⟨s,p,_,hw,hd⟩ | ⟨_,_,_,hw,_,_⟩
          · rw [empty_tail hw] at hd
            contradiction
          · omega
        · rw [empty_tail (by omega : p.weight = 0)]
          exact h₄ i j k l
      · obtain ⟨s,p,rfl,hw,_⟩ := ordinaryB (Nat.succ.inj hw) hd
        rw [empty_tail hw]
        exact h₃ i j l s
    · obtain ⟨r,p,rfl,hw,hd⟩ := ordinaryA (Nat.succ.inj hw) hd
      obtain ⟨s,p,rfl,hw,_⟩ := ordinaryB hw hd
      rw [empty_tail hw]
      exact h₂ i l r s
  · obtain ⟨k,p,rfl,hw,hd⟩ := ordinaryC (Nat.succ.inj hw) hd
    obtain ⟨r,p,rfl,hw,hd⟩ := ordinaryA hw hd
    obtain ⟨s,p,rfl,hw,_⟩ := ordinaryB hw hd
    rw [empty_tail hw]
    exact h₁ l k r s

variable {K : Type*} [CommRing K] (W : Potential counts K)

theorem d_rel₁ (l k : Fin 4) (r s : Fin 3) :
    d W (basis (rel₁ l k r s)) =
      ∑ i, ∑ j, W i j l • basis (xyzxy i j k r s) := by
  simp [rel₁, xyzxy, dPath, delta, LinearMap.sum_apply]

theorem d_rel₂ (i l r s : Fin 3) :
    d W (basis (rel₂ i l r s)) =
      ∑ j, ∑ k, W l j k • basis (xyzxy i j k r s) := by
  simp [rel₂, xyzxy, dPath, delta, LinearMap.sum_apply, cost]

theorem d_rel₃ (i j l s : Fin 3) :
    d W (basis (rel₃ i j l s)) =
      ∑ k, ∑ r, W r l k • basis (xyzxy i j k r s) := by
  simp [rel₃, xyzxy, dPath, delta, LinearMap.sum_apply, cost]

theorem d_rel₄ (i j : Fin 3) (k l : Fin 4) :
    d W (basis (rel₄ i j k l)) =
      ∑ r, ∑ s, W r s l • basis (xyzxy i j k r s) := by
  simp [rel₄, xyzxy, dPath, delta, LinearMap.sum_apply, cost]

/-- Four families of contraction identities suffice to vanish on all boundaries. -/
theorem kills_boundaries (F : Chains counts K .A .C →ₗ[K] K)
    (h₁ : ∀ (l k : Fin 4) (r s : Fin 3),
      ∑ i, ∑ j, W i j l * F (basis (xyzxy i j k r s)) = 0)
    (h₂ : ∀ (i l r s : Fin 3),
      ∑ j, ∑ k, W l j k * F (basis (xyzxy i j k r s)) = 0)
    (h₃ : ∀ (i j l s : Fin 3),
      ∑ k, ∑ r, W r l k * F (basis (xyzxy i j k r s)) = 0)
    (h₄ : ∀ (i j : Fin 3) (k l : Fin 4),
      ∑ r, ∑ s, W r s l * F (basis (xyzxy i j k r s)) = 0)
    {a : Chains counts K .A .C} (ha : a ∈ piece counts K .A .C 5 (-1)) :
    F (d W a) = 0 := by
  refine on_piece (F.comp (d W)) ⊥ ?_ ha
  intro p hw hd
  change F (d W (basis p)) = 0
  refine relation_cases (P := fun p => F (d W (basis p)) = 0) ?_ ?_ ?_ ?_ hw hd
  · intros; simp only [d_rel₁, map_sum, map_smul, smul_eq_mul, h₁]
  · intros; simp only [d_rel₂, map_sum, map_smul, smul_eq_mul, h₂]
  · intros; simp only [d_rel₃, map_sum, map_smul, smul_eq_mul, h₃]
  · intros; simp only [d_rel₄, map_sum, map_smul, smul_eq_mul, h₄]

end TriangularGinzburg.Bad334
