module

public import TriangularGinzburg.Koszul.Bar
public import TriangularGinzburg.DG.Strip
public import TriangularGinzburg.DG.Finite
public import TriangularGinzburg.DG.Components
public import TriangularGinzburg.Certificate.Rank

/-! The finite multiplication table of `F = E^op` on extended arrows,
the internal bar differential `dInt`, its exact transpose relation with `Koszul.bar`,
and transpose invariance of exactness for finite-dimensional complexes. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path Matrix Module LinearMap
open scoped DG

variable {q : ArrowCounts} {u v w s : Vertex} {K : Type*} [Field K]

/-- Number of arrows in a path (bar homological length). -/
def _root_.TriangularGinzburg.DG.Path.pathLen {q : ArrowCounts} {u v : Vertex} : Path q u v → ℕ
  | .nil _ => 0
  | .cons _ p => p.pathLen + 1

@[simp] theorem pathLen_nil {q : ArrowCounts} (u : Vertex) :
    (Path.nil u : Path q u u).pathLen = 0 := rfl

@[simp] theorem pathLen_cons {q : ArrowCounts} {u v w : Vertex}
    (g : Arrow q u v) (p : Path q v w) :
    (Path.cons g p).pathLen = p.pathLen + 1 := rfl

/-- Alias for `DG.Path.pathLen`. -/
abbrev pathLen {q : ArrowCounts} {u v : Vertex} (p : Path q u v) : ℕ := p.pathLen

theorem pathLen_sub_weight (p : Path q u v) : (p.pathLen : ℤ) - p.weight = p.degree := by
  induction p with
  | nil => simp [DG.Path.pathLen, Path.weight, Path.degree]
  | cons g p ih =>
    simp only [DG.Path.pathLen, Path.weight, Path.degree, Nat.cast_add, Nat.cast_one]
    omega

theorem pathLen_le_weight (p : Path q u v) : p.pathLen ≤ p.weight := by
  have := pathLen_sub_weight p
  have := p.degree_nonpos
  omega

/-- Multiplication structure constants of the positive ideal `J = F_{>0}`
in the basis of extended arrows `Arrow q`. -/
def mulArrow (W : Potential q K) :
    ∀ {u v w : Vertex}, Arrow q u v → Arrow q v w → Arrow q u w → K
  | _, _, _, .x i, .y j, .z' k => W i j k
  | _, _, _, .y j, .z k, .x' i => W i j k
  | _, _, _, .z k, .x i, .y' j => W i j k
  | _, _, _, .x i, .x' i', .t .A => if i = i' then 1 else 0
  | _, _, _, .z' k, .z k', .t .A => if k = k' then 1 else 0
  | _, _, _, .y j, .y' j', .t .B => if j = j' then 1 else 0
  | _, _, _, .x' i, .x i', .t .B => if i = i' then 1 else 0
  | _, _, _, .z k, .z' k', .t .C => if k = k' then 1 else 0
  | _, _, _, .y' j, .y j', .t .C => if j = j' then 1 else 0
  | _, _, _, _, _, _ => 0

theorem mulArrow_weight (W : Potential q K) {g : Arrow q u v} {h : Arrow q v w}
    {f : Arrow q u w} (hne : mulArrow W g h f ≠ 0) :
    f.cost = g.cost + h.cost + 1 := by
  cases g <;> cases h <;> cases f <;> simp [mulArrow, Arrow.cost] at hne ⊢

open Classical in
private theorem left_left_basis_eq (a : Arrow q u v) (b : Arrow q v w) (s : Path q w s')
    (g : Arrow q u v') (h : Arrow q v' w) (p : Path q w s') :
    (left a (left b (basis s : Chains q K w s'))) (.cons g (.cons h p)) =
      if v = v' ∧ HEq a g ∧ HEq b h ∧ s = p then 1 else 0 := by
  rw [left_basis, left_basis, basis, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨rfl, ha, hrest⟩ := Path.cons.inj h1
    cases eq_of_heq ha
    obtain ⟨_, hb, hp⟩ := Path.cons.inj (eq_of_heq hrest)
    cases eq_of_heq hb
    exact (h2 ⟨rfl, HEq.rfl, HEq.rfl, eq_of_heq hp⟩).elim
  · obtain ⟨rfl, ha, hb, rfl⟩ := h2
    cases eq_of_heq ha
    cases eq_of_heq hb
    exact (h1 rfl).elim
  · rfl

private theorem left_left_basis_ne (a : Arrow q u v) (b : Arrow q v w) (s : Path q w s')
    (g : Arrow q u v') (h : Arrow q v' w') (p : Path q w' s') (hne : w ≠ w') :
    (left a (left b (basis s : Chains q K w s'))) (.cons g (.cons h p)) = 0 := by
  rw [left_basis, left_basis, basis, Finsupp.single_eq_of_ne]
  intro heq
  obtain ⟨rfl, _, hrest⟩ := Path.cons.inj heq
  exact hne (Path.cons.inj (eq_of_heq hrest)).1.symm

open Classical in
/-- Exact duality between `split W` and `mulArrow W` when the suffix vertices match. -/
theorem split_basis_cons_cons_eq (W : Potential q K)
    (f : Arrow q u w) (s : Path q w s')
    (g : Arrow q u v) (h : Arrow q v w) (p : Path q w s') :
    split W f (basis s) (.cons g (.cons h p)) =
      if s = p then mulArrow W g h f else 0 := by
  cases f
  case' t => cases u
  all_goals cases g <;> cases h
  all_goals
    simp only [split, delta, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, left_left_basis_eq, mulArrow]
  all_goals
    by_cases hp : s = p <;>
      simp [hp, ite_and, eq_comm]

theorem split_basis_cons_cons_ne (W : Potential q K)
    (f : Arrow q u w) (s : Path q w s')
    (g : Arrow q u v) (h : Arrow q v w') (p : Path q w' s') (hne : w ≠ w') :
    split W f (basis s) (.cons g (.cons h p)) = 0 := by
  cases f
  case' t => cases u
  all_goals
    simp only [split, delta, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, left_left_basis_ne _ _ _ _ _ _ hne,
      smul_zero, Finset.sum_const_zero, add_zero]

/-- Internal bar differential on paths: multiplies adjacent arrows with alternating signs. -/
def dIntPath (W : Potential q K) : ∀ {u v : Vertex}, Path q u v → Chains q K u v
  | _, _, .nil _ => 0
  | _, _, .cons _ (.nil _) => 0
  | _, _, .cons g (.cons h p) =>
      (∑ f : Arrow q _ _, mulArrow W g h f • basis (.cons f p)) -
        left g (dIntPath W (.cons h p))

def dInt (W : Potential q K) : Chains q K u v →ₗ[K] Chains q K u v :=
  Finsupp.linearCombination K (dIntPath W)

@[simp] theorem dInt_basis (W : Potential q K) (p : Path q u v) :
    dInt W (basis p) = dIntPath W p := by
  simp [basis, dInt, Finsupp.linearCombination_single]

private theorem left_nil_zero (g : Arrow q u v) (a : Chains q K v u) :
    left g a (.nil u) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v u) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, left_basis, Finsupp.smul_apply, basis, Finsupp.single_eq_of_ne (by simp),
      smul_zero]

private theorem split_nil (W : Potential q K) (f : Arrow q u v) (s : Path q v u) :
    split W f (basis s) (.nil u) = 0 := by
  cases f
  case' t => cases u
  all_goals
    simp only [split, delta, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, left_nil_zero, smul_zero, Finset.sum_const_zero,
      add_zero]

private theorem left_left_single_zero (a : Arrow q u v) (b : Arrow q v w) (s : Path q w s')
    (g : Arrow q u s') :
    (left a (left b (basis s : Chains q K w s'))) (.cons g (.nil s')) = 0 := by
  rw [left_basis, left_basis, basis, Finsupp.single_eq_of_ne]
  intro h
  have := congrArg pathLen h
  simp [pathLen] at this

private theorem split_single (W : Potential q K) (f : Arrow q u v) (s : Path q v w)
    (g : Arrow q u w) :
    split W f (basis s) (.cons g (.nil w)) = 0 := by
  cases f
  case' t => cases u
  all_goals
    simp only [split, delta, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, left_left_single_zero, smul_zero,
      Finset.sum_const_zero, add_zero]

private theorem barPath_nil_zero (W : Potential q K) (s : Path q u u) :
    barPath W s (.nil u) = 0 := by
  cases s with
  | nil => simp [barPath]
  | cons f s => simp [barPath, split_nil, left_nil_zero]

private theorem barPath_single_zero (W : Potential q K) (s : Path q u v) (g : Arrow q u v) :
    barPath W s (.cons g (.nil v)) = 0 := by
  classical
  cases s with
  | nil => simp [barPath]
  | cons f s =>
    rename_i v'
    simp only [barPath, Finsupp.sub_apply, split_single, zero_sub, neg_eq_zero]
    by_cases he : v' = v ∧ HEq f g
    · obtain ⟨rfl, hfg⟩ := he
      cases eq_of_heq hfg
      rw [show left f (barPath W s) (.cons f (.nil _)) = barPath W s (.nil _) from
        DFunLike.congr_fun (strip_left f _) _]
      exact barPath_nil_zero W s
    · exact DFunLike.congr_fun (strip_disjoint g f (fun h => he ⟨h.1.symm, h.2.symm⟩) _) _

/-- `dInt W` is the exact transpose of `Koszul.bar W` in the path basis. -/
theorem dIntPath_apply (W : Potential q K) (t s : Path q u v) :
    dIntPath W t s = barPath W s t := by
  classical
  induction t with
  | nil =>
    simp only [dIntPath, Finsupp.zero_apply]
    exact (barPath_nil_zero W s).symm
  | cons g t ih =>
    rename_i u₀ v₁ v₀
    cases t with
    | nil =>
      simp only [dIntPath, Finsupp.zero_apply]
      exact (barPath_single_zero W s g).symm
    | cons h p =>
      rename_i v₂
      cases s with
      | nil =>
        simp only [dIntPath, barPath, Finsupp.zero_apply, Finsupp.sub_apply,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, left_nil_zero, sub_zero]
        apply Finset.sum_eq_zero
        intro f _
        simp [basis]
      | cons f s' =>
        rename_i v₃
        simp only [dIntPath, barPath, Finsupp.sub_apply, Finsupp.finsetSum_apply,
          Finsupp.smul_apply]
        congr 1
        · by_cases hv : v₃ = v₂
          · subst hv
            rw [split_basis_cons_cons_eq]
            rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
            · by_cases hsp : s' = p <;> simp [basis, hsp]
            · intro f' _ hf'
              simp [basis, Path.cons.injEq, hf']
          · rw [split_basis_cons_cons_ne W f s' g h p hv]
            apply Finset.sum_eq_zero
            intro f' _
            have hne : Path.cons f' p ≠ Path.cons f s' := by
              intro he; exact hv (Path.cons.inj he).1.symm
            simp [basis, hne]
        · by_cases he : v₁ = v₃ ∧ HEq g f
          · obtain ⟨rfl, hgf⟩ := he
            cases eq_of_heq hgf
            rw [show left g (dIntPath W (.cons h p)) (.cons g s') = dIntPath W (.cons h p) s' from
              DFunLike.congr_fun (strip_left g _) _]
            rw [show left g (barPath W s') (.cons g (.cons h p)) = barPath W s' (.cons h p) from
              DFunLike.congr_fun (strip_left g _) _]
            exact ih s'
          · rw [show left g (dIntPath W (.cons h p)) (.cons f s') = 0 from
              DFunLike.congr_fun (strip_disjoint f g (fun h => he ⟨h.1.symm, h.2.symm⟩) _) _]
            rw [show left f (barPath W s') (.cons g (.cons h p)) = 0 from
              DFunLike.congr_fun (strip_disjoint g f he _) _]

/-- Transpose of an exact sequence of finite matrices over a field is exact. -/
theorem exact_transpose {I₂ I₁ I₀ : Type*} [Fintype I₂] [Fintype I₁] [Fintype I₀]
    [DecidableEq I₂] [DecidableEq I₁] [DecidableEq I₀]
    (M₂ : Matrix I₁ I₂ K) (M₁ : Matrix I₀ I₁ K)
    (h : Function.Exact M₂.toLin' M₁.toLin') :
    Function.Exact M₁ᵀ.toLin' M₂ᵀ.toLin' := by
  have h0 : M₁ * M₂ = 0 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, map_zero]
    apply LinearMap.ext
    intro x
    exact (h (M₂.toLin' x)).mpr ⟨x, rfl⟩
  have h0T : M₂ᵀ * M₁ᵀ = 0 := by
    rw [← Matrix.transpose_mul, h0, Matrix.transpose_zero]
  have hle : LinearMap.range M₁ᵀ.toLin' ≤ LinearMap.ker M₂ᵀ.toLin' := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← Matrix.toLin'_mul_apply, h0T, map_zero, LinearMap.zero_apply]
  have h1 := M₁.toLin'.finrank_range_add_finrank_ker
  have h2 := M₂ᵀ.toLin'.finrank_range_add_finrank_ker
  have hr1 : finrank K (LinearMap.range M₁ᵀ.toLin') = finrank K (LinearMap.range M₁.toLin') :=
    Matrix.rank_transpose M₁
  have hr2 : finrank K (LinearMap.range M₂ᵀ.toLin') = finrank K (LinearMap.ker M₁.toLin') := by
    have htr : finrank K (LinearMap.range M₂ᵀ.toLin') = finrank K (LinearMap.range M₂.toLin') :=
      Matrix.rank_transpose M₂
    rw [htr, h.linearMap_ker_eq]
  rw [LinearMap.exact_iff]
  exact (Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_pi] at h1 h2
    omega)).symm

end TriangularGinzburg.Koszul
