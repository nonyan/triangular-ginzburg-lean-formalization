module
public import TriangularGinzburg.DG.Grading
public import TriangularGinzburg.Mutation.Integral

@[expose] public section
noncomputable section
namespace TriangularGinzburg
open DG DG.Vertex Mutation

variable {q : ArrowCounts} {R : Type*} [CommRing R] {W : Potential q R}
  {u v : Vertex}

theorem DG.weight_degree_bound (p : Path q u v) : 0 ≤ (p.weight : ℤ) + p.degree := by
  induction p with
  | nil => simp [Path.weight, Path.degree]
  | cons g p ih => rw [Path.weight, Path.degree]; omega

theorem GinzburgRegular.weight_two (h : GinzburgRegular W)
    {a : Chains q R u v} (ha : a ∈ piece q R u v 2 (-1)) (hd : d W a = 0) : a = 0 := by
  obtain ⟨b,hb,rfl⟩ := h u v 2 (-1) (by decide) a ha hd
  have hempty : piece q R u v 2 (-1-1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,⟨hw,hn⟩,rfl⟩
    cases p with
    | nil => simp [Path.weight] at hw
    | cons g p =>
      rw [Path.weight] at hw
      rw [Path.degree] at hn
      have := DG.weight_degree_bound p
      omega
  rw [show b = 0 from hempty hb, map_zero]

private theorem injOfPaths {a b c : ℕ} (h : GinzburgRegular W)
    (T : Fin a → Fin b → Fin c → R)
    (p : Fin c → Path q u v) (s : Fin a → Fin b → Chains q R u v)
    (hi : Function.Injective p) (hw : ∀ l, (p l).weight = 2)
    (hn : ∀ l, (p l).degree = -1)
    (hd : ∀ l, d W (basis (p l)) = ∑ i, ∑ j, T i j l • s i j) :
    Function.Injective (flatten T).toLin' := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have coeff (i : Fin a) (j : Fin b) : ∑ l, T i j l * x l = 0 := by
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, flatten] using congrFun hx (i,j)
  have hz : (∑ l, x l • basis (p l) : Chains q R u v) = 0 := by
    apply h.weight_two
    · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (basis_mem _ (hw l) (hn l))
    simp only [map_sum, map_smul, hd, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [smul_smul, mul_comm (x _) _]
    rw [← Finset.sum_smul, coeff, zero_smul]
  funext l
  simpa [basis, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    hi.eq_iff] using DFunLike.congr_fun hz (p l)

theorem GinzburgRegular.injective_z (h : GinzburgRegular W) :
    Function.Injective (flatten W).toLin' := by
  refine injOfPaths h _ (fun l => .cons (.z' l) (.nil C))
    (fun i j => basis (.cons (.x i) (.cons (.y j) (.nil C))))
    (by intro l m e; cases e; rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro l
  simp [dPath, delta, LinearMap.sum_apply]

theorem GinzburgRegular.injective_x (h : GinzburgRegular W) :
    Function.Injective (flatten (fun j k i => W i j k)).toLin' := by
  refine injOfPaths h _ (fun l => .cons (.x' l) (.nil A))
    (fun i j => basis (.cons (.y i) (.cons (.z j) (.nil A))))
    (by intro l m e; cases e; rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro l
  simp [dPath, delta, LinearMap.sum_apply]

theorem GinzburgRegular.injective_y (h : GinzburgRegular W) :
    Function.Injective (flatten (fun k i j => W i j k)).toLin' := by
  refine injOfPaths h _ (fun l => .cons (.y' l) (.nil B))
    (fun i j => basis (.cons (.z i) (.cons (.x j) (.nil B))))
    (by intro l m e; cases e; rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro l
  simp [dPath, delta, LinearMap.sum_apply]

end TriangularGinzburg
