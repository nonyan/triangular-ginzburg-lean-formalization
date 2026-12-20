module

public import TriangularGinzburg.Mutation.Dim
public import TriangularGinzburg.DG.First

/-! Exactness of the left complex at the vertex `B` for a potential with the
correct dimensions and no left socle:
`J(B,w) → J(A,w)^a → J(C,w)^b → J(B,w)`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem

variable {K : Type*} [Field K] {q : ArrowCounts}

theorem mulLR_nil_nil (z : List (OrdArrow q) →₀ K) : mulLR K [] [] z = z := by
  have := congrArg co (ofCoeff_mulLR (K := K) [] [] z)
  simpa [wd_nil] using this

theorem relX_mem (W : Potential q K) (i : Fin q.a) : ∑ j, Y j * vv W i j ∈ Idl W := by
  rw [← ofCoeff_cycDiffX, mem_Idl_ofC]
  exact Submodule.subset_span (Or.inl (Or.inl ⟨i, [], [], (mulLR_nil_nil _).symm⟩))

theorem relY_mem (W : Potential q K) (j : Fin q.b) : ∑ i, vv W i j * X i ∈ Idl W := by
  have : ∑ i, vv W i j * X (K := K) i = ofC (cycDiffY W j) := by
    rw [ofCoeff_cycDiffY]
    simp only [vv, Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_comm
  rw [this, mem_Idl_ofC]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨j, [], [], (mulLR_nil_nil _).symm⟩))

theorem relZ_mem (W : Potential q K) (k : Fin q.c) :
    ∑ i, ∑ j, W i j k • (X (K := K) i * Y j) ∈ Idl W := by
  rw [← ofCoeff_cycDiffZ, mem_Idl_ofC]
  exact Submodule.subset_span (Or.inr ⟨k, [], [], (mulLR_nil_nil _).symm⟩)

/-! ### The three maps -/

/-- `h ↦ (xᵢ h)ᵢ`. -/
def LX : Fr q K →ₗ[K] (Fin q.a → Fr q K) :=
  LinearMap.pi fun i => LinearMap.mulLeft K (X i)

/-- `(pᵢ) ↦ (∑ᵢ vᵢⱼ pᵢ)ⱼ`. -/
def Lal (W : Potential q K) : (Fin q.a → Fr q K) →ₗ[K] (Fin q.b → Fr q K) :=
  LinearMap.pi fun j => ∑ i, (LinearMap.mulLeft K (vv W i j)).comp (LinearMap.proj i)

/-- `(sⱼ) ↦ ∑ⱼ yⱼ sⱼ`. -/
def LY : (Fin q.b → Fr q K) →ₗ[K] Fr q K :=
  ∑ j, (LinearMap.mulLeft K (Y j)).comp (LinearMap.proj j)

@[simp] theorem LX_apply (h : Fr q K) (i : Fin q.a) : LX h i = X i * h := rfl

@[simp] theorem Lal_apply (W : Potential q K) (p : Fin q.a → Fr q K) (j : Fin q.b) :
    Lal W p j = ∑ i, vv W i j * p i := by
  simp [Lal, LinearMap.sum_apply]

@[simp] theorem LY_apply (s : Fin q.b → Fr q K) : LY s = ∑ j, Y j * s j := by
  simp [LY, LinearMap.sum_apply]

section
variable (W : Potential q K) (w : Vertex)

theorem LX_V (n : ℕ) : ∀ x ∈ Vw q K .B w n, LX x ∈ piV q.a (Vw q K .A w (1 + n)) :=
  fun x hx => mem_piV.mpr fun i => mul_mem_Vw (X_mem i) hx

theorem LX_I : ∀ x ∈ Vw q K .B w n, x ∈ Idl W → LX x ∈ piV q.a (Idl W) :=
  fun x _ hx => mem_piV.mpr fun i => Idl_mul_left W _ hx

theorem Lal_V (n : ℕ) :
    ∀ x ∈ piV q.a (Vw q K .A w n), Lal W x ∈ piV q.b (Vw q K .C w (1 + n)) :=
  fun x hx => mem_piV.mpr fun j => by
    rw [Lal_apply]
    exact Submodule.sum_mem _ fun i _ => mul_mem_Vw (vv_mem W i j) (mem_piV.mp hx i)

theorem Lal_I : ∀ x ∈ piV q.a (Vw q K .A w n), x ∈ piV q.a (Idl W) →
    Lal W x ∈ piV q.b (Idl W) :=
  fun x _ hx => mem_piV.mpr fun j => by
    rw [Lal_apply]
    exact Submodule.sum_mem _ fun i _ => Idl_mul_left W _ (mem_piV.mp hx i)

theorem LY_V (n : ℕ) : ∀ x ∈ piV q.b (Vw q K .C w n), LY x ∈ Vw q K .B w (1 + n) :=
  fun x hx => by
    rw [LY_apply]
    exact Submodule.sum_mem _ fun j _ => mul_mem_Vw (Y_mem j) (mem_piV.mp hx j)

theorem LY_I : ∀ x ∈ piV q.b (Vw q K .C w n), x ∈ piV q.b (Idl W) → LY x ∈ Idl W :=
  fun x _ hx => by
    rw [LY_apply]
    exact Submodule.sum_mem _ fun j _ => Idl_mul_left W _ (mem_piV.mp hx j)

theorem LY_Lal (p : Fin q.a → Fr q K) : LY (Lal W p) ∈ Idl W := by
  have : LY (Lal W p) = ∑ i, (∑ j, Y j * vv W i j) * p i := by
    simp only [LY_apply, Lal_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Idl_mul_right W _ (relX_mem W i)

theorem Lal_LX (h : Fr q K) : Lal W (LX h) ∈ piV q.b (Idl W) := by
  refine mem_piV.mpr fun j => ?_
  have : Lal W (LX h) j = (∑ i, vv W i j * X i) * h := by
    simp only [Lal_apply, LX_apply, Finset.sum_mul, mul_assoc]
  rw [this]
  exact Idl_mul_right W _ (relY_mem W j)
end

/-! ### Exactness -/

variable {W : Potential q K}

/-- Exactness of `J(A,w)^a → J(C,w)^b → J(B,w)` in all lengths. -/
theorem leftB_exact_CB (w : Vertex) (n : ℕ) :
    ∀ y ∈ piV q.b (Vw q K .C w (n+1)), LY y ∈ Idl W →
      ∃ x ∈ piV q.a (Vw q K .A w n), y - Lal W x ∈ piV q.b (Idl W) := by
  intro y hy hY
  rw [LY_apply] at hY
  obtain ⟨p, hp, hd⟩ := pres_left W y (fun j => mem_piV.mp hy j) hY
  exact ⟨p, mem_piV.mpr hp, mem_piV.mpr fun j => by rw [Pi.sub_apply, Lal_apply]; exact hd j⟩

theorem LY_surj (w : Vertex) (n : ℕ) :
    ∀ y ∈ Vw q K .B w (n+1), ∃ x ∈ piV q.b (Vw q K .C w n), y - LY x ∈ Idl W := by
  intro y hy
  obtain ⟨e, he⟩ := stripY_reconstruct hy
  refine ⟨fun j => stripY j y, mem_piV.mpr he, ?_⟩
  rw [LY_apply, ← e, sub_self]
  exact Submodule.zero_mem _

theorem vw_eq {u v : Vertex} {m m' : ℕ} (h : m = m') : Vw q K u v m = Vw q K u v m' := by
  subst h; rfl

/-- **J3.** For a potential with the correct dimensions and no left socle, the
left complex at `B` is exact at `J(A,w)`. -/
theorem leftB_exact (hd : CorrectDimensions W) (hn : NLS W) (w : Vertex) (n : ℕ)
    (p : Fin q.a → Fr q K) (hp : ∀ i, p i ∈ Vw q K .A w (n+1))
    (h : ∀ j, ∑ i, vv W i j * p i ∈ Idl W) :
    ∃ x ∈ Vw q K .B w n, ∀ i, p i - X i * x ∈ Idl W := by
  -- the four subquotients
  have eA : Vw q K .A w (1 + n) = Vw q K .A w (n+1) := vw_eq (by omega)
  have eC : Vw q K .C w (1 + (n+1)) = Vw q K .C w (n+2) := vw_eq (by omega)
  have eB : Vw q K .B w (1 + (n+2)) = Vw q K .B w (n+3) := vw_eq (by omega)
  have hV1 := LX_V (K := K) (q := q) w n
  rw [eA] at hV1
  have hV2 := Lal_V W w (n+1)
  rw [eC] at hV2
  have hV3 := LY_V (K := K) (q := q) w (n+2)
  rw [eB] at hV3
  let f := jmap (V := Vw q K .B w n) (I := Idl W) (I' := piV q.a (Idl W)) LX hV1
    (LX_I W w)
  let g := jmap (I := piV q.a (Idl W)) (I' := piV q.b (Idl W)) (Lal W) hV2 (Lal_I W w)
  let hh := jmap (I := piV q.b (Idl W)) (I' := Idl W) LY hV3 (LY_I W w)
  have hf : Function.Injective f := jmap_injective _ _ _ fun x hx hX =>
    hn .B w n x hx fun a ha => by
      cases a with
      | x i => exact mem_piV.mp hX i
      | y j => cases ha
      | z k => cases ha
  have hhs : Function.Surjective hh := jmap_surjective _ _ _ (LY_surj w (n+2))
  have hgh : Function.Exact g hh :=
    jmap_exact _ _ _ _ _ _ (fun x _ => LY_Lal W x) (leftB_exact_CB w (n+1))
  have hgf : g.comp f = 0 := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, hx, rfl⟩ := cl_surjective z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [jmap_cl, jmap_cl, cl_eq_zero]
    exact Lal_LX W x
  have hdim := firstB q w (n+2)
  have d0 := finrank_Jc_H hd .B w n
  have d1 := finrank_Jc_H hd .A w (n+1)
  have d2 := finrank_Jc_H hd .C w (n+2)
  have d3 := finrank_Jc_H hd .B w (n+3)
  have hex := exact_of_finrank f g hh hf hhs hgh hgf (by
    rw [finrank_SQ_pi, finrank_SQ_pi]
    simp only [if_pos (show 1 ≤ n+2 by omega), if_pos (show 2 ≤ n+2 by omega),
      show n+2-1 = n+1 by omega, show n+2-2 = n by omega] at hdim
    change (finrank K (Jc W .A w (n+1)) : ℤ) = _ at d1
    zify
    simp only [Jc] at d0 d1 d2 d3
    rw [d0, d1, d2, show n + 3 = n + 2 + 1 by rfl, d3.trans (by rfl : _ = H q .B w (n+2+1)), hdim]
    ring)
  obtain ⟨x, hx, hx'⟩ := exact_jmap_elem _ _ _ _ _ _ hex p (mem_piV.mpr hp)
    (mem_piV.mpr fun j => by rw [Lal_apply]; exact h j)
  exact ⟨x, hx, fun i => mem_piV.mp hx' i⟩

/-- **J3**, lowest length: `J(A,w)_0^a → J(C,w)^b` is injective. -/
theorem leftB_exact_zero (hd : CorrectDimensions W) (w : Vertex)
    (p : Fin q.a → Fr q K) (hp : ∀ i, p i ∈ Vw q K .A w 0)
    (h : ∀ j, ∑ i, vv W i j * p i ∈ Idl W) : ∀ i, p i ∈ Idl W := by
  have eC : Vw q K .C w (1 + 0) = Vw q K .C w 1 := vw_eq (by omega)
  have eB : Vw q K .B w (1 + 1) = Vw q K .B w 2 := vw_eq (by omega)
  have hV2 := Lal_V W w 0
  rw [eC] at hV2
  have hV3 := LY_V (K := K) (q := q) w 1
  rw [eB] at hV3
  let g := jmap (I := piV q.a (Idl W)) (I' := piV q.b (Idl W)) (Lal W) hV2 (Lal_I W w)
  let hh := jmap (I := piV q.b (Idl W)) (I' := Idl W) LY hV3 (LY_I W w)
  have hhs : Function.Surjective hh := jmap_surjective _ _ _ (LY_surj w 1)
  have hgh : Function.Exact g hh :=
    jmap_exact _ _ _ _ _ _ (fun x _ => LY_Lal W x) (leftB_exact_CB w 0)
  have hdim := firstB q w 1
  have d1 := finrank_Jc_H hd .A w 0
  have d2 := finrank_Jc_H hd .C w 1
  have d3 := finrank_Jc_H hd .B w 2
  have hinj := injective_of_finrank g hh hhs hgh (by
    rw [finrank_SQ_pi, finrank_SQ_pi]
    simp only [if_pos (show 1 ≤ 1 by omega), if_neg (show ¬ 2 ≤ 1 by omega),
      show 1-1 = 0 by omega] at hdim
    zify
    simp only [Jc] at d1 d2 d3
    rw [d1, d2, d3, hdim]
    ring)
  have := injective_jmap_elem _ _ _ hinj p (mem_piV.mpr hp)
    (mem_piV.mpr fun j => by rw [Lal_apply]; exact h j)
  exact fun i => mem_piV.mp this i

end TriangularGinzburg.Mutation
