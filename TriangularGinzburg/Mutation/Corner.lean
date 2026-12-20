module

public import TriangularGinzburg.Mutation.LeftB
public import TriangularGinzburg.Mutation.Coordinates

/-! The corner map of the mutation.  Words between the vertices `A` and `C`
are sequences of blocks `xᵢyⱼ` and `z_k`.  The map `Φ` reverses the block
sequence and replaces `xᵢyⱼ ↦ wᵢⱼ = ∑ₗ Uᵢⱼₗ Zₗ`, `z_k ↦ ∑ P_{k,ij} XᵢYⱼ`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem
open scoped Matrix

/-! ### Block words -/

section Blocks
variable {q : ArrowCounts}

/-- Words made of blocks `z` and `xy`. -/
inductive Blk : List (OrdArrow q) → Prop
  | nil : Blk []
  | z (k : Fin q.c) (t : List (OrdArrow q)) : Blk t → Blk (.z k :: t)
  | xy (i : Fin q.a) (j : Fin q.b) (t : List (OrdArrow q)) : Blk t → Blk (.x i :: .y j :: t)

theorem blk_of_valid : ∀ (w : List (OrdArrow q)) {u v : Vertex}, ValidWord q u v w →
    u ≠ .B → v ≠ .B → Blk w
  | [], _, _, _, _, _ => .nil
  | .z k :: t, _, _, h, _, hv => .z k t (blk_of_valid t h.2 (by simp [OrdArrow.tgt]) hv)
  | [.x _], _, _, h, _, hv => absurd h.2.symm (by simpa [OrdArrow.tgt] using hv)
  | .x i :: e :: t, _, _, h, _, hv => by
      cases e with
      | y j => exact .xy i j t (blk_of_valid t h.2.2 (by simp [OrdArrow.tgt]) hv)
      | x _ => exact absurd h.2.1 (by simp [OrdArrow.src, OrdArrow.tgt])
      | z _ => exact absurd h.2.1 (by simp [OrdArrow.src, OrdArrow.tgt])
  | .y _ :: _, _, _, h, hu, _ => absurd h.1 (by simpa [OrdArrow.src, eq_comm] using hu)

theorem valid_toB {u : Vertex} {p : List (OrdArrow q)} (h : ValidWord q u .B p) (hu : u ≠ .B) :
    ∃ p' i, p = p' ++ [.x i] ∧ ValidWord q u .A p' := by
  rcases List.eq_nil_or_concat' p with rfl | ⟨p', e, rfl⟩
  · exact absurd h hu
  · obtain ⟨s, h1, h2⟩ := validWord_append_iff.mp h
    cases e with
    | x i =>
      have : s = .A := h2.1.symm
      subst this
      exact ⟨p', i, rfl, h1⟩
    | y _ => exact absurd h2.2 (by simp [ValidWord, OrdArrow.tgt])
    | z _ => exact absurd h2.2 (by simp [ValidWord, OrdArrow.tgt])

theorem valid_fromB {v : Vertex} {s : List (OrdArrow q)} (h : ValidWord q .B v s) (hv : v ≠ .B) :
    ∃ j s', s = .y j :: s' ∧ ValidWord q .C v s' := by
  rcases s with _ | ⟨e, s'⟩
  · exact absurd h.symm hv
  · cases e with
    | y j => exact ⟨j, s', rfl, h.2⟩
    | x _ => exact absurd h.1 (by simp [OrdArrow.src])
    | z _ => exact absurd h.1 (by simp [OrdArrow.src])

/-- Length after the block substitution. -/
def bl : List (OrdArrow q) → ℕ
  | [] => 0
  | .z _ :: t => bl t + 2
  | .x _ :: t => match t with
    | .y _ :: t' => bl t' + 1
    | _ => 0
  | .y _ :: _ => 0

/-- Length change of the corner map. -/
def dl : Vertex → Vertex → ℤ
  | .C, .A => 1
  | .A, .C => -1
  | _, _ => 0

theorem cl_len {w : List (OrdArrow q)} (hb : Blk w) :
    ∀ {u v : Vertex}, ValidWord q u v w → u ≠ .B → v ≠ .B →
      (bl w : ℤ) = w.length + dl u v := by
  induction hb with
  | nil =>
    intro u v h hu _
    cases h; cases u <;> simp_all [bl, dl]
  | z k t _ ih =>
    intro u v h hu hv
    have e := ih h.2 (by simp [OrdArrow.tgt]) hv
    have hu' : u = .C := h.1.symm
    subst hu'
    simp only [bl, List.length_cons, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, e]
    cases v <;> simp_all [dl, OrdArrow.tgt] <;> omega
  | xy i j t _ ih =>
    intro u v h hu hv
    have e := ih h.2.2 (by simp [OrdArrow.tgt]) hv
    have hu' : u = .A := h.1.symm
    subst hu'
    simp only [bl, List.length_cons, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, e]
    cases v <;> simp_all [dl, OrdArrow.tgt] <;> omega

/-- Valid words between the vertices `A` and `C`. -/
def CV (w : List (OrdArrow q)) : Prop := ∃ u v, u ≠ .B ∧ v ≠ .B ∧ ValidWord q u v w

end Blocks

/-! ### The map -/

variable {a b c d : ℕ} {K : Type*} [Field K]

/-- Image of `z_k`. -/
def zImg (P : Matrix (Fin c) (Fin a × Fin b) K) (k : Fin c) : Fr ⟨a, b, d⟩ K :=
  ∑ ij : Fin a × Fin b, P k ij • (X ij.1 * Y ij.2)

/-- Block substitution on words. -/
def phiW (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K) :
    List (OrdArrow ⟨a, b, c⟩) → Fr ⟨a, b, d⟩ K
  | [] => 1
  | .z k :: t => phiW U P t * zImg P k
  | .x i :: t => match t with
    | .y j :: t' => phiW U P t' * vv U i j
    | _ => 0
  | .y _ :: _ => 0

open Classical in
/-- Block substitution, zero away from the corner. -/
def phiC (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K)
    (w : List (OrdArrow ⟨a, b, c⟩)) : Fr ⟨a, b, d⟩ K :=
  if CV w then phiW U P w else 0

/-- The corner map. -/
def Phi (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K) :
    Fr ⟨a, b, c⟩ K →ₗ[K] Fr ⟨a, b, d⟩ K :=
  (Finsupp.linearCombination K (phiC U P)).comp co

variable (U : Potential ⟨a, b, d⟩ K) (P : Matrix (Fin c) (Fin a × Fin b) K)

theorem Phi_wd (w : List (OrdArrow ⟨a, b, c⟩)) : Phi U P (wd w) = phiC U P w := by
  simp [Phi, co_wd, Finsupp.linearCombination_single]

theorem phiC_of_CV {w : List (OrdArrow ⟨a, b, c⟩)} (h : CV w) : phiC U P w = phiW U P w := by
  simp [phiC, h]

theorem phiC_of_not_CV {w : List (OrdArrow ⟨a, b, c⟩)} (h : ¬ CV w) : phiC U P w = 0 := by
  simp [phiC, h]

theorem phiW_append {p : List (OrdArrow ⟨a, b, c⟩)} (hp : Blk p) (r : List (OrdArrow ⟨a, b, c⟩)) :
    phiW U P (p ++ r) = phiW U P r * phiW U P p := by
  induction hp with
  | nil => simp [phiW]
  | z k t _ ih => simp only [List.cons_append, phiW, ih, mul_assoc]
  | xy i j t _ ih => simp only [List.cons_append, phiW, ih, mul_assoc]

theorem zImg_mem (k : Fin c) : zImg (d := d) (K := K) P k ∈ Vw ⟨a, b, d⟩ K .A .C 2 := by
  refine Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ ?_
  have h1 := X_mem (q := ⟨a, b, d⟩) (K := K) ij.1
  have h2 := Y_mem (q := ⟨a, b, d⟩) (K := K) ij.2
  exact mul_mem_Vw h1 h2

theorem one_mem_Vw (u : Vertex) {q : ArrowCounts} : (1 : Fr q K) ∈ Vw q K u u 0 :=
  wd_mem_Vw (K := K) (u := u) (v := u) (w := []) rfl

theorem phiW_mem {w : List (OrdArrow ⟨a, b, c⟩)} (hb : Blk w) :
    ∀ {u v : Vertex}, ValidWord _ u v w → phiW U P w ∈ Vw ⟨a, b, d⟩ K v u (bl w) := by
  induction hb with
  | nil => intro u v h; cases h; exact one_mem_Vw u
  | z k t _ ih =>
    intro u v h
    have hu : u = .C := h.1.symm
    subst hu
    exact mul_mem_Vw (ih h.2) (zImg_mem P k)
  | xy i j t _ ih =>
    intro u v h
    have hu : u = .A := h.1.symm
    subst hu
    exact mul_mem_Vw (ih h.2.2) (vv_mem U i j)

theorem Phi_mem {u v : Vertex} (hu : u ≠ .B) (hv : v ≠ .B) {m m' : ℕ}
    (hm : (m' : ℤ) = m + dl u v) {x : Fr ⟨a, b, c⟩ K} (hx : x ∈ Vw _ K u v m) :
    Phi U P x ∈ Vw ⟨a, b, d⟩ K v u m' := by
  rw [Vw_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, ⟨hw, hl⟩, rfl⟩ := hy
    have hb := blk_of_valid w hw hu hv
    rw [Phi_wd, phiC_of_CV U P ⟨u, v, hu, hv, hw⟩]
    have e := cl_len hb hw hu hv
    have : bl w = m' := by omega
    rw [← this]
    exact phiW_mem U P hb hw
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem Phi_mul {u s v : Vertex} (hu : u ≠ .B) (hs : s ≠ .B) (hv : v ≠ .B) {m₁ m₂ : ℕ}
    {x y : Fr ⟨a, b, c⟩ K} (hx : x ∈ Vw _ K u s m₁) (hy : y ∈ Vw _ K s v m₂) :
    Phi U P (x * y) = Phi U P y * Phi U P x := by
  rw [Vw_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x' hx' =>
    obtain ⟨w₁, ⟨hw₁, -⟩, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨w₂, ⟨hw₂, -⟩, rfl⟩ := hy'
      rw [← wd_append, Phi_wd, Phi_wd, Phi_wd,
        phiC_of_CV U P ⟨u, v, hu, hv, validWord_append hw₁ hw₂⟩,
        phiC_of_CV U P ⟨u, s, hu, hs, hw₁⟩, phiC_of_CV U P ⟨s, v, hs, hv, hw₂⟩,
        phiW_append U P (blk_of_valid w₁ hw₁ hu hs)]
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, add_mul]
    | smul r y _ h => rw [mul_smul_comm, map_smul, map_smul, h, smul_mul_assoc]
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, mul_add]
  | smul r x _ h => rw [smul_mul_assoc, map_smul, map_smul, h, mul_smul_comm]

/-! ### Coordinate identities -/

/-- `∂_{Z_l} U`. -/
def DZ (l : Fin d) : Fr ⟨a, b, d⟩ K :=
  ∑ ij : Fin a × Fin b, U ij.1 ij.2 l • (X ij.1 * Y ij.2)

theorem DZ_mem (l : Fin d) : DZ U l ∈ Idl U := by
  rw [DZ, Fintype.sum_prod_type]
  exact relZ_mem U l

variable {W : Potential ⟨a, b, c⟩ K} {S : Matrix (Fin a × Fin b) (Fin d) K}

theorem KL (h : Coordinates (flatten W) P (flatten U)ᵀ S) (i : Fin a) (j : Fin b) :
    ∑ k, W i j k • zImg (d := d) P k = X i * Y j - ∑ l, S (i, j) l • DZ U l := by
  have E : ∀ ab : Fin a × Fin b, ∑ k, W i j k * P k ab =
      (if (i, j) = ab then 1 else 0) - ∑ l, S (i, j) l * U ab.1 ab.2 l := by
    intro ab
    have := congrFun (congrFun h.2.2.2.2 (i, j)) ab
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, flatten, Matrix.of_apply,
      Matrix.transpose_apply] at this
    rw [← this]; ring
  have lhs : ∑ k, W i j k • zImg (d := d) P k =
      ∑ ab : Fin a × Fin b, (∑ k, W i j k * P k ab) • (X ab.1 * Y ab.2) := by
    simp only [zImg, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [lhs]
  simp_rw [E]
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, DZ, Finset.smul_sum, smul_smul, Finset.sum_smul]
  congr 1
  exact Finset.sum_comm

theorem MZ (h : Coordinates (flatten W) P (flatten U)ᵀ S) (k : Fin c) :
    ∑ i, ∑ j, W i j k • vv U i j = 0 := by
  have E : ∀ l, ∑ i, ∑ j, W i j k * U i j l = 0 := by
    intro l
    have := congrFun (congrFun h.2.2.1 l) k
    simp only [Matrix.mul_apply, flatten, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Fintype.sum_prod_type] at this
    rw [← this]
    simp only [mul_comm]
  simp only [vv, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.sum_smul, E, zero_smul, Finset.sum_const_zero]

theorem MX (h : Coordinates (flatten W) P (flatten U)ᵀ S) (i i' : Fin a) :
    ∑ j, ∑ k, W i j k • (zImg (d := d) P k * vv U i' j) ∈ Idl U := by
  have e1 : ∑ j, ∑ k, W i j k • (zImg (d := d) P k * vv U i' j) =
      ∑ j, (∑ k, W i j k • zImg (d := d) P k) * vv U i' j := by
    simp only [Finset.sum_mul, smul_mul_assoc]
  rw [e1]
  simp_rw [KL U P h]
  have e2 : ∑ j, (X i * Y j - ∑ l, S (i, j) l • DZ U l) * vv U i' j =
      X i * ∑ j, Y j * vv U i' j - ∑ j, (∑ l, S (i, j) l • DZ U l) * vv U i' j := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [e2]
  refine Submodule.sub_mem _ (Idl_mul_left _ _ (relX_mem U i')) (Submodule.sum_mem _ fun j _ => ?_)
  refine Idl_mul_right _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (DZ_mem U l))

theorem MY (h : Coordinates (flatten W) P (flatten U)ᵀ S) (j j' : Fin b) :
    ∑ k, ∑ i, W i j k • (vv U i j' * zImg (d := d) P k) ∈ Idl U := by
  have e1 : ∑ k, ∑ i, W i j k • (vv U i j' * zImg (d := d) P k) =
      ∑ i, vv U i j' * (∑ k, W i j k • zImg (d := d) P k) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_smul_comm]
  rw [e1]
  simp_rw [KL U P h]
  have e2 : ∑ i, vv U i j' * (X i * Y j - ∑ l, S (i, j) l • DZ U l) =
      (∑ i, vv U i j' * X i) * Y j - ∑ i, vv U i j' * ∑ l, S (i, j) l • DZ U l := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [e2]
  refine Submodule.sub_mem _ (Idl_mul_right _ _ (relY_mem U j')) (Submodule.sum_mem _ fun i _ => ?_)
  refine Idl_mul_left _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (DZ_mem U l))

/-- Three-letter words in the middle of a word. -/
theorem valid_mid {q : ArrowCounts} {u v : Vertex} {p t s : List (OrdArrow q)}
    (h : ValidWord q u v (p ++ t ++ s)) :
    ∃ s₀ s₁, ValidWord q u s₀ p ∧ ValidWord q s₀ s₁ t ∧ ValidWord q s₁ v s := by
  obtain ⟨s₁, h1, h2⟩ := validWord_append_iff.mp h
  obtain ⟨s₀, h0, h3⟩ := validWord_append_iff.mp h1
  exact ⟨s₀, s₁, h0, h3, h2⟩

/-- **The corner map respects the Jacobian ideals.** -/
theorem Phi_Idl (h : Coordinates (flatten W) P (flatten U)ᵀ S) {x : Fr ⟨a, b, c⟩ K}
    (hx : x ∈ Idl W) : Phi U P x ∈ Idl U := by
  rw [mem_Idl] at hx
  change Finsupp.linearCombination K (phiC U P) (co x) ∈ Idl U
  generalize co x = z at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩
    · -- `∂_{x_i} W`
      simp only [cycDiffX, map_sum, map_smul, mulLR_single, Finsupp.linearCombination_single,
        one_smul]
      by_cases hc : ∃ u v, u ≠ .B ∧ v ≠ .B ∧ ValidWord _ u .B p ∧ ValidWord _ .A v s
      · obtain ⟨u, v, hu, hv, hp, hs⟩ := hc
        obtain ⟨p', i', rfl, hp'⟩ := valid_toB hp hu
        have e : ∀ j k, phiC U P (p' ++ [.x i'] ++ [.y j, .z k] ++ s) =
            phiW U P s * (zImg (d := d) P k * vv U i' j) * phiW U P p' := by
          intro j k
          have hw : ValidWord _ u v (p' ++ [.x i'] ++ [.y j, .z k] ++ s) :=
            validWord_append (validWord_append (validWord_append hp' ⟨rfl, rfl⟩)
              ⟨rfl, rfl, rfl⟩) hs
          rw [phiC_of_CV U P ⟨u, v, hu, hv, hw⟩,
            show p' ++ [.x i'] ++ [.y j, .z k] ++ s = p' ++ (.x i' :: .y j :: .z k :: s) by simp,
            phiW_append U P (blk_of_valid p' hp' hu (by simp))]
          simp only [phiW, mul_assoc]
        simp_rw [e]
        have e2 : ∑ j, ∑ k, W i j k • (phiW U P s * (zImg (d := d) P k * vv U i' j) *
            phiW U P p') = phiW U P s * (∑ j, ∑ k, W i j k • (zImg (d := d) P k * vv U i' j)) *
            phiW U P p' := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        rw [e2]
        exact Idl_mul_right _ _ (Idl_mul_left _ _ (MX U P h i i'))
      · have hn : ∀ j k, ¬ CV (p ++ [.y j, .z k] ++ s) := by
          rintro j k ⟨u, v, hu, hv, hw⟩
          obtain ⟨s₀, s₁, h0, h3, h2⟩ := valid_mid hw
          obtain ⟨rfl, -, rfl⟩ := h3
          exact hc ⟨u, v, hu, hv, h0, h2⟩
        simp only [phiC_of_not_CV U P (hn _ _), smul_zero, Finset.sum_const_zero]
        exact Submodule.zero_mem _
    · -- `∂_{y_j} W`
      simp only [cycDiffY, map_sum, map_smul, mulLR_single, Finsupp.linearCombination_single,
        one_smul]
      by_cases hc : ∃ u v, u ≠ .B ∧ v ≠ .B ∧ ValidWord _ u .C p ∧ ValidWord _ .B v s
      · obtain ⟨u, v, hu, hv, hp, hs⟩ := hc
        obtain ⟨j', s', rfl, hs'⟩ := valid_fromB hs hv
        have e : ∀ k i, phiC U P (p ++ [.z k, .x i] ++ (.y j' :: s')) =
            phiW U P s' * (vv U i j' * zImg (d := d) P k) * phiW U P p := by
          intro k i
          have hw : ValidWord _ u v (p ++ [.z k, .x i] ++ (.y j' :: s')) :=
            validWord_append (validWord_append hp ⟨rfl, rfl, rfl⟩) ⟨rfl, hs'⟩
          rw [phiC_of_CV U P ⟨u, v, hu, hv, hw⟩,
            show p ++ [.z k, .x i] ++ (.y j' :: s') = p ++ (.z k :: .x i :: .y j' :: s') by simp,
            phiW_append U P (blk_of_valid p hp hu (by simp))]
          simp only [phiW, mul_assoc]
        simp_rw [e]
        have e2 : ∑ k, ∑ i, W i j k • (phiW U P s' * (vv U i j' * zImg (d := d) P k) *
            phiW U P p) = phiW U P s' * (∑ k, ∑ i, W i j k • (vv U i j' * zImg (d := d) P k)) *
            phiW U P p := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        rw [e2]
        exact Idl_mul_right _ _ (Idl_mul_left _ _ (MY U P h j j'))
      · have hn : ∀ k i, ¬ CV (p ++ [.z k, .x i] ++ s) := by
          rintro k i ⟨u, v, hu, hv, hw⟩
          obtain ⟨s₀, s₁, h0, h3, h2⟩ := valid_mid hw
          obtain ⟨rfl, -, rfl⟩ := h3
          exact hc ⟨u, v, hu, hv, h0, h2⟩
        simp only [phiC_of_not_CV U P (hn _ _), smul_zero, Finset.sum_const_zero]
        exact Submodule.zero_mem _
    · -- `∂_{z_k} W`
      simp only [cycDiffZ, map_sum, map_smul, mulLR_single, Finsupp.linearCombination_single,
        one_smul]
      by_cases hc : ∃ u v, u ≠ .B ∧ v ≠ .B ∧ ValidWord _ u .A p ∧ ValidWord _ .C v s
      · obtain ⟨u, v, hu, hv, hp, hs⟩ := hc
        have e : ∀ i j, phiC U P (p ++ [.x i, .y j] ++ s) =
            phiW U P s * vv U i j * phiW U P p := by
          intro i j
          have hw : ValidWord _ u v (p ++ [.x i, .y j] ++ s) :=
            validWord_append (validWord_append hp ⟨rfl, rfl, rfl⟩) hs
          rw [phiC_of_CV U P ⟨u, v, hu, hv, hw⟩,
            show p ++ [.x i, .y j] ++ s = p ++ (.x i :: .y j :: s) by simp,
            phiW_append U P (blk_of_valid p hp hu (by simp))]
          simp only [phiW]
        simp_rw [e]
        have e2 : ∑ i, ∑ j, W i j k • (phiW U P s * vv U i j * phiW U P p) =
            phiW U P s * (∑ i, ∑ j, W i j k • vv U i j) * phiW U P p := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        rw [e2, MZ U P h k, mul_zero, zero_mul]
        exact Submodule.zero_mem _
      · have hn : ∀ i j, ¬ CV (p ++ [.x i, .y j] ++ s) := by
          rintro i j ⟨u, v, hu, hv, hw⟩
          obtain ⟨s₀, s₁, h0, h3, h2⟩ := valid_mid hw
          obtain ⟨rfl, -, rfl⟩ := h3
          exact hc ⟨u, v, hu, hv, h0, h2⟩
        simp only [phiC_of_not_CV U P (hn _ _), smul_zero, Finset.sum_const_zero]
        exact Submodule.zero_mem _
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-! ### The inverse -/

theorem coord_symm (h : Coordinates (flatten W) P (flatten U)ᵀ S) :
    Coordinates (flatten U) Sᵀ (flatten W)ᵀ Pᵀ := by
  simpa using h.reverse

theorem XY_wd {q : ArrowCounts} (i : Fin q.a) (j : Fin q.b) :
    X (K := K) i * Y j = wd [.x i, .y j] := by
  rw [← wd_append]; rfl

theorem Phi_XY (i : Fin a) (j : Fin b) :
    Phi U P (X (q := ⟨a, b, c⟩) (K := K) i * Y j) = vv U i j := by
  rw [XY_wd, Phi_wd, phiC_of_CV U P (w := [.x i, .y j]) ⟨.A, .C, by simp, by simp, ⟨rfl, rfl, rfl⟩⟩]
  simp [phiW]

theorem Phi_Z (k : Fin c) : Phi U P (Z (q := ⟨a, b, c⟩) (K := K) k) = zImg P k := by
  rw [Phi_wd, phiC_of_CV U P (w := [.z k]) ⟨.C, .A, by simp, by simp, ⟨rfl, rfl⟩⟩]
  simp [phiW]

theorem Phi_one : Phi U P (1 : Fr ⟨a, b, c⟩ K) = 1 := by
  rw [← wd_nil, Phi_wd, phiC_of_CV U P (w := []) ⟨.A, .A, by simp, by simp, rfl⟩]
  rfl

theorem Psi_zImg (h : Coordinates (flatten W) P (flatten U)ᵀ S) (k : Fin c) :
    Phi W Sᵀ (zImg (d := d) P k) = Z k := by
  have E : ∀ k', ∑ ab : Fin a × Fin b, P k ab * W ab.1 ab.2 k' = if k = k' then 1 else 0 := by
    intro k'
    have := congrFun (congrFun h.1 k) k'
    simpa [Matrix.mul_apply, flatten, Matrix.one_apply] using this
  simp only [zImg, map_sum, map_smul, Phi_XY, vv, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, E, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem Psi_vv (h : Coordinates (flatten W) P (flatten U)ᵀ S) (i : Fin a) (j : Fin b) :
    Phi W Sᵀ (vv U i j) = X i * Y j - ∑ k, Pᵀ (i, j) k • DZ W k := by
  have := KL W Sᵀ (coord_symm U P h) i j
  rw [← this]
  simp only [vv, map_sum, map_smul, Phi_Z]

/-- `Ψ Φ ≡ 1` on corner words. -/
theorem PsiPhi_word (h : Coordinates (flatten W) P (flatten U)ᵀ S)
    {w : List (OrdArrow ⟨a, b, c⟩)} (hb : Blk w) :
    ∀ {u v : Vertex}, ValidWord _ u v w → u ≠ .B → v ≠ .B →
      Phi W Sᵀ (phiW U P w) - wd w ∈ Idl W := by
  induction hb with
  | nil =>
    intro u v _ _ _
    rw [show phiW U P [] = 1 from rfl, Phi_one, wd_nil, sub_self]
    exact Submodule.zero_mem _
  | z k t _ ih =>
    intro u v hw hu hv
    have ht := ih hw.2 (by simp [OrdArrow.tgt]) hv
    have hm := phiW_mem U P (by assumption) hw.2
    rw [show phiW U P (.z k :: t) = phiW U P t * zImg P k from rfl,
      Phi_mul W Sᵀ hv (by simp [OrdArrow.tgt]) (by simp) hm (zImg_mem P k), Psi_zImg U P h,
      show wd (.z k :: t) = Z (K := K) k * wd t from (wd_append [.z k] t), ← mul_sub]
    exact Idl_mul_left _ _ ht
  | xy i j t _ ih =>
    intro u v hw hu hv
    have ht := ih hw.2.2 (by simp [OrdArrow.tgt]) hv
    have hm := phiW_mem U P (by assumption) hw.2.2
    rw [show phiW U P (.x i :: .y j :: t) = phiW U P t * vv U i j from rfl,
      Phi_mul W Sᵀ hv (by simp [OrdArrow.tgt]) (by simp) hm (vv_mem U i j), Psi_vv U P h,
      show wd (.x i :: .y j :: t) = X (K := K) i * Y j * wd t by
        rw [XY_wd, ← wd_append]; rfl]
    have : (X i * Y j - ∑ k, Pᵀ (i, j) k • DZ W k) * Phi W Sᵀ (phiW U P t) - X i * Y j * wd t =
        X i * Y j * (Phi W Sᵀ (phiW U P t) - wd t) -
          (∑ k, Pᵀ (i, j) k • DZ W k) * Phi W Sᵀ (phiW U P t) := by
      rw [sub_mul, mul_sub]; abel
    rw [this]
    exact Submodule.sub_mem _ (Idl_mul_left _ _ ht)
      (Idl_mul_right _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (DZ_mem W k)))

theorem PsiPhi (h : Coordinates (flatten W) P (flatten U)ᵀ S) {u v : Vertex} (hu : u ≠ .B)
    (hv : v ≠ .B) {m : ℕ} {x : Fr ⟨a, b, c⟩ K} (hx : x ∈ Vw _ K u v m) :
    Phi W Sᵀ (Phi U P x) - x ∈ Idl W := by
  rw [Vw_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hy
    rw [Phi_wd, phiC_of_CV U P ⟨u, v, hu, hv, hw⟩]
    exact PsiPhi_word U P h (blk_of_valid w hw hu hv) hw hu hv
  | zero => simp only [map_zero, sub_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hx

theorem dl_symm {u v : Vertex} (hu : u ≠ .B) (hv : v ≠ .B) : dl u v + dl v u = 0 := by
  cases u <;> cases v <;> simp_all [dl]

/-- **Corner dimensions.** -/
theorem corner_finrank (h : Coordinates (flatten W) P (flatten U)ᵀ S) {u v : Vertex}
    (hu : u ≠ .B) (hv : v ≠ .B) {m m' : ℕ} (hm : (m' : ℤ) = m + dl u v) :
    finrank K (Jc U v u m') = finrank K (Jc W u v m) := by
  have hs := coord_symm U P h
  have hm' : (m : ℤ) = m' + dl v u := by have := dl_symm hu hv; omega
  let f := jmap (V := Vw _ K u v m) (I := Idl W) (V' := Vw _ K v u m') (I' := Idl U) (Phi U P)
    (fun x hx => Phi_mem U P hu hv hm hx) (fun x _ hx => Phi_Idl U P h hx)
  let g := jmap (V := Vw _ K v u m') (I := Idl U) (V' := Vw _ K u v m) (I' := Idl W) (Phi W Sᵀ)
    (fun x hx => Phi_mem W Sᵀ hv hu hm' hx) (fun x _ hx => Phi_Idl W Sᵀ hs hx)
  have gf : ∀ y, g (f y) = y := by
    intro y
    obtain ⟨x, hx, rfl⟩ := cl_surjective y
    simp only [f, g, jmap_cl]
    rw [← sub_eq_zero]
    change cl (I := Idl W) (Phi W Sᵀ (Phi U P x) - x) (Submodule.sub_mem _ (Phi_mem W Sᵀ hv hu hm'
      (Phi_mem U P hu hv hm hx)) hx) = 0
    rw [cl_eq_zero]
    exact PsiPhi U P h hu hv hx
  have fg : ∀ y, f (g y) = y := by
    intro y
    obtain ⟨x, hx, rfl⟩ := cl_surjective y
    simp only [f, g, jmap_cl]
    rw [← sub_eq_zero]
    change cl (I := Idl U) (Phi U P (Phi W Sᵀ x) - x) (Submodule.sub_mem _ (Phi_mem U P hu hv hm
      (Phi_mem W Sᵀ hv hu hm' hx)) hx) = 0
    rw [cl_eq_zero]
    have := PsiPhi W Sᵀ hs hv hu hx
    simpa using this
  exact (LinearEquiv.ofLinearMap f g (LinearMap.ext fg) (LinearMap.ext gf)).finrank_eq.symm

end TriangularGinzburg.Mutation
