module

public import TriangularGinzburg.Koszul.DualBar
public import TriangularGinzburg.Koszul.Filtration

/-! The non-dependent bar complex `AllBar M v₀` of a graded right `F`-module `M`,
its differential `dBar`, `dBar² = 0`, graded pieces `BarPiece`, and functoriality
preserving short exact sequences. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path

variable {q : ArrowCounts} {K : Type*} [Field K] {u v w s v₀ : Vertex}

/-- A graded right module over the positive ideal `F_{>0}` of `W`. -/
structure RightFMod (W : Potential q K) where
  Carrier : Type*
  [add : AddCommGroup Carrier]
  [mod : Module K Carrier]
  grade : Vertex → ℕ → Submodule K Carrier
  act : ∀ {v w : Vertex}, Arrow q v w → Carrier →ₗ[K] Carrier
  act_mem : ∀ {v w : Vertex} (g : Arrow q v w) (r : ℕ) {x : Carrier},
    x ∈ grade v r → act g x ∈ grade w (r + g.cost + 1)
  act_assoc : ∀ {u v w : Vertex} (g : Arrow q u v) (h : Arrow q v w) (x : Carrier),
    act h (act g x) = ∑ f : Arrow q u w, mulArrow W g h f • act f x

attribute [instance] RightFMod.add RightFMod.mod

/-- Ambient bar chains ending at `v₀` with coefficients in a `K`-module `M`. -/
abbrev AllBar (q : ArrowCounts) (M : Type*) [AddCommGroup M] (v₀ : Vertex) :=
  (Σ v : Vertex, Path q v v₀) →₀ M

/-- Place a fixed module element `x` in front of a chain of paths starting at `v`. -/
def liftBar {M : Type*} [AddCommGroup M] [Module K M] (x : M) :
    Chains q K v v₀ →ₗ[K] AllBar q M v₀ :=
  Finsupp.linearCombination K fun p => Finsupp.single ⟨v, p⟩ x

@[simp] theorem liftBar_basis {M : Type*} [AddCommGroup M] [Module K M]
    (x : M) (p : Path q v v₀) :
    liftBar (K := K) x (basis p : Chains q K v v₀) = Finsupp.single ⟨v, p⟩ x := by
  simp [liftBar, basis, Finsupp.linearCombination_single]

theorem liftBar_add {M : Type*} [AddCommGroup M] [Module K M] (x y : M) (a : Chains q K v v₀) :
    liftBar (K := K) (x + y) a = liftBar x a + liftBar y a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]; abel
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v v₀) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, liftBar_basis, liftBar_basis, liftBar_basis,
      ← smul_add, Finsupp.single_add]

theorem liftBar_smul {M : Type*} [AddCommGroup M] [Module K M] (c : K) (x : M)
    (a : Chains q K v v₀) :
    liftBar (K := K) (c • x) a = c • liftBar x a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb, smul_add]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v v₀) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, liftBar_basis, liftBar_basis,
      ← Finsupp.smul_single, smul_comm]

theorem liftBar_zero {M : Type*} [AddCommGroup M] [Module K M] (a : Chains q K v v₀) :
    liftBar (K := K) (0 : M) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v v₀) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, liftBar_basis, Finsupp.single_zero, smul_zero]

/-- The bar differential on one tagged path `⟨v, p⟩`. -/
def dBarTerm {W : Potential q K} (M : RightFMod W) :
    (Σ v : Vertex, Path q v v₀) → M.Carrier →ₗ[K] AllBar q M.Carrier v₀
  | ⟨_, .nil _⟩ => 0
  | ⟨_, .cons g p⟩ =>
    { toFun := fun x => Finsupp.single ⟨_, p⟩ (M.act g x) - liftBar x (dIntPath W (.cons g p))
      map_add' := fun x y => by
        rw [map_add, Finsupp.single_add, liftBar_add]
        abel
      map_smul' := fun c x => by
        rw [map_smul, ← Finsupp.smul_single, liftBar_smul, RingHom.id_apply, ← smul_sub] }

/-- Full bar differential on `AllBar q M.Carrier v₀`. -/
def dBar {W : Potential q K} (M : RightFMod W) :
    AllBar q M.Carrier v₀ →ₗ[K] AllBar q M.Carrier v₀ :=
  Finsupp.lsum K (dBarTerm M)

@[simp] theorem dBar_single_nil {W : Potential q K} (M : RightFMod W) (x : M.Carrier) :
    dBar M (Finsupp.single ⟨v₀, .nil v₀⟩ x) = 0 := by
  rw [dBar, Finsupp.lsum_single]; rfl

@[simp] theorem dBar_single_cons {W : Potential q K} (M : RightFMod W)
    (g : Arrow q u v) (p : Path q v v₀) (x : M.Carrier) :
    dBar M (Finsupp.single ⟨u, .cons g p⟩ x) =
      Finsupp.single ⟨v, p⟩ (M.act g x) - liftBar x (dIntPath W (.cons g p)) := by
  rw [dBar, Finsupp.lsum_single]; rfl

theorem dInt_mem_weight_len (W : Potential q K) (p : Path q u v) (t : Path q u v)
    (ht : dIntPath W p t ≠ 0) :
    t.weight = p.weight ∧ t.pathLen + 1 = p.pathLen := by
  classical
  induction p with
  | nil => simp [dIntPath] at ht
  | @cons u' v₁ w' g p ih =>
    cases p with
    | nil => simp [dIntPath] at ht
    | cons h r =>
      simp only [dIntPath, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply] at ht
      by_cases h1 : (∑ f : Arrow q _ _, mulArrow W g h f • (basis (.cons f r) : Chains q K _ _) t) = 0
      · rw [h1, zero_sub, neg_ne_zero] at ht
        cases t with
        | nil =>
          have : left g (dIntPath W (.cons h r)) (.nil _) = 0 := by
            generalize dIntPath W (.cons h r) = a
            induction a using Finsupp.induction_linear with
            | zero => simp
            | add _ _ ha hb => simp [ha, hb]
            | single s' c => simp [left, basis, Finsupp.linearCombination_single]
          exact (ht this).elim
        | @cons _ v₂ _ f s' =>
          by_cases he : v₁ = v₂ ∧ HEq g f
          · obtain ⟨rfl, hgf⟩ := he
            cases eq_of_heq hgf
            rw [show left g (dIntPath W (.cons h r)) (.cons g s') = dIntPath W (.cons h r) s' from
              DFunLike.congr_fun (strip_left g _) _] at ht
            obtain ⟨hw, hl⟩ := ih s' ht
            simp only [Path.weight, pathLen_cons] at hw hl ⊢
            exact ⟨by omega, by omega⟩
          · have hz := DFunLike.congr_fun
              (strip_disjoint (R := K) f g (fun h => he ⟨h.1.symm, h.2.symm⟩) (dIntPath W (.cons h r))) s'
            exact (ht hz).elim
      · obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        have hmul : mulArrow W g h f ≠ 0 := fun h0 => hf (by rw [h0, zero_smul])
        have ht' : t = .cons f r := by
          by_contra hne
          simp [basis, Ne.symm hne] at hf
        subst ht'
        have hcost := mulArrow_weight W hmul
        refine ⟨?_, rfl⟩
        simp only [Path.weight]
        omega

theorem dInt_squared_path (W : Potential q K) (p : Path q u v) :
    dInt W (dIntPath W p) = 0 := by
  classical
  ext s
  rw [Finsupp.zero_apply]
  have hsum : dInt W (dIntPath W p) s =
      ∑ t ∈ (dIntPath W p).support, dIntPath W p t * dIntPath W t s := by
    rw [dInt, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
    simp [Finsupp.smul_apply, smul_eq_mul]
  rw [hsum]
  have hbar : bar W (barPath W s) p =
      ∑ t ∈ (barPath W s).support, barPath W s t * barPath W t p := by
    rw [bar, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
    simp [Finsupp.smul_apply, smul_eq_mul]
  have h0 : bar W (barPath W s) p = 0 := by
    rw [← bar_basis, bar_squared, Finsupp.zero_apply]
  rw [← h0, hbar]
  have hsupp : ∀ t : Path q u v, dIntPath W p t * dIntPath W t s = barPath W s t * barPath W t p := by
    intro t
    rw [dIntPath_apply W p t, dIntPath_apply W t s, mul_comm]
  let U := (dIntPath W p).support ∪ (barPath W s).support
  have hU1 : ∑ t ∈ (dIntPath W p).support, dIntPath W p t * dIntPath W t s =
      ∑ t ∈ U, dIntPath W p t * dIntPath W t s :=
    Finset.sum_subset Finset.subset_union_left fun t _ hn => by
      rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
  have hU2 : ∑ t ∈ (barPath W s).support, barPath W s t * barPath W t p =
      ∑ t ∈ U, barPath W s t * barPath W t p :=
    Finset.sum_subset Finset.subset_union_right fun t _ hn => by
      rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
  rw [hU1, hU2]
  exact Finset.sum_congr rfl fun t _ => hsupp t

private def peelBar {W : Potential q K} (M : RightFMod W) (x : M.Carrier)
    {v v₀ : Vertex} : Path q v v₀ → AllBar q M.Carrier v₀
  | .nil _ => 0
  | .cons g r => Finsupp.single ⟨_, r⟩ (M.act g x)

private theorem dBar_liftBar {W : Potential q K} (M : RightFMod W) (x : M.Carrier)
    (a : Chains q K v v₀) :
    dBar M (liftBar x a) =
      Finsupp.linearCombination K (peelBar M x) a - liftBar x (dInt W a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v v₀) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    cases p with
    | nil =>
      rw [map_smul, map_smul, map_smul, map_smul, liftBar_basis, dBar_single_nil, dInt_basis]
      simp [dIntPath, peelBar, basis, Finsupp.linearCombination_single]
    | cons g p' =>
      rw [map_smul, map_smul, map_smul, map_smul, liftBar_basis, dBar_single_cons, dInt_basis,
        basis, Finsupp.linearCombination_single, smul_sub, one_smul, map_smul]
      rfl

theorem dBar_squared {W : Potential q K} (M : RightFMod W) (z : AllBar q M.Carrier v₀) :
    dBar M (dBar M z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single t x =>
    rcases t with ⟨v, p⟩
    cases p with
    | nil => simp
    | cons g p =>
      cases p with
      | nil => simp [dIntPath]
      | cons h r =>
        rw [dBar_single_cons, map_sub, dBar_single_cons, dBar_liftBar, dInt_squared_path,
          map_zero, sub_zero]
        rw [dIntPath, map_sub, map_sum]
        have h1 : ∀ f : Arrow q _ _,
            Finsupp.linearCombination K (peelBar M x)
              (mulArrow W g h f • (basis (.cons f r) : Chains q K _ v₀)) =
            Finsupp.single ⟨_, r⟩ (mulArrow W g h f • M.act f x) := by
          intro f
          simp [basis, Finsupp.linearCombination_single, peelBar, Finsupp.smul_single]
        simp_rw [h1]
        have h2 : (∑ f : Arrow q _ _, Finsupp.single (⟨_, r⟩ : Σ w, Path q w v₀) (mulArrow W g h f • M.act f x)) =
            Finsupp.single ⟨_, r⟩ (M.act h (M.act g x)) := by
          rw [M.act_assoc, ← Finsupp.single_finsetSum]
        have h3 : Finsupp.linearCombination K (peelBar M x)
            (left g (dIntPath W (.cons h r))) =
            liftBar (M.act g x) (dIntPath W (.cons h r)) := by
          generalize dIntPath W (.cons h r) = c
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp [ha, hb]
          | single p' k =>
            have he : Finsupp.single p' k = k • (basis p' : Chains q K _ v₀) := by
              simp [basis, Finsupp.smul_single]
            rw [he, map_smul, map_smul, map_smul, left_basis, liftBar_basis]
            simp [basis, Finsupp.linearCombination_single, peelBar]
        rw [h2, h3]
        abel

/-- The graded piece of `AllBar` at total weight `m` and bar length `p`. -/
def BarPiece {W : Potential q K} (M : RightFMod W) (v₀ : Vertex) (m p : ℕ) :
    Submodule K (AllBar q M.Carrier v₀) where
  carrier := {z | ∀ t : Σ v : Vertex, Path q v v₀,
    (t.2.pathLen = p ∧ t.2.weight ≤ m → z t ∈ M.grade t.1 (m - t.2.weight)) ∧
    (¬ (t.2.pathLen = p ∧ t.2.weight ≤ m) → z t = 0)}
  zero_mem' t := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' ha hb t := ⟨fun h => Submodule.add_mem _ ((ha t).1 h) ((hb t).1 h),
    fun h => by simp [(ha t).2 h, (hb t).2 h]⟩
  smul_mem' c _ ha t := ⟨fun h => Submodule.smul_mem _ c ((ha t).1 h),
    fun h => by simp [(ha t).2 h]⟩

theorem single_mem_barPiece {W : Potential q K} (M : RightFMod W) {v : Vertex}
    {t : Path q v v₀} {x : M.Carrier} {m p : ℕ}
    (hl : t.pathLen = p) (hw : t.weight ≤ m) (hx : x ∈ M.grade v (m - t.weight)) :
    Finsupp.single ⟨v, t⟩ x ∈ BarPiece M v₀ m p := by
  classical
  intro s
  by_cases hst : s = ⟨v, t⟩
  · subst hst
    exact ⟨fun _ => by simpa using hx, fun hn => (hn ⟨hl, hw⟩).elim⟩
  · have hz : (Finsupp.single (⟨v, t⟩ : Σ w, Path q w v₀) x) s = 0 :=
      Finsupp.single_eq_of_ne hst
    exact ⟨fun _ => by rw [hz]; exact Submodule.zero_mem _, fun _ => hz⟩

theorem liftBar_mem_barPiece {W : Potential q K} (M : RightFMod W) {v : Vertex}
    {x : M.Carrier} {a : Chains q K v v₀} {m p r : ℕ}
    (hx : x ∈ M.grade v r)
    (ha : ∀ t, a t ≠ 0 → t.pathLen = p ∧ t.weight + r = m) :
    liftBar x a ∈ BarPiece M v₀ m p := by
  classical
  rw [liftBar, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro t ht
  obtain ⟨hl, hw⟩ := ha t (Finsupp.mem_support_iff.mp ht)
  rw [Finsupp.smul_single]
  exact single_mem_barPiece M hl (by omega)
    (Submodule.smul_mem _ _ (by rw [show m - t.weight = r by omega]; exact hx))

theorem dBar_mem_barPiece {W : Potential q K} (M : RightFMod W) {m p : ℕ}
    {z : AllBar q M.Carrier v₀} (hz : z ∈ BarPiece M v₀ m (p + 1)) :
    dBar M z ∈ BarPiece M v₀ m p := by
  classical
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro t ht
  have hne : z t ≠ 0 := Finsupp.mem_support_iff.mp ht
  have hcond : t.2.pathLen = p + 1 ∧ t.2.weight ≤ m := by
    by_contra hc
    exact hne ((hz t).2 hc)
  have hx : z t ∈ M.grade t.1 (m - t.2.weight) := (hz t).1 hcond
  rcases t with ⟨v, s⟩
  dsimp only at hcond hx
  cases s with
  | nil => simp at hcond
  | cons g r =>
    rw [dBar_single_cons]
    apply Submodule.sub_mem
    · have hw : r.weight ≤ m := by simp [Path.weight] at hcond; omega
      have hact := M.act_mem g (m - (Path.cons g r).weight) hx
      rw [show m - (Path.cons g r).weight + g.cost + 1 = m - r.weight by
        simp only [Path.weight] at hcond ⊢; omega] at hact
      exact single_mem_barPiece M (by simp at hcond; omega) hw hact
    · refine liftBar_mem_barPiece M hx fun s' hs' => ?_
      obtain ⟨hw', hl'⟩ := dInt_mem_weight_len W (.cons g r) s' hs'
      exact ⟨by omega, by omega⟩

/-- The restricted bar differential between graded pieces. -/
def dBarPiece {W : Potential q K} (M : RightFMod W) (v₀ : Vertex) (m p : ℕ) :
    BarPiece M v₀ m (p + 1) →ₗ[K] BarPiece M v₀ m p :=
  ((dBar M).comp (BarPiece M v₀ m (p + 1)).subtype).codRestrict _
    (fun z => dBar_mem_barPiece M z.property)

theorem dBarPiece_sq {W : Potential q K} (M : RightFMod W) (v₀ : Vertex) (m p : ℕ)
    (z : BarPiece M v₀ m (p + 2)) :
    dBarPiece M v₀ m p (dBarPiece M v₀ m (p + 1) z) = 0 :=
  Subtype.ext (dBar_squared M z.val)

/-- A degree-shifting morphism of graded right `F`-modules induces a chain map on `BarPiece`. -/
def mapBar {W : Potential q K} {M N : RightFMod W} (φ : M.Carrier →ₗ[K] N.Carrier) :
    AllBar q M.Carrier v₀ →ₗ[K] AllBar q N.Carrier v₀ :=
  Finsupp.mapRange.linearMap φ

theorem mapBar_liftBar {W : Potential q K} {M N : RightFMod W} (φ : M.Carrier →ₗ[K] N.Carrier)
    (x : M.Carrier) (a : Chains q K v v₀) :
    mapBar φ (liftBar x a) = liftBar (φ x) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q K v v₀) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, liftBar_basis, liftBar_basis, mapBar,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

theorem mapBar_dBar {W : Potential q K} {M N : RightFMod W} (φ : M.Carrier →ₗ[K] N.Carrier)
    (hact : ∀ {u v : Vertex} (g : Arrow q u v) (x : M.Carrier), φ (M.act g x) = N.act g (φ x))
    (z : AllBar q M.Carrier v₀) :
    mapBar φ (dBar M z) = dBar N (mapBar φ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single t x =>
    rcases t with ⟨v, p⟩
    have hsing : mapBar φ (Finsupp.single (⟨v, p⟩ : Σ w, Path q w v₀) x) =
        Finsupp.single ⟨v, p⟩ (φ x) := by
      simp [mapBar]
    rw [hsing]
    cases p with
    | nil => simp
    | cons g r =>
      rw [dBar_single_cons, dBar_single_cons, map_sub, mapBar_liftBar, ← hact]
      simp [mapBar]

theorem mapBar_mem_barPiece {W : Potential q K} {M N : RightFMod W}
    (φ : M.Carrier →ₗ[K] N.Carrier) (shift : ℕ)
    (hgr : ∀ v r {x}, x ∈ M.grade v r → φ x ∈ N.grade v (r + shift))
    {m p : ℕ} {z : AllBar q M.Carrier v₀} (hz : z ∈ BarPiece M v₀ m p) :
    mapBar φ z ∈ BarPiece N v₀ (m + shift) p := by
  intro t
  change (t.2.pathLen = p ∧ t.2.weight ≤ m + shift → φ (z t) ∈ N.grade t.1 (m + shift - t.2.weight)) ∧
    (¬ (t.2.pathLen = p ∧ t.2.weight ≤ m + shift) → φ (z t) = 0)
  constructor
  · intro h
    by_cases hw : t.2.weight ≤ m
    · rw [show m + shift - t.2.weight = (m - t.2.weight) + shift by omega]
      exact hgr t.1 (m - t.2.weight) ((hz t).1 ⟨h.1, hw⟩)
    · rw [(hz t).2 (fun h' => hw h'.2), map_zero]
      exact Submodule.zero_mem _
  · intro hn
    rw [(hz t).2 (fun h' => hn ⟨h'.1, by omega⟩), map_zero]

end TriangularGinzburg.Koszul
