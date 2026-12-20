module

public import TriangularGinzburg.Koszul.BarFiltration.Maps

/-! Propositions 5.1–5.2: from a finite Koszul filtration on the finite multiplication
table `F = E^op` to `GinzburgRegular W` via the bar complex and transpose duality. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Koszul

open DG DG.Vertex DG.Arrow DG.Path Certificate Module LinearMap Submodule
open scoped DG

variable {q : ArrowCounts} {K : Type*} [Field K]

section HomotopyAndExactness

variable {W : Potential q K}

/-- Helper object for the bar filtration induction (definitional on `Int.ofNat m` and `p + 1`). -/
def barFiltObj (W : Potential q K) (v₀ : Vertex) (u : Vertex)
    (U : Submodule K (Out1 q u → K)) : ℤ → ℕ → Type _
  | .ofNat m, p + 1 => BarPiece (quotMod W u U) v₀ m p
  | .ofNat _, 0 => PUnit
  | .negSucc _, _ => PUnit

instance barFiltObjAddCommGroup (W : Potential q K) (v₀ : Vertex) (u : Vertex)
    (U : Submodule K (Out1 q u → K)) (r : ℤ) (n : ℕ) :
    AddCommGroup (barFiltObj W v₀ u U r n) := by
  cases r with
  | ofNat m =>
    cases n with
    | zero => exact inferInstanceAs (AddCommGroup PUnit)
    | succ p => exact inferInstanceAs (AddCommGroup (BarPiece (quotMod W u U) v₀ m p))
  | negSucc _ => exact inferInstanceAs (AddCommGroup PUnit)

/-- Differential on the helper objects. -/
def barFiltD (W : Potential q K) (v₀ : Vertex) (u : Vertex) (U : Submodule K (Out1 q u → K)) :
    ∀ (r : ℤ) (n : ℕ), barFiltObj W v₀ u U r (n + 1) →+ barFiltObj W v₀ u U r n
  | .ofNat m, p + 1 => (dBarPiece (quotMod W u U) v₀ m p).toAddMonoidHom
  | .ofNat _, 0 => 0
  | .negSucc _, _ => 0

theorem barFiltObj_zero_eq {v₀ u : Vertex} {U : Submodule K (Out1 q u → K)} {r : ℤ}
    (x y : barFiltObj W v₀ u U r 0) : x = y := by
  cases r <;> exact Subsingleton.elim (α := PUnit) x y

theorem barFiltObj_neg_eq {v₀ u : Vertex} {U : Submodule K (Out1 q u → K)} {k n : ℕ}
    (x y : barFiltObj W v₀ u U (Int.negSucc k) n) : x = y := by
  cases n <;> exact Subsingleton.elim (α := PUnit) x y

theorem barFiltD_sq (v₀ u : Vertex) (U : Submodule K (Out1 q u → K)) (r : ℤ) (n : ℕ)
    (y : barFiltObj W v₀ u U r (n + 1 + 1)) :
    barFiltD W v₀ u U r n (barFiltD W v₀ u U r (n + 1) y) = 0 := by
  cases r with
  | ofNat m =>
    cases n with
    | zero => exact barFiltObj_zero_eq _ _
    | succ p => exact dBarPiece_sq (quotMod W u U) v₀ m p y
  | negSucc _ => exact barFiltObj_neg_eq _ _

/-- Restriction of `mapBar φ` to graded pieces, for a weight-preserving `φ`. -/
def pieceMap0 {M N : RightFMod W} (φ : M.Carrier →ₗ[K] N.Carrier)
    (hgr : ∀ v r {x}, x ∈ M.grade v r → φ x ∈ N.grade v r) (v₀ : Vertex) (m p : ℕ) :
    BarPiece M v₀ m p →ₗ[K] BarPiece N v₀ m p :=
  ((mapBar φ).comp (BarPiece M v₀ m p).subtype).codRestrict _ (fun z =>
    mapBar_mem_barPiece φ 0 hgr z.property)

/-- Restriction of `mapBar φ` to graded pieces, for a weight-raising `φ`. -/
def pieceMap1 {M N : RightFMod W} (φ : M.Carrier →ₗ[K] N.Carrier)
    (hgr : ∀ v r {x}, x ∈ M.grade v r → φ x ∈ N.grade v (r + 1)) (v₀ : Vertex) (m p : ℕ) :
    BarPiece M v₀ m p →ₗ[K] BarPiece N v₀ (m + 1) p :=
  ((mapBar φ).comp (BarPiece M v₀ m p).subtype).codRestrict _ (fun z =>
    mapBar_mem_barPiece φ 1 hgr z.property)

theorem barPiece_lift {M N : RightFMod W} (φ : M.Carrier →ₗ[K] N.Carrier) {v₀ : Vertex}
    {m p : ℕ} (hsurj : ∀ v r {y : N.Carrier}, y ∈ N.grade v r → ∃ x ∈ M.grade v r, φ x = y)
    {y : AllBar q N.Carrier v₀} (hy : y ∈ BarPiece N v₀ m p) :
    ∃ z ∈ BarPiece M v₀ m p, mapBar φ z = y := by
  classical
  have hlift : ∀ t : Σ v : Vertex, Path q v v₀, ∃ x : M.Carrier,
      ((t.2.pathLen = p ∧ t.2.weight ≤ m → x ∈ M.grade t.1 (m - t.2.weight)) ∧
       (¬ (t.2.pathLen = p ∧ t.2.weight ≤ m) → x = 0)) ∧ φ x = y t := by
    intro t
    by_cases hc : t.2.pathLen = p ∧ t.2.weight ≤ m
    · obtain ⟨x, hx, he⟩ := hsurj t.1 _ ((hy t).1 hc)
      exact ⟨x, ⟨fun _ => hx, fun hn => (hn hc).elim⟩, he⟩
    · exact ⟨0, ⟨fun h => (hc h).elim, fun _ => rfl⟩, by rw [map_zero, (hy t).2 hc]⟩
  choose fx hfx hpe using hlift
  refine ⟨Finsupp.onFinset y.support (fun t => if t ∈ y.support then fx t else 0) ?_, ?_, ?_⟩
  · intro t ht
    by_contra hnot
    exact ht (by simp [hnot])
  · intro t
    simp only [Finsupp.onFinset_apply]
    split_ifs
    · exact hfx t
    · exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  · refine Finsupp.ext fun t => ?_
    simp only [mapBar, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      Finsupp.onFinset_apply]
    split_ifs with ht
    · exact hpe t
    · rw [map_zero]; exact (Finsupp.notMem_support_iff.mp ht).symm

theorem barPiece_ker_succ {M N P : RightFMod W} (ι : M.Carrier →ₗ[K] N.Carrier)
    (π : N.Carrier →ₗ[K] P.Carrier) {v₀ : Vertex} {m p : ℕ}
    (hker : ∀ v r {x : N.Carrier}, x ∈ N.grade v r → π x = 0 →
      ∃ y, (if 1 ≤ r then y ∈ M.grade v (r - 1) else y = 0) ∧ ι y = x)
    {z : AllBar q N.Carrier v₀} (hz : z ∈ BarPiece N v₀ (m + 1) p) (hπ : mapBar π z = 0) :
    ∃ w ∈ BarPiece M v₀ m p, mapBar ι w = z := by
  classical
  have hpoint : ∀ t : Σ v : Vertex, Path q v v₀, ∃ y : M.Carrier,
      ((t.2.pathLen = p ∧ t.2.weight ≤ m → y ∈ M.grade t.1 (m - t.2.weight)) ∧
       (¬ (t.2.pathLen = p ∧ t.2.weight ≤ m) → y = 0)) ∧ ι y = z t := by
    intro t
    by_cases hc : t.2.pathLen = p ∧ t.2.weight ≤ m + 1
    · have hzt : π (z t) = 0 := by
        have := DFunLike.congr_fun hπ t
        simpa [mapBar] using this
      obtain ⟨y, hy, he⟩ := hker t.1 (m + 1 - t.2.weight) ((hz t).1 hc) hzt
      refine ⟨y, ⟨fun hc' => ?_, fun hnc' => ?_⟩, he⟩
      · rw [if_pos (by omega)] at hy
        rwa [show m - t.2.weight = m + 1 - t.2.weight - 1 by omega]
      · rw [if_neg (by omega)] at hy
        exact hy
    · exact ⟨0, ⟨fun hc' => (hc ⟨hc'.1, by omega⟩).elim, fun _ => rfl⟩,
        by rw [map_zero, (hz t).2 hc]⟩
  choose fy hfy hye using hpoint
  refine ⟨Finsupp.onFinset z.support (fun t => if t ∈ z.support then fy t else 0) ?_, ?_, ?_⟩
  · intro t ht
    by_contra hnot
    exact ht (by simp [hnot])
  · intro t
    simp only [Finsupp.onFinset_apply]
    split_ifs
    · exact hfy t
    · exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  · refine Finsupp.ext fun t => ?_
    simp only [mapBar, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      Finsupp.onFinset_apply]
    split_ifs with ht
    · exact hye t
    · rw [map_zero]; exact (Finsupp.notMem_support_iff.mp ht).symm

theorem barPiece_ker_zero {M N P : RightFMod W} (ι : M.Carrier →ₗ[K] N.Carrier)
    (π : N.Carrier →ₗ[K] P.Carrier) {v₀ : Vertex} {p : ℕ}
    (hker : ∀ v r {x : N.Carrier}, x ∈ N.grade v r → π x = 0 →
      ∃ y, (if 1 ≤ r then y ∈ M.grade v (r - 1) else y = 0) ∧ ι y = x)
    {z : AllBar q N.Carrier v₀} (hz : z ∈ BarPiece N v₀ 0 p) (hπ : mapBar π z = 0) :
    z = 0 := by
  refine Finsupp.ext fun t => ?_
  by_cases hc : t.2.pathLen = p ∧ t.2.weight ≤ 0
  · have hzt : π (z t) = 0 := by
      have := DFunLike.congr_fun hπ t
      simpa [mapBar] using this
    obtain ⟨y, hy, he⟩ := hker t.1 (0 - t.2.weight) ((hz t).1 hc) hzt
    rw [if_neg (by omega)] at hy
    rw [← he, hy, map_zero, Finsupp.zero_apply]
  · rw [(hz t).2 hc, Finsupp.zero_apply]

/-- Off-diagonal exactness in bar length zero (`m > 0`), via the projective cover. -/
theorem bar_exact_zero (u v₀ : Vertex) (U : Submodule K (Out1 q u → K)) {m : ℕ} (hm : 0 < m)
    (z : BarPiece (quotMod W u U) v₀ m 0) :
    ∃ w : BarPiece (quotMod W u U) v₀ m 1, dBarPiece (quotMod W u U) v₀ m 0 w = z := by
  classical
  have hle : (⊥ : Submodule K (Out1 q u → K)) ≤ U := bot_le
  obtain ⟨z', hz', hmap⟩ := barPiece_lift (M := quotMod W u ⊥) (N := quotMod W u U)
    (projMap (W := W) u hle) (fun v r _ hy => projMap_surj_grade u hle v r hy) z.property
  have hw0 := projHomotopy_mem (W := W) u v₀ hz'
  have hd0 : dBar (quotMod W u ⊥) z' = 0 := by
    rw [← Finsupp.sum_single z', Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro t ht
    have hc : t.2.pathLen = 0 ∧ t.2.weight ≤ m := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp ht ((hz' t).2 hn)
    rcases t with ⟨v, p⟩
    cases p with
    | nil => exact dBar_single_nil _ _
    | cons _ _ => simp [pathLen] at hc
  have hrec : dBar (quotMod W u ⊥) (projHomotopy (W := W) u v₀ z') = z' := by
    have := projHomotopy_dBar_add (W := W) u v₀ (Or.inl hm) hz'
    rwa [hd0, map_zero, add_zero] at this
  refine ⟨⟨mapBar (M := quotMod W u ⊥) (N := quotMod W u U) (projMap (W := W) u hle)
    (projHomotopy (W := W) u v₀ z'), mapBar_mem_barPiece (M := quotMod W u ⊥)
      (N := quotMod W u U) (projMap (W := W) u hle) 0
      (fun v s _ hx => projMap_grade u hle v s hx) hw0⟩, Subtype.ext ?_⟩
  change dBar (quotMod W u U) (mapBar (M := quotMod W u ⊥) (N := quotMod W u U)
    (projMap (W := W) u hle) (projHomotopy (W := W) u v₀ z')) = z.val
  rw [← mapBar_dBar _ (fun g x => projMap_act u hle g x), hrec, hmap]

/-- Exactness of the bar complex of the projective `P_u = quotMod W u ⊥` in positive length. -/
theorem bar_exact_bot (u v₀ : Vertex) (U : Submodule K (Out1 q u → K)) (hU : U = ⊥) (m p : ℕ)
    (z : BarPiece (quotMod W u U) v₀ m (p + 1))
    (hz : dBarPiece (quotMod W u U) v₀ m p z = 0) :
    ∃ w : BarPiece (quotMod W u U) v₀ m (p + 2), dBarPiece (quotMod W u U) v₀ m (p + 1) w = z := by
  subst hU
  refine ⟨⟨projHomotopy (W := W) u v₀ z.val, projHomotopy_mem u v₀ z.property⟩, Subtype.ext ?_⟩
  have := projHomotopy_dBar_add (W := W) u v₀ (Or.inr (Nat.succ_pos p)) z.property
  have hz' : dBar (quotMod W u ⊥) z.val = 0 := congrArg Subtype.val hz
  rw [hz', map_zero, add_zero] at this
  exact this

/-- The multiplication map of the colon sequence, on helper objects. -/
def colonI (v₀ u : Vertex) {J : Submodule K (Out1 q u → K)}
    (a : Out1 q u → K) {C : Submodule K (Out1 q u.next → K)}
    (hC1 : C = (products (mulOp W u) J).comap (mulOp W u a))
    (hC2 : products (mulOpNext W u) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤) (m : ℕ) :
    ∀ n, barFiltObj W v₀ u.next C (Int.ofNat m) n →+ barFiltObj W v₀ u J (Int.ofNat (m + 1)) n
  | 0 => 0
  | p + 1 => (pieceMap1 (M := quotMod W u.next C) (N := quotMod W u J)
      (leftMulMap (W := W) u a hC1 hC2) (fun v r _ hx => leftMulMap_grade u a hC1 hC2 v r hx)
      v₀ m p).toAddMonoidHom

/-- The projection map of the colon sequence, on helper objects. -/
def colonP (v₀ u : Vertex) {J U : Submodule K (Out1 q u → K)} (hle : J ≤ U) :
    ∀ (r : ℤ) (n : ℕ), barFiltObj W v₀ u J r n →+ barFiltObj W v₀ u U r n
  | .ofNat m, p + 1 => (pieceMap0 (M := quotMod W u J) (N := quotMod W u U)
      (projMap (W := W) u hle) (fun v r _ hx => projMap_grade u hle v r hx) v₀ m p).toAddMonoidHom
  | .ofNat _, 0 => 0
  | .negSucc _, _ => 0

/-- The index set of the Koszul filtration. -/
abbrev KIdx (F : KoszulFiltration W) := Σ u : Vertex, {U : Submodule K (Out1 q u → K) // U ∈ F.fam u}

/-- One step of the Koszul filtration gives a degreewise short exact sequence of bar complexes. -/
theorem colon_sequence (v₀ u : Vertex) {J U : Submodule K (Out1 q u → K)}
    {a : Out1 q u → K} {C : Submodule K (Out1 q u.next → K)}
    (ha0 : a ≠ 0) (hUeq : U = J ⊔ K ∙ a) (hdisj : Disjoint J (K ∙ a)) (hCne : C ≠ ⊥)
    (hC1 : C = (products (mulOp W u) J).comap (mulOp W u a))
    (hC2 : products (mulOpNext W u) C = if J = ⊥ then LinearMap.ker (dotWith a) else ⊤)
    (r : ℤ) :
    ColonSequence (fun (i : Σ u : Vertex, Submodule K (Out1 q u → K)) r n =>
        barFiltObj W v₀ i.1 i.2 r n)
      (fun i r n => barFiltD W v₀ i.1 i.2 r n) ⟨u.next, C⟩ ⟨u, J⟩ ⟨u, U⟩ r := by
  have hle : J ≤ U := hUeq ▸ le_sup_left
  have hι_inj : Function.Injective (leftMulMap (W := W) u a hC1 hC2) :=
    leftMulMap_inj u ha0 hdisj hCne hC1 hC2
  have hker : ∀ v r {x : ModCarrier W u J}, x ∈ (quotMod W u J).grade v r →
      projMap (W := W) u hle x = 0 →
      ∃ y, (if 1 ≤ r then y ∈ (quotMod W u.next C).grade v (r - 1) else y = 0) ∧
        leftMulMap (W := W) u a hC1 hC2 y = x :=
    fun v r _ hx h0 => (projMap_ker_grade u ha0 hUeq hC1 hC2 v r hx).mp h0
  unfold ColonSequence
  cases r with
  | negSucc k =>
    rw [show Int.negSucc k - 1 = Int.negSucc (k + 1) by omega]
    exact ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ => barFiltObj_neg_eq _ _,
      fun _ _ => ⟨0, barFiltObj_neg_eq _ _⟩,
      fun _ _ => ⟨fun _ => ⟨0, barFiltObj_neg_eq _ _⟩, fun _ => barFiltObj_neg_eq _ _⟩,
      fun _ _ => barFiltObj_neg_eq _ _, fun _ _ => barFiltObj_neg_eq _ _⟩
  | ofNat m =>
    cases m with
    | zero =>
      rw [show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl]
      refine ⟨fun _ => 0, colonP v₀ u hle (Int.ofNat 0), fun _ _ _ _ => barFiltObj_neg_eq _ _,
        ?_, ?_, ?_, ?_⟩
      · intro n y
        cases n with
        | zero => exact ⟨0, barFiltObj_zero_eq _ _⟩
        | succ p =>
          obtain ⟨z, hz, hmap⟩ := barPiece_lift (M := quotMod W u J) (N := quotMod W u U)
            (projMap (W := W) u hle) (fun v r _ hy => projMap_surj_grade u hle v r hy) y.property
          exact ⟨⟨z, hz⟩, Subtype.ext hmap⟩
      · intro n z
        cases n with
        | zero => exact ⟨fun _ => ⟨0, barFiltObj_zero_eq _ _⟩, fun _ => barFiltObj_zero_eq _ _⟩
        | succ p =>
          constructor
          · intro h0
            have hz0 := barPiece_ker_zero (M := quotMod W u.next C) (N := quotMod W u J)
              (P := quotMod W u U) _ _ hker z.property (congrArg Subtype.val h0)
            refine ⟨0, ?_⟩
            rw [AddMonoidHom.zero_apply]
            exact Subtype.ext hz0.symm
          · rintro ⟨t, rfl⟩
            rw [AddMonoidHom.zero_apply, map_zero]
      · intro n x
        rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
      · intro n y
        cases n with
        | zero => exact barFiltObj_zero_eq _ _
        | succ p =>
          exact Subtype.ext (mapBar_dBar (M := quotMod W u J) (N := quotMod W u U)
            (projMap (W := W) u hle)
            (fun g x => projMap_act u hle g x) y.val).symm
    | succ m =>
      rw [show Int.ofNat (m + 1) - 1 = Int.ofNat m by simp only [Int.ofNat_eq_coe]; omega]
      refine ⟨colonI v₀ u a hC1 hC2 m, colonP v₀ u hle (Int.ofNat (m + 1)), ?_, ?_, ?_, ?_, ?_⟩
      · intro n x y hxy
        cases n with
        | zero => exact barFiltObj_zero_eq _ _
        | succ p =>
          have hxy' : mapBar (M := quotMod W u.next C) (N := quotMod W u J)
              (leftMulMap (W := W) u a hC1 hC2) x.val =
              mapBar (M := quotMod W u.next C) (N := quotMod W u J)
              (leftMulMap (W := W) u a hC1 hC2) y.val := congrArg Subtype.val hxy
          refine Subtype.ext (Finsupp.ext fun t => hι_inj ?_)
          have := DFunLike.congr_fun hxy' t
          simpa [mapBar] using this
      · intro n y
        cases n with
        | zero => exact ⟨0, barFiltObj_zero_eq _ _⟩
        | succ p =>
          obtain ⟨z, hz, hmap⟩ := barPiece_lift (M := quotMod W u J) (N := quotMod W u U)
            (projMap (W := W) u hle) (fun v r _ hy => projMap_surj_grade u hle v r hy) y.property
          exact ⟨⟨z, hz⟩, Subtype.ext hmap⟩
      · intro n z
        cases n with
        | zero => exact ⟨fun _ => ⟨0, barFiltObj_zero_eq _ _⟩, fun _ => barFiltObj_zero_eq _ _⟩
        | succ p =>
          constructor
          · intro h0
            obtain ⟨w, hw, hmap⟩ := barPiece_ker_succ (M := quotMod W u.next C)
              (N := quotMod W u J) (P := quotMod W u U) _ _ hker z.property
              (congrArg Subtype.val h0)
            exact ⟨⟨w, hw⟩, Subtype.ext hmap⟩
          · rintro ⟨w, rfl⟩
            refine Subtype.ext (Finsupp.ext fun t => ?_)
            change projMap (W := W) u hle (leftMulMap (W := W) u a hC1 hC2 (w.val t)) = 0
            exact projMap_leftMulMap u ha0 hUeq hC1 hC2 hle _
      · intro n x
        cases n with
        | zero => exact barFiltObj_zero_eq _ _
        | succ p =>
          exact Subtype.ext (mapBar_dBar (M := quotMod W u.next C) (N := quotMod W u J)
            (leftMulMap (W := W) u a hC1 hC2)
            (fun g x => leftMulMap_act u a hC1 hC2 g x) x.val).symm
      · intro n y
        cases n with
        | zero => exact barFiltObj_zero_eq _ _
        | succ p =>
          exact Subtype.ext (mapBar_dBar (M := quotMod W u J) (N := quotMod W u U)
            (projMap (W := W) u hle)
            (fun g x => projMap_act u hle g x) y.val).symm

/-- Exactness of the bar complex for `S_u = quotMod W u ⊤` off the diagonal `m ≠ p + 1`. -/
theorem KoszulFiltration.bar_exact (F : KoszulFiltration W) (v₀ u : Vertex) (m p : ℕ)
    (hne : m ≠ p + 1) (z : BarPiece (quotMod W u ⊤) v₀ m (p + 1))
    (hz : dBarPiece (quotMod W u ⊤) v₀ m p z = 0) :
    ∃ w : BarPiece (quotMod W u ⊤) v₀ m (p + 2), dBarPiece (quotMod W u ⊤) v₀ m (p + 1) w = z := by
  classical
  have hv := filtration_vanishing
    (fun (i : KIdx F) r n => barFiltObj W v₀ i.1 i.2.val r n)
    (fun i r n => barFiltD W v₀ i.1 i.2.val r n)
    (fun i => finrank K i.2.val)
    (fun i r n y => barFiltD_sq v₀ i.1 i.2.val r n y)
    (fun i r hr => by
      intro z _
      cases r with
      | negSucc _ => exact ⟨0, barFiltObj_neg_eq _ _⟩
      | ofNat m =>
        have hm : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · exact (hr (by rw [h]; rfl)).elim
          · exact h
        exact bar_exact_zero i.1 v₀ i.2.val hm z)
    (fun i hdim r p => by
      intro z hz
      cases r with
      | negSucc _ => exact ⟨0, barFiltObj_neg_eq _ _⟩
      | ofNat m => exact bar_exact_bot i.1 v₀ i.2.val (Submodule.finrank_eq_zero.mp hdim) m p z hz)
    (fun U hdim => by
      have hUne : U.2.val ≠ ⊥ := fun h0 => hdim (by rw [h0, finrank_bot])
      obtain ⟨J, hJ, a, C, hC, ha0, hUeq, hdisj, hCne, hC1, hC2⟩ :=
        F.step U.1 U.2.val U.2.property hUne
      have hlt : finrank K J < finrank K U.2.val := by
        have hsp : finrank K (K ∙ a) = 1 := finrank_span_singleton ha0
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq J (K ∙ a)
        rw [hdisj.eq_bot, finrank_bot, add_zero, ← hUeq, hsp] at hsup
        omega
      exact ⟨⟨U.1, J, hJ⟩, ⟨U.1.next, C, hC⟩, hlt, fun r =>
        colon_sequence v₀ U.1 ha0 hUeq hdisj hCne hC1 hC2 r⟩)
    (p + 1) ⟨u, ⊤, F.top_mem u⟩ (m : ℤ) (by omega)
  exact hv z hz

theorem actQ_fst (u : Vertex) (U : Submodule K (Out1 q u → K)) {v w : Vertex}
    (g : Arrow q v w) (x : ModCarrier W u U) : (actQ W u U g x).1 = 0 := by
  cases u <;> cases g
  all_goals try cases v
  all_goals rfl

theorem top_act_zero (F : KoszulFiltration W) (u : Vertex) {v w : Vertex}
    (g : Arrow q v w) (x : ModCarrier W u ⊤) :
    (quotMod W u ⊤).act g x = 0 := by
  have htop_ne : (⊤ : Submodule K (Out1 q u → K)) ≠ ⊥ := by
    intro h0
    have hne : Nonempty (Out1 q u) := by
      cases u
      · exact ⟨⟨0, F.pos.1⟩⟩
      · exact ⟨⟨0, F.pos.2.1⟩⟩
      · exact ⟨⟨0, F.pos.2.2⟩⟩
    obtain ⟨i⟩ := hne
    have h1 : unitVec K i ∈ (⊤ : Submodule K (Out1 q u → K)) := trivial
    rw [h0, mem_bot] at h1
    have := congrFun h1 i
    simp [unitVec_apply] at this
  have hq1 : ∀ y : Q1 q K u ⊤, y = 0 := fun y => by
    obtain ⟨v, rfl⟩ := (⊤ : Submodule K (Out1 q u → K)).mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr trivial
  have hq2 : ∀ y : Q2 W u ⊤, y = 0 := fun y => by
    obtain ⟨v, rfl⟩ := (products (mulOp W u) ⊤).mkQ_surjective y
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, F.gen u]; trivial
  have hq3 : ∀ y : Q3 (⊤ : Submodule K (Out1 q u → K)), y = 0 := fun y => by
    obtain ⟨v, rfl⟩ := (I3 (⊤ : Submodule K (Out1 q u → K))).mkQ_surjective y
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, I3, ite_eq_right htop_ne]; trivial
  exact Prod.ext (actQ_fst u ⊤ g x) (Prod.ext (hq1 _) (Prod.ext (hq2 _) (hq3 _)))

theorem top_grade_zero (F : KoszulFiltration W) (u w : Vertex) (r : ℕ)
    (x : ModCarrier W u ⊤) (hx : x ∈ (quotMod W u ⊤).grade w r) (hx0 : x ≠ 0) :
    r = 0 ∧ w = u ∧ x = (x.1, 0, 0, 0) := by
  have htop_ne : (⊤ : Submodule K (Out1 q u → K)) ≠ ⊥ := by
    intro h0
    have hne : Nonempty (Out1 q u) := by
      cases u
      · exact ⟨⟨0, F.pos.1⟩⟩
      · exact ⟨⟨0, F.pos.2.1⟩⟩
      · exact ⟨⟨0, F.pos.2.2⟩⟩
    obtain ⟨i⟩ := hne
    have h1 : unitVec K i ∈ (⊤ : Submodule K (Out1 q u → K)) := trivial
    rw [h0, mem_bot] at h1
    have := congrFun h1 i
    simp [unitVec_apply] at this
  rcases x with ⟨c, m₁, m₂, m₃⟩
  obtain ⟨v₁, rfl⟩ := (⊤ : Submodule K (Out1 q u → K)).mkQ_surjective m₁
  obtain ⟨v₂, rfl⟩ := (products (mulOp W u) ⊤).mkQ_surjective m₂
  obtain ⟨v₃, rfl⟩ := (I3 (⊤ : Submodule K (Out1 q u → K))).mkQ_surjective m₃
  have h1 : (⊤ : Submodule K (Out1 q u → K)).mkQ v₁ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr trivial
  have h2 : (products (mulOp W u) ⊤).mkQ v₂ = 0 := by
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, F.gen u]; trivial
  have h3 : (I3 (⊤ : Submodule K (Out1 q u → K))).mkQ v₃ = 0 := by
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, I3, ite_eq_right htop_ne]; trivial
  rcases r with _ | _ | _ | _ | r
  · by_cases hwu : w = u
    · subst hwu; exact ⟨rfl, rfl, Prod.ext rfl (Prod.ext h1 (Prod.ext h2 h3))⟩
    · exfalso
      simp only [gradeQ, hwu, ↓reduceIte, Submodule.mem_bot] at hx
      exact hx0 hx
  · exfalso; simp only [gradeQ] at hx; split_ifs at hx
    · exact hx0 (Prod.ext hx.1 (Prod.ext h1 (Prod.ext h2 h3)))
    · exact hx0 hx
  · exfalso; simp only [gradeQ] at hx; split_ifs at hx
    · exact hx0 (Prod.ext hx.1 (Prod.ext h1 (Prod.ext h2 h3)))
    · exact hx0 hx
  · exfalso; simp only [gradeQ] at hx; split_ifs at hx
    · exact hx0 (Prod.ext hx.1 (Prod.ext h1 (Prod.ext h2 h3)))
    · exact hx0 hx
  · exact (hx0 hx).elim

/-- Proposition 5.1 + 5.2: a Koszul filtration on the finite multiplication table `F = E^op`
implies `GinzburgRegular W`. -/
theorem KoszulFiltration.regular (F : KoszulFiltration W) : GinzburgRegular W := by
  classical
  rw [regular_iff_bar]
  intro u v m n hn a ha hbar
  by_cases hneg : (m : ℤ) + n < 0
  · have ha0 : a = 0 := by
      have hbot : piece q K u v m n ≤ ⊥ := by
        apply span_le.mpr
        rintro _ ⟨s, ⟨hw, hd⟩, rfl⟩
        have := pathLen_sub_weight s
        omega
      exact hbot ha
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, ha0]⟩
  let p : ℕ := ((m : ℤ) + n).toNat
  have hp_lt : p < m := by omega
  by_cases hp0 : p = 0
  · have ha0 : a = 0 := by
      have hbot : piece q K u v m n ≤ ⊥ := by
        apply span_le.mpr
        rintro _ ⟨s, ⟨hw, hd⟩, rfl⟩
        have hlen := pathLen_sub_weight s
        have hlen0 : s.pathLen = 0 := by omega
        cases s with
        | nil => simp [Path.weight] at hw; omega
        | cons _ _ => simp [pathLen] at hlen0
      exact hbot ha
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, ha0]⟩
  -- Now 1 ≤ p < m! Define finite path index sets at fixed weight m and length k.
  let Idx (k : ℕ) := { s : Path q u v // s.weight = m ∧ s.pathLen = k }
  let (k : ℕ) : Fintype (Idx k) :=
    ((finite_bounded q u v m).subset fun _ hs => hs.1.le).fintype
  let (k : ℕ) : DecidableEq (Idx k) := Classical.decEq _
  let emb (k : ℕ) : (Idx k → K) →ₗ[K] BarPiece (quotMod W u ⊤) v m k :=
    { toFun := fun f =>
        ⟨∑ s : Idx k, Finsupp.single ⟨u, s.val⟩ (f s, 0, 0, 0),
         Submodule.sum_mem _ fun s _ =>
           single_mem_barPiece (quotMod W u ⊤) s.property.2 s.property.1.le (by
             rw [s.property.1, Nat.sub_self]; simp [quotMod_grade, gradeQ])⟩
      map_add' := fun f g => Subtype.ext (by
        change (∑ s : Idx k, Finsupp.single (⟨u, s.val⟩ : Σ w, Path q w v) (f s + g s, 0, 0, 0)) =
          (∑ s : Idx k, Finsupp.single (⟨u, s.val⟩ : Σ w, Path q w v) (f s, 0, 0, 0)) +
          (∑ s : Idx k, Finsupp.single (⟨u, s.val⟩ : Σ w, Path q w v) (g s, 0, 0, 0))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by
          rw [← Finsupp.single_add]; congr 1
          exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp))))
      map_smul' := fun c f => Subtype.ext (by
        change (∑ s : Idx k, Finsupp.single (⟨u, s.val⟩ : Σ w, Path q w v) (c * f s, 0, 0, 0)) =
          c • (∑ s : Idx k, Finsupp.single (⟨u, s.val⟩ : Σ w, Path q w v) (f s, 0, 0, 0))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [Finsupp.smul_single]; congr 1
          exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))) }
  have hemb_apply (k : ℕ) (f : Idx k → K) (s : Idx k) :
      ((emb k f).val ⟨u, s.val⟩).1 = f s := by
    change ((∑ t : Idx k, Finsupp.single (⟨u, t.val⟩ : Σ w, Path q w v) (f t, 0, 0, 0))
      ⟨u, s.val⟩).1 = f s
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · simp
    · intro t _ ht
      have hne : (⟨u, t.val⟩ : Σ w, Path q w v) ≠ ⟨u, s.val⟩ :=
        fun h => ht (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
      rw [Finsupp.single_eq_of_ne hne.symm]
  have hemb_bij (k : ℕ) : Function.Bijective (emb k) := by
    constructor
    · intro f g hfg
      funext s
      rw [← hemb_apply k f s, ← hemb_apply k g s, hfg]
    · intro z
      refine ⟨fun s => (z.val ⟨u, s.val⟩).1, Subtype.ext ?_⟩
      refine Finsupp.ext fun ⟨w, s⟩ => ?_
      by_cases hs : w = u ∧ s.weight = m ∧ s.pathLen = k
      · obtain ⟨hwu, hw, hl⟩ := hs
        subst w
        let s' : Idx k := ⟨s, hw, hl⟩
        have h1 : ((emb k (fun t => (z.val ⟨u, t.val⟩).1)).val ⟨u, s⟩) =
            ((z.val ⟨u, s⟩).1, 0, 0, 0) := by
          change (∑ t : Idx k, Finsupp.single (⟨u, t.val⟩ : Σ w', Path q w' v)
            ((z.val ⟨u, t.val⟩).1, 0, 0, 0)) ⟨u, s⟩ = _
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem s' (Finset.mem_univ _)]
          · simp [s']
          · intro t _ ht
            have hne : (⟨u, t.val⟩ : Σ w', Path q w' v) ≠ ⟨u, s⟩ :=
              fun h => ht (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
            rw [Finsupp.single_eq_of_ne hne.symm]
        rw [h1]
        by_cases hz0 : z.val ⟨u, s⟩ = 0
        · simp [hz0]
        · have hg := (z.property ⟨u, s⟩).1 ⟨hl, hw.le⟩
          rw [hw, Nat.sub_self] at hg
          exact (top_grade_zero F u u 0 _ hg hz0).2.2.symm
      · have hz0 : z.val ⟨w, s⟩ = 0 := by
          by_contra hne
          have hc : s.pathLen = k ∧ s.weight ≤ m := by
            by_contra hc'; exact hne ((z.property ⟨w, s⟩).2 hc')
          obtain ⟨hr, hw', _⟩ := top_grade_zero F u w (m - s.weight) _ ((z.property ⟨w, s⟩).1 hc) hne
          exact hs ⟨hw', by omega, hc.1⟩
        rw [hz0]
        change (∑ t : Idx k, Finsupp.single (⟨u, t.val⟩ : Σ w', Path q w' v)
          ((z.val ⟨u, t.val⟩).1, 0, 0, 0)) ⟨w, s⟩ = 0
        rw [Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro t _
        have hne : (⟨u, t.val⟩ : Σ w', Path q w' v) ≠ ⟨w, s⟩ := by
          intro h
          obtain ⟨hwu, hs'⟩ := Sigma.mk.inj h
          subst w
          cases eq_of_heq hs'
          exact hs ⟨rfl, t.property.1, t.property.2⟩
        rw [Finsupp.single_eq_of_ne hne.symm]
  -- Define the matrices of `-dInt` on `Idx`
  let M (k : ℕ) : Matrix (Idx k) (Idx (k + 1)) K :=
    Matrix.of fun s t => -dIntPath W t.val s.val
  have hdBar_eq (k : ℕ) (f : Idx (k + 1) → K) :
      dBarPiece (quotMod W u ⊤) v m k (emb (k + 1) f) = emb k ((M k).toLin' f) := by
    have hcomp (s : Idx k) : ((dBarPiece (quotMod W u ⊤) v m k (emb (k + 1) f)).val ⟨u, s.val⟩).1 =
        (M k).toLin' f s := by
      change (dBar (quotMod W u ⊤) (∑ t : Idx (k + 1),
        Finsupp.single (⟨u, t.val⟩ : Σ w, Path q w v) (f t, 0, 0, 0)) ⟨u, s.val⟩).1 = _
      rw [map_sum, Finsupp.finsetSum_apply, Prod.fst_sum]
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases ht : t.val with _ | ⟨g, r⟩
      · have := t.property.2; rw [ht] at this; simp [pathLen] at this
      · rw [dBar_single_cons, top_act_zero F, Finsupp.single_zero, zero_sub, Finsupp.neg_apply,
          Prod.fst_neg]
        have hlift : (liftBar (K := K) (v₀ := v) ((f t, 0, 0, 0) : ModCarrier W u ⊤)
            (dIntPath W (.cons g r)) ⟨u, s.val⟩).1 = f t * dIntPath W (.cons g r) s.val := by
          generalize dIntPath W (.cons g r) = c
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy => simp [hx, hy, mul_add]
          | single q' coeff =>
            have he : Finsupp.single q' coeff = coeff • (basis q' : Chains q K u v) := by
              simp [basis, Finsupp.smul_single]
            rw [he, map_smul, liftBar_basis, Finsupp.smul_apply, Finsupp.smul_apply,
              Prod.smul_fst, smul_eq_mul, basis]
            by_cases hqs : q' = s.val
            · subst hqs; simp [mul_comm]
            · have hne : (⟨u, q'⟩ : Σ w, Path q w v) ≠ ⟨u, s.val⟩ :=
                fun h => hqs (eq_of_heq (Sigma.mk.inj h).2)
              rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hqs)]; simp
        rw [hlift]; ring
    obtain ⟨g, hg⟩ := (hemb_bij k).2 (dBarPiece (quotMod W u ⊤) v m k (emb (k + 1) f))
    rw [← hg]
    congr 1
    funext s
    rw [← hemb_apply k g s, hg, hcomp s]
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp0
  have hexM : Function.Exact (M (p' + 1)).toLin' (M p').toLin' := by
    intro y
    constructor
    · intro hy
      have hz0 : dBarPiece (quotMod W u ⊤) v m p' (emb (p' + 1) y) = 0 := by
        rw [hdBar_eq p' y, hy, map_zero]
      obtain ⟨z, hz⟩ := F.bar_exact v u m p' (by omega) (emb (p' + 1) y) hz0
      obtain ⟨x, rfl⟩ := (hemb_bij (p' + 2)).2 z
      rw [hdBar_eq (p' + 1) x] at hz
      exact ⟨x, (hemb_bij (p' + 1)).1 hz⟩
    · rintro ⟨x, rfl⟩
      apply (hemb_bij p').1
      rw [map_zero, ← hdBar_eq p', ← hdBar_eq (p' + 1)]
      apply Subtype.ext
      exact dBar_squared (quotMod W u ⊤) _
  have hexMT : Function.Exact (Matrix.transpose (M p')).toLin' (Matrix.transpose (M (p' + 1))).toLin' :=
    exact_transpose (M (p' + 1)) (M p') hexM
  have hpiece_zero (k : ℕ) (d : ℤ) (hk : (k : ℤ) = (m : ℤ) + d)
      (c : Chains q K u v) (hc : c ∈ piece q K u v m d)
      (t : Path q u v) (ht : ¬(t.weight = m ∧ t.pathLen = k)) : c t = 0 := by
    have hle : piece q K u v m d ≤
        { carrier := { x | x t = 0 }
          add_mem' := fun {x y} hx hy => by
            change x t = 0 at hx; change y t = 0 at hy
            change (x + y) t = 0; simp [hx, hy]
          zero_mem' := by change (0 : Chains q K u v) t = 0; simp
          smul_mem' := fun r x hx => by
            change x t = 0 at hx; change (r • x) t = 0; simp [hx] } := by
      apply span_le.mpr
      rintro _ ⟨s, ⟨hw, hd⟩, rfl⟩
      have hlen := pathLen_sub_weight s
      have hst : s ≠ t := by
        intro h; subst h; exact ht ⟨hw, by omega⟩
      change (basis s : Chains q K u v) t = 0
      simp [basis, Finsupp.single_eq_of_ne hst.symm]
    exact hle hc
  have hbar_sum (k : ℕ) (g : Idx k → K) (t : Idx (k + 1)) :
      (bar W (∑ s : Idx k, g s • (basis s.val : Chains q K u v))) t.val =
        -((Matrix.transpose (M k)).toLin' g t) := by
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, bar_basis, Finsupp.smul_apply, smul_eq_mul, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dIntPath_apply, mul_comm]
  have ha_eq : a = ∑ s : Idx (p' + 1), a s.val • (basis s.val : Chains q K u v) := by
    ext t
    rw [Finsupp.finsetSum_apply]
    by_cases ht : t.weight = m ∧ t.pathLen = p' + 1
    · let t' : Idx (p' + 1) := ⟨t, ht⟩
      rw [Finset.sum_eq_single_of_mem t' (Finset.mem_univ _)]
      · simp [t', basis]
      · intro s _ hst
        have hne : s.val ≠ t := fun h => hst (Subtype.ext h)
        simp [basis, Finsupp.single_eq_of_ne hne.symm]
    · rw [hpiece_zero (p' + 1) n (by omega) a ha t ht]
      symm
      apply Finset.sum_eq_zero
      intro s _
      have hne : s.val ≠ t := fun h => ht (h ▸ s.property)
      simp [basis, Finsupp.single_eq_of_ne hne.symm]
  let f : Idx (p' + 1) → K := fun s => a s.val
  have hf_ker : (Matrix.transpose (M (p' + 1))).toLin' f = 0 := by
    funext t
    have h1 := hbar_sum (p' + 1) f t
    rw [← ha_eq, hbar, Finsupp.zero_apply] at h1
    exact neg_eq_zero.mp h1.symm
  obtain ⟨g, hg⟩ := (hexMT f).mp hf_ker
  let b : Chains q K u v := -(∑ s : Idx p', g s • (basis s.val : Chains q K u v))
  have hb_mem : b ∈ piece q K u v m (n - 1) := by
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    apply basis_mem s.val s.property.1
    have := pathLen_sub_weight s.val
    have := s.property.1
    have := s.property.2
    omega
  have hbarb_mem : bar W b ∈ piece q K u v m n := by
    rw [← twist_twice 0 (bar W b), twist_bar]
    have hdm : d W (twist 0 b) ∈ piece q K u v m ((n - 1) + 1) := d_mem W (twist_mem hb_mem)
    rw [sub_add_cancel] at hdm
    exact twist_mem hdm
  refine ⟨b, hb_mem, ?_⟩
  ext t
  by_cases ht : t.weight = m ∧ t.pathLen = p' + 1
  · let t' : Idx (p' + 1) := ⟨t, ht⟩
    change (bar W b) t'.val = f t'
    simp only [b, map_neg, Finsupp.neg_apply]
    rw [hbar_sum p' g t', neg_neg]
    exact congrFun hg t'
  · rw [hpiece_zero (p' + 1) n (by omega) (bar W b) hbarb_mem t ht,
      hpiece_zero (p' + 1) n (by omega) a ha t ht]

end HomotopyAndExactness
end TriangularGinzburg.Koszul
