module

public import TriangularGinzburg.Koszul.BarFiltration
public import TriangularGinzburg.DG.Rotate
public import TriangularGinzburg.DG.Reverse
public import TriangularGinzburg.Witness

/-! Soundness of direct coordinate certificates (§7.1) via Proposition 5.2
(`KoszulFiltration.regular`), plus cyclic/reversal transport `(X,Z,Y) → (X,Y,Z)`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Certificate

open DG Koszul Submodule

/-- A direct coordinate certificate on `(Fin q.a, Fin q.b, Fin q.c)` in cyclic order `(A,B,C)`. -/
structure CoordCert (q : ArrowCounts) where
  pos : q.Positive
  supp : Fin q.a → Fin q.b → Fin q.c → Prop
  xy : ∀ x y z z', supp x y z → supp x y z' → z = z'
  xz : ∀ x z y y', supp x y z → supp x y' z → y = y'
  yz : ∀ y z x x', supp x y z → supp x' y z → x = x'
  usedX : ∀ x, ∃ y z, supp x y z
  usedY : ∀ y, ∃ x z, supp x y z
  usedZ : ∀ z, ∃ x y, supp x y z
  famA : Set (Set (Fin q.a))
  famB : Set (Set (Fin q.b))
  famC : Set (Set (Fin q.c))
  emptyA : ∅ ∈ famA
  emptyB : ∅ ∈ famB
  emptyC : ∅ ∈ famC
  univA : Set.univ ∈ famA
  univB : Set.univ ∈ famB
  univC : Set.univ ∈ famC
  stepA : ∀ U ∈ famA, U.Nonempty →
    ∃ J ∈ famA, ∃ x, x ∉ J ∧ U = insert x J ∧
      (colonSet supp J x).Nonempty ∧
      colonSet supp J x ∈ famB ∧
      imageSet (fun y z x => supp x y z) (colonSet supp J x) = {i | J.Nonempty ∨ i ≠ x}
  stepB : ∀ U ∈ famB, U.Nonempty →
    ∃ J ∈ famB, ∃ y, y ∉ J ∧ U = insert y J ∧
      (colonSet (fun y z x => supp x y z) J y).Nonempty ∧
      colonSet (fun y z x => supp x y z) J y ∈ famC ∧
      imageSet (fun z x y => supp x y z) (colonSet (fun y z x => supp x y z) J y) =
        {j | J.Nonempty ∨ j ≠ y}
  stepC : ∀ U ∈ famC, U.Nonempty →
    ∃ J ∈ famC, ∃ z, z ∉ J ∧ U = insert z J ∧
      (colonSet (fun z x y => supp x y z) J z).Nonempty ∧
      colonSet (fun z x y => supp x y z) J z ∈ famA ∧
      imageSet supp (colonSet (fun z x y => supp x y z) J z) = {k | J.Nonempty ∨ k ≠ z}

namespace CoordCert

variable {q : ArrowCounts} (C : CoordCert q)

private theorem ker_dotWith_unitVec {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (x : I) (v : I → K) :
    v ∈ LinearMap.ker (dotWith (unitVec K x)) ↔ v x = 0 := by
  rw [LinearMap.mem_ker, dotWith]
  simp [unitVec_apply, ite_mul]

private theorem unitVec_ne_zero {I K : Type*} [DecidableEq I] [Field K] (x : I) :
    unitVec K x ≠ 0 := by
  intro h
  have := congrFun h x
  simp [unitVec_apply] at this

private theorem space_eq_bot_iff {I K : Type*} [Field K] {U : Set I} :
    space K U = ⊥ ↔ ¬ U.Nonempty := by
  classical
  constructor
  · intro h hne
    exact space_nonzero (K := K) hne h
  · intro hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, space_empty]

/-- Any potential over any field whose nonzero support equals `C.supp` admits a `KoszulFiltration`. -/
def koszulFiltration {K : Type*} [Field K] (W : Potential q K)
    (hsupp : ∀ x y z, W x y z ≠ 0 ↔ C.supp x y z) : KoszulFiltration W where
  pos := C.pos
  fam u := match u with
    | .A => space K '' C.famA
    | .B => space K '' C.famB
    | .C => space K '' C.famC
  bot_mem u := by
    cases u
    · exact ⟨∅, C.emptyA, space_empty⟩
    · exact ⟨∅, C.emptyB, space_empty⟩
    · exact ⟨∅, C.emptyC, space_empty⟩
  top_mem u := by
    cases u
    · exact ⟨Set.univ, C.univA, space_univ⟩
    · exact ⟨Set.univ, C.univB, space_univ⟩
    · exact ⟨Set.univ, C.univC, space_univ⟩
  gen u := by
    cases u
    · exact products_full hsupp C.xy C.usedZ
    · exact products_full (fun y z x => hsupp x y z) C.yz (fun x => by
        obtain ⟨y, z, h⟩ := C.usedX x; exact ⟨y, z, h⟩)
    · exact products_full (fun z x y => hsupp x y z)
        (fun z x y y' h h' => C.xz x z y y' h h') (fun y => by
        obtain ⟨x, z, h⟩ := C.usedY y; exact ⟨z, x, h⟩)
  step u := by
    cases u
    · rintro _ ⟨U, hU, rfl⟩ hne
      have hUne : U.Nonempty := by
        by_contra h0
        exact hne ((space_eq_bot_iff (K := K)).mpr h0)
      obtain ⟨J, hJ, x, hxJ, rfl, hDne, hDmem, hDim⟩ := C.stepA U hU hUne
      have hcs := coordinate_step (K := K) hsupp C.xy C.xz C.yz hxJ rfl rfl hDne hDim
      refine ⟨space K J, ⟨J, hJ, rfl⟩, unitVec K x, space K (colonSet C.supp J x),
        ⟨_, hDmem, rfl⟩, unitVec_ne_zero x, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, ?_⟩
      ext v
      have h2 := hcs.2.2.2.2.2.1 v
      by_cases hJne : J.Nonempty
      · have hJb : space K J ≠ ⊥ := space_nonzero hJne
        simp only [if_neg hJb, Submodule.mem_top, iff_true]
        exact h2.mpr (Or.inl hJne)
      · have hJb : space K J = ⊥ := (space_eq_bot_iff (K := K)).mpr hJne
        rw [if_pos hJb, ker_dotWith_unitVec]
        exact h2.trans (by simp [hJne])
    · rintro _ ⟨U, hU, rfl⟩ hne
      have hUne : U.Nonempty := by
        by_contra h0
        exact hne ((space_eq_bot_iff (K := K)).mpr h0)
      obtain ⟨J, hJ, y, hyJ, rfl, hDne, hDmem, hDim⟩ := C.stepB U hU hUne
      have hcs := coordinate_step (K := K) (S := fun y z x => C.supp x y z)
        (T := fun y z x => W x y z)
        (fun y z x => hsupp x y z) (fun y z x x' h h' => C.yz y z x x' h h')
        (fun y x z z' h h' => C.xy x y z z' h h') (fun z x y y' h h' => C.xz x z y y' h h') hyJ rfl rfl hDne hDim
      refine ⟨space K J, ⟨J, hJ, rfl⟩, unitVec K y,
        space K (colonSet (fun y z x => C.supp x y z) J y),
        ⟨_, hDmem, rfl⟩, unitVec_ne_zero y, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, ?_⟩
      ext v
      have h2 := hcs.2.2.2.2.2.1 v
      by_cases hJne : J.Nonempty
      · have hJb : space K J ≠ ⊥ := space_nonzero hJne
        simp only [if_neg hJb, Submodule.mem_top, iff_true]
        exact h2.mpr (Or.inl hJne)
      · have hJb : space K J = ⊥ := (space_eq_bot_iff (K := K)).mpr hJne
        rw [if_pos hJb, ker_dotWith_unitVec]
        exact h2.trans (by simp [hJne])
    · rintro _ ⟨U, hU, rfl⟩ hne
      have hUne : U.Nonempty := by
        by_contra h0
        exact hne ((space_eq_bot_iff (K := K)).mpr h0)
      obtain ⟨J, hJ, z, hzJ, rfl, hDne, hDmem, hDim⟩ := C.stepC U hU hUne
      have hcs := coordinate_step (K := K) (S := fun z x y => C.supp x y z)
        (T := fun z x y => W x y z)
        (fun z x y => hsupp x y z) (fun z x y y' h h' => C.xz x z y y' h h')
        (fun z y x x' h h' => C.yz y z x x' h h') (fun x y z z' h h' => C.xy x y z z' h h') hzJ rfl rfl hDne hDim
      refine ⟨space K J, ⟨J, hJ, rfl⟩, unitVec K z,
        space K (colonSet (fun z x y => C.supp x y z) J z),
        ⟨_, hDmem, rfl⟩, unitVec_ne_zero z, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, ?_⟩
      ext v
      have h2 := hcs.2.2.2.2.2.1 v
      by_cases hJne : J.Nonempty
      · have hJb : space K J ≠ ⊥ := space_nonzero hJne
        simp only [if_neg hJb, Submodule.mem_top, iff_true]
        exact h2.mpr (Or.inl hJne)
      · have hJb : space K J = ⊥ := (space_eq_bot_iff (K := K)).mpr hJne
        rw [if_pos hJb, ker_dotWith_unitVec]
        exact h2.trans (by simp [hJne])

/-- The canonical 0/1 integral potential associated to a coordinate certificate. -/
def potential : Potential q ℤ := fun i j k => by
  classical
  exact if C.supp i j k then 1 else 0

theorem regular_over (K : Type*) [Field K] :
    GinzburgRegular (specialize K C.potential) := by
  apply (C.koszulFiltration (specialize K C.potential) ?_).regular
  intro x y z
  classical
  simp only [specialize, potential]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem goodFibers : GoodFibers C.potential :=
  fun K _ => C.regular_over K

end CoordCert

/-- Swapping the second and third arrow families `(a, c, b) → (a, b, c)` preserves
`GinzburgRegular`, via two rotations followed by reversal (`op (W.rotate.rotate)`). -/
def swapBC {q : ArrowCounts} {R : Type*} (W : Potential ⟨q.a, q.c, q.b⟩ R) : Potential q R :=
  fun i j k => W i k j

theorem ginzburgRegular_swapBC {q : ArrowCounts} {K : Type*} [Field K]
    {W : Potential ⟨q.a, q.c, q.b⟩ K} (h : GinzburgRegular W) :
    GinzburgRegular (swapBC W) := by
  have h1 : GinzburgRegular W.rotate.rotate := h.rotate.rotate
  have h2 : GinzburgRegular (Reverse.op W.rotate.rotate) := h1.reverse
  exact h2

theorem goodFibers_swapBC {q : ArrowCounts} {W : Potential ⟨q.a, q.c, q.b⟩ ℤ}
    (h : GoodFibers W) : GoodFibers (swapBC W) :=
  fun K _ => ginzburgRegular_swapBC (h K)

end TriangularGinzburg.Certificate
