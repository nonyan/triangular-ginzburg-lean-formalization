module

public import TriangularGinzburg.Certificate.CoordFiltration
public import TriangularGinzburg.Numeric.Cover
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-! Proposition 7.1: bridge extension preserves direct coordinate certificates
and all four bridge conditions, allowing arbitrary finite iteration. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Certificate

open DG Koszul

/-- A coordinate certificate in cyclic order `(X, Z, Y)` equipped with a bridge
anchor `(α, z₀)` and a family of admissible color subsets `allowed`. -/
structure BridgeCert (X Z Y : Type) [Fintype X] [Fintype Z] [Fintype Y]
    [DecidableEq X] [DecidableEq Z] [DecidableEq Y] where
  nonemptyX : Nonempty X
  nonemptyZ : Nonempty Z
  nonemptyY : Nonempty Y
  supp : X → Z → Y → Prop
  xz : ∀ x z y y', supp x z y → supp x z y' → y = y'
  xy : ∀ x y z z', supp x z y → supp x z' y → z = z'
  zy : ∀ z y x x', supp x z y → supp x' z y → x = x'
  usedX : ∀ x, ∃ z y, supp x z y
  usedZ : ∀ z, ∃ x y, supp x z y
  usedY : ∀ y, ∃ x z, supp x z y
  famX : Set (Set X)
  famZ : Set (Set Z)
  famY : Set (Set Y)
  emptyX : ∅ ∈ famX
  emptyZ : ∅ ∈ famZ
  emptyY : ∅ ∈ famY
  univX : Set.univ ∈ famX
  univZ : Set.univ ∈ famZ
  univY : Set.univ ∈ famY
  α : X
  z₀ : Z
  allowed : Set (Finset X)
  bridge1 : ∀ y, ¬ supp α z₀ y
  bridge3 : ∀ L ∈ allowed, L.Nonempty ∧ α ∉ L ∧ (L : Set X)ᶜ ∈ famX ∧
    imageSet supp (L : Set X)ᶜ = Set.univ
  stepX : ∀ U ∈ famX, U.Nonempty →
    ∃ J ∈ famX, ∃ x, x ∉ J ∧ U = insert x J ∧
      (colonSet supp J x).Nonempty ∧
      colonSet supp J x ∈ famZ ∧
      imageSet (fun z y x => supp x z y) (colonSet supp J x) = {i | J.Nonempty ∨ i ≠ x}
  stepZ : ∀ U ∈ famZ, U.Nonempty →
    ∃ J ∈ famZ, ∃ z, z ∉ J ∧ U = insert z J ∧
      (colonSet (fun z y x => supp x z y) J z).Nonempty ∧
      colonSet (fun z y x => supp x z y) J z ∈ famY ∧
      imageSet (fun y x z => supp x z y) (colonSet (fun z y x => supp x z y) J z) =
        {j | J.Nonempty ∨ j ≠ z} ∧
      (z = z₀ → imageSet (fun z y x => supp x z y) U = imageSet (fun z y x => supp x z y) J)
  stepY : ∀ U ∈ famY, U.Nonempty →
    ∃ J ∈ famY, ∃ y, y ∉ J ∧ U = insert y J ∧
      (colonSet (fun y x z => supp x z y) J y).Nonempty ∧
      colonSet (fun y x z => supp x z y) J y ∈ famX ∧
      imageSet supp (colonSet (fun y x z => supp x z y) J y) = {k | J.Nonempty ∨ k ≠ y} ∧
      ∀ L ∈ allowed, (colonSet (fun y x z => supp x z y) J y ∩ insert α (L : Set X)).Nonempty

namespace BridgeCert

section Extend

variable {X Z Y : Type} [Fintype X] [Fintype Z] [Fintype Y]
  [DecidableEq X] [DecidableEq Z] [DecidableEq Y]

abbrev suppZ (C : BridgeCert X Z Y) : Z → Y → X → Prop := fun z y x => C.supp x z y
abbrev suppY (C : BridgeCert X Z Y) : Y → X → Z → Prop := fun y x z => C.supp x z y

theorem imageSet_insert {A B D : Type*} (S : A → B → D → Prop) (J : Set A) (a : A) :
    imageSet S (insert a J) = imageSet S {a} ∪ imageSet S J := by
  ext d
  simp only [imageSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | hx, b, h⟩
    · exact Or.inl ⟨x, rfl, b, h⟩
    · exact Or.inr ⟨x, hx, b, h⟩
  · rintro (⟨x, rfl, b, h⟩ | ⟨x, hx, b, h⟩)
    · exact ⟨x, Or.inl rfl, b, h⟩
    · exact ⟨x, Or.inr hx, b, h⟩

/-- Part (a): deleting the bridge vertex `z₀` preserves `B_Z` on every state in `famZ`. -/
theorem erase_z0_image (C : BridgeCert X Z Y) :
    ∀ U ∈ C.famZ, imageSet C.suppZ (U \ {C.z₀}) = imageSet C.suppZ U := by
  classical
  suffices h : ∀ n (U : Set Z), U.ncard = n → U ∈ C.famZ →
      imageSet C.suppZ (U \ {C.z₀}) = imageSet C.suppZ U by
    intro U hU
    exact h U.ncard U rfl hU
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hcard hU
    by_cases hne : U.Nonempty
    · obtain ⟨J, hJ, z, hzJ, rfl, _, _, _, hbr⟩ := C.stepZ U hU hne
      have hJcard : J.ncard < n := by
        subst hcard
        exact Set.ncard_lt_ncard (Set.ssubset_insert hzJ) (Set.toFinite _)
      have hih := ih _ hJcard J rfl hJ
      by_cases hzz : z = C.z₀
      · subst hzz
        have hdel : insert C.z₀ J \ {C.z₀} = J \ {C.z₀} := by
          ext w; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hw, hne'⟩
            · exact (hne' rfl).elim
            · exact ⟨hw, hne'⟩
          · rintro ⟨hw, hne'⟩
            exact ⟨Or.inr hw, hne'⟩
        rw [hdel, hih, ← hbr rfl]
      · have hdel : insert z J \ {C.z₀} = insert z (J \ {C.z₀}) := by
          ext w; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hw, hne'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw, hne'⟩
          · rintro (rfl | ⟨hw, hne'⟩)
            · exact ⟨Or.inl rfl, hzz⟩
            · exact ⟨Or.inr hw, hne'⟩
        rw [hdel, imageSet_insert, imageSet_insert, hih]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

theorem erase_z0_nonempty (C : BridgeCert X Z Y) {U : Set Z}
    (hU : U ∈ C.famZ) (hne : U.Nonempty) : (U \ {C.z₀}).Nonempty := by
  by_contra h0
  have heq : U \ {C.z₀} = ∅ := Set.not_nonempty_iff_eq_empty.mp h0
  have hsub : U ⊆ {C.z₀} := fun z hz => by
    by_contra hne'
    exact Set.notMem_empty z (heq ▸ ⟨hz, hne'⟩)
  have hUeq : U = {C.z₀} := by
    obtain ⟨z, hz⟩ := hne
    have hzz : z = C.z₀ := hsub hz
    subst hzz
    ext w
    exact ⟨fun hw => hsub hw, fun hw => by rw [Set.mem_singleton_iff.mp hw]; exact hz⟩
  have him := C.erase_z0_image U hU
  rw [heq, hUeq] at him
  obtain ⟨x, y, hxy⟩ := C.usedZ C.z₀
  have hx : x ∈ imageSet C.suppZ {C.z₀} := ⟨C.z₀, rfl, y, hxy⟩
  rw [← him] at hx
  obtain ⟨_, hmem, _, _⟩ := hx
  exact hmem

theorem erase_z0_step (C : BridgeCert X Z Y) {U : Set Z}
    (hU : U ∈ C.famZ) (hne : (U \ {C.z₀}).Nonempty) :
    ∃ J ∈ C.famZ, ∃ z, z ≠ C.z₀ ∧ z ∉ J \ {C.z₀} ∧ U \ {C.z₀} = insert z (J \ {C.z₀}) ∧
      (colonSet C.suppZ J z).Nonempty ∧
      colonSet C.suppZ J z ∈ C.famY ∧
      imageSet C.suppY (colonSet C.suppZ J z) = {j | J.Nonempty ∨ j ≠ z} ∧
      (J.Nonempty ↔ (J \ {C.z₀}).Nonempty) := by
  have hUne : U.Nonempty := hne.mono Set.diff_subset
  obtain ⟨J, hJ, z, hzJ, hUJ, hDne, hDmem, hDim, _⟩ := C.stepZ U hU hUne
  by_cases hzz : z = C.z₀
  · subst hzz
    have hJU : J = U \ {C.z₀} := by
      rw [hUJ]
      ext w; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hw; exact ⟨Or.inr hw, fun h => hzJ (h ▸ hw)⟩
      · rintro ⟨rfl | hw, hne'⟩
        · exact (hne' rfl).elim
        · exact hw
    have hJne : J.Nonempty := hJU ▸ hne
    obtain ⟨J', hJ', z', hz'J', hJJ', hD'ne, hD'mem, hD'im, _⟩ := C.stepZ J hJ hJne
    have hz'0 : z' ≠ C.z₀ := fun h => by
      have : z' ∈ U \ {C.z₀} := hJU ▸ hJJ' ▸ Set.mem_insert _ _
      exact this.2 h
    have hz0J' : C.z₀ ∉ J' := fun h => by
      have : C.z₀ ∈ U \ {C.z₀} := hJU ▸ hJJ' ▸ Set.mem_insert_of_mem _ h
      exact this.2 rfl
    have hJ'eq : J' \ {C.z₀} = J' := by
      ext w; simp only [Set.mem_diff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hw heq; exact hz0J' (heq ▸ hw)
    refine ⟨J', hJ', z', hz'0, by rwa [hJ'eq], by rw [← hJU, hJJ', hJ'eq],
      hD'ne, hD'mem, hD'im, by rw [hJ'eq]⟩
  · have hdel : U \ {C.z₀} = insert z (J \ {C.z₀}) := by
      rw [hUJ]
      ext w; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hw, hne'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hw, hne'⟩
      · rintro (rfl | ⟨hw, hne'⟩)
        · exact ⟨Or.inl rfl, hzz⟩
        · exact ⟨Or.inr hw, hne'⟩
    refine ⟨J, hJ, z, hzz, fun h => hzJ h.1, hdel, hDne, hDmem, hDim,
      ⟨fun h => C.erase_z0_nonempty hJ h, fun h => h.mono Set.diff_subset⟩⟩

/-- One bridge extension step (Proposition 7.1): given `L ∈ C.allowed`, adjoin
one new `Y`-arrow `none` and `|L|` new `Z`-arrows `{β : X // β ∈ L}`, keeping
`X` and `C.allowed` unchanged. -/
def extend (C : BridgeCert X Z Y) (L : Finset X) (hL : L ∈ C.allowed) :
    BridgeCert X (Z ⊕ {β : X // β ∈ L}) (Option Y) := by
  classical
  have hLne : L.Nonempty := (C.bridge3 L hL).1
  have hαL : C.α ∉ L := (C.bridge3 L hL).2.1
  have hHL_mem : (L : Set X)ᶜ ∈ C.famX := (C.bridge3 L hL).2.2.1
  have hHL_im : imageSet C.supp (L : Set X)ᶜ = Set.univ := (C.bridge3 L hL).2.2.2
  let γ : X := hLne.choose
  have hγL : γ ∈ L := hLne.choose_spec
  let supp' : X → (Z ⊕ {β : X // β ∈ L}) → (Option Y) → Prop := fun x z' y' =>
    match z', y' with
    | .inl z, .some y => C.supp x z y
    | .inl z, .none => x = C.α ∧ z = C.z₀
    | .inr _, .some _ => False
    | .inr β, .none => x = β.val
  let suppZ' : (Z ⊕ {β : X // β ∈ L}) → (Option Y) → X → Prop := fun z' y' x => supp' x z' y'
  let suppY' : (Option Y) → X → (Z ⊕ {β : X // β ∈ L}) → Prop := fun y' x z' => supp' x z' y'
  have hxz' : ∀ x z' y₁ y₂, supp' x z' y₁ → supp' x z' y₂ → y₁ = y₂ := by
    intro x z' y₁ y₂ h1 h2
    cases z' <;> cases y₁ <;> cases y₂
    · rfl
    · obtain ⟨rfl, rfl⟩ := h1; exact (C.bridge1 _ h2).elim
    · obtain ⟨rfl, rfl⟩ := h2; exact (C.bridge1 _ h1).elim
    · exact congrArg Option.some (C.xz _ _ _ _ h1 h2)
    · rfl
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
  have hxy' : ∀ x y' z₁ z₂, supp' x z₁ y' → supp' x z₂ y' → z₁ = z₂ := by
    intro x y' z₁ z₂ h1 h2
    cases y' <;> cases z₁ <;> cases z₂
    · exact congrArg Sum.inl (h1.2.trans h2.2.symm)
    · exfalso; exact hαL (h1.1 ▸ h2 ▸ ‹{β : X // β ∈ L}›.property)
    · exfalso; exact hαL (h2.1 ▸ h1 ▸ ‹{β : X // β ∈ L}›.property)
    · exact congrArg Sum.inr (Subtype.ext (h1.symm.trans h2))
    · exact congrArg Sum.inl (C.xy _ _ _ _ h1 h2)
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
  have hzy' : ∀ z' y' x₁ x₂, supp' x₁ z' y' → supp' x₂ z' y' → x₁ = x₂ := by
    intro z' y' x₁ x₂ h1 h2
    cases z' <;> cases y'
    · exact h1.1.trans h2.1.symm
    · exact C.zy _ _ _ _ h1 h2
    · exact h1.trans h2.symm
    · exact h1.elim
  have husedX' : ∀ x, ∃ z' y', supp' x z' y' := fun x => by
    obtain ⟨z, y, h⟩ := C.usedX x; exact ⟨.inl z, .some y, h⟩
  have husedZ' : ∀ z', ∃ x y', supp' x z' y' := by
    rintro (z | β)
    · obtain ⟨x, y, h⟩ := C.usedZ z; exact ⟨x, .some y, h⟩
    · exact ⟨β.val, .none, rfl⟩
  have husedY' : ∀ y', ∃ x z', supp' x z' y' := by
    rintro (_ | y)
    · exact ⟨C.α, .inl C.z₀, rfl, rfl⟩
    · obtain ⟨x, z, h⟩ := C.usedY y; exact ⟨x, .inl z, h⟩
  -- Key sets from §7.2 (b)
  let E : Set (Z ⊕ {β : X // β ∈ L}) := insert (.inl C.z₀) (Set.range Sum.inr)
  let Gfam : Set (Set (Z ⊕ {β : X // β ∈ L})) := (fun U : Set Z => Sum.inl '' (U \ {C.z₀})) '' C.famZ
  let Tfam : Set (Set (Z ⊕ {β : X // β ∈ L})) :=
    insert Set.univ
      { T : Set (Z ⊕ {β : X // β ∈ L}) | ∃ J ∈ C.famX, ∃ x, x ∉ J ∧ insert x J ∈ C.famX ∧
        (colonSet C.supp J x).Nonempty ∧
        colonSet C.supp J x ∈ C.famZ ∧
        imageSet C.suppZ (colonSet C.supp J x) = {i | J.Nonempty ∨ i ≠ x} ∧
        T = colonSet supp' J x }
  let Dfam : Set (Set Y) :=
    { D ∈ C.famY | D.Nonempty ∧ C.z₀ ∈ imageSet C.suppY D }
  let famX' : Set (Set X) := C.famX
  let famZ' : Set (Set (Z ⊕ {β : X // β ∈ L})) :=
    Gfam ∪ { P : Set (Z ⊕ {β : X // β ∈ L}) | ∃ T ∈ Tfam, T \ E ⊆ P ∧ P ⊆ T }
  let famY' : Set (Set (Option Y)) :=
    (fun U : Set Y => Option.some '' U) '' C.famY ∪
    (fun D : Set Y => insert Option.none (Option.some '' D)) '' Dfam
  -- Helper lemmas for images under supp'
  have himX' (J : Set X) :
      imageSet supp' J =
        (Option.some '' imageSet C.supp J) ∪
          (if (J ∩ insert C.α (L : Set X)).Nonempty then {Option.none} else ∅) := by
    ext y'
    cases y' with
    | none =>
      simp only [imageSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_image,
        reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨x, hxJ, z', h⟩
        have hmem : x ∈ J ∩ insert C.α (L : Set X) := by
          cases z' with
          | inl z => exact ⟨hxJ, Or.inl h.1⟩
          | inr β => exact ⟨hxJ, Or.inr (h ▸ β.property)⟩
        rw [if_pos ⟨x, hmem⟩]; rfl
      · intro h
        split_ifs at h with hne
        · obtain ⟨x, hxJ, rfl | hxL⟩ := hne
          · exact ⟨C.α, hxJ, .inl C.z₀, rfl, rfl⟩
          · exact ⟨x, hxJ, .inr ⟨x, hxL⟩, rfl⟩
        · exact h.elim
    | some y =>
      simp only [imageSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Option.some.injEq]
      constructor
      · rintro ⟨x, hxJ, z', h⟩
        left
        cases z' with
        | inl z => exact ⟨y, ⟨x, hxJ, z, h⟩, rfl⟩
        | inr β => exact h.elim
      · rintro (⟨y₁, ⟨x, hxJ, z, h⟩, rfl⟩ | h)
        · exact ⟨x, hxJ, .inl z, h⟩
        · split_ifs at h
          · exact nomatch h
          · exact h.elim
  have himZ'_inl (U : Set Z) (hz0 : C.z₀ ∉ U) :
      imageSet suppZ' (Sum.inl '' U) = imageSet C.suppZ U := by
    ext x
    simp only [imageSet, Set.mem_setOf_eq, Set.mem_image, suppZ', suppZ]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, y', h⟩
      cases y' with
      | none => exact (hz0 (h.2 ▸ hz)).elim
      | some y => exact ⟨z, hz, y, h⟩
    · rintro ⟨z, hz, y, h⟩
      exact ⟨.inl z, ⟨z, hz, rfl⟩, .some y, h⟩
  have himY'_some (U : Set Y) :
      imageSet suppY' (Option.some '' U) = Sum.inl '' imageSet C.suppY U := by
    ext z'
    simp only [imageSet, Set.mem_setOf_eq, Set.mem_image, suppY', suppY]
    cases z' with
    | inl z =>
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, x, h⟩
        exact ⟨z, ⟨y, hy, x, h⟩, rfl⟩
      · rintro ⟨z₁, ⟨y, hy, x, h⟩, hzz⟩
        cases Sum.inl.inj hzz
        exact ⟨.some y, ⟨y, hy, rfl⟩, x, h⟩
    | inr β =>
      constructor
      · rintro ⟨_, ⟨y, _, rfl⟩, x, h⟩; exact h.elim
      · rintro ⟨_, _, h⟩; exact nomatch h
  have himY'_insert_none (D : Set Y) (hz0 : C.z₀ ∈ imageSet C.suppY D) :
      imageSet suppY' (insert Option.none (Option.some '' D)) =
        (Sum.inl '' imageSet C.suppY D) ∪ Set.range Sum.inr := by
    rw [imageSet_insert, himY'_some]
    ext z'
    cases z' with
    | inl z =>
      simp only [imageSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_image, Set.mem_range, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro (⟨_, rfl, x, rfl, rfl⟩ | ⟨z₁, hz₁, rfl⟩)
        · exact ⟨C.z₀, hz0, rfl⟩
        · exact ⟨z₁, hz₁, rfl⟩
      · rintro ⟨z₁, hz₁, rfl⟩
        exact Or.inr ⟨z₁, hz₁, rfl⟩
    | inr β =>
      simp only [imageSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_image, Set.mem_range, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq, exists_eq, iff_true]
      exact Or.inl ⟨.none, rfl, β.val, rfl⟩
  -- Key property of every T ∈ Tfam: T \ E ∈ Gfam, T \ E is nonempty, and every e ∈ T ∩ E
  -- adds no new elements to imageSet suppZ'.
  have hT_props (T : Set (Z ⊕ {β : X // β ∈ L})) (hT : T ∈ Tfam) :
      T \ E ∈ Gfam ∧ (T \ E).Nonempty ∧
      ∀ e ∈ T, e ∈ E → imageSet suppZ' {e} ⊆ imageSet suppZ' (T \ E) := by
    rcases hT with rfl | ⟨J, hJ, x, hxJ, hUx, hDne, hDmem, hDim, rfl⟩
    · -- T = Set.univ
      have hdiff : (Set.univ : Set (Z ⊕ {β : X // β ∈ L})) \ E = Sum.inl '' ((Set.univ : Set Z) \ {C.z₀}) := by
        ext z'; cases z' with
        | inl z => simp [E]
        | inr β => simp [E]
      have hG : (Set.univ : Set (Z ⊕ {β : X // β ∈ L})) \ E ∈ Gfam := ⟨Set.univ, C.univZ, hdiff.symm⟩
      have hne : ((Set.univ : Set (Z ⊕ {β : X // β ∈ L})) \ E).Nonempty := by
        rw [hdiff]
        obtain ⟨z, hz⟩ := C.erase_z0_nonempty C.univZ ⟨C.z₀, trivial⟩
        exact ⟨.inl z, z, hz, rfl⟩
      refine ⟨hG, hne, ?_⟩
      intro e _ _ x' _
      rw [hdiff, himZ'_inl _ (fun h => h.2 rfl), C.erase_z0_image _ C.univZ]
      obtain ⟨z, y, hxy⟩ := C.usedX x'
      exact ⟨z, trivial, y, hxy⟩
    · -- T = colonSet supp' J x
      let D := colonSet C.supp J x
      have hdiff : colonSet supp' J x \ E = Sum.inl '' (D \ {C.z₀}) := by
        ext z'; cases z' with
        | inr β => simp [E]
        | inl z =>
          simp only [Set.mem_diff, Set.mem_image, Sum.inl.injEq, exists_eq_right, E,
            Set.mem_insert_iff, Set.mem_range, reduceCtorEq, exists_false, or_false,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hc, hne⟩
            refine ⟨fun y hxy => ?_, hne⟩
            have hmem := hc (.some y) hxy
            rw [himX'] at hmem
            rcases hmem with ⟨y', hy', hyy⟩ | hmem
            · exact Option.some.inj hyy ▸ hy'
            · split_ifs at hmem
              · exact nomatch hmem
              · exact hmem.elim
          · rintro ⟨hc, hne⟩
            refine ⟨fun y' hxy' => ?_, hne⟩
            cases y' with
            | none => exact (hne hxy'.2).elim
            | some y =>
              rw [himX']
              exact Or.inl ⟨y, hc y hxy', rfl⟩
      have hG : colonSet supp' J x \ E ∈ Gfam := ⟨D, hDmem, hdiff.symm⟩
      have hne : (colonSet supp' J x \ E).Nonempty := by
        rw [hdiff]
        obtain ⟨z, hz⟩ := C.erase_z0_nonempty hDmem hDne
        exact ⟨.inl z, z, hz, rfl⟩
      have him_base : imageSet suppZ' (colonSet supp' J x \ E) = imageSet C.suppZ D := by
        rw [hdiff, himZ'_inl _ (fun h => h.2 rfl), C.erase_z0_image _ hDmem]
      refine ⟨hG, hne, ?_⟩
      intro e heT heE x' hx'
      rw [him_base]
      obtain ⟨_, rfl, y', hy'⟩ := hx'
      rcases heE with rfl | ⟨β, rfl⟩
      · -- e = inl C.z₀
        cases y' with
        | some y =>
          -- old edge (x', z₀, y): show z₀ ∈ D!
          have hz0D : C.z₀ ∈ D := fun y₁ hy₁ => by
            have hmem := heT (.some y₁) hy₁
            rw [himX'] at hmem
            rcases hmem with ⟨y₂, hy₂, heq⟩ | hmem
            · exact Option.some.inj heq ▸ hy₂
            · split_ifs at hmem
              · exact nomatch hmem
              · exact hmem.elim
          exact ⟨C.z₀, hz0D, y, hy'⟩
        | none =>
          -- new edge (α, z₀, none): x' = α
          obtain ⟨rfl, _⟩ := hy'
          rw [hDim]
          by_cases hJne : J.Nonempty
          · exact Or.inl hJne
          · right
            intro hxa
            subst hxa
            have hmem := heT .none ⟨rfl, rfl⟩
            rw [himX'] at hmem
            rcases hmem with ⟨_, _, heq⟩ | hmem
            · exact nomatch heq
            · have hempty : ¬ (J ∩ insert C.α (L : Set X)).Nonempty :=
                fun ⟨w, hw, _⟩ => hJne ⟨w, hw⟩
              rw [if_neg hempty] at hmem
              exact hmem
      · -- e = inr β
        cases y' with
        | some y => exact hy'.elim
        | none =>
          have hxβ : x' = β.val := hy'
          subst hxβ
          rw [hDim]
          by_cases hJne : J.Nonempty
          · exact Or.inl hJne
          · right
            intro hxβ'
            subst hxβ'
            have hmem := heT .none rfl
            rw [himX'] at hmem
            rcases hmem with ⟨_, _, heq⟩ | hmem
            · exact nomatch heq
            · have hempty : ¬ (J ∩ insert C.α (L : Set X)).Nonempty :=
                fun ⟨w, hw, _⟩ => hJne ⟨w, hw⟩
              rw [if_neg hempty] at hmem
              exact hmem
  -- From hT_props, any P with T \ E ⊆ P ⊆ T has imageSet suppZ' P = imageSet suppZ' (T \ E)!
  have hP_im {T P : Set (Z ⊕ {β : X // β ∈ L})} (hT : T ∈ Tfam) (h1 : T \ E ⊆ P) (h2 : P ⊆ T) :
      imageSet suppZ' P = imageSet suppZ' (T \ E) := by
    obtain ⟨_, _, hall⟩ := hT_props T hT
    apply Set.Subset.antisymm
    · rintro x ⟨e, heP, y', hy'⟩
      by_cases heE : e ∈ E
      · exact hall e (h2 heP) heE ⟨e, rfl, y', hy'⟩
      · exact ⟨e, ⟨h2 heP, heE⟩, y', hy'⟩
    · rintro x ⟨e, he, y', hy'⟩
      exact ⟨e, h1 he, y', hy'⟩
  -- Construct the extended BridgeCert!
  refine
    { nonemptyX := C.nonemptyX
      nonemptyZ := ⟨.inr ⟨γ, hγL⟩⟩
      nonemptyY := ⟨.none⟩
      supp := supp'
      xz := hxz'
      xy := hxy'
      zy := hzy'
      usedX := husedX'
      usedZ := husedZ'
      usedY := husedY'
      famX := famX'
      famZ := famZ'
      famY := famY'
      emptyX := C.emptyX
      emptyZ := Or.inl ⟨∅, C.emptyZ, by simp⟩
      emptyY := Or.inl ⟨∅, C.emptyY, by simp⟩
      univX := C.univX
      univZ := Or.inr ⟨Set.univ, Or.inl rfl, Set.diff_subset, Set.Subset.rfl⟩
      univY := Or.inr ⟨Set.univ, ⟨C.univY, ⟨C.nonemptyY.some, trivial⟩, by
        obtain ⟨x, y, h⟩ := C.usedZ C.z₀; exact ⟨y, trivial, x, h⟩⟩, by
        ext y'; cases y' <;> simp⟩
      α := C.α
      z₀ := .inr ⟨γ, hγL⟩
      allowed := C.allowed
      bridge1 := fun y' h => by
        cases y' with
        | some y => exact h
        | none => exact hαL (h ▸ hγL)
      bridge3 := fun L' hL' => by
        obtain ⟨hL'ne, hαL', hHL'_mem, hHL'_im⟩ := C.bridge3 L' hL'
        refine ⟨hL'ne, hαL', hHL'_mem, ?_⟩
        rw [himX', hHL'_im]
        have hαmem : (L' : Set X)ᶜ ∩ insert C.α (L : Set X) |>.Nonempty :=
          ⟨C.α, by simpa using hαL', Or.inl rfl⟩
        rw [if_pos hαmem]
        ext y'; cases y' <;> simp
      stepX := ?_
      stepZ := ?_
      stepY := ?_ }
  · -- Row 1: stepX
    intro U hU hUne
    obtain ⟨J, hJ, x, hxJ, hUJ, hDne, hDmem, hDim⟩ := C.stepX U hU hUne
    have hTmem : colonSet supp' J x ∈ Tfam :=
      Or.inr ⟨J, hJ, x, hxJ, hUJ ▸ hU, hDne, hDmem, hDim, rfl⟩
    obtain ⟨_, hTne, _⟩ := hT_props _ hTmem
    have himT : imageSet suppZ' (colonSet supp' J x) = {i | J.Nonempty ∨ i ≠ x} := by
      rw [hP_im hTmem Set.diff_subset Set.Subset.rfl]
      have hdiff : colonSet supp' J x \ E = Sum.inl '' (colonSet C.supp J x \ {C.z₀}) := by
        ext z'; cases z' with
        | inr β => simp [E]
        | inl z =>
          simp only [Set.mem_diff, Set.mem_image, Sum.inl.injEq, exists_eq_right, E,
            Set.mem_insert_iff, Set.mem_range, reduceCtorEq, exists_false, or_false,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hc, hne⟩
            refine ⟨fun y hxy => ?_, hne⟩
            have hmem := hc (.some y) hxy
            rw [himX'] at hmem
            rcases hmem with ⟨y', hy', hyy⟩ | hmem
            · exact Option.some.inj hyy ▸ hy'
            · split_ifs at hmem
              · exact nomatch hmem
              · exact hmem.elim
          · rintro ⟨hc, hne⟩
            refine ⟨fun y' hxy' => ?_, hne⟩
            cases y' with
            | none => exact (hne hxy'.2).elim
            | some y => rw [himX']; exact Or.inl ⟨y, hc y hxy', rfl⟩
      rw [hdiff, himZ'_inl _ (fun h => h.2 rfl), C.erase_z0_image _ hDmem, hDim]
    exact ⟨J, hJ, x, hxJ, hUJ, hTne.mono Set.diff_subset,
      Or.inr ⟨_, hTmem, Set.diff_subset, Set.Subset.rfl⟩, himT⟩
  · -- Rows 2 & 5: stepZ
    intro P hP hPne
    rcases hP with ⟨U, hU, rfl⟩ | ⟨T, hT, hsub1, hsub2⟩
    · -- Row 2: P ∈ Gfam, P = inl '' (U \ {z₀})
      have hUne : (U \ {C.z₀}).Nonempty := by
        obtain ⟨_, z, hz, _⟩ := hPne; exact ⟨z, hz⟩
      obtain ⟨J, hJ, z, hz0, hzJ, hUJ, hDne, hDmem, hDim, hJiff⟩ := C.erase_z0_step hU hUne
      have hJ'mem : Sum.inl '' (J \ {C.z₀}) ∈ famZ' := Or.inl ⟨J, hJ, rfl⟩
      have hcol : colonSet suppZ' (Sum.inl '' (J \ {C.z₀})) (.inl z) =
          insert Option.none (Option.some '' colonSet C.suppZ J z) := by
        ext y'
        cases y' with
        | none =>
          simp only [colonSet, Set.mem_setOf_eq, Set.mem_insert_iff, true_or, iff_true]
          intro x h; exact (hz0 h.2).elim
        | some y =>
          simp only [colonSet, Set.mem_setOf_eq, Set.mem_insert_iff, reduceCtorEq, false_or,
            Set.mem_image, Option.some.injEq, exists_eq_right]
          rw [himZ'_inl _ (fun h => h.2 rfl), C.erase_z0_image _ hJ]
      have hz0im : C.z₀ ∈ imageSet C.suppY (colonSet C.suppZ J z) := by
        rw [hDim]; exact Or.inr hz0.symm
      have hD'mem : insert Option.none (Option.some '' colonSet C.suppZ J z) ∈ famY' :=
        Or.inr ⟨_, ⟨hDmem, hDne, hz0im⟩, rfl⟩
      have himD' : imageSet suppY' (insert Option.none (Option.some '' colonSet C.suppZ J z)) =
          {w : Z ⊕ {β : X // β ∈ L} | (Sum.inl '' (J \ {C.z₀}) : Set (Z ⊕ {β : X // β ∈ L})).Nonempty ∨ w ≠ .inl z} := by
        rw [himY'_insert_none _ hz0im, hDim]
        ext z'; cases z' with
        | inl w =>
          simp only [Set.mem_union, Set.mem_image, Set.mem_range, reduceCtorEq, exists_false,
            or_false, Sum.inl.injEq, exists_eq_right, Set.mem_setOf_eq, ne_eq]
          constructor
          · rintro (hJne | hwz)
            · left; obtain ⟨z₁, hz₁⟩ := hJiff.mp hJne; exact ⟨.inl z₁, z₁, hz₁, rfl⟩
            · exact Or.inr hwz
          · rintro (⟨_, z₁, hz₁, _⟩ | hwz)
            · exact Or.inl (hJiff.mpr ⟨z₁, hz₁⟩)
            · exact Or.inr hwz
        | inr β =>
          simp
      refine ⟨Sum.inl '' (J \ {C.z₀}), hJ'mem, .inl z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨w, hw, heq⟩; exact hzJ (Sum.inl.inj heq ▸ hw)
      · beta_reduce; rw [hUJ, Set.image_insert_eq]
      · rw [hcol]; exact ⟨.none, Or.inl rfl⟩
      · rwa [hcol]
      · rwa [hcol]
      · intro h; exact nomatch h
    · -- Row 5 (or falls back to Row 2 if P = T \ E)
      by_cases hPE : (P ∩ E).Nonempty
      · obtain ⟨e, heP, heE⟩ := hPE
        let J' := P \ {e}
        have hJ'1 : T \ E ⊆ J' := fun w hw => ⟨hsub1 hw, fun heq => hw.2 (heq ▸ heE)⟩
        have hJ'2 : J' ⊆ T := Set.diff_subset.trans hsub2
        have hJ'mem : J' ∈ famZ' := Or.inr ⟨T, hT, hJ'1, hJ'2⟩
        have hJ'ne : J'.Nonempty := (hT_props T hT).2.1.mono hJ'1
        have hPe : P = insert e J' := by
          ext w
          constructor
          · intro hw
            by_cases h : w = e
            · exact Or.inl h
            · exact Or.inr ⟨hw, h⟩
          · rintro (rfl | ⟨hw, _⟩)
            · exact heP
            · exact hw
        have him_eq : imageSet suppZ' P = imageSet suppZ' J' := by
          rw [hP_im hT hsub1 hsub2, hP_im hT hJ'1 hJ'2]
        have hcol : colonSet suppZ' J' e = Set.univ := by
          ext y'
          simp only [colonSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro x hx
          have : x ∈ imageSet suppZ' P := ⟨e, heP, y', hx⟩
          rwa [him_eq] at this
        have himY_univ : imageSet suppY' (Set.univ : Set (Option Y)) = Set.univ := by
          ext z'; simp only [imageSet, Set.mem_setOf_eq, Set.mem_univ, true_and, iff_true]
          obtain ⟨x, y', h⟩ := husedZ' z'; exact ⟨y', x, h⟩
        refine ⟨J', hJ'mem, e, fun h => h.2 rfl, hPe, ?_, ?_, ?_, fun _ => him_eq⟩
        · rw [hcol]; exact ⟨.none, trivial⟩
        · rw [hcol]
          exact Or.inr ⟨Set.univ, ⟨C.univY, ⟨C.nonemptyY.some, trivial⟩, by
            obtain ⟨x, y, h⟩ := C.usedZ C.z₀; exact ⟨y, trivial, x, h⟩⟩, by
            ext y'; cases y' <;> simp⟩
        · rw [hcol, himY_univ]
          ext w; simp [hJ'ne]
      · -- P ∩ E = ∅, so P = T \ E ∈ Gfam!
        have hPeq : P = T \ E := by
          apply Set.Subset.antisymm
          · intro w hw; exact ⟨hsub2 hw, fun hwE => hPE ⟨w, hw, hwE⟩⟩
          · exact hsub1
        obtain ⟨U, hU, hUeq⟩ := (hT_props T hT).1
        have hPU : P = Sum.inl '' (U \ {C.z₀}) := hPeq.trans hUeq.symm
        subst hPU
        have hUne : (U \ {C.z₀}).Nonempty := by
          obtain ⟨_, z, hz, _⟩ := hPne; exact ⟨z, hz⟩
        obtain ⟨J, hJ, z, hz0, hzJ, hUJ, hDne, hDmem, hDim, hJiff⟩ := C.erase_z0_step hU hUne
        have hJ'mem : Sum.inl '' (J \ {C.z₀}) ∈ famZ' := Or.inl ⟨J, hJ, rfl⟩
        have hcol : colonSet suppZ' (Sum.inl '' (J \ {C.z₀})) (.inl z) =
            insert Option.none (Option.some '' colonSet C.suppZ J z) := by
          ext y'
          cases y' with
          | none =>
            simp only [colonSet, Set.mem_setOf_eq, Set.mem_insert_iff, true_or, iff_true]
            intro x h; exact (hz0 h.2).elim
          | some y =>
            simp only [colonSet, Set.mem_setOf_eq, Set.mem_insert_iff, reduceCtorEq, false_or,
              Set.mem_image, Option.some.injEq, exists_eq_right]
            rw [himZ'_inl _ (fun h => h.2 rfl), C.erase_z0_image _ hJ]
        have hz0im : C.z₀ ∈ imageSet C.suppY (colonSet C.suppZ J z) := by
          rw [hDim]; exact Or.inr hz0.symm
        have hD'mem : insert Option.none (Option.some '' colonSet C.suppZ J z) ∈ famY' :=
          Or.inr ⟨_, ⟨hDmem, hDne, hz0im⟩, rfl⟩
        have himD' : imageSet suppY' (insert Option.none (Option.some '' colonSet C.suppZ J z)) =
            {w : Z ⊕ {β : X // β ∈ L} | (Sum.inl '' (J \ {C.z₀}) : Set (Z ⊕ {β : X // β ∈ L})).Nonempty ∨ w ≠ .inl z} := by
          rw [himY'_insert_none _ hz0im, hDim]
          ext z'; cases z' with
          | inl w =>
            simp only [Set.mem_union, Set.mem_image, Set.mem_range, reduceCtorEq, exists_false,
              or_false, Sum.inl.injEq, exists_eq_right, Set.mem_setOf_eq, ne_eq]
            constructor
            · rintro (hJne | hwz)
              · left; obtain ⟨z₁, hz₁⟩ := hJiff.mp hJne; exact ⟨.inl z₁, z₁, hz₁, rfl⟩
              · exact Or.inr hwz
            · rintro (⟨_, z₁, hz₁, _⟩ | hwz)
              · exact Or.inl (hJiff.mpr ⟨z₁, hz₁⟩)
              · exact Or.inr hwz
          | inr β => simp
        refine ⟨Sum.inl '' (J \ {C.z₀}), hJ'mem, .inl z, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨w, hw, heq⟩; exact hzJ (Sum.inl.inj heq ▸ hw)
        · beta_reduce; rw [hUJ, Set.image_insert_eq]
        · rw [hcol]; exact ⟨.none, Or.inl rfl⟩
        · rwa [hcol]
        · rwa [hcol]
        · intro h; exact nomatch h
  · -- Rows 3 & 4: stepY
    intro V hV hVne
    rcases hV with ⟨U, hU, rfl⟩ | ⟨D, ⟨hDmem, hDne, hz0D⟩, rfl⟩
    · -- Row 3: V = some '' U
      have hUne : U.Nonempty := by
        obtain ⟨_, y, hy, _⟩ := hVne; exact ⟨y, hy⟩
      obtain ⟨J, hJ, y, hyJ, hUJ, hDne, hDmem, hDim, hbr4⟩ := C.stepY U hU hUne
      have hcol : colonSet suppY' (Option.some '' J) (.some y) = colonSet C.suppY J y := by
        ext x
        simp only [colonSet, Set.mem_setOf_eq, himY'_some, suppY', suppY]
        constructor
        · intro h z hz
          obtain ⟨z₁, hz₁, heq⟩ := h (.inl z) hz
          exact Sum.inl.inj heq ▸ hz₁
        · intro h z' hz'
          cases z' with
          | inl z => exact ⟨z, h z hz', rfl⟩
          | inr β => exact hz'.elim
      have himX_D : imageSet supp' (colonSet C.suppY J y) =
          {w | (Option.some '' J).Nonempty ∨ w ≠ .some y} := by
        rw [himX', hDim, if_pos (hbr4 L hL)]
        ext y'; cases y' with
        | none => simp
        | some w =>
          simp only [Set.mem_union, Set.mem_image, Option.some.injEq, exists_eq_right,
            Set.mem_singleton_iff, reduceCtorEq, or_false, Set.mem_setOf_eq, ne_eq]
          constructor
          · rintro (hJne | hwy)
            · left; obtain ⟨y₁, hy₁⟩ := hJne; exact ⟨.some y₁, y₁, hy₁, rfl⟩
            · exact Or.inr hwy
          · rintro (⟨_, y₁, hy₁, _⟩ | hwy)
            · exact Or.inl ⟨y₁, hy₁⟩
            · exact Or.inr hwy
      refine ⟨Option.some '' J, Or.inl ⟨J, hJ, rfl⟩, .some y, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨w, hw, heq⟩; exact hyJ (Option.some.inj heq ▸ hw)
      · rw [hUJ]; exact Set.image_insert_eq
      · rwa [hcol]
      · rwa [hcol]
      · rwa [hcol]
      · rw [hcol]; exact hbr4
    · -- Row 4: V = insert none (some '' D)
      have hcol : colonSet suppY' (Option.some '' D) Option.none = (L : Set X)ᶜ := by
        ext x
        simp only [colonSet, Set.mem_setOf_eq, himY'_some, suppY', Set.mem_compl_iff,
          Finset.mem_coe]
        constructor
        · intro hx hxL
          have hmem := hx (.inr ⟨x, hxL⟩) rfl
          obtain ⟨_, _, heq⟩ := hmem
          exact nomatch heq
        · intro hxL z' hz'
          cases z' with
          | inl z => exact ⟨C.z₀, hz0D, congrArg Sum.inl hz'.2.symm⟩
          | inr β => exact (hxL (hz' ▸ β.property)).elim
      have himX_HL : imageSet supp' (L : Set X)ᶜ =
          {w | (Option.some '' D).Nonempty ∨ w ≠ Option.none} := by
        rw [himX', hHL_im]
        have hαmem : ((L : Set X)ᶜ ∩ insert C.α (L : Set X)).Nonempty :=
          ⟨C.α, by simpa using hαL, Or.inl rfl⟩
        rw [if_pos hαmem]
        have hD'ne : (Option.some '' D).Nonempty := by
          obtain ⟨y, hy⟩ := hDne; exact ⟨.some y, y, hy, rfl⟩
        ext y'; cases y' <;> simp [hD'ne]
      refine ⟨Option.some '' D, Or.inl ⟨D, hDmem, rfl⟩, .none, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_, _, h⟩; exact nomatch h
      · rw [hcol]; exact ⟨C.α, by simpa using hαL⟩
      · rwa [hcol]
      · rwa [hcol]
      · rw [hcol]; intro L' _; exact ⟨C.α, by simpa using hαL, Or.inl rfl⟩

/-- Transport a `BridgeCert X Z Y` to a `CoordCert` on `⟨|X|, |Z|, |Y|⟩`. -/
def toCoordCert (C : BridgeCert X Z Y) :
    CoordCert ⟨Fintype.card X, Fintype.card Z, Fintype.card Y⟩ :=
  let eX : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let eZ : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let eY : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
  let supp' : Fin (Fintype.card X) → Fin (Fintype.card Z) → Fin (Fintype.card Y) → Prop :=
    fun i j k => C.supp (eX i) (eZ j) (eY k)
  have hpos : (⟨Fintype.card X, Fintype.card Z, Fintype.card Y⟩ : ArrowCounts).Positive :=
    ⟨Fintype.card_pos_iff.mpr C.nonemptyX,
     Fintype.card_pos_iff.mpr C.nonemptyZ,
     Fintype.card_pos_iff.mpr C.nonemptyY⟩
  have hcolA (J : Set X) (x : X) :
      colonSet supp' (eX ⁻¹' J) (eX.symm x) = eZ ⁻¹' colonSet C.supp J x := by
    ext j
    simp only [colonSet, Set.mem_setOf_eq, Set.mem_preimage, imageSet, supp', Equiv.apply_symm_apply]
    constructor
    · intro h y hy
      obtain ⟨i, hi, j', h'⟩ := h (eY.symm y) (by simpa using hy)
      exact ⟨eX i, hi, eZ j', by simpa using h'⟩
    · intro h k hk
      obtain ⟨x', hx', z', h'⟩ := h (eY k) hk
      exact ⟨eX.symm x', by simpa using hx', eZ.symm z', by simpa using h'⟩
  have hcolB (J : Set Z) (z : Z) :
      colonSet (fun j k i => supp' i j k) (eZ ⁻¹' J) (eZ.symm z) =
        eY ⁻¹' colonSet C.suppZ J z := by
    ext k
    simp only [colonSet, Set.mem_setOf_eq, Set.mem_preimage, imageSet, supp', suppZ,
      Equiv.apply_symm_apply]
    constructor
    · intro h x hx
      obtain ⟨j, hj, k', h'⟩ := h (eX.symm x) (by simpa using hx)
      exact ⟨eZ j, hj, eY k', by simpa using h'⟩
    · intro h i hi
      obtain ⟨z', hz', y', h'⟩ := h (eX i) hi
      exact ⟨eZ.symm z', by simpa using hz', eY.symm y', by simpa using h'⟩
  have hcolC (J : Set Y) (y : Y) :
      colonSet (fun k i j => supp' i j k) (eY ⁻¹' J) (eY.symm y) =
        eX ⁻¹' colonSet C.suppY J y := by
    ext i
    simp only [colonSet, Set.mem_setOf_eq, Set.mem_preimage, imageSet, supp', suppY,
      Equiv.apply_symm_apply]
    constructor
    · intro h z hz
      obtain ⟨k, hk, i', h'⟩ := h (eZ.symm z) (by simpa using hz)
      exact ⟨eY k, hk, eX i', by simpa using h'⟩
    · intro h j hj
      obtain ⟨y', hy', x', h'⟩ := h (eZ j) hj
      exact ⟨eY.symm y', by simpa using hy', eX.symm x', by simpa using h'⟩
  have himA (U : Set X) : imageSet supp' (eX ⁻¹' U) = eY ⁻¹' imageSet C.supp U := by
    ext k; simp only [imageSet, Set.mem_setOf_eq, Set.mem_preimage, supp']
    constructor
    · rintro ⟨i, hi, j, h⟩; exact ⟨eX i, hi, eZ j, h⟩
    · rintro ⟨x, hx, z, h⟩; exact ⟨eX.symm x, by simpa using hx, eZ.symm z, by simpa using h⟩
  have himB (U : Set Z) :
      imageSet (fun j k i => supp' i j k) (eZ ⁻¹' U) = eX ⁻¹' imageSet C.suppZ U := by
    ext i; simp only [imageSet, Set.mem_setOf_eq, Set.mem_preimage, supp', suppZ]
    constructor
    · rintro ⟨j, hj, k, h⟩; exact ⟨eZ j, hj, eY k, h⟩
    · rintro ⟨z, hz, y, h⟩; exact ⟨eZ.symm z, by simpa using hz, eY.symm y, by simpa using h⟩
  have himC (U : Set Y) :
      imageSet (fun k i j => supp' i j k) (eY ⁻¹' U) = eZ ⁻¹' imageSet C.suppY U := by
    ext j; simp only [imageSet, Set.mem_setOf_eq, Set.mem_preimage, supp', suppY]
    constructor
    · rintro ⟨k, hk, i, h⟩; exact ⟨eY k, hk, eX i, h⟩
    · rintro ⟨y, hy, x, h⟩; exact ⟨eY.symm y, by simpa using hy, eX.symm x, by simpa using h⟩
  { pos := hpos
    supp := supp'
    xy := fun i j k₁ k₂ h1 h2 => eY.injective (C.xz _ _ _ _ h1 h2)
    xz := fun i k j₁ j₂ h1 h2 => eZ.injective (C.xy _ _ _ _ h1 h2)
    yz := fun j k i₁ i₂ h1 h2 => eX.injective (C.zy _ _ _ _ h1 h2)
    usedX := fun i => by obtain ⟨z, y, h⟩ := C.usedX (eX i); exact ⟨eZ.symm z, eY.symm y, by simpa [supp'] using h⟩
    usedY := fun j => by obtain ⟨x, y, h⟩ := C.usedZ (eZ j); exact ⟨eX.symm x, eY.symm y, by simpa [supp'] using h⟩
    usedZ := fun k => by obtain ⟨x, z, h⟩ := C.usedY (eY k); exact ⟨eX.symm x, eZ.symm z, by simpa [supp'] using h⟩
    famA := (fun U => eX ⁻¹' U) '' C.famX
    famB := (fun U => eZ ⁻¹' U) '' C.famZ
    famC := (fun U => eY ⁻¹' U) '' C.famY
    emptyA := ⟨∅, C.emptyX, rfl⟩
    emptyB := ⟨∅, C.emptyZ, rfl⟩
    emptyC := ⟨∅, C.emptyY, rfl⟩
    univA := ⟨Set.univ, C.univX, rfl⟩
    univB := ⟨Set.univ, C.univZ, rfl⟩
    univC := ⟨Set.univ, C.univY, rfl⟩
    stepA := by
      rintro _ ⟨U, hU, rfl⟩ hne
      have hUne : U.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨eX i, hi⟩
      obtain ⟨J, hJ, x, hxJ, rfl, hDne, hDmem, hDim⟩ := C.stepX U hU hUne
      refine ⟨eX ⁻¹' J, ⟨J, hJ, rfl⟩, eX.symm x, by simpa using hxJ, ?_, ?_, ?_, ?_⟩
      · ext i; simp [eX.eq_symm_apply]
      · rw [hcolA]; obtain ⟨z, hz⟩ := hDne; exact ⟨eZ.symm z, by simpa using hz⟩
      · rw [hcolA]; exact ⟨_, hDmem, rfl⟩
      · rw [hcolA, himB, hDim]
        ext i; simp only [Set.mem_preimage, Set.mem_setOf_eq, ne_eq, eX.eq_symm_apply]
        constructor
        · rintro (⟨w, hw⟩ | hne')
          · exact Or.inl ⟨eX.symm w, by simpa using hw⟩
          · exact Or.inr (fun h => hne' h)
        · rintro (⟨i', hi'⟩ | hne')
          · exact Or.inl ⟨eX i', hi'⟩
          · exact Or.inr (fun h => hne' h)
    stepB := by
      rintro _ ⟨U, hU, rfl⟩ hne
      have hUne : U.Nonempty := by obtain ⟨j, hj⟩ := hne; exact ⟨eZ j, hj⟩
      obtain ⟨J, hJ, z, hzJ, rfl, hDne, hDmem, hDim, _⟩ := C.stepZ U hU hUne
      refine ⟨eZ ⁻¹' J, ⟨J, hJ, rfl⟩, eZ.symm z, by simpa using hzJ, ?_, ?_, ?_, ?_⟩
      · ext j; simp [eZ.eq_symm_apply]
      · rw [hcolB]; obtain ⟨y, hy⟩ := hDne; exact ⟨eY.symm y, by simpa using hy⟩
      · rw [hcolB]; exact ⟨_, hDmem, rfl⟩
      · rw [hcolB, himC, hDim]
        ext j; simp only [Set.mem_preimage, Set.mem_setOf_eq, ne_eq, eZ.eq_symm_apply]
        constructor
        · rintro (⟨w, hw⟩ | hne')
          · exact Or.inl ⟨eZ.symm w, by simpa using hw⟩
          · exact Or.inr (fun h => hne' h)
        · rintro (⟨j', hj'⟩ | hne')
          · exact Or.inl ⟨eZ j', hj'⟩
          · exact Or.inr (fun h => hne' h)
    stepC := by
      rintro _ ⟨U, hU, rfl⟩ hne
      have hUne : U.Nonempty := by obtain ⟨k, hk⟩ := hne; exact ⟨eY k, hk⟩
      obtain ⟨J, hJ, y, hyJ, rfl, hDne, hDmem, hDim, _⟩ := C.stepY U hU hUne
      refine ⟨eY ⁻¹' J, ⟨J, hJ, rfl⟩, eY.symm y, by simpa using hyJ, ?_, ?_, ?_, ?_⟩
      · ext k; simp [eY.eq_symm_apply]
      · rw [hcolC]; obtain ⟨x, hx⟩ := hDne; exact ⟨eX.symm x, by simpa using hx⟩
      · rw [hcolC]; exact ⟨_, hDmem, rfl⟩
      · rw [hcolC, himA, hDim]
        ext k; simp only [Set.mem_preimage, Set.mem_setOf_eq, ne_eq, eY.eq_symm_apply]
        constructor
        · rintro (⟨w, hw⟩ | hne')
          · exact Or.inl ⟨eY.symm w, by simpa using hw⟩
          · exact Or.inr (fun h => hne' h)
        · rintro (⟨k', hk'⟩ | hne')
          · exact Or.inl ⟨eY k', hk'⟩
          · exact Or.inr (fun h => hne' h) }

/-- Repeatedly extend a `BridgeCert` `n` times using a fixed color set `L ∈ C.allowed`,
producing a good-fibers integral potential on `bridgeCounts ⟨|X|, |Y|, |Z|⟩ L.card n`
in `(X, Y, Z)` order! -/
theorem goodFibers_of_bridge (C : BridgeCert X Z Y) :
    ∃ W : Potential ⟨Fintype.card X, Fintype.card Y, Fintype.card Z⟩ ℤ, GoodFibers W :=
  ⟨swapBC C.toCoordCert.potential, goodFibers_swapBC C.toCoordCert.goodFibers⟩

/-- Inductive bridge extension `n` times with one fixed `L ∈ C.allowed`, preserving `allowed`. -/
theorem extendN_exists (C : BridgeCert X Z Y) (L : Finset X) (hL : L ∈ C.allowed) (n : ℕ) :
    ∃ (Z' Y' : Type) (_ : Fintype Z') (_ : Fintype Y') (_ : DecidableEq Z') (_ : DecidableEq Y')
      (C' : BridgeCert X Z' Y'),
      C'.allowed = C.allowed ∧
      Fintype.card Z' = Fintype.card Z + L.card * n ∧
      Fintype.card Y' = Fintype.card Y + n := by
  induction n with
  | zero =>
    exact ⟨Z, Y, inferInstance, inferInstance, inferInstance, inferInstance, C, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Z₁, Y₁, _, _, _, _, C₁, hall, hcardZ, hcardY⟩ := ih
    let C₂ := C₁.extend L (hall.symm ▸ hL)
    refine ⟨Z₁ ⊕ {β : X // β ∈ L}, Option Y₁, inferInstance, inferInstance,
      inferInstance, inferInstance, C₂, hall, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_coe, hcardZ, Nat.mul_succ]; omega
    · simp only [Fintype.card_option, hcardY]; omega

/-- Corollary of Proposition 7.1 for a single color set `L ∈ C.allowed`. -/
theorem bridge_family_one (C : BridgeCert X Z Y) (L : Finset X) (hL : L ∈ C.allowed) (n : ℕ) :
    ∃ W : Potential (bridgeCounts ⟨Fintype.card X, Fintype.card Y, Fintype.card Z⟩ L.card n) ℤ,
      GoodFibers W := by
  obtain ⟨Z', Y', _, _, _, _, C', _, hcardZ, hcardY⟩ := C.extendN_exists L hL n
  have heq : (⟨Fintype.card X, Fintype.card Y', Fintype.card Z'⟩ : ArrowCounts) =
      bridgeCounts ⟨Fintype.card X, Fintype.card Y, Fintype.card Z⟩ L.card n := by
    simp [bridgeCounts, hcardY, hcardZ]
  rw [← heq]
  exact C'.goodFibers_of_bridge

/-- Corollary of Proposition 7.1 for two color sets `L₁, L₂ ∈ C.allowed` (used for the second bridge family). -/
theorem bridge_family_two (C : BridgeCert X Z Y)
    (L₁ L₂ : Finset X) (hL₁ : L₁ ∈ C.allowed) (hL₂ : L₂ ∈ C.allowed) (m n : ℕ) :
    ∃ W : Potential
      (bridgeCounts (bridgeCounts ⟨Fintype.card X, Fintype.card Y, Fintype.card Z⟩ L₁.card m) L₂.card n) ℤ,
      GoodFibers W := by
  obtain ⟨Z₁, Y₁, _, _, _, _, C₁, hall₁, hcardZ₁, hcardY₁⟩ := C.extendN_exists L₁ hL₁ m
  obtain ⟨Z₂, Y₂, _, _, _, _, C₂, _, hcardZ₂, hcardY₂⟩ := C₁.extendN_exists L₂ (hall₁.symm ▸ hL₂) n
  have heq : (⟨Fintype.card X, Fintype.card Y₂, Fintype.card Z₂⟩ : ArrowCounts) =
      bridgeCounts (bridgeCounts ⟨Fintype.card X, Fintype.card Y, Fintype.card Z⟩ L₁.card m) L₂.card n := by
    simp [bridgeCounts, hcardY₁, hcardZ₁, hcardY₂, hcardZ₂]
  rw [← heq]
  exact C₂.goodFibers_of_bridge

end Extend

end BridgeCert
end TriangularGinzburg.Certificate
