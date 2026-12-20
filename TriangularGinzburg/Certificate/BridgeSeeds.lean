module

public import TriangularGinzburg.Certificate.BridgeExtension
public import TriangularGinzburg.Numeric.Cover

/-! Corollary 7.2: the five direct bridge seeds from `certificates/bridge_direct.json`,
verified by a kernel-checked `Bool` verifier (`decide`) whose soundness constructs
`BridgeCert`, yielding all five infinite bridge families. -/

@[expose] public section

namespace TriangularGinzburg.Certificate

open DG Koszul

/-- Compact bitmask representation of a direct coordinate bridge seed in `(X, Z, Y)` order. -/
structure RawBridgeSeed where
  a : ℕ
  c : ℕ
  b : ℕ
  α : ℕ
  z₀ : ℕ
  allowedMasks : List ℕ
  supp : List (ℕ × ℕ × ℕ)
  /-- Each entry `(U, J, x, D)` uses bitmasks for `U, J, D` and an index for `x`. -/
  stepsX : List (ℕ × ℕ × ℕ × ℕ)
  stepsZ : List (ℕ × ℕ × ℕ × ℕ)
  stepsY : List (ℕ × ℕ × ℕ × ℕ)

/-- Set of `Fin n` indices whose bit is set in `m`. -/
def maskSet {n : ℕ} (m : ℕ) : Set (Fin n) :=
  { i | m.testBit i.val = true }

/-- `Finset` of `Fin n` indices whose bit is set in `m`. -/
def maskFinset (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => m.testBit i.val = true

theorem coe_maskFinset (n m : ℕ) : ((maskFinset n m : Finset (Fin n)) : Set (Fin n)) = maskSet m := by
  ext i
  simp [maskFinset, maskSet]

def fullMask (n : ℕ) : ℕ := 2 ^ n - 1

theorem testBit_fullMask {n i : ℕ} (hi : i < n) : (fullMask n).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem maskSet_zero {n : ℕ} : (maskSet (n := n) 0 : Set (Fin n)) = ∅ := by
  ext i; simp [maskSet]

theorem maskSet_fullMask (n : ℕ) : (maskSet (n := n) (fullMask n) : Set (Fin n)) = Set.univ := by
  ext i; simp [maskSet, testBit_fullMask i.isLt]

def maskNonempty (n m : ℕ) : Bool :=
  (List.range n).any fun i => m.testBit i

def hasMask (steps : List (ℕ × ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  m == 0 || steps.any fun s => s.1 == m

def hasStep (steps : List (ℕ × ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  steps.any fun s => s.1 == m

def memSupp (supp : List (ℕ × ℕ × ℕ)) (x z y : ℕ) : Bool :=
  supp.any fun t => t.1 == x && t.2.1 == z && t.2.2 == y

def inImageX (supp : List (ℕ × ℕ × ℕ)) (uMask y : ℕ) : Bool :=
  supp.any fun t => uMask.testBit t.1 && t.2.2 == y

def inImageZ (supp : List (ℕ × ℕ × ℕ)) (uMask x : ℕ) : Bool :=
  supp.any fun t => uMask.testBit t.2.1 && t.1 == x

def inImageY (supp : List (ℕ × ℕ × ℕ)) (uMask z : ℕ) : Bool :=
  supp.any fun t => uMask.testBit t.2.2 && t.2.1 == z

def inColonX (supp : List (ℕ × ℕ × ℕ)) (jMask x z : ℕ) : Bool :=
  supp.all fun t => !(t.1 == x && t.2.1 == z) || inImageX supp jMask t.2.2

def inColonZ (supp : List (ℕ × ℕ × ℕ)) (jMask z y : ℕ) : Bool :=
  supp.all fun t => !(t.2.1 == z && t.2.2 == y) || inImageZ supp jMask t.1

def inColonY (supp : List (ℕ × ℕ × ℕ)) (jMask y x : ℕ) : Bool :=
  supp.all fun t => !(t.2.2 == y && t.1 == x) || inImageY supp jMask t.2.1

def checkStepX (s : RawBridgeSeed) (st : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (u, j, x, d) := st
  decide (x < s.a) &&
  !(j.testBit x) &&
  ((List.range s.a).all fun i => u.testBit i == (i == x || j.testBit i)) &&
  hasMask s.stepsX j &&
  maskNonempty s.c d &&
  hasStep s.stepsZ d &&
  ((List.range s.c).all fun z => d.testBit z == inColonX s.supp j x z) &&
  ((List.range s.a).all fun i => inImageZ s.supp d i == (maskNonempty s.a j || i != x))

def checkStepZ (s : RawBridgeSeed) (st : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (u, j, z, d) := st
  decide (z < s.c) &&
  !(j.testBit z) &&
  ((List.range s.c).all fun k => u.testBit k == (k == z || j.testBit k)) &&
  hasMask s.stepsZ j &&
  maskNonempty s.b d &&
  hasStep s.stepsY d &&
  ((List.range s.b).all fun y => d.testBit y == inColonZ s.supp j z y) &&
  ((List.range s.c).all fun k => inImageY s.supp d k == (maskNonempty s.c j || k != z)) &&
  (!(z == s.z₀) || (List.range s.a).all fun i => inImageZ s.supp u i == inImageZ s.supp j i)

def checkStepY (s : RawBridgeSeed) (st : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (u, j, y, d) := st
  decide (y < s.b) &&
  !(j.testBit y) &&
  ((List.range s.b).all fun k => u.testBit k == (k == y || j.testBit k)) &&
  hasMask s.stepsY j &&
  maskNonempty s.a d &&
  hasStep s.stepsX d &&
  ((List.range s.a).all fun i => d.testBit i == inColonY s.supp j y i) &&
  ((List.range s.b).all fun k => inImageX s.supp d k == (maskNonempty s.b j || k != y)) &&
  s.allowedMasks.all fun lMask =>
    (List.range s.a).any fun i => d.testBit i && (i == s.α || lMask.testBit i)

def checkBridgeSeed (s : RawBridgeSeed) : Bool :=
  decide (0 < s.a) && decide (0 < s.c) && decide (0 < s.b) &&
  decide (s.α < s.a) && decide (s.z₀ < s.c) &&
  (s.supp.all fun t => decide (t.1 < s.a) && decide (t.2.1 < s.c) && decide (t.2.2 < s.b)) &&
  (s.supp.all fun t1 => s.supp.all fun t2 =>
    (!(t1.1 == t2.1 && t1.2.1 == t2.2.1) || t1.2.2 == t2.2.2) &&
    (!(t1.1 == t2.1 && t1.2.2 == t2.2.2) || t1.2.1 == t2.2.1) &&
    (!(t1.2.1 == t2.2.1 && t1.2.2 == t2.2.2) || t1.1 == t2.1)) &&
  ((List.range s.a).all fun x => s.supp.any fun t => t.1 == x) &&
  ((List.range s.c).all fun z => s.supp.any fun t => t.2.1 == z) &&
  ((List.range s.b).all fun y => s.supp.any fun t => t.2.2 == y) &&
  (s.supp.all fun t => !(t.1 == s.α && t.2.1 == s.z₀)) &&
  (s.allowedMasks.all fun lMask =>
    maskNonempty s.a lMask &&
    !(lMask.testBit s.α) &&
    (s.stepsX.any fun st => (List.range s.a).all fun i => st.1.testBit i == !(lMask.testBit i)) &&
    ((List.range s.b).all fun y => s.supp.any fun t => !(lMask.testBit t.1) && t.2.2 == y)) &&
  hasStep s.stepsX (fullMask s.a) &&
  hasStep s.stepsZ (fullMask s.c) &&
  hasStep s.stepsY (fullMask s.b) &&
  s.stepsX.all (checkStepX s) &&
  s.stepsZ.all (checkStepZ s) &&
  s.stepsY.all (checkStepY s)

section Soundness

theorem maskNonempty_iff {n m : ℕ} :
    maskNonempty n m = true ↔ (maskSet (n := n) m).Nonempty := by
  simp only [maskNonempty, List.any_eq_true, List.mem_range, maskSet, Set.Nonempty,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hi, hbit⟩; exact ⟨⟨i, hi⟩, hbit⟩
  · rintro ⟨i, hbit⟩; exact ⟨i.val, i.isLt, hbit⟩

theorem mem_imageX_iff (s : RawBridgeSeed)
    (hb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b)
    (uMask : ℕ) (y : Fin s.b) :
    inImageX s.supp uMask y.val = true ↔
      y ∈ imageSet (fun (x : Fin s.a) (z : Fin s.c) (y : Fin s.b) => memSupp s.supp x.val z.val y.val = true)
        (maskSet uMask) := by
  simp only [inImageX, imageSet, memSupp, maskSet, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht, hbit, hy⟩
    obtain ⟨h1, h2, _⟩ := hb t ht
    exact ⟨⟨t.1, h1⟩, hbit, ⟨t.2.1, h2⟩, t, ht, ⟨rfl, rfl⟩, hy⟩
  · rintro ⟨x, hx, z, t, ht, ⟨h1, h2⟩, h3⟩
    exact ⟨t, ht, h1 ▸ hx, h3⟩

theorem mem_imageZ_iff (s : RawBridgeSeed)
    (hb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b)
    (uMask : ℕ) (x : Fin s.a) :
    inImageZ s.supp uMask x.val = true ↔
      x ∈ imageSet (fun (z : Fin s.c) (y : Fin s.b) (x : Fin s.a) => memSupp s.supp x.val z.val y.val = true)
        (maskSet uMask) := by
  simp only [inImageZ, imageSet, memSupp, maskSet, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht, hbit, hx⟩
    obtain ⟨_, h2, h3⟩ := hb t ht
    exact ⟨⟨t.2.1, h2⟩, hbit, ⟨t.2.2, h3⟩, t, ht, ⟨hx, rfl⟩, rfl⟩
  · rintro ⟨z, hz, y, t, ht, ⟨h1, h2⟩, _⟩
    exact ⟨t, ht, h2 ▸ hz, h1⟩

theorem mem_imageY_iff (s : RawBridgeSeed)
    (hb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b)
    (uMask : ℕ) (z : Fin s.c) :
    inImageY s.supp uMask z.val = true ↔
      z ∈ imageSet (fun (y : Fin s.b) (x : Fin s.a) (z : Fin s.c) => memSupp s.supp x.val z.val y.val = true)
        (maskSet uMask) := by
  simp only [inImageY, imageSet, memSupp, maskSet, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht, hbit, hz⟩
    obtain ⟨h1, _, h3⟩ := hb t ht
    exact ⟨⟨t.2.2, h3⟩, hbit, ⟨t.1, h1⟩, t, ht, ⟨rfl, hz⟩, rfl⟩
  · rintro ⟨y, hy, x, t, ht, ⟨_, h2⟩, h3⟩
    exact ⟨t, ht, h3 ▸ hy, h2⟩

theorem mem_colonX_iff (s : RawBridgeSeed)
    (hb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b)
    (jMask : ℕ) (x : Fin s.a) (z : Fin s.c) :
    inColonX s.supp jMask x.val z.val = true ↔
      z ∈ colonSet (fun (x : Fin s.a) (z : Fin s.c) (y : Fin s.b) => memSupp s.supp x.val z.val y.val = true)
        (maskSet jMask) x := by
  simp only [inColonX, colonSet, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Set.mem_setOf_eq]
  constructor
  · intro hall y hy
    simp only [memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hy
    obtain ⟨t, ht, ⟨h1, h2⟩, h3⟩ := hy
    rcases hall t ht with (hne | hne) | him
    · exact (hne h1).elim
    · exact (hne h2).elim
    · rw [h3] at him
      exact (mem_imageX_iff s hb jMask y).mp him
  · intro hcol t ht
    by_cases h1 : t.1 = x.val
    · by_cases h2 : t.2.1 = z.val
      · right
        obtain ⟨_, _, h3⟩ := hb t ht
        apply (mem_imageX_iff s hb jMask ⟨t.2.2, h3⟩).mpr
        apply hcol ⟨t.2.2, h3⟩
        simp only [memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨t, ht, ⟨h1, h2⟩, rfl⟩
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

theorem mem_colonZ_iff (s : RawBridgeSeed)
    (hb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b)
    (jMask : ℕ) (z : Fin s.c) (y : Fin s.b) :
    inColonZ s.supp jMask z.val y.val = true ↔
      y ∈ colonSet (fun (z : Fin s.c) (y : Fin s.b) (x : Fin s.a) => memSupp s.supp x.val z.val y.val = true)
        (maskSet jMask) z := by
  simp only [inColonZ, colonSet, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Set.mem_setOf_eq]
  constructor
  · intro hall x hx
    simp only [memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨t, ht, ⟨h1, h2⟩, h3⟩ := hx
    rcases hall t ht with (hne | hne) | him
    · exact (hne h2).elim
    · exact (hne h3).elim
    · rw [h1] at him
      exact (mem_imageZ_iff s hb jMask x).mp him
  · intro hcol t ht
    by_cases h2 : t.2.1 = z.val
    · by_cases h3 : t.2.2 = y.val
      · right
        obtain ⟨h1, _, _⟩ := hb t ht
        apply (mem_imageZ_iff s hb jMask ⟨t.1, h1⟩).mpr
        apply hcol ⟨t.1, h1⟩
        simp only [memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨t, ht, ⟨rfl, h2⟩, h3⟩
      · exact Or.inl (Or.inr h3)
    · exact Or.inl (Or.inl h2)

theorem mem_colonY_iff (s : RawBridgeSeed)
    (hb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b)
    (jMask : ℕ) (y : Fin s.b) (x : Fin s.a) :
    inColonY s.supp jMask y.val x.val = true ↔
      x ∈ colonSet (fun (y : Fin s.b) (x : Fin s.a) (z : Fin s.c) => memSupp s.supp x.val z.val y.val = true)
        (maskSet jMask) y := by
  simp only [inColonY, colonSet, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Set.mem_setOf_eq]
  constructor
  · intro hall z hz
    simp only [memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨t, ht, ⟨h1, h2⟩, h3⟩ := hz
    rcases hall t ht with (hne | hne) | him
    · exact (hne h3).elim
    · exact (hne h1).elim
    · rw [h2] at him
      exact (mem_imageY_iff s hb jMask z).mp him
  · intro hcol t ht
    by_cases h3 : t.2.2 = y.val
    · by_cases h1 : t.1 = x.val
      · right
        obtain ⟨_, h2, _⟩ := hb t ht
        apply (mem_imageY_iff s hb jMask ⟨t.2.1, h2⟩).mpr
        apply hcol ⟨t.2.1, h2⟩
        simp only [memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨t, ht, ⟨h1, rfl⟩, h3⟩
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h3)

/-- Soundness of `checkBridgeSeed`: a `true` check constructs a full `BridgeCert`. -/
noncomputable def RawBridgeSeed.toBridgeCert (s : RawBridgeSeed)
    (h : checkBridgeSeed s = true) : BridgeCert (Fin s.a) (Fin s.c) (Fin s.b) := by
  unfold checkBridgeSeed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  -- Projections rather than `obtain`, so that the data fields of the resulting
  -- certificate do not sit under `And.casesOn` and reduce definitionally.
  have ha := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hc := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hb := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hα := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hz0 := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hsupp_bnd := h.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hproj := h.1.1.1.1.1.1.1.1.1.1.1.2
  have husedX := h.1.1.1.1.1.1.1.1.1.1.2
  have husedZ := h.1.1.1.1.1.1.1.1.1.2
  have husedY := h.1.1.1.1.1.1.1.1.2
  have hbr1 := h.1.1.1.1.1.1.1.2
  have hbr3 := h.1.1.1.1.1.1.2
  have hfullX := h.1.1.1.1.1.2
  have hfullZ := h.1.1.1.1.2
  have hfullY := h.1.1.1.2
  have hstepsX := h.1.1.2
  have hstepsZ := h.1.2
  have hstepsY := h.2
  have hsb : ∀ t ∈ s.supp, t.1 < s.a ∧ t.2.1 < s.c ∧ t.2.2 < s.b := by
    intro t ht
    have h1 := List.all_eq_true.mp hsupp_bnd t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  let supp : Fin s.a → Fin s.c → Fin s.b → Prop :=
    fun x z y => memSupp s.supp x.val z.val y.val = true
  let famX : Set (Set (Fin s.a)) :=
    { U | U = ∅ ∨ ∃ st ∈ s.stepsX, U = maskSet st.1 }
  let famZ : Set (Set (Fin s.c)) :=
    { U | U = ∅ ∨ ∃ st ∈ s.stepsZ, U = maskSet st.1 }
  let famY : Set (Set (Fin s.b)) :=
    { U | U = ∅ ∨ ∃ st ∈ s.stepsY, U = maskSet st.1 }
  let allowed : Set (Finset (Fin s.a)) :=
    (fun m => maskFinset s.a m) '' { m | m ∈ s.allowedMasks }
  have hhasMask {n : ℕ} {steps : List (ℕ × ℕ × ℕ × ℕ)} {m : ℕ}
      (hm : hasMask steps m = true) :
      maskSet (n := n) m = ∅ ∨ ∃ st ∈ steps, maskSet (n := n) m = maskSet st.1 := by
    simp only [hasMask, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hm
    rcases hm with rfl | ⟨st, hst, heq⟩
    · exact Or.inl maskSet_zero
    · exact Or.inr ⟨st, hst, by rw [heq]⟩
  have hhasStep {n : ℕ} {steps : List (ℕ × ℕ × ℕ × ℕ)} {m : ℕ}
      (hm : hasStep steps m = true) :
      ∃ st ∈ steps, maskSet (n := n) m = maskSet st.1 := by
    simp only [hasStep, List.any_eq_true, beq_iff_eq] at hm
    obtain ⟨st, hst, heq⟩ := hm
    exact ⟨st, hst, by rw [heq]⟩
  refine
    { nonemptyX := ⟨⟨0, ha⟩⟩
      nonemptyZ := ⟨⟨0, hc⟩⟩
      nonemptyY := ⟨⟨0, hb⟩⟩
      supp := supp
      xz := fun x z y₁ y₂ h1 h2 => by
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
        obtain ⟨t1, ht1, ⟨hx1, hz1⟩, hy1⟩ := h1
        obtain ⟨t2, ht2, ⟨hx2, hz2⟩, hy2⟩ := h2
        have hp := List.all_eq_true.mp (List.all_eq_true.mp hproj t1 ht1) t2 ht2
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq] at hp
        rcases hp.1.1 with (h | h) | h
        · exact (h (hx1.trans hx2.symm)).elim
        · exact (h (hz1.trans hz2.symm)).elim
        · exact Fin.ext (hy1.symm.trans (h.trans hy2))
      xy := fun x y z₁ z₂ h1 h2 => by
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
        obtain ⟨t1, ht1, ⟨hx1, hz1⟩, hy1⟩ := h1
        obtain ⟨t2, ht2, ⟨hx2, hz2⟩, hy2⟩ := h2
        have hp := List.all_eq_true.mp (List.all_eq_true.mp hproj t1 ht1) t2 ht2
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq] at hp
        rcases hp.1.2 with (h | h) | h
        · exact (h (hx1.trans hx2.symm)).elim
        · exact (h (hy1.trans hy2.symm)).elim
        · exact Fin.ext (hz1.symm.trans (h.trans hz2))
      zy := fun z y x₁ x₂ h1 h2 => by
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
        obtain ⟨t1, ht1, ⟨hx1, hz1⟩, hy1⟩ := h1
        obtain ⟨t2, ht2, ⟨hx2, hz2⟩, hy2⟩ := h2
        have hp := List.all_eq_true.mp (List.all_eq_true.mp hproj t1 ht1) t2 ht2
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq] at hp
        rcases hp.2 with (h | h) | h
        · exact (h (hz1.trans hz2.symm)).elim
        · exact (h (hy1.trans hy2.symm)).elim
        · exact Fin.ext (hx1.symm.trans (h.trans hx2))
      usedX := fun x => by
        have hx := List.all_eq_true.mp husedX x.val (List.mem_range.mpr x.isLt)
        simp only [List.any_eq_true, beq_iff_eq] at hx
        obtain ⟨t, ht, h1⟩ := hx
        obtain ⟨_, h2, h3⟩ := hsb t ht
        refine ⟨⟨t.2.1, h2⟩, ⟨t.2.2, h3⟩, ?_⟩
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨t, ht, ⟨h1, rfl⟩, rfl⟩
      usedZ := fun z => by
        have hz := List.all_eq_true.mp husedZ z.val (List.mem_range.mpr z.isLt)
        simp only [List.any_eq_true, beq_iff_eq] at hz
        obtain ⟨t, ht, h2⟩ := hz
        obtain ⟨h1, _, h3⟩ := hsb t ht
        refine ⟨⟨t.1, h1⟩, ⟨t.2.2, h3⟩, ?_⟩
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨t, ht, ⟨rfl, h2⟩, rfl⟩
      usedY := fun y => by
        have hy := List.all_eq_true.mp husedY y.val (List.mem_range.mpr y.isLt)
        simp only [List.any_eq_true, beq_iff_eq] at hy
        obtain ⟨t, ht, h3⟩ := hy
        obtain ⟨h1, h2, _⟩ := hsb t ht
        refine ⟨⟨t.1, h1⟩, ⟨t.2.1, h2⟩, ?_⟩
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨t, ht, ⟨rfl, rfl⟩, h3⟩
      famX := famX
      famZ := famZ
      famY := famY
      emptyX := Or.inl rfl
      emptyZ := Or.inl rfl
      emptyY := Or.inl rfl
      univX := Or.inr (by rw [← maskSet_fullMask s.a]; exact hhasStep hfullX)
      univZ := Or.inr (by rw [← maskSet_fullMask s.c]; exact hhasStep hfullZ)
      univY := Or.inr (by rw [← maskSet_fullMask s.b]; exact hhasStep hfullY)
      α := ⟨s.α, hα⟩
      z₀ := ⟨s.z₀, hz0⟩
      allowed := allowed
      bridge1 := fun y hy => by
        simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hy
        obtain ⟨t, ht, ⟨h1, h2⟩, _⟩ := hy
        have hno := List.all_eq_true.mp hbr1 t ht
        simp [h1, h2] at hno
      bridge3 := by
        rintro L ⟨lMask, hlMem, rfl⟩
        have hcheck := List.all_eq_true.mp hbr3 lMask hlMem
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true] at hcheck
        obtain ⟨⟨⟨hne, hnotα⟩, ⟨st, hst, hstEq⟩⟩, him⟩ := hcheck
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨i, hi⟩ := maskNonempty_iff.mp hne
          exact ⟨i, by simpa [maskFinset, maskSet] using hi⟩
        · simp [maskFinset, hnotα]
        · right
          refine ⟨st, hst, ?_⟩
          ext i
          rw [coe_maskFinset]
          have hbit := hstEq i.val (List.mem_range.mpr i.isLt)
          simp only [Set.mem_compl_iff, maskSet, Set.mem_setOf_eq, beq_iff_eq] at hbit ⊢
          rw [hbit]; cases lMask.testBit i.val <;> simp
        · ext y
          simp only [imageSet, Set.mem_setOf_eq, Set.mem_univ, iff_true, coe_maskFinset,
            Set.mem_compl_iff, maskSet]
          obtain ⟨t, ht, hnotl, hy⟩ := him y.val (List.mem_range.mpr y.isLt)
          have hy' : t.2.2 = y.val := by simpa using hy
          obtain ⟨h1, h2, _⟩ := hsb t ht
          refine ⟨⟨t.1, h1⟩, by simpa using hnotl, ⟨t.2.1, h2⟩, ?_⟩
          simp only [supp, memSupp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨t, ht, ⟨rfl, rfl⟩, hy'⟩
      stepX := ?_
      stepZ := ?_
      stepY := ?_ }
  · -- stepX
    rintro U (rfl | ⟨⟨u, j, x, d⟩, hst, rfl⟩) hUne
    · exact (Set.not_nonempty_empty hUne).elim
    have hchk := List.all_eq_true.mp hstepsX (u, j, x, d) hst
    unfold checkStepX at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hxlt, hjx⟩, huEq⟩, hjMem⟩, hdNe⟩, hdMem⟩, hdCol⟩, hdIm⟩ := hchk
    have hcolEq : maskSet (n := s.c) d = colonSet supp (maskSet j) ⟨x, hxlt⟩ := by
      ext z
      rw [← mem_colonX_iff s hsb j ⟨x, hxlt⟩ z]
      exact Eq.to_iff (congrArg (· = true) (hdCol z.val (List.mem_range.mpr z.isLt)))
    refine ⟨maskSet j, hhasMask hjMem, ⟨x, hxlt⟩, by simp [maskSet, hjx], ?_, ?_, ?_, ?_⟩
    · ext i
      have hbit := huEq i.val (List.mem_range.mpr i.isLt)
      simp only [maskSet, Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
      rw [hbit, Bool.or_eq_true, beq_iff_eq]
    · rw [← hcolEq]; exact maskNonempty_iff.mp hdNe
    · rw [← hcolEq]; exact Or.inr (hhasStep hdMem)
    · rw [← hcolEq]
      ext i
      rw [← mem_imageZ_iff s hsb d i]
      have hbit := hdIm i.val (List.mem_range.mpr i.isLt)
      simp only [Set.mem_setOf_eq, ne_eq, Fin.ext_iff]
      rw [hbit, Bool.or_eq_true, bne_iff_ne, maskNonempty_iff]
  · -- stepZ
    rintro U (rfl | ⟨⟨u, j, z, d⟩, hst, rfl⟩) hUne
    · exact (Set.not_nonempty_empty hUne).elim
    have hchk := List.all_eq_true.mp hstepsZ (u, j, z, d) hst
    unfold checkStepZ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hzlt, hjz⟩, huEq⟩, hjMem⟩, hdNe⟩, hdMem⟩, hdCol⟩, hdIm⟩, hbr2⟩ := hchk
    have hcolEq : maskSet (n := s.b) d =
        colonSet (fun z y x => supp x z y) (maskSet j) ⟨z, hzlt⟩ := by
      ext y
      rw [← mem_colonZ_iff s hsb j ⟨z, hzlt⟩ y]
      exact Eq.to_iff (congrArg (· = true) (hdCol y.val (List.mem_range.mpr y.isLt)))
    refine ⟨maskSet j, hhasMask hjMem, ⟨z, hzlt⟩, by simp [maskSet, hjz], ?_, ?_, ?_, ?_, ?_⟩
    · ext k
      have hbit := huEq k.val (List.mem_range.mpr k.isLt)
      simp only [maskSet, Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
      rw [hbit, Bool.or_eq_true, beq_iff_eq]
    · rw [← hcolEq]; exact maskNonempty_iff.mp hdNe
    · rw [← hcolEq]; exact Or.inr (hhasStep hdMem)
    · rw [← hcolEq]
      ext k
      rw [← mem_imageY_iff s hsb d k]
      have hbit := hdIm k.val (List.mem_range.mpr k.isLt)
      simp only [Set.mem_setOf_eq, ne_eq, Fin.ext_iff]
      rw [hbit, Bool.or_eq_true, bne_iff_ne, maskNonempty_iff]
    · intro hzz0
      have hval : z = s.z₀ := congrArg Fin.val hzz0
      simp only [hval, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true,
        beq_iff_eq] at hbr2
      ext i
      rw [← mem_imageZ_iff s hsb u i, ← mem_imageZ_iff s hsb j i,
        hbr2 i.val (List.mem_range.mpr i.isLt)]
  · -- stepY
    rintro U (rfl | ⟨⟨u, j, y, d⟩, hst, rfl⟩) hUne
    · exact (Set.not_nonempty_empty hUne).elim
    have hchk := List.all_eq_true.mp hstepsY (u, j, y, d) hst
    unfold checkStepY at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hylt, hjy⟩, huEq⟩, hjMem⟩, hdNe⟩, hdMem⟩, hdCol⟩, hdIm⟩, hbr4⟩ := hchk
    have hcolEq : maskSet (n := s.a) d =
        colonSet (fun y x z => supp x z y) (maskSet j) ⟨y, hylt⟩ := by
      ext i
      rw [← mem_colonY_iff s hsb j ⟨y, hylt⟩ i]
      exact Eq.to_iff (congrArg (· = true) (hdCol i.val (List.mem_range.mpr i.isLt)))
    refine ⟨maskSet j, hhasMask hjMem, ⟨y, hylt⟩, by simp [maskSet, hjy], ?_, ?_, ?_, ?_, ?_⟩
    · ext k
      have hbit := huEq k.val (List.mem_range.mpr k.isLt)
      simp only [maskSet, Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
      rw [hbit, Bool.or_eq_true, beq_iff_eq]
    · rw [← hcolEq]; exact maskNonempty_iff.mp hdNe
    · rw [← hcolEq]; exact Or.inr (hhasStep hdMem)
    · rw [← hcolEq]
      ext k
      rw [← mem_imageX_iff s hsb d k]
      have hbit := hdIm k.val (List.mem_range.mpr k.isLt)
      simp only [Set.mem_setOf_eq, ne_eq, Fin.ext_iff]
      rw [hbit, Bool.or_eq_true, bne_iff_ne, maskNonempty_iff]
    · rintro L ⟨lMask, hlMem, rfl⟩
      rw [← hcolEq, coe_maskFinset]
      have hex := hbr4 lMask hlMem
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hex
      obtain ⟨i, hi, hdi, hmem⟩ := hex
      refine ⟨⟨i, hi⟩, hdi, ?_⟩
      rcases hmem with rfl | hli
      · exact Or.inl rfl
      · exact Or.inr hli

end Soundness

section FiveSeeds

def rawSeed1 : RawBridgeSeed := {
  a := 3, c := 6, b := 5, α := 0, z₀ := 2,
  allowedMasks := [4],
  supp := [(0, 0, 0), (0, 1, 1), (0, 3, 2), (0, 4, 3), (1, 0, 1), (1, 1, 2), (1, 2, 0), (1, 3, 4), (1, 5, 3), (2, 0, 3), (2, 2, 2), (2, 3, 0), (2, 4, 4), (2, 5, 1)],
  stepsX := [(1, 0, 0, 36), (4, 0, 2, 2), (3, 1, 1, 55), (5, 4, 0, 63), (7, 3, 2, 63)],
  stepsZ := [(2, 0, 1, 25), (32, 0, 5, 21), (36, 32, 2, 31), (52, 36, 4, 23), (54, 52, 1, 31), (55, 54, 0, 31), (63, 55, 3, 31)],
  stepsY := [(16, 0, 4, 1), (17, 16, 0, 4), (21, 17, 2, 5), (25, 17, 3, 5), (23, 21, 1, 3), (29, 25, 2, 5), (31, 29, 1, 7)] }

def rawSeed2 : RawBridgeSeed := {
  a := 3, c := 7, b := 5, α := 2, z₀ := 3,
  allowedMasks := [2, 3],
  supp := [(0, 1, 4), (0, 2, 0), (0, 3, 1), (0, 4, 3), (0, 6, 2), (1, 0, 3), (1, 1, 2), (1, 3, 0), (1, 6, 1), (2, 0, 1), (2, 1, 3), (2, 2, 2), (2, 4, 0), (2, 5, 4)],
  stepsX := [(2, 0, 1, 52), (4, 0, 2, 72), (3, 2, 0, 125), (5, 4, 0, 127), (6, 4, 1, 127), (7, 6, 0, 127)],
  stepsZ := [(4, 0, 2, 26), (64, 0, 6, 25), (36, 4, 5, 31), (72, 64, 3, 31), (80, 64, 4, 30), (52, 36, 4, 31), (112, 80, 5, 31), (120, 112, 3, 31), (124, 120, 2, 31), (125, 124, 0, 31), (126, 124, 1, 31), (127, 126, 0, 31)],
  stepsY := [(16, 0, 4, 2), (24, 16, 3, 4), (25, 24, 0, 4), (26, 24, 1, 4), (30, 26, 2, 3), (31, 30, 0, 7)] }

def rawSeed3 : RawBridgeSeed := {
  a := 4, c := 8, b := 4, α := 0, z₀ := 0,
  allowedMasks := [10],
  supp := [(0, 5, 1), (0, 6, 3), (0, 7, 0), (1, 2, 0), (1, 4, 2), (1, 5, 3), (2, 0, 2), (2, 1, 1), (2, 3, 3), (2, 6, 0), (3, 0, 3), (3, 1, 0), (3, 2, 1), (3, 7, 2)],
  stepsX := [(1, 0, 0, 31), (2, 0, 1, 203), (8, 0, 3, 120), (3, 2, 0, 223), (5, 1, 2, 254), (9, 8, 0, 255), (10, 8, 1, 255), (13, 5, 3, 255), (15, 13, 1, 255)],
  stepsZ := [(8, 0, 3, 7), (16, 0, 4, 11), (10, 8, 1, 14), (20, 16, 2, 13), (48, 16, 5, 13), (22, 20, 1, 13), (138, 10, 7, 14), (148, 20, 7, 14), (112, 48, 6, 14), (30, 22, 3, 15), (202, 138, 6, 15), (212, 148, 6, 14), (120, 112, 3, 15), (31, 30, 0, 15), (203, 202, 0, 15), (220, 212, 3, 15), (222, 220, 1, 15), (252, 220, 5, 15), (223, 222, 0, 15), (254, 252, 1, 15), (255, 254, 0, 15)],
  stepsY := [(2, 0, 1, 2), (4, 0, 2, 1), (3, 2, 0, 10), (12, 4, 3, 8), (7, 3, 2, 9), (11, 3, 3, 3), (13, 12, 0, 5), (14, 12, 1, 3), (15, 11, 2, 13)] }

def rawSeed4 : RawBridgeSeed := {
  a := 4, c := 7, b := 4, α := 0, z₀ := 3,
  allowedMasks := [6],
  supp := [(0, 0, 2), (0, 4, 1), (0, 5, 3), (1, 2, 1), (1, 3, 3), (1, 4, 0), (1, 6, 2), (2, 0, 3), (2, 1, 1), (2, 3, 2), (2, 6, 0), (3, 1, 3), (3, 2, 2), (3, 5, 0)],
  stepsX := [(1, 0, 0, 78), (2, 0, 1, 35), (9, 1, 3, 95), (6, 2, 2, 127), (10, 2, 3, 127), (7, 6, 0, 127), (14, 10, 2, 127), (15, 14, 0, 127)],
  stepsZ := [(2, 0, 1, 5), (34, 2, 5, 7), (66, 2, 6, 11), (35, 34, 0, 15), (74, 66, 3, 15), (78, 74, 2, 15), (94, 78, 4, 13), (95, 94, 0, 15), (127, 95, 5, 15)],
  stepsY := [(1, 0, 0, 1), (3, 1, 1, 9), (5, 1, 2, 2), (7, 3, 2, 10), (11, 3, 3, 9), (13, 5, 3, 7), (15, 13, 1, 15)] }

def rawSeed5 : RawBridgeSeed := {
  a := 5, c := 9, b := 4, α := 4, z₀ := 6,
  allowedMasks := [13],
  supp := [(0, 0, 2), (0, 3, 1), (0, 4, 0), (0, 6, 3), (1, 2, 2), (1, 4, 3), (1, 6, 1), (1, 7, 0), (2, 0, 3), (2, 1, 2), (2, 8, 1), (3, 3, 0), (3, 5, 3), (3, 8, 2), (4, 1, 1), (4, 5, 2), (4, 7, 3), (4, 8, 0)],
  stepsX := [(4, 0, 2, 252), (8, 0, 3, 215), (16, 0, 4, 93), (18, 16, 1, 511), (12, 8, 2, 255), (24, 16, 3, 511), (19, 18, 0, 511), (13, 12, 0, 511), (25, 24, 0, 511), (28, 24, 2, 511), (29, 28, 0, 511), (31, 29, 1, 511)],
  stepsZ := [(4, 0, 2, 11), (20, 4, 4, 14), (28, 20, 3, 14), (84, 20, 6, 15), (29, 28, 0, 7), (212, 84, 7, 7), (93, 29, 6, 15), (213, 212, 0, 7), (244, 212, 5, 7), (215, 213, 1, 15), (252, 244, 3, 15), (253, 252, 0, 7), (508, 252, 8, 13), (255, 253, 1, 15), (510, 508, 1, 15), (511, 510, 0, 15)],
  stepsY := [(1, 0, 0, 4), (2, 0, 1, 8), (3, 2, 0, 28), (9, 1, 3, 18), (6, 2, 2, 12), (7, 6, 0, 28), (11, 3, 3, 19), (13, 9, 2, 25), (14, 6, 3, 13), (15, 11, 2, 29)] }

theorem rawSeed1_valid : checkBridgeSeed rawSeed1 = true := by decide
theorem rawSeed2_valid : checkBridgeSeed rawSeed2 = true := by decide
theorem rawSeed3_valid : checkBridgeSeed rawSeed3 = true := by decide
theorem rawSeed4_valid : checkBridgeSeed rawSeed4 = true := by decide
theorem rawSeed5_valid : checkBridgeSeed rawSeed5 = true := by decide

theorem bridge_family_first (n : ℕ) :
    ∃ W : Potential (bridgeCounts ⟨3, 5, 6⟩ 1 n) ℤ, GoodFibers W := by
  have h := (rawSeed1.toBridgeCert rawSeed1_valid).bridge_family_one
    (maskFinset rawSeed1.a 4) ⟨4, by simp [rawSeed1], rfl⟩ n
  have hcard : (maskFinset rawSeed1.a 4).card = 1 := by decide
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcard] at h
  exact h

theorem bridge_family_second (m n : ℕ) :
    ∃ W : Potential (bridgeCounts (bridgeCounts ⟨3, 5, 7⟩ 2 m) 1 n) ℤ, GoodFibers W := by
  have h := (rawSeed2.toBridgeCert rawSeed2_valid).bridge_family_two
    (maskFinset rawSeed2.a 3) (maskFinset rawSeed2.a 2)
    ⟨3, by simp [rawSeed2], rfl⟩ ⟨2, by simp [rawSeed2], rfl⟩ m n
  have hcard1 : (maskFinset rawSeed2.a 3).card = 2 := by decide
  have hcard2 : (maskFinset rawSeed2.a 2).card = 1 := by decide
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcard1, hcard2] at h
  exact h

theorem bridge_family_third (n : ℕ) :
    ∃ W : Potential (bridgeCounts ⟨4, 4, 8⟩ 2 n) ℤ, GoodFibers W := by
  have h := (rawSeed3.toBridgeCert rawSeed3_valid).bridge_family_one
    (maskFinset rawSeed3.a 10) ⟨10, by simp [rawSeed3], rfl⟩ n
  have hcard : (maskFinset rawSeed3.a 10).card = 2 := by decide
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcard] at h
  exact h

theorem bridge_family_fourth (n : ℕ) :
    ∃ W : Potential (bridgeCounts ⟨4, 4, 7⟩ 2 n) ℤ, GoodFibers W := by
  have h := (rawSeed4.toBridgeCert rawSeed4_valid).bridge_family_one
    (maskFinset rawSeed4.a 6) ⟨6, by simp [rawSeed4], rfl⟩ n
  have hcard : (maskFinset rawSeed4.a 6).card = 2 := by decide
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcard] at h
  exact h

theorem bridge_family_fifth (n : ℕ) :
    ∃ W : Potential (bridgeCounts ⟨5, 4, 9⟩ 3 n) ℤ, GoodFibers W := by
  have h := (rawSeed5.toBridgeCert rawSeed5_valid).bridge_family_one
    (maskFinset rawSeed5.a 13) ⟨13, by simp [rawSeed5], rfl⟩ n
  have hcard : (maskFinset rawSeed5.a 13).card = 3 := by decide
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcard] at h
  exact h

end FiveSeeds

end TriangularGinzburg.Certificate
