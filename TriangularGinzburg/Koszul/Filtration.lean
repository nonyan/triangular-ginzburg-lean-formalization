module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace TriangularGinzburg.Koszul

/-- Element chase from a degreewise short exact sequence. Only the part
near the indicated homological degree is needed. -/
theorem exact_quotient_of_exact_neighbors
    {A₂ A₁ A₀ B₃ B₂ B₁ B₀ C₃ C₂ C₁ : Type*}
    [AddCommGroup A₂] [AddCommGroup A₁] [AddCommGroup A₀]
    [AddCommGroup B₃] [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀]
    [AddCommGroup C₃] [AddCommGroup C₂] [AddCommGroup C₁]
    (a₂ : A₂ →+ A₁) (a₁ : A₁ →+ A₀)
    (b₃ : B₃ →+ B₂) (b₂ : B₂ →+ B₁) (b₁ : B₁ →+ B₀)
    (c₃ : C₃ →+ C₂) (c₂ : C₂ →+ C₁)
    (i₂ : A₂ →+ B₂) (i₁ : A₁ →+ B₁) (i₀ : A₀ →+ B₀)
    (π₃ : B₃ →+ C₃) (π₂ : B₂ →+ C₂) (π₁ : B₁ →+ C₁)
    (dsq : ∀ y, b₁ (b₂ y) = 0)
    (inj : Function.Injective i₀) (surj : Function.Surjective π₂)
    (ex₁ : ∀ z, π₁ z = 0 → ∃ t, i₁ t = z) (zero₂ : ∀ t, π₂ (i₂ t) = 0)
    (ci₂ : ∀ x, b₂ (i₂ x) = i₁ (a₂ x)) (ci₁ : ∀ x, b₁ (i₁ x) = i₀ (a₁ x))
    (cp₃ : ∀ y, c₃ (π₃ y) = π₂ (b₃ y)) (cp₂ : ∀ y, c₂ (π₂ y) = π₁ (b₂ y))
    (ha : ∀ t, a₁ t = 0 → ∃ x, a₂ x = t)
    (hb : ∀ y, b₂ y = 0 → ∃ w, b₃ w = y) :
    ∀ z, c₂ z = 0 → ∃ w, c₃ w = z := by
  intro z hz
  obtain ⟨y, rfl⟩ := surj z
  rw [cp₂] at hz
  obtain ⟨t, ht⟩ := ex₁ _ hz
  have h : a₁ t = 0 := inj (by rw [← ci₁, ht, dsq, map_zero])
  obtain ⟨x, rfl⟩ := ha t h
  obtain ⟨w, hw⟩ := hb (y - i₂ x) (by rw [map_sub, ci₂, ht, sub_self])
  exact ⟨π₃ w, by rw [cp₃, hw, map_sub, zero₂, sub_zero]⟩

section

variable {ι : Type*} (X : ι → ℤ → ℕ → Type*) [∀ i q n, AddCommGroup (X i q n)]
  (d : ∀ i q n, X i q (n+1) →+ X i q n)

/-- The last index is shifted by one, so the differential out of
homological degree zero has a target (the zero group in a reduced bar model). -/
def ExactAt (i : ι) (q : ℤ) (p : ℕ) : Prop :=
  ∀ z, d i q p z = 0 → ∃ w, d i q (p+1) w = z

/-- A degreewise short exact sequence of complexes, with the shift of
internal weight required by multiplication by a degree-one arrow. -/
def ColonSequence (C J U : ι) (q : ℤ) : Prop :=
  ∃ (i : ∀ n, X C (q-1) n →+ X J q n) (π : ∀ n, X J q n →+ X U q n),
    (∀ n, Function.Injective (i n)) ∧
    (∀ n, Function.Surjective (π n)) ∧
    (∀ n z, π n z = 0 ↔ ∃ t, i n t = z) ∧
    (∀ n x, d J q n (i (n+1) x) = i n (d C (q-1) n x)) ∧
    (∀ n y, d U q n (π (n+1) y) = π n (d J q n y))

/-- Proposition 5.2, from short exact sequences to off-diagonal vanishing.
No ordering on colon references C is needed. -/
theorem filtration_vanishing (dim : ι → ℕ)
    (dsq : ∀ i q n y, d i q n (d i q (n+1) y) = 0)
    (generated : ∀ i q, q ≠ 0 → ExactAt X d i q 0)
    (projective : ∀ i, dim i = 0 → ∀ q p, ExactAt X d i q (p+1))
    (step : ∀ U, dim U ≠ 0 → ∃ J C, dim J < dim U ∧ ∀ q, ColonSequence X d C J U q)
    (p : ℕ) (U : ι) (q : ℤ) (hne : q ≠ p) : ExactAt X d U q p := by
  induction p generalizing U q with
  | zero => exact generated U q hne
  | succ p ih =>
    suffices ∀ n V, dim V = n → ExactAt X d V q (p+1) from this _ U rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n inner =>
      intro V hV
      by_cases hz : dim V = 0
      · exact projective V hz q p
      obtain ⟨J, C, hJ, seq⟩ := step V hz
      obtain ⟨i, π, inj, surj, ex, ci, cp⟩ := seq q
      exact exact_quotient_of_exact_neighbors
        (d C (q-1) (p+1)) (d C (q-1) p)
        (d J q (p+2)) (d J q (p+1)) (d J q p) (d V q (p+2)) (d V q (p+1))
        (i (p+2)) (i (p+1)) (i p) (π (p+3)) (π (p+2)) (π (p+1))
        (dsq J q p) (inj p) (surj (p+2)) (fun z => (ex _ z).mp)
        (fun t => (ex _ _).mpr ⟨t, rfl⟩) (ci _) (ci _) (cp _) (cp _)
        (ih C (q-1) (by omega)) (inner _ (by omega : dim J < n) J rfl)

end
end TriangularGinzburg.Koszul
