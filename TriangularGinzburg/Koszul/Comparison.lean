module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace TriangularGinzburg.Koszul

section Bar

/-- Offset is the weight of the prefix already consumed. We use +1 in place
of -1 in the exponent since only its parity matters. -/
def cuts (offset : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => offset + x + 1 + cuts (offset + x) (y :: xs)

theorem cuts_split (l t : List ℕ) (a b offset : ℕ) :
    cuts offset (l ++ a :: b :: t) =
      cuts offset (l ++ (a+b) :: t) + (offset + l.sum + a + 1) := by
  induction l generalizing offset with
  | nil =>
    cases t <;> simp only [List.nil_append, List.sum_nil, cuts, Nat.add_assoc] <;> omega
  | cons x l ih =>
    have step (r : List ℕ) (u : ℕ) :
        cuts offset ((x :: l) ++ u :: r) =
          offset + x + 1 + cuts (offset + x) (l ++ u :: r) := by
      cases l <;> rfl
    rw [step, step, ih, List.sum_cons]
    omega

/-- The dual bar sign for F, after conjugation by the cut signs, is the
graded Leibniz sign multiplied by the generator split sign. -/
theorem bar_split_sign (R : Type*) [CommRing R] (l t : List ℕ) (a b : ℕ) (ha : 0 < a) :
    (-1 : R) ^ l.length * (-1 : R) ^ cuts 0 (l ++ a :: b :: t) =
      (-1 : R) ^ cuts 0 (l ++ (a+b) :: t) *
      (-1 : R) ^ (l.length + l.sum) * (-1 : R) ^ (a-1) := by
  rw [← pow_add, ← pow_add, ← pow_add, cuts_split]
  have h : l.length + (cuts 0 (l ++ (a+b) :: t) + (0 + l.sum + a + 1)) =
      cuts 0 (l ++ (a+b) :: t) + (l.length + l.sum) + (a-1) + 2 := by omega
  rw [h, pow_add _ _ 2, neg_one_sq, mul_one]

end Bar

open Module LinearMap

/-- Rank argument in Proposition 5.3 at one weight and one pair of vertices. -/
theorem standard_exact_middle {k X₃ X₂ X₁ X₀ S : Type*} [Field k]
    [AddCommGroup X₃] [Module k X₃] [FiniteDimensional k X₃]
    [AddCommGroup X₂] [Module k X₂] [FiniteDimensional k X₂]
    [AddCommGroup X₁] [Module k X₁] [FiniteDimensional k X₁]
    [AddCommGroup X₀] [Module k X₀] [FiniteDimensional k X₀]
    [AddCommGroup S] [Module k S] [FiniteDimensional k S]
    (d₃ : X₃ →ₗ[k] X₂) (d₂ : X₂ →ₗ[k] X₁) (d₁ : X₁ →ₗ[k] X₀) (e : X₀ →ₗ[k] S)
    (h₃ : Function.Injective d₃) (h₂ : range d₃ ≤ ker d₂)
    (h₁ : range d₂ = ker d₁) (h₀ : range d₁ = ker e) (hs : Function.Surjective e)
    (h : finrank k X₃ + finrank k X₁ + finrank k S = finrank k X₂ + finrank k X₀) :
    range d₃ = ker d₂ := by
  apply Submodule.eq_of_le_of_finrank_eq h₂
  have r₂ := d₂.finrank_range_add_finrank_ker
  have r₁ := d₁.finrank_range_add_finrank_ker
  have r₀ := e.finrank_range_add_finrank_ker
  rw [h₁] at r₂
  rw [h₀] at r₁
  rw [range_eq_top.mpr hs, finrank_top] at r₀
  rw [LinearMap.finrank_range_of_inj h₃]
  omega

end TriangularGinzburg.Koszul
