module

public import TriangularGinzburg.Numeric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite arithmetic reduction for the large-invariant case of Proposition 3.1.
The diagonal Euler identities for the actual path complex are a separate step. -/
namespace TriangularGinzburg

/-- The coefficients through s⁴ of
`(1+(C-3)s-(C-3)s²-s³) H = 1+(x²-2)s+s²` with `s=t³`.
The opposite edge for diagonal entries 00,11,22 is respectively b,c,a. -/
def DiagonalPrefix (C x : ℤ) (h : ℕ → ℤ) : Prop :=
  h 0 = 1 ∧
  h 1 = x^2 - 2 - (C - 3) * h 0 ∧
  h 2 = 1 - (C - 3) * h 1 + (C - 3) * h 0 ∧
  h 3 = -(C - 3) * h 2 + (C - 3) * h 1 + h 0 ∧
  h 4 = -(C - 3) * h 3 + (C - 3) * h 2 + h 1

theorem DiagonalPrefix.window {C x : ℤ} {h : ℕ → ℤ} (hp : DiagonalPrefix C x h) :
    h 3 = 1 + (x^2 - C) * ((C - 2) * (C - 3)) ∧
    h 4 = 1 - (x^2 - C) * ((C - 2) * ((C - 2) * (C - 3) - 1)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  constructor <;> simp only [h4, h3, h2, h1, h0] <;> ring

/-- Unlike the unboundedness argument, only weights 9 and 12 require nonnegativity. -/
theorem DiagonalPrefix.square_eq {C x : ℤ} {h : ℕ → ℤ} (hp : DiagonalPrefix C x h)
    (hC : 4 ≤ C) (h9 : 0 ≤ h 3) (h12 : 0 ≤ h 4) : x^2 = C := by
  obtain ⟨h3, h4⟩ := hp.window
  let v := (C - 2) * (C - 3)
  have hv : 2 ≤ v := by
    change 2 * (1 : ℤ) ≤ _
    exact mul_le_mul (by omega) (by omega) (by decide) (by omega)
  have hw : 2 ≤ (C - 2) * (v - 1) := by
    change 2 * (1 : ℤ) ≤ _
    exact mul_le_mul (by omega) (by omega) (by decide) (by omega)
  rcases lt_trichotomy (x^2) C with hlt | heq | hgt
  · have he : 1 * (2 : ℤ) ≤ (C - x^2) * v :=
      mul_le_mul (by omega) hv (by decide) (by omega)
    dsimp [v] at he
    linarith only [he, h3, h9]
  · exact heq
  · have he : 1 * (2 : ℤ) ≤ (x^2 - C) * ((C - 2) * (v - 1)) :=
      mul_le_mul (by omega) hw (by decide) (by omega)
    dsimp [v] at he
    linarith only [he, h4, h12]

private theorem nat_eq_of_int_sq_eq {a b : ℕ} (h : (a : ℤ)^2 = (b : ℤ)^2) : a = b := by
  have hz : ((a : ℤ) - b) * ((a : ℤ) + b) = 0 := by linarith
  rcases mul_eq_zero.mp hz with hz | hz <;> omega

/-- For the large-invariant branch, the three numerical diagonal equations and
nonnegativity at the two specified weights force the unique candidate (2,2,2). -/
theorem hilbert_finite_window (q : ArrowCounts) (hC : 4 ≤ markov q)
    (ha : ℕ → ℤ) (hb : ℕ → ℤ) (hc : ℕ → ℤ)
    (pa : DiagonalPrefix (markov q) q.a ha) (pb : DiagonalPrefix (markov q) q.b hb)
    (pc : DiagonalPrefix (markov q) q.c hc)
    (na : 0 ≤ ha 3 ∧ 0 ≤ ha 4) (nb : 0 ≤ hb 3 ∧ 0 ≤ hb 4)
    (nc : 0 ≤ hc 3 ∧ 0 ≤ hc 4) : q = ⟨2,2,2⟩ := by
  have ea := pa.square_eq hC na.1 na.2
  have eb := pb.square_eq hC nb.1 nb.2
  have ec := pc.square_eq hC nc.1 nc.2
  have eab := nat_eq_of_int_sq_eq (ea.trans eb.symm)
  have eac := nat_eq_of_int_sq_eq (ea.trans ec.symm)
  obtain ⟨a,b,c⟩ := q
  change a = b at eab
  change a = c at eac
  subst b c
  have hpos : 4 ≤ (a : ℤ)^2 := ea.ge.trans' hC
  simp only [markov] at ea
  have hz : ((a : ℤ) - 2) * (a : ℤ)^2 = 0 := by linarith only [ea]
  have ha2 : a = 2 := by
    rcases mul_eq_zero.mp hz with h | h <;> omega
  subst a
  rfl

end TriangularGinzburg
