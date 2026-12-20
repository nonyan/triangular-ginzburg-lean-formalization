module

public import TriangularGinzburg.DG.One
public import TriangularGinzburg.DG.TwoObstruction
public import TriangularGinzburg.DG.First
public import TriangularGinzburg.Numeric.Prefix
public import TriangularGinzburg.Witness

@[expose] public section
namespace TriangularGinzburg
open DG
variable {q : ArrowCounts} {K : Type*} [Field K]

/-- Proposition 3.1 for the actual differential, in every characteristic. -/
theorem GinzburgRegular.nonpositive {W : Potential q K} (h : GinzburgRegular W)
    (hp : q.Positive) : markov q ≤ 0 := by
  rcases lt_or_ge (markov q) 4 with hl | hg
  · exact regular_gap hp h hl
  obtain ⟨pb,pc,pa⟩ := diagonal_prefix q (H q) (H_zero q) (firstA q) (firstB q) (firstC q)
  have e := hilbert_finite_window q hg _ _ _ pa pb pc
    ⟨H_nonneg h _ _ _, H_nonneg h _ _ _⟩
    ⟨H_nonneg h _ _ _, H_nonneg h _ _ _⟩
    ⟨H_nonneg h _ _ _, H_nonneg h _ _ _⟩
  subst q
  exact (no222 W h).elim

theorem ExistsRegularPotential.nonpositive (h : ExistsRegularPotential q K) (hp : q.Positive) :
    markov q ≤ 0 := by
  obtain ⟨_,hw⟩ := h
  exact hw.nonpositive hp

end TriangularGinzburg
