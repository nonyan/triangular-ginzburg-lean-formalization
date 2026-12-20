module

public import TriangularGinzburg.Witness
public import TriangularGinzburg.Necessary
public import TriangularGinzburg.Mutation.Dims
public import TriangularGinzburg.Numeric.Descent
public import TriangularGinzburg.Numeric.Cover
public import TriangularGinzburg.PBW.Seeds
public import TriangularGinzburg.Certificate.BridgeSeeds
public import TriangularGinzburg.Certificate.Seed345
public import TriangularGinzburg.Certificate.Seed346Final
public import TriangularGinzburg.Certificate.CoordFiltration
public import TriangularGinzburg.Bad334.Universal
public import TriangularGinzburg.DG.Rotate
public import TriangularGinzburg.DG.Reverse
public import Mathlib.Tactic.TFAE

/-! # Theorem 1.1: classification of triangular Ginzburg-regular quivers

For positive `a, b, c`, a field `K` and `C = a² + b² + c² - a b c` the following are
equivalent:

1. some cubic potential over `K` on `Q(a,b,c)` is Ginzburg-regular;
2. `C ≤ 0` and `C ≠ -2`;
3. one integral potential `W_ℤ` is regular after base change to every commutative ring,
   with `H⁰` finite free in every weight.

Invariance under the moves (exchange of adjacent edges and the Vieta move `c ↦ ab - c`)
transports both regularity over a field and good fibres of integral potentials. -/

@[expose] public section
namespace TriangularGinzburg
open DG Mutation
universe u

variable {q r : ArrowCounts}

/-! ### Invariance under moves -/

theorem ExistsRegularPotential.move {K : Type*} [Field K] (m : Move q r)
    (h : ExistsRegularPotential q K) : ExistsRegularPotential r K := by
  obtain ⟨W, hW⟩ := h
  cases m with
  | ab hp => exact ⟨Reverse.op W, Reverse.regular_op hW⟩
  | @bc a b c hp =>
    exact ⟨Certificate.swapBC (q := ⟨a, c, b⟩) W, Certificate.ginzburgRegular_swapBC hW⟩
  | @vieta a b c hp hlt =>
    obtain ⟨U, hU⟩ := exists_quotientTensor_of_injective W hW.injective_z
    exact ⟨(U : Potential ⟨a, b, a * b - c⟩ K),
      regular_of_quotientTensor (a := a) (b := b) (c := c) (d := a * b - c) (K := K)
        (W := W) (U := U) hp.1 hW hU⟩

theorem ExistsRegularPotential.reach {K : Type*} [Field K] (p : Reach q r)
    (h : ExistsRegularPotential q K) : ExistsRegularPotential r K := by
  induction p with
  | refl => exact h
  | tail _ m ih => exact ih.move m

theorem goodFibers_move (m : Move q r) (h : ∃ W : Potential q ℤ, GoodFibers W) :
    ∃ U : Potential r ℤ, GoodFibers U := by
  obtain ⟨W, hW⟩ := h
  cases m with
  | ab hp => exact ⟨Reverse.op W, fun K _ => Reverse.regular_op (hW K)⟩
  | @bc a b c hp =>
    exact ⟨Certificate.swapBC (q := ⟨a, c, b⟩) W, Certificate.goodFibers_swapBC hW⟩
  | @vieta a b c hp hlt =>
    obtain ⟨U, -, hU⟩ := integral_mutation_input.{0} hW
    exact ⟨U, fun K _ => regular_of_quotientTensor hp.1 (hW K) (hU K)⟩

theorem goodFibers_reach (p : Reach q r) (h : ∃ W : Potential q ℤ, GoodFibers W) :
    ∃ U : Potential r ℤ, GoodFibers U := by
  induction p with
  | refl => exact h
  | tail _ m ih => exact goodFibers_move m ih

/-! ### Reduced triples (§§6–9) -/

/-- Every reduced nonexceptional triple has an integral potential with good fibres. -/
theorem reduced_goodFibers (hr : Reduced q) (hne : markov q ≠ -2) :
    ∃ W : Potential q ℤ, GoodFibers W := by
  have hc := reduced_cases q hr hne
  generalize coverPlan q = plan at hc
  cases plan with
  | pbw => exact DG.PBW.general_pbw q hc
  | first n => obtain rfl : q = _ := hc; exact Certificate.bridge_family_first n
  | second m n => obtain rfl : q = _ := hc; exact Certificate.bridge_family_second m n
  | third n => obtain rfl : q = _ := hc; exact Certificate.bridge_family_third n
  | fourth n => obtain rfl : q = _ := hc; exact Certificate.bridge_family_fourth n
  | fifth n => obtain rfl : q = _ := hc; exact Certificate.bridge_family_fifth n
  | seed345 => obtain rfl : q = _ := hc; exact Certificate.seed_345
  | seed346 =>
    obtain rfl : q = _ := hc
    exact ⟨Certificate.Seed346.W346, Certificate.Seed346.seed346_goodFibers⟩

/-! ### The two directions -/

/-- Sufficiency: the numerical condition gives an integral potential with good fibres. -/
theorem goodFibers_of_markov (hp : q.Positive) (h : markov q ≤ 0) (hne : markov q ≠ -2) :
    ∃ W : Potential q ℤ, GoodFibers W := by
  obtain ⟨r, p, hr⟩ := numerical_descent hp h
  exact goodFibers_reach (reach_reverse p)
    (reduced_goodFibers hr (by rw [reach_invariant p]; exact hne))

/-- Necessity over an arbitrary field. -/
theorem ExistsRegularPotential.markov_cond {K : Type*} [Field K] (hp : q.Positive)
    (h : ExistsRegularPotential q K) : markov q ≤ 0 ∧ markov q ≠ -2 := by
  refine ⟨h.nonpositive hp, fun he => ?_⟩
  obtain ⟨W, hW⟩ := h.reach ((reach_334_iff hp).mpr he)
  exact (Bad334.universal_334 W).2.2 hW

/-- **Theorem 1.1.** For positive arrow counts and any field `K` (in universe `u`), the three
conditions are equivalent; in (3) the rings range over `Type u`. -/
theorem classification (q : ArrowCounts) (hp : q.Positive) (K : Type u) [Field K] :
    List.TFAE [ExistsRegularPotential q K, markov q ≤ 0 ∧ markov q ≠ -2,
      UniformWitness.{u} q] := by
  tfae_have 1 → 2 := fun h => h.markov_cond hp
  tfae_have 2 → 3 := fun h => by
    obtain ⟨W, hW⟩ := goodFibers_of_markov hp h.1 h.2
    exact uniform_of_good hW
  tfae_have 3 → 1 := fun h => h.over K
  tfae_finish

end TriangularGinzburg
