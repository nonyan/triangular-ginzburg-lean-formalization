module

public import TriangularGinzburg.DG.First
public import TriangularGinzburg.Bad334.Dual

@[expose] public section
namespace TriangularGinzburg.Bad334
open DG

abbrev counts : ArrowCounts := ⟨3,3,4⟩

theorem signed_paths : H counts .A .C 5 = 29 := by
  norm_num [firstA,firstB,firstC,H_zero,counts]

variable {K : Type*} [Field K] {W : Potential counts K}

theorem regular_dimension (h : GinzburgRegular W) :
    Module.finrank K (H0corner K W .A .C 5) = 29 := by
  have he := signed_paths
  rw [H_eq_finrank h] at he
  exact_mod_cast he

theorem irregular_of_dimension (h : 30 ≤ Module.finrank K (H0corner K W .A .C 5)) :
    ¬ GinzburgRegular W := by
  intro hw
  rw [regular_dimension hw] at h
  omega

end TriangularGinzburg.Bad334
