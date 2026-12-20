module

public import TriangularGinzburg.DG.Concise
public import TriangularGinzburg.Numeric.Descent

@[expose] public section
noncomputable section
namespace TriangularGinzburg
open DG DG.Vertex

variable {R : Type*} [CommRing R] [Nontrivial R]

private abbrev oneQ : ArrowCounts := ⟨1,1,1⟩
private def pair : Path oneQ A B := .cons (.z' 0) (.cons (.y' 0) (.nil B))
private def beforeX : Path oneQ A B := .cons (.t A) (.cons (.x 0) (.nil B))
private def afterX : Path oneQ A B := .cons (.x 0) (.cons (.t B) (.nil B))

theorem no111 (W : Potential ⟨1,1,1⟩ R) : ¬ GinzburgRegular W := by
  classical
  intro h
  let a : Chains oneQ R A B := basis pair - W 0 0 0 • (basis beforeX + basis afterX)
  have ha : a ∈ piece oneQ R A B 4 (-2) :=
    Submodule.sub_mem _ (basis_mem pair rfl rfl) (Submodule.smul_mem _ _
      (Submodule.add_mem _ (basis_mem beforeX rfl rfl) (basis_mem afterX rfl rfl)))
  have he : d W a = 0 := by
    simp [a, pair, beforeX, afterX, dPath, delta, DG.Arrow.cost,
      oneQ, smul_sub, smul_add]
  obtain ⟨b,hb,hdb⟩ := h A B 4 (-2) (by decide) a ha he
  have hempty : piece oneQ R A B 4 (-2-1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,⟨hw,hd⟩,rfl⟩
    cases p with
    | cons g p =>
      rw [Path.weight] at hw
      rw [Path.degree] at hd
      cases p with
      | nil => cases g; simp [Arrow.cost,Path.weight] at hw
      | cons g' p =>
        rw [Path.weight] at hw
        rw [Path.degree] at hd
        have := weight_degree_bound p
        omega
  rw [show b = 0 from hempty hb, map_zero] at hdb
  have hn : beforeX ≠ pair := by intro e; cases e
  have hn' : afterX ≠ pair := by intro e; cases e
  have := DFunLike.congr_fun hdb pair
  simp [a, basis, hn, hn'] at this

theorem regular_gap {q : ArrowCounts} (hp : q.Positive) {W : Potential q R}
    (h : GinzburgRegular W) (h₄ : markov q < 4) : markov q ≤ 0 := by
  by_contra! h₀
  obtain rfl := small_positive hp h₀ h₄
  exact no111 W h

end TriangularGinzburg
