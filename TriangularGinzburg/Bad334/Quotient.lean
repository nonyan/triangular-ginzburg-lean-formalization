module

public import TriangularGinzburg.Bad334.Words
public import TriangularGinzburg.Bad334.Independence

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334

open DG Module

section
variable {K : Type*} [CommRing K] (W : Potential counts K)

/-- The four insertions of cyclic derivatives into an XYZXY word. -/
def Relations (f : Word5 → K) : Prop :=
  (∀ (l k : Fin 4) (r s : Fin 3), ∑ i, ∑ j, W i j l * f (i,j,k,r,s) = 0) ∧
  (∀ (i l r s : Fin 3), ∑ j, ∑ k, W l j k * f (i,j,k,r,s) = 0) ∧
  (∀ (i j l s : Fin 3), ∑ k, ∑ r, W r l k * f (i,j,k,r,s) = 0) ∧
  (∀ (i j : Fin 3) (k l : Fin 4), ∑ r, ∑ s, W r s l * f (i,j,k,r,s) = 0)

def onChains (f : Word5 → K) : Chains counts K .A .C →ₗ[K] K :=
  Finsupp.linearCombination K fun p =>
    if h : p.weight = 5 ∧ p.degree = 0 then f (wordEquiv ⟨p,h⟩) else 0

@[simp] theorem onChains_xyzxy (f : Word5 → K) (i j : Fin 3) (k : Fin 4) (r s : Fin 3) :
    onChains f (basis (xyzxy i j k r s)) = f (i,j,k,r,s) := by
  rw [onChains, basis, Finsupp.linearCombination_single, one_smul, dite_eq_left ⟨rfl, rfl⟩]
  exact congrArg f (wordEquiv_wordPath (i,j,k,r,s))

def onCoordinates (f : Word5 → K) : P K counts .A .C 5 0 →ₗ[K] K :=
  (onChains f).comp ((piece counts K .A .C 5 (-(0 : ℕ) : ℤ)).subtype.comp
    (coord K counts .A .C 5 0).symm.toLinearMap)

theorem range_le_ker (f : Word5 → K) (hf : Relations W f) :
    LinearMap.range (D K W .A .C 5 0) ≤ LinearMap.ker (onCoordinates f) := by
  rintro _ ⟨a,rfl⟩
  rw [LinearMap.mem_ker]
  simp only [onCoordinates, D, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Submodule.subtype_apply, diff_val]
  refine kills_boundaries W (onChains f) ?_ ?_ ?_ ?_
    ((coord K counts .A .C 5 (0+1)).symm a).property
  · simpa only [onChains_xyzxy] using hf.1
  · simpa only [onChains_xyzxy] using hf.2.1
  · simpa only [onChains_xyzxy] using hf.2.2.1
  · simpa only [onChains_xyzxy] using hf.2.2.2

def toCorner (f : Word5 → K) (hf : Relations W f) : Dual K (H0corner K W .A .C 5) :=
  (LinearMap.range (D K W .A .C 5 0)).liftQ (onCoordinates f) (range_le_ker W f hf)

def wordClass (t : Word5) : H0corner K W .A .C 5 :=
  (LinearMap.range (D K W .A .C 5 0)).mkQ
    (coord K counts .A .C 5 0 ⟨basis (wordPath t).val,
      basis_mem _ (wordPath t).property.1 (wordPath t).property.2⟩)

@[simp] theorem toCorner_wordClass (f : Word5 → K) (hf : Relations W f) (t : Word5) :
    toCorner W f hf (wordClass W t) = f t := by
  simp only [toCorner, wordClass, Submodule.mkQ_apply, Submodule.liftQ_apply, onCoordinates, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.subtype_apply]
  rcases t with ⟨i,j,k,r,s⟩
  exact onChains_xyzxy f i j k r s

def evalWords : Dual K (H0corner K W .A .C 5) →ₗ[K] (Word5 → K) where
  toFun F t := F (wordClass W t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem independent_on_corner (F : Edge → Word5 → K) (hF : LinearIndependent K F)
    (h : ∀ e, Relations W (F e)) :
    LinearIndependent K (fun e => toCorner W (F e) (h e)) := by
  apply LinearIndependent.of_comp (evalWords W)
  have he : ⇑(evalWords W) ∘ (fun e => toCorner W (F e) (h e)) = F := by
    funext e t
    exact toCorner_wordClass W (F e) (h e) t
  rw [he]
  exact hF

end

variable {K : Type*} [Field K] (W : Potential counts K)

theorem corner_ge_thirty (F : Edge → Word5 → K) (hF : LinearIndependent K F)
    (h : ∀ e, Relations W (F e)) : 30 ≤ finrank K (H0corner K W .A .C 5) := by
  simpa only [card_edge, Subspace.dual_finrank_eq] using
    (independent_on_corner W F hF h).fintype_card_le_finrank

theorem irregular_of_edges (p : Fin 5 → XY K) (hp : LinearIndependent K p)
    (z : Edge → Fin 4 → K)
    (opp : ∀ (r : Fin 5) (a b : K),
      a • z (.inl r) + b • z (.inr (.inl r)) = 0 → a = 0 ∧ b = 0)
    (hn : ∀ e : OffDiag, z (.inr (.inr e)) ≠ 0)
    (h : ∀ e, Relations W (edgeTensor p z e)) : ¬ GinzburgRegular W :=
  irregular_of_dimension (corner_ge_thirty W _ (edge_independent p hp z opp hn) h)

theorem corner_ge_iff_rank :
    30 ≤ finrank K (H0corner K W .A .C 5) ↔
    finrank K (LinearMap.range (D K W .A .C 5 0)) ≤ 294 := by
  have h : finrank K (P K counts .A .C 5 0) = 324 := by
    let inst : Fintype (PathIndex counts .A .C 5 0) := Fintype.ofEquiv Word wordEquiv.symm
    change finrank K (PathIndex counts .A .C 5 0 → K) = 324
    rw [finrank_pi]
    rw [Fintype.card_congr wordEquiv]
    simp [Word]
  have eq := (LinearMap.range (D K W .A .C 5 0)).finrank_quotient_add_finrank
  rw [h] at eq
  unfold H0corner
  omega

end TriangularGinzburg.Bad334
