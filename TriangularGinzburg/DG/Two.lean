module

public import TriangularGinzburg.DG.Concise

@[expose] public section
noncomputable section
namespace TriangularGinzburg
open DG DG.Vertex DG.Arrow

namespace Two
variable {K : Type*} [CommRing K]

abbrev Q : ArrowCounts := ⟨2,2,2⟩
abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

def px (i a : Fin 2) : Path Q A A := .cons (x i) (.cons (x' a) (.nil A))
def pz (l k : Fin 2) : Path Q A A := .cons (z' l) (.cons (z k) (.nil A))
def pt : Path Q A A := .cons (t A) (.nil A)

def syz (M N : Mat K) : Chains Q K A A :=
  (∑ i, ∑ a, M i a • basis (px i a)) - ∑ k, ∑ l, N l k • basis (pz l k)

theorem syz_mem (M N : Mat K) : syz M N ∈ piece Q K A A 3 (-1) := by
  apply Submodule.sub_mem
  all_goals exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (basis_mem _ rfl rfl)

theorem one_boundary (W : Potential Q K) : d W (basis pt) = syz 1 1 := by
  simp [pt, dPath, delta, syz, Matrix.one_apply, px, pz, Q]

theorem boundary {b : Chains Q K A A} (hb : b ∈ piece Q K A A 3 (-1-1)) :
    ∃ r : K, r • basis pt = b := by
  apply Submodule.mem_span_singleton.mp
  suffices piece Q K A A 3 (-1-1) ≤ Submodule.span K {basis pt} from this hb
  apply Submodule.span_le.mpr
  rintro _ ⟨p,⟨hw,hn⟩,rfl⟩
  cases p with
  | nil => simp [Path.weight] at hw
  | cons g p =>
    rw [Path.weight] at hw
    rw [Path.degree] at hn
    cases p with
    | nil => cases g; exact Submodule.subset_span (Set.mem_singleton _)
    | cons f p =>
      rw [Path.weight] at hw
      rw [Path.degree] at hn
      have := weight_degree_bound p
      omega

theorem cycle (W : Potential Q K) (M N : Mat K)
    (e : ∀ j : Fin 2, M * Matrix.of (fun i k => W i j k) =
      Matrix.of (fun i k => W i j k) * N) : d W (syz M N) = 0 := by
  classical
  unfold syz
  rw [map_sub, sub_eq_zero]
  simp [-Fin.sum_univ_two, px, pz, dPath, delta, LinearMap.sum_apply, cost, Finset.smul_sum, smul_smul]
  conv_rhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have eq := congrArg (fun X : Mat K => X i k) (e j)
  simp only [Matrix.mul_apply, Matrix.of_apply] at eq
  simp_rw [mul_comm (N _ _) _, ← Finset.sum_smul, eq]

theorem syz_px (M N : Mat K) (i a : Fin 2) : syz M N (px i a) = M i a := by
  classical
  have xeq (j b : Fin 2) : px j b = px i a ↔ j = i ∧ b = a := by
    constructor
    · intro h; unfold px at h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have zeq (j b : Fin 2) : pz j b ≠ px i a := by intro h; unfold px pz at h; cases h
  simp [-Fin.sum_univ_two, syz, basis,
    Finsupp.single_apply, xeq, zeq, ite_and]

theorem syz_pz (M N : Mat K) (l k : Fin 2) : syz M N (pz l k) = -N l k := by
  classical
  have zeq (j b : Fin 2) : pz j b = pz l k ↔ b = k ∧ j = l := by
    constructor
    · intro h; unfold pz at h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have xeq (j b : Fin 2) : px j b ≠ pz l k := by intro h; unfold px pz at h; cases h
  simp [-Fin.sum_univ_two, syz, basis,
    Finsupp.single_apply, xeq, zeq, ite_and]

end Two

open Two

theorem scalar222 {K : Type*} [CommRing K] (W : Potential ⟨2,2,2⟩ K)
    (h : GinzburgRegular W) (M N : Matrix (Fin 2) (Fin 2) K)
    (e : ∀ j : Fin 2, M * Matrix.of (fun i k => W i j k) =
      Matrix.of (fun i k => W i j k) * N) :
    ∃ r : K, M = r • (1 : Matrix (Fin 2) (Fin 2) K) ∧ N = r • (1 : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨b, hb, he⟩ := h A A 3 (-1) (by decide) _ (syz_mem M N) (cycle W M N e)
  obtain ⟨r, rfl⟩ := boundary hb
  rw [map_smul, one_boundary] at he
  refine ⟨r, ?_, ?_⟩
  · ext i a
    simpa only [Finsupp.smul_apply, syz_px, Matrix.smul_apply] using
      DFunLike.congr_fun he.symm (px i a)
  · ext l k
    simpa only [Finsupp.smul_apply, syz_pz, Matrix.smul_apply, smul_neg, neg_inj] using
      DFunLike.congr_fun he.symm (pz l k)

end TriangularGinzburg
