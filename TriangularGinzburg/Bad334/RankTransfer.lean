module

public import TriangularGinzburg.Bad334.Words
public import TriangularGinzburg.Bad334.Pencil

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Bad334
open DG Polynomial Module

variable {K L : Type*} [Field K] [Field L]
variable (W₀ W : Potential counts K) (φ : K[X] →+* L)

abbrev pencilPotential : Potential counts L :=
  fun i j k => φ (Polynomial.C (W₀ i j k) + X * Polynomial.C (W i j k))

private abbrev Src := PathIndex counts .A .C 5 (-1)
private abbrev Tgt := PathIndex counts .A .C 5 0

private theorem column [DecidableEq Src] (j : Src) (i : Tgt) :
    D K W .A .C 5 0 (Pi.single j 1) i = d W (basis j.val) i.val := by
  classical
  let x : DG.C counts K .A .C 5 1 := ⟨basis j.val, basis_mem _ j.property.1 j.property.2⟩
  have hx : coord K counts .A .C 5 1 x = Pi.single j 1 := by
    funext s
    change Finsupp.single j.val (1 : K) s.val = _
    simp [Finsupp.single_apply, Pi.single_apply, Subtype.val_inj, eq_comm]
  rw [← hx]
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private theorem map_basis {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p i : Path counts .A .C) : f (basis p i) = basis p i := by
  classical
  by_cases h : p = i <;> simp [basis, h]

theorem pencil_entry (i : Path counts .A .C) {p : Path counts .A .C}
    (hw : p.weight = 5) (hd : p.degree = -1) :
    d (pencilPotential W₀ W φ) (basis p) i =
      φ (Polynomial.C (d W₀ (basis p) i)) + φ X * φ (Polynomial.C (d W (basis p) i)) := by
  classical
  refine relation_cases (P := fun p => d (pencilPotential W₀ W φ) (basis p) i =
    φ (Polynomial.C (d W₀ (basis p) i)) + φ X * φ (Polynomial.C (d W (basis p) i)))
    ?_ ?_ ?_ ?_ hw hd
  all_goals
    intros
    simp only [d_rel₁, d_rel₂, d_rel₃, d_rel₄]
    simp only [Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, pencilPotential, map_add, map_mul, map_sum,
      map_basis, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]

theorem rank_transfer (hi : Function.Injective φ) :
    finrank L (H0corner L (pencilPotential W₀ W φ) .A .C 5) ≤
      finrank K (H0corner K W .A .C 5) := by
  classical
  let _ : Fintype Src := Fintype.ofFinite _
  let _ : Fintype Tgt := Fintype.ofFinite _
  let A : Matrix Tgt Src K := (D K W .A .C 5 0).toMatrix'
  let B : Matrix Tgt Src K := (D K W₀ .A .C 5 0).toMatrix'
  let T := pencilPotential W₀ W φ
  have he : B.map (φ.comp Polynomial.C) + φ X • A.map (φ.comp Polynomial.C) =
      (D L T .A .C 5 0).toMatrix' := by
    ext i j
    simp only [A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      LinearMap.toMatrix'_apply, smul_eq_mul, RingHom.comp_apply, column]
    exact (pencil_entry W₀ W φ i.val j.property.1 j.property.2).symm
  have hr := rank_pencil A B φ hi
  rw [he] at hr
  change finrank K (LinearMap.range (Matrix.toLin' (D K W .A .C 5 0).toMatrix')) ≤
    finrank L (LinearMap.range (Matrix.toLin' (D L T .A .C 5 0).toMatrix')) at hr
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix'] at hr
  have eK := (LinearMap.range (D K W .A .C 5 0)).finrank_quotient_add_finrank
  have eL := (LinearMap.range (D L T .A .C 5 0)).finrank_quotient_add_finrank
  rw [finrank_P] at eK eL
  change finrank L (H0corner L T .A .C 5) ≤ _
  unfold H0corner
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hr _).trans (eL.trans eK.symm).le)

theorem thirty_transfer (hi : Function.Injective φ)
    (h : 30 ≤ finrank L (H0corner L (pencilPotential W₀ W φ) .A .C 5)) :
    30 ≤ finrank K (H0corner K W .A .C 5) :=
  h.trans (rank_transfer W₀ W φ hi)

end TriangularGinzburg.Bad334
