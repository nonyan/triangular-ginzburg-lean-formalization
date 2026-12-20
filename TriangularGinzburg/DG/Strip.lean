module

public import TriangularGinzburg.DG.Finite

@[expose] public section
noncomputable section

namespace TriangularGinzburg.DG

variable {q : ArrowCounts} {u v v' w : Vertex} {m : ℕ} {n : ℤ}
  {R : Type*} [CommRing R]

theorem cons_injective (g : Arrow q u v) :
    Function.Injective (Path.cons (w := w) g) :=
  fun _ _ h => eq_of_heq (Path.cons.inj h).2.2

/-- Read the coefficient of the path obtained by placing g before a suffix. -/
def strip (g : Arrow q u v) : Chains q R u w →ₗ[R] Chains q R v w :=
  Finsupp.lcomapDomain (Path.cons g) (cons_injective g)

theorem strip_apply (g : Arrow q u v) (a : Chains q R u w) (p : Path q v w) :
    strip g a p = a (.cons g p) := rfl

@[simp] theorem strip_basis (g : Arrow q u v) (p : Path q v w) :
    strip g (basis (.cons g p) : Chains q R u w) = basis p :=
  Finsupp.comapDomain_single (Path.cons g) p 1 _

theorem strip_basis_of_notMem (g : Arrow q u v) {p : Path q u w}
    (hp : p ∉ Set.range (Path.cons g)) : strip g (basis p : Chains q R u w) = 0 :=
  Finsupp.comapDomain_single_of_notMem_range hp 1 _

theorem strip_nil (g : Arrow q u v) :
    strip g (basis (.nil u) : Chains q R u u) = 0 := by
  apply strip_basis_of_notMem
  rintro ⟨p, h⟩
  contradiction

@[simp] theorem strip_left (g : Arrow q u v) (a : Chains q R v w) :
    strip g (left g a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he]
    simp

theorem left_injective (g : Arrow q u v) :
    Function.Injective (left (R := R) (w := w) g) :=
  Function.LeftInverse.injective (strip_left g)

theorem strip_disjoint (g : Arrow q u v) (f : Arrow q u v')
    (hne : ¬ (v = v' ∧ HEq g f)) (a : Chains q R v' w) :
    strip g (left f a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single p r =>
    have he : Finsupp.single p r = r • (basis p : Chains q R v' w) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, left_basis, map_smul, strip_basis_of_notMem, smul_zero]
    rintro ⟨s,hs⟩
    exact hne ⟨(Path.cons.inj hs).1, (Path.cons.inj hs).2.1⟩

theorem strip_other (g : Arrow q u v) (f : Arrow q u v')
    (hne : ¬ HEq g f) (a : Chains q R v' w) : strip g (left f a) = 0 :=
  strip_disjoint g f (fun h => hne h.2) a

theorem strip_other_vertex (g : Arrow q u v) (f : Arrow q u v')
    (hne : v ≠ v') (a : Chains q R v' w) : strip g (left f a) = 0 :=
  strip_disjoint g f (fun h => hne h.1) a

theorem strip_mem {a : Chains q R u w} (g : Arrow q u v) (ha : a ∈ piece q R u w m n) :
    strip g a ∈ piece q R v w (m - (g.cost + 1)) (n + g.cost) := by
  refine on_piece _ _ ?_ ha
  intro p hw hd
  by_cases hp : p ∈ Set.range (Path.cons g)
  · obtain ⟨s,rfl⟩ := hp
    rw [strip_basis]
    rw [Path.weight] at hw
    rw [Path.degree] at hd
    exact basis_mem _ (by omega) (by omega)
  · rw [strip_basis_of_notMem g hp]
    exact Submodule.zero_mem _

theorem strip_zero_of_lt {a : Chains q R u w} (g : Arrow q u v)
    (ha : a ∈ piece q R u w m n) (hm : m < g.cost + 1) : strip g a = 0 := by
  refine on_piece (strip g) ⊥ ?_ ha
  intro p hw _
  apply strip_basis_of_notMem
  rintro ⟨s,rfl⟩
  rw [Path.weight] at hw
  omega

scoped instance vertexFintype : Fintype Vertex := Fintype.ofFinite _
scoped instance arrowFintype : Fintype (Arrow q u v) := Fintype.ofFinite _

theorem reconstruct_left (g : Arrow q u v) (a : Chains q R v w) :
    left g a = ∑ i : Vertex, ∑ f : Arrow q u i, left f (strip f (left g a)) := by
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _), strip_left]
    intro f _ hf
    rw [strip_other f g (fun h => hf (eq_of_heq h)), map_zero]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro f _
    rw [strip_other_vertex f g hi, map_zero]

theorem reconstruct {a : Chains q R u w} (ha : a ∈ piece q R u w m n) (hm : 0 < m) :
    a = ∑ i : Vertex, ∑ g : Arrow q u i, left g (strip g a) := by
  unfold piece at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,⟨hw,_⟩,rfl⟩ := h
    cases p with
    | nil => simp [Path.weight] at hw; omega
    | cons g p =>
      rw [← left_basis]
      exact reconstruct_left g _
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  | smul r a _ ha =>
    simp only [map_smul, ← Finset.smul_sum]
    exact congrArg (r • ·) ha

theorem strip_ext {a b : Chains q R u w} (ha : a ∈ piece q R u w m n)
    (hb : b ∈ piece q R u w m n) (hm : 0 < m)
    (h : ∀ i (g : Arrow q u i), strip g a = strip g b) : a = b := by
  rw [reconstruct ha hm, reconstruct hb hm]
  simp only [h]

end TriangularGinzburg.DG
