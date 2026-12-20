module

public import TriangularGinzburg.Split.Fibers

/-! Transport the three-term splitting criterion to concrete coefficient modules. -/

public section

namespace TriangularGinzburg.Split

open LinearMap TensorProduct

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  (f : U →ₗ[ℤ] V) (g : V →ₗ[ℤ] W)
  {R : Type*} [CommRing R]
  {U' V' W' : Type*} [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
  [Module R U'] [Module R V'] [Module R W']
  (f' : U' →ₗ[R] V') (g' : V' →ₗ[R] W')
  (eU : (R ⊗[ℤ] U) ≃ₗ[R] U') (eV : (R ⊗[ℤ] V) ≃ₗ[R] V')
  (eW : (R ⊗[ℤ] W) ≃ₗ[R] W')
  (hf : ∀ x, eV (f.baseChange R x) = f' (eU x))
  (hg : ∀ x, eW (g.baseChange R x) = g' (eV x))

include hf hg in
theorem exactBaseChange_iff :
    Function.Exact (f.baseChange R) (g.baseChange R) ↔ Function.Exact f' g' :=
  LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    eU.toLinearMap eV.toLinearMap eW.toLinearMap
    (LinearMap.ext fun x => (hf x).symm) (LinearMap.ext fun x => (hg x).symm)
    eU.surjective eV.bijective eW.injective

/-- The induced isomorphism on the cokernel uses only the right square. -/
noncomputable def cokerBaseChangeEquiv
    (comm : ∀ x, eW (g.baseChange R x) = g' (eV x)) :
    ((R ⊗[ℤ] W) ⧸ range (g.baseChange R)) ≃ₗ[R] (W' ⧸ range g') :=
  Submodule.Quotient.equiv _ _ eW (by
    rw [← range_comp, show eW.toLinearMap.comp (g.baseChange R) = g'.comp eV.toLinearMap
      from LinearMap.ext comm, range_comp, range_eq_top_of_surjective _ eV.surjective,
      Submodule.map_top])

variable (hfg : g.comp f = 0)
  (fib : ∀ (K : Type) [Field K], Function.Exact (f.baseChange K) (g.baseChange K))
  [Module.Free ℤ W] [Module.Finite ℤ W]

include hfg fib hg in
theorem finiteFreeCokerTransport :
    Module.Finite R (W' ⧸ range g') ∧ Module.Free R (W' ⧸ range g') := by
  obtain ⟨_, _⟩ := finiteFreeCokerBaseChange f g hfg fib R
  let e := cokerBaseChangeEquiv g g' eV eW hg
  exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

include hfg fib hf hg in
theorem exactTransport [Module.Free ℤ V] [Module.Finite ℤ V] :
    Function.Exact f' g' :=
  (exactBaseChange_iff f g f' g' eU eV eW hf hg).mp (exactBaseChange f g hfg fib R)

end TriangularGinzburg.Split
