module

public import TriangularGinzburg.Mutation.Socle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear algebra on subquotients `V / (V ∩ I)`: induced maps, products and a
dimension test for exactness. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module

variable {K : Type*} [Field K]
variable {E E' E'' : Type*} [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E'']

/-- The class of an element of `V`. -/
def cl {V I : Submodule K E} (x : E) (hx : x ∈ V) : SQ V I := Submodule.Quotient.mk ⟨x, hx⟩

theorem cl_eq_zero {V I : Submodule K E} {x : E} (hx : x ∈ V) : cl (I := I) x hx = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero _

theorem cl_surjective {V I : Submodule K E} (y : SQ V I) : ∃ x, ∃ hx : x ∈ V, cl x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, hx, rfl⟩

/-- Map induced on subquotients. -/
def jmap (L : E →ₗ[K] E') {V I : Submodule K E} {V' I' : Submodule K E'}
    (hV : ∀ x ∈ V, L x ∈ V') (hI : ∀ x ∈ V, x ∈ I → L x ∈ I') : SQ V I →ₗ[K] SQ V' I' :=
  Submodule.mapQ (I.comap V.subtype) (I'.comap V'.subtype) (L.restrict hV)
    (fun x hx => hI x.1 x.2 hx)

theorem jmap_cl (L : E →ₗ[K] E') {V I : Submodule K E} {V' I' : Submodule K E'}
    (hV : ∀ x ∈ V, L x ∈ V') (hI : ∀ x ∈ V, x ∈ I → L x ∈ I') {x : E} (hx : x ∈ V) :
    jmap L hV hI (cl x hx) = cl (L x) (hV x hx) := rfl

section
variable (L : E →ₗ[K] E') {V I : Submodule K E} {V' I' : Submodule K E'}
    (hV : ∀ x ∈ V, L x ∈ V') (hI : ∀ x ∈ V, x ∈ I → L x ∈ I')

theorem jmap_injective (h : ∀ x ∈ V, L x ∈ I' → x ∈ I) :
    Function.Injective (jmap L hV hI) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, hx, rfl⟩ := cl_surjective y
  rw [jmap_cl, cl_eq_zero] at hy
  exact (cl_eq_zero hx).mpr (h x hx hy)

theorem jmap_surjective (h : ∀ y ∈ V', ∃ x ∈ V, y - L x ∈ I') :
    Function.Surjective (jmap L hV hI) := by
  intro z
  obtain ⟨y, hy, rfl⟩ := cl_surjective z
  obtain ⟨x, hx, hxy⟩ := h y hy
  refine ⟨cl x hx, ?_⟩
  rw [jmap_cl, ← sub_eq_zero]
  change cl (L x) _ - cl y hy = 0
  rw [show cl (L x) (hV x hx) - cl y hy = cl (I := I') (L x - y) (Submodule.sub_mem _ (hV x hx) hy)
    from rfl, cl_eq_zero, ← neg_sub]
  exact Submodule.neg_mem _ hxy

theorem injective_jmap_elem (h : Function.Injective (jmap L hV hI)) :
    ∀ x ∈ V, L x ∈ I' → x ∈ I := by
  intro x hx hL
  have : jmap L hV hI (cl x hx) = jmap L hV hI 0 := by
    rw [jmap_cl, map_zero, cl_eq_zero]; exact hL
  exact (cl_eq_zero hx).mp (h this)
end

theorem jmap_exact {V₁ I₁ : Submodule K E} {V₂ I₂ : Submodule K E'} {V₃ I₃ : Submodule K E''}
    (L₁ : E →ₗ[K] E') (L₂ : E' →ₗ[K] E'')
    (hV₁ : ∀ x ∈ V₁, L₁ x ∈ V₂) (hI₁ : ∀ x ∈ V₁, x ∈ I₁ → L₁ x ∈ I₂)
    (hV₂ : ∀ x ∈ V₂, L₂ x ∈ V₃) (hI₂ : ∀ x ∈ V₂, x ∈ I₂ → L₂ x ∈ I₃)
    (h0 : ∀ x ∈ V₁, L₂ (L₁ x) ∈ I₃)
    (h : ∀ y ∈ V₂, L₂ y ∈ I₃ → ∃ x ∈ V₁, y - L₁ x ∈ I₂) :
    Function.Exact (jmap L₁ hV₁ hI₁) (jmap L₂ hV₂ hI₂) := by
  intro z
  obtain ⟨y, hy, rfl⟩ := cl_surjective z
  rw [jmap_cl, cl_eq_zero]
  constructor
  · intro h2
    obtain ⟨x, hx, hxy⟩ := h y hy h2
    refine ⟨cl x hx, ?_⟩
    rw [jmap_cl, ← sub_eq_zero]
    rw [show cl (L₁ x) (hV₁ x hx) - cl y hy = cl (I := I₂) (L₁ x - y)
      (Submodule.sub_mem _ (hV₁ x hx) hy) from rfl, cl_eq_zero, ← neg_sub]
    exact Submodule.neg_mem _ hxy
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx, rfl⟩ := cl_surjective w
    rw [jmap_cl] at hw
    have e : cl (I := I₂) (L₁ x - y) (Submodule.sub_mem _ (hV₁ x hx) hy) = 0 := by
      change cl (L₁ x) (hV₁ x hx) - cl y hy = 0
      rw [hw, sub_self]
    rw [cl_eq_zero] at e
    have := Submodule.sub_mem _ (h0 x hx) (hI₂ _ (Submodule.sub_mem _ (hV₁ x hx) hy) e)
    rwa [map_sub, sub_sub_cancel] at this

theorem exact_jmap_elem {V₁ I₁ : Submodule K E} {V₂ I₂ : Submodule K E'} {V₃ I₃ : Submodule K E''}
    (L₁ : E →ₗ[K] E') (L₂ : E' →ₗ[K] E'')
    (hV₁ : ∀ x ∈ V₁, L₁ x ∈ V₂) (hI₁ : ∀ x ∈ V₁, x ∈ I₁ → L₁ x ∈ I₂)
    (hV₂ : ∀ x ∈ V₂, L₂ x ∈ V₃) (hI₂ : ∀ x ∈ V₂, x ∈ I₂ → L₂ x ∈ I₃)
    (h : Function.Exact (jmap L₁ hV₁ hI₁) (jmap L₂ hV₂ hI₂)) :
    ∀ y ∈ V₂, L₂ y ∈ I₃ → ∃ x ∈ V₁, y - L₁ x ∈ I₂ := by
  intro y hy hL
  have : jmap L₂ hV₂ hI₂ (cl y hy) = 0 := by rw [jmap_cl, cl_eq_zero]; exact hL
  obtain ⟨w, hw⟩ := (h _).mp this
  obtain ⟨x, hx, rfl⟩ := cl_surjective w
  refine ⟨x, hx, ?_⟩
  rw [jmap_cl] at hw
  have e : cl (I := I₂) (y - L₁ x) (Submodule.sub_mem _ hy (hV₁ x hx)) = 0 := by
    change cl y hy - cl (L₁ x) (hV₁ x hx) = 0
    rw [hw, sub_self]
  exact (cl_eq_zero _).mp e

/-! ### Products -/

/-- Tuples with every entry in `V`. -/
abbrev piV (a : ℕ) (V : Submodule K E) : Submodule K (Fin a → E) :=
  Submodule.pi Set.univ fun _ => V

theorem mem_piV {a : ℕ} {V : Submodule K E} {x : Fin a → E} : x ∈ piV a V ↔ ∀ i, x i ∈ V := by
  simp [piV, Submodule.mem_pi]

/-- Classes of a tuple, entry by entry. -/
def piSQ (a : ℕ) (V I : Submodule K E) : SQ (piV a V) (piV a I) →ₗ[K] (Fin a → SQ V I) :=
  Submodule.liftQ _ (LinearMap.pi fun i =>
    (Submodule.mkQ _).comp ((LinearMap.proj i).restrict (fun x hx => mem_piV.mp hx i)))
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      funext i
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Pi.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact mem_piV.mp hx i)

theorem piSQ_bijective (a : ℕ) (V I : Submodule K E) : Function.Bijective (piSQ a V I) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.mk_eq_zero]
    refine mem_piV.mpr fun i => ?_
    have h2 : (Submodule.Quotient.mk (⟨x i, mem_piV.mp hx i⟩ : V) : SQ V I) = 0 := congrFun hy i
    exact (Submodule.Quotient.mk_eq_zero (I.comap V.subtype)).mp h2
  · intro y
    choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
    refine ⟨Submodule.Quotient.mk ⟨fun i => (x i).1, mem_piV.mpr fun i => (x i).2⟩, ?_⟩
    funext i
    rw [← hx i]
    rfl

theorem finrank_SQ_pi (a : ℕ) (V I : Submodule K E) [FiniteDimensional K (SQ V I)] :
    finrank K (SQ (piV a V) (piV a I)) = a * finrank K (SQ V I) := by
  rw [(LinearEquiv.ofBijective _ (piSQ_bijective a V I)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

instance finite_SQ_pi (a : ℕ) (V I : Submodule K E) [FiniteDimensional K (SQ V I)] :
    FiniteDimensional K (SQ (piV a V) (piV a I)) :=
  haveI : Module.Finite K (Fin a → SQ V I) := Module.Finite.pi
  Module.Finite.equiv (LinearEquiv.ofBijective _ (piSQ_bijective a V I)).symm

/-! ### A dimension test -/

theorem exact_of_finrank {S₀ S₁ S₂ S₃ : Type*} [AddCommGroup S₀] [Module K S₀]
    [AddCommGroup S₁] [Module K S₁] [AddCommGroup S₂] [Module K S₂] [AddCommGroup S₃] [Module K S₃]
    [FiniteDimensional K S₀] [FiniteDimensional K S₁] [FiniteDimensional K S₂]
    [FiniteDimensional K S₃]
    (f : S₀ →ₗ[K] S₁) (g : S₁ →ₗ[K] S₂) (h : S₂ →ₗ[K] S₃)
    (hf : Function.Injective f) (hh : Function.Surjective h) (hgh : Function.Exact g h)
    (hgf : g.comp f = 0)
    (hd : finrank K S₁ + finrank K S₃ = finrank K S₂ + finrank K S₀) :
    Function.Exact f g := by
  rw [LinearMap.exact_iff]
  have hle : LinearMap.range f ≤ LinearMap.ker g := LinearMap.range_le_ker_iff.mpr hgf
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have e1 := g.finrank_range_add_finrank_ker
  have e2 := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh, finrank_top, hgh.linearMap_ker_eq] at e2
  have e3 := LinearMap.finrank_range_of_inj hf
  omega

theorem injective_of_finrank {S₁ S₂ S₃ : Type*}
    [AddCommGroup S₁] [Module K S₁] [AddCommGroup S₂] [Module K S₂] [AddCommGroup S₃] [Module K S₃]
    [FiniteDimensional K S₁] [FiniteDimensional K S₂] [FiniteDimensional K S₃]
    (g : S₁ →ₗ[K] S₂) (h : S₂ →ₗ[K] S₃) (hh : Function.Surjective h)
    (hgh : Function.Exact g h) (hd : finrank K S₁ + finrank K S₃ = finrank K S₂) :
    Function.Injective g := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have e1 := g.finrank_range_add_finrank_ker
  have e2 := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh, finrank_top, hgh.linearMap_ker_eq] at e2
  omega

/-! ### Finite dimensionality of the word components -/

variable {q : ArrowCounts}

instance finite_Vw (u v : Vertex) (m : ℕ) : FiniteDimensional K (Vw q K u v m) :=
  Module.Finite.equiv ((coord K q u v m 0).symm.trans (pieceEquiv u v m))

instance finite_Jc (W : Potential q K) (u v : Vertex) (m : ℕ) : FiniteDimensional K (Jc W u v m) :=
  inferInstance

theorem finrank_Jc_H {W : Potential q K} (hd : CorrectDimensions W) (u v : Vertex) (m : ℕ) :
    (finrank K (Jc W u v m) : ℤ) = H q u v m := by
  rw [finrank_Jc]; exact hd u v m

end TriangularGinzburg.Mutation
