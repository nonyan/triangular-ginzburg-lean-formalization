module

public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.Int.Field

/-! Proposition 5.4, local form at three consecutive terms of the complex. -/

public section

namespace TriangularGinzburg.Split

open LinearMap TensorProduct
open scoped Pointwise

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  (f : U →ₗ[ℤ] V) (g : V →ₗ[ℤ] W)
  (hfg : g.comp f = 0)
  (h : ∀ (K : Type) [Field K], Function.Exact (f.baseChange K) (g.baseChange K))

include h in
theorem liftModPrime {p : ℤ} (hp : Prime p) (x : V) (y : W) (e : g x = p • y) :
    ∃ u v, p • v = x - f u := by
  let I : Ideal ℤ := Ideal.span {p}
  have : I.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp
    hp.irreducible
  let K := ℤ ⧸ I
  let : Field K := Ideal.Quotient.field I
  have aux (M : Type) [AddCommGroup M] (m : M) :
      (1 : K) ⊗ₜ[ℤ] m = 0 ↔ ∃ a, p • a = m := by
    change m ∈ ker (TensorProduct.mk ℤ (ℤ ⧸ I) M 1) ↔ _
    rw [ker_tensorProductMk]
    simp [I, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  have hz : g.baseChange K ((1 : K) ⊗ₜ[ℤ] x) = 0 := by
    rw [baseChange_tmul, aux W]
    exact ⟨y, e.symm⟩
  obtain ⟨t, ht⟩ := (h K _).mp hz
  obtain ⟨u, rfl⟩ := TensorProduct.mk_surjective ℤ U (ℤ ⧸ I) Ideal.Quotient.mk_surjective t
  refine ⟨u, (aux V _).mp ?_⟩
  change f.baseChange K ((1 : K) ⊗ₜ[ℤ] u) = _ at ht
  rw [baseChange_tmul] at ht
  rw [tmul_sub, ht, sub_self]

theorem subsingleton_of_divisible [Module.Finite ℤ V]
    (hd : ∀ (p : ℤ), Prime p → ∀ x : V, ∃ y : V, p • y = x) :
    Subsingleton V := by
  by_contra! hn
  obtain ⟨I, φ, hI, hφ⟩ := Module.exists_surjective_quotient_of_finite ℤ V
  obtain ⟨J, hJ, hIJ⟩ := Ideal.ne_top_iff_exists_maximal.mp hI
  let p := Submodule.IsPrincipal.generator J
  have he : Ideal.span {p} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hp : Prime p := by
    apply Irreducible.prime
    rw [Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField Int.not_isField]
    rw [Submodule.IsPrincipal.span_singleton_generator]
    exact hJ
  obtain ⟨x, hx⟩ := ((Ideal.Quotient.factor_surjective hIJ).comp hφ) 1
  obtain ⟨y, rfl⟩ := hd p hp x
  have hz : Ideal.Quotient.mk J p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (he ▸ Ideal.subset_span (Set.mem_singleton p))
  change Ideal.Quotient.factor hIJ (φ (p • y)) = 1 at hx
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk J),
    Int.cast_id, hz, zero_mul] at hx
  exact zero_ne_one hx

variable [Module.Free ℤ W] [Module.Finite ℤ W] [Module.Finite ℤ V]

include hfg h in
omit [Module.Finite ℤ W] in
theorem exact : Function.Exact f g := by
  have hz (x : U) : g (f x) = 0 := DFunLike.congr_fun hfg x
  let F := f.codRestrict (ker g) hz
  have hs : Subsingleton (ker g ⧸ range F) := by
    apply subsingleton_of_divisible
    intro p hp c
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (range F) c
    have hx : g x = 0 := x.2
    obtain ⟨u, v, ev⟩ := liftModPrime f g h hp x 0 (by rw [hx, smul_zero])
    have hv : g v = 0 := by
      apply (smul_right_inj hp.ne_zero).mp
      rw [← map_zsmul, ev, map_sub, hz, hx, sub_zero, smul_zero]
    let y : ker g := ⟨v, hv⟩
    have ey : p • y = x - F u := Subtype.ext ev
    refine ⟨(range F).mkQ y, ?_⟩
    rw [← map_zsmul, ey, map_sub, Submodule.mkQ_apply _ (F u),
      (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self F u), sub_zero]
  intro x
  constructor
  · intro hx
    let y : ker g := ⟨x, hx⟩
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero (range F) (x := y)).mp
      (Subsingleton.elim _ _)
    exact ⟨u, congrArg Subtype.val hu⟩
  · rintro ⟨u, rfl⟩
    exact hz u

include hfg h in
omit [Module.Finite ℤ V] in
theorem freeCoker : Module.Free ℤ (W ⧸ range g) := by
  apply Module.free_iff_isTorsionFree.mpr
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  have hp0 (p : ℤ) (hp : Prime p) (z : W ⧸ range g) (ez : p • z = 0) : z = 0 := by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (range g) z
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ez
    obtain ⟨x, hx⟩ := ez
    obtain ⟨u, v, ev⟩ := liftModPrime f g h hp x w hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨v, (smul_right_inj hp.ne_zero).mp ?_⟩
    rw [← map_zsmul, ev, map_sub, show g (f u) = 0 from DFunLike.congr_fun hfg u,
      sub_zero, hx]
  intro r
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun _ _ => .inl rfl
  | h₂ r hr =>
    intro z hz
    exact .inr (hr.smul_left_cancel.mp (hz.trans (smul_zero r).symm))
  | h₃ a p ha hp ih =>
    intro z hz
    rw [mul_smul] at hz
    exact .inr ((ih z (hp0 p hp _ hz)).resolve_left ha)

theorem liftRange {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Free ℤ C] (d : A →ₗ[ℤ] B) (p : C →ₗ[ℤ] B)
    (hp : ∀ x, p x ∈ range d) : ∃ s : C →ₗ[ℤ] A, d.comp s = p := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict
    (p.codRestrict _ hp) d.surjective_rangeRestrict
  exact ⟨s, LinearMap.ext fun x => congrArg Subtype.val (DFunLike.congr_fun hs x)⟩

variable [Module.Free ℤ V]

include hfg h in
theorem contraction : ∃ (a : V →ₗ[ℤ] U) (b : W →ₗ[ℤ] V),
    f.comp a + b.comp g = LinearMap.id := by
  have := freeCoker f g hfg h
  let q := (range g).mkQ
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective
    (range_eq_top_of_surjective _ (Submodule.mkQ_surjective _))
  obtain ⟨b, hb⟩ := liftRange g (LinearMap.id - s.comp q) (by
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change q (x - s (q x)) = 0
    rw [map_sub, show q (s (q x)) = q x from DFunLike.congr_fun hs _, sub_self])
  obtain ⟨a, ha⟩ := liftRange f (LinearMap.id - b.comp g) (by
    intro x
    apply (exact f g hfg h _).mp
    change g (x - b (g x)) = 0
    have hq : q (g x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self g x)
    have he : g (b (g x)) = g x - s (q (g x)) := DFunLike.congr_fun hb (g x)
    rw [map_sub, he, hq, map_zero, sub_zero, sub_self])
  exact ⟨a, b, by rw [ha, sub_add_cancel]⟩

theorem retraction (hinj : ∀ (K : Type) [Field K], Function.Injective (g.baseChange K)) :
    ∃ b : W →ₗ[ℤ] V, b.comp g = LinearMap.id := by
  obtain ⟨_, b, e⟩ := contraction (0 : V →ₗ[ℤ] V) g (by simp) (by
    intro K hK y
    rw [baseChange_zero]
    constructor
    · intro hy
      exact ⟨0, hinj K (by simpa using hy.symm)⟩
    · rintro ⟨z, rfl⟩
      simp)
  exact ⟨b, by simpa using e⟩

include hfg h in
theorem exactBaseChange (R : Type*) [CommRing R] :
    Function.Exact (f.baseChange R) (g.baseChange R) := by
  obtain ⟨a,b,e⟩ := contraction f g hfg h
  have E := congrArg (LinearMap.baseChange R) e
  have H := congrArg (LinearMap.baseChange R) hfg
  rw [baseChange_add, baseChange_comp, baseChange_comp, baseChange_id] at E
  rw [baseChange_comp, baseChange_zero] at H
  intro x
  constructor
  · intro hx
    exact ⟨a.baseChange R x, by simpa [hx] using DFunLike.congr_fun E x⟩
  · rintro ⟨u, rfl⟩
    exact DFunLike.congr_fun H u

include hfg h in
omit [Module.Finite ℤ V] [Module.Free ℤ V] in
theorem finiteFreeCokerBaseChange (R : Type*) [CommRing R] :
    Module.Finite R ((R ⊗[ℤ] W) ⧸ range (g.baseChange R)) ∧
    Module.Free R ((R ⊗[ℤ] W) ⧸ range (g.baseChange R)) := by
  have := freeCoker f g hfg h
  have ex : Function.Exact (g.baseChange R) ((range g).mkQ.baseChange R) :=
    lTensor_exact R g.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  rw [← ex.linearMap_ker_eq]
  have surj : Function.Surjective ((range g).mkQ.baseChange R) :=
    lTensor_surjective R (Submodule.mkQ_surjective _)
  let e := ((range g).mkQ.baseChange R).quotKerEquivOfSurjective surj
  exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

section Chain

theorem coordinates {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module.Free ℤ D] (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] D)
    (hs : Function.Surjective q) (he : Function.Exact i q) :
    ∃ e : B ≃ₗ[ℤ] range i × D, (∀ x, e (i x) = (i.rangeRestrict x, 0)) ∧
      ∀ y, (e y).2 = q y := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top_of_surjective _ hs)
  have sec (d : D) : q (s d) = d := DFunLike.congr_fun hs d
  have kill (x : range i) : q x = 0 := (he _).mpr x.2
  let p := (LinearMap.id - s.comp q).codRestrict (range i) (by
    intro y
    apply (he _).mp
    change q (y - s (q y)) = 0
    rw [map_sub, sec, sub_self])
  have h₁ : (p.prod q).comp ((range i).subtype.coprod s) = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x,d⟩
    have e : q (x + s d) = d := by rw [map_add, kill, sec, zero_add]
    refine Prod.ext (Subtype.ext ?_) e
    change (x : B) + s d - s (q (x + s d)) = x
    rw [e, add_sub_cancel_right]
  have h₂ : ((range i).subtype.coprod s).comp (p.prod q) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact sub_add_cancel y (s (q y))
  refine ⟨LinearEquiv.ofLinearMap _ _ h₁ h₂, fun x => ?_, fun y => rfl⟩
  have hx : q (i x) = 0 := (he _).mpr ⟨x, rfl⟩
  refine Prod.ext (Subtype.ext ?_) hx
  change i x - s (q (i x)) = i x
  rw [hx, map_zero, sub_zero]

/-- In degree -n, split off the incoming image. In these coordinates every
differential is the identity from the second summand to the first summand. -/
theorem splitComplex (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    [∀ n, Module.Free ℤ (C n)] [∀ n, Module.Finite ℤ (C n)]
    (d : ∀ n, C (n+1) →ₗ[ℤ] C n) (sq : ∀ n, (d n).comp (d (n+1)) = 0)
    (fib : ∀ n (K : Type) [Field K],
      Function.Exact ((d (n+1)).baseChange K) ((d n).baseChange K)) :
    Module.Free ℤ (C 0 ⧸ range (d 0)) ∧ Module.Finite ℤ (C 0 ⧸ range (d 0)) ∧
    ∃ (z : C 0 ≃ₗ[ℤ] range (d 0) × (C 0 ⧸ range (d 0)))
      (e : ∀ n, C (n+1) ≃ₗ[ℤ] range (d (n+1)) × range (d n)),
      (∀ x, z (d 0 x) = ((e 0 x).2, 0)) ∧
      ∀ n x, e n (d (n+1) x) = ((e (n+1) x).2, 0) := by
  have hf := freeCoker _ _ (sq 0) (fib 0)
  obtain ⟨z, hz, _⟩ := coordinates (d 0) _ (Submodule.mkQ_surjective _) (d 0).exact_map_mkQ_range
  have ex (n : ℕ) : Function.Exact (d (n+1)) (d n).rangeRestrict := by
    rw [LinearMap.exact_iff, ker_rangeRestrict]
    exact (TriangularGinzburg.Split.exact _ _ (sq n) (fib n)).linearMap_ker_eq
  choose e he hp using fun n => coordinates (d (n+1)) _ (d n).surjective_rangeRestrict (ex n)
  exact ⟨hf, inferInstance, z, e, fun x => by rw [hz, hp], fun n x => by rw [he, hp]⟩

end Chain

end TriangularGinzburg.Split
