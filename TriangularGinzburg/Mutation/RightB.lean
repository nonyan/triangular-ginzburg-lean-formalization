module

public import TriangularGinzburg.Mutation.LeftB
public import TriangularGinzburg.Mutation.Rev

/-! Consequences of regularity in word form, including the right complex at `B`,
obtained from the left one for the opposite potential. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Mutation

open DG Module Certificate RewriteSystem Reverse

variable {q : ArrowCounts} {K : Type*} [Field K] {W : Potential q K}

theorem cd_of_regular (hr : GinzburgRegular W) : CorrectDimensions W :=
  ((regular_iff_dimensions_and_socle W).mp hr).1

theorem nls_of_regular (hr : GinzburgRegular W) : NLS W :=
  nls_of_noLeftSocle (noLeftSocle_of_regular hr)

theorem nrs_of_regular (hr : GinzburgRegular W) : NRS W :=
  nrs_of_nls_op (nls_of_regular (regular_op hr))

/-- Left exactness at `J(A,w)` for a regular potential, all lengths. -/
theorem leftB_exact' (hr : GinzburgRegular W) (w : Vertex) (n : ℕ)
    (p : Fin q.a → Fr q K) (hp : ∀ i, p i ∈ Vw q K .A w (n+1))
    (h : ∀ j, ∑ i, vv W i j * p i ∈ Idl W) :
    ∃ x ∈ Vw q K .B w n, ∀ i, p i - X i * x ∈ Idl W :=
  leftB_exact (cd_of_regular hr) (nls_of_regular hr) w n p hp h

/-- **J4.** Exactness of the right complex at `B`, at `J(w,C)^b`. -/
theorem rightB_exact (hr : GinzburgRegular W) (w : Vertex) (n : ℕ)
    (r : Fin q.b → Fr q K) (hrm : ∀ j, r j ∈ Vw q K w .C (n+1))
    (h : ∀ i, ∑ j, r j * vv W i j ∈ Idl W) :
    ∃ t ∈ Vw q K w .B n, ∀ j, r j - t * Y j ∈ Idl W := by
  cases q
  have hr' := regular_op hr
  have hp : ∀ j, rv (r j) ∈ Vw _ K .A (flip w) (n+1) := fun j => rv_mem_Vw (hrm j)
  have h' : ∀ i, ∑ j, vv (op W) j i * rv (r j) ∈ Idl (op W) := by
    intro i
    have := rv_Idl W (h i)
    simpa only [map_sum, rv_mul, rv_vv] using this
  obtain ⟨x, hx, hxI⟩ := leftB_exact' hr' (flip w) n (fun j => rv (r j)) hp h'
  refine ⟨rv x, ?_, fun j => ?_⟩
  · have h1 : x ∈ Vw _ K (flip .B) (flip w) n := hx
    exact rv_mem_Vw' h1
  · have := rv_Idl (op W) (hxI j)
    simp only [map_sub, rv_mul, rv_rv, rv_X] at this
    exact this

theorem rightB_exact_zero (hr : GinzburgRegular W) (w : Vertex)
    (r : Fin q.b → Fr q K) (hrm : ∀ j, r j ∈ Vw q K w .C 0)
    (h : ∀ i, ∑ j, r j * vv W i j ∈ Idl W) : ∀ j, r j ∈ Idl W := by
  cases q
  have hr' := regular_op hr
  have hp : ∀ j, rv (r j) ∈ Vw _ K .A (flip w) 0 := fun j => rv_mem_Vw (hrm j)
  have h' : ∀ i, ∑ j, vv (op W) j i * rv (r j) ∈ Idl (op W) := by
    intro i
    have := rv_Idl W (h i)
    simpa only [map_sum, rv_mul, rv_vv] using this
  intro j
  have := leftB_exact_zero (cd_of_regular hr') (flip w) (fun j => rv (r j)) hp h' j
  exact (rv_Idl_iff W).mp this

end TriangularGinzburg.Mutation
