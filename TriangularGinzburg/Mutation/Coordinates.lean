module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! Quotient coordinates in Proposition 3.2. For a tensor T, M (i,j) l = T i j l.
After reversing and ordering the sides, the new flattening is Qᵀ.
No assertion of dg invariance is made here. -/

namespace TriangularGinzburg.Mutation

open Matrix LinearMap Module

variable {R I J D : Type*} [CommRing R]
  [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] [DecidableEq J] [DecidableEq D]

/-- Mutually inverse coordinate changes, written in blocks. -/
def Coordinates (M : Matrix I J R) (P : Matrix J I R) (Q : Matrix D I R) (S : Matrix I D R) :
    Prop :=
  P * M = 1 ∧ P * S = 0 ∧ Q * M = 0 ∧ Q * S = 1 ∧ M * P + S * Q = 1

variable {M : Matrix I J R} {P : Matrix J I R} {Q : Matrix D I R} {S : Matrix I D R}

theorem Coordinates.reverse (h : Coordinates M P Q S) :
    Coordinates Qᵀ Sᵀ Mᵀ Pᵀ := by
  rcases h with ⟨a,b,c,d,e⟩
  unfold Coordinates
  rw [add_comm (Qᵀ * Sᵀ)]
  simp [← transpose_mul, ← transpose_add, a, b, c, d, e]

theorem Coordinates.map {A : Type*} [CommRing A] (h : Coordinates M P Q S) (f : R →+* A) :
    Coordinates (M.map f) (P.map f) (Q.map f) (S.map f) := by
  rcases h with ⟨a,b,c,d,e⟩
  unfold Coordinates
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add f (map_add f)]
  simp [a, b, c, d, e]

/-- The quotient has exactly the original flattening as its relation space. -/
theorem Coordinates.exact (h : Coordinates M P Q S) :
    Function.Exact M.toLin' Q.toLin' := by
  intro y
  constructor
  · intro hy
    refine ⟨P.toLin' y, ?_⟩
    have he := congrArg (fun B : Matrix I I R => B.toLin' y) h.2.2.2.2
    simpa [Matrix.toLin'_mul, hy] using he
  · rintro ⟨x, rfl⟩
    rw [← Matrix.toLin'_mul_apply, h.2.2.1, map_zero, LinearMap.zero_apply]

/-- A split inclusion admits quotient coordinates over any PID. -/
theorem exists_coordinates [IsDomain R] [IsPrincipalIdealRing R] (h : P * M = 1) :
    ∃ (Q : Matrix (Fin (Fintype.card I - Fintype.card J)) I R)
      (S : Matrix I (Fin (Fintype.card I - Fintype.card J)) R), Coordinates M P Q S := by
  let p := P.toLin'
  let m := M.toLin'
  have hp (x) : p (m x) = x := by
    unfold p m
    rw [← Matrix.toLin'_mul_apply, h, Matrix.toLin'_one, LinearMap.id_apply]
  let w := (LinearMap.id - m.comp p).codRestrict (ker p) (by
    intro x
    simp [mem_ker, hp])
  have hw (x) : (w x : I → R) = x - m (p x) := rfl
  have hw' (x : ker p) : w x = x := by
    apply Subtype.ext
    rw [hw, mem_ker.mp x.property, map_zero, sub_zero]
  have wm (x) : w (m x) = 0 := by
    apply Subtype.ext
    rw [hw, hp, sub_self]
    rfl
  let e : (I → R) ≃ₗ[R] (J → R) × ker p := LinearEquiv.ofLinearMap (p.prod w) (m.coprod (ker p).subtype) (by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    simp [hp, wm, hw', mem_ker.mp y.property]) (by
    apply LinearMap.ext
    intro x
    simp [hw])
  have hd : finrank R (ker p) = Fintype.card I - Fintype.card J := by
    have he := e.finrank_eq
    rw [finrank_prod, finrank_pi, finrank_pi] at he
    omega
  let b := (finBasisOfFinrankEq R (ker p) hd).equivFun
  let q := b.toLinearMap.comp w
  let s := (ker p).subtype.comp b.symm.toLinearMap
  refine ⟨q.toMatrix', s.toMatrix', h, ?_, ?_, ?_, ?_⟩
  all_goals
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, map_add, Matrix.toLin'_toMatrix', map_zero, Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
  · exact mem_ker.mp (b.symm x).property
  · change b (w (m x)) = 0
    rw [wm, map_zero]
  · change b (w (b.symm x)) = x
    rw [hw', b.apply_symm_apply]
  · change m (p x) + (b.symm (b (w x)) : ker p).val = x
    rw [b.symm_apply_apply, hw, add_sub_cancel]


theorem Coordinates.injective (h : Coordinates M P Q S) : Function.Injective M.toLin' := by
  have hl : Function.LeftInverse P.toLin' M.toLin' := by
    intro x
    rw [← Matrix.toLin'_mul_apply, h.1, Matrix.toLin'_one, LinearMap.id_apply]
  exact hl.injective

variable {a b c d : ℕ}

/-- Coefficients of cyclic derivatives with respect to the third side. -/
def flatten (W : Fin a → Fin b → Fin c → R) : Matrix (Fin a × Fin b) (Fin c) R :=
  Matrix.of fun i l => W i.1 i.2 l

/-- The tensor obtained by quotient coordinates, after restoring side order.
This relation can be used before establishing any dg comparison. -/
def QuotientTensor (W : Fin a → Fin b → Fin c → R) (U : Fin a → Fin b → Fin d → R) :=
  ∃ (P : Matrix (Fin c) (Fin a × Fin b) R) (S : Matrix (Fin a × Fin b) (Fin d) R),
    Coordinates (flatten W) P (flatten U)ᵀ S

variable {W : Fin a → Fin b → Fin c → R} {U : Fin a → Fin b → Fin d → R}

theorem QuotientTensor.symm (h : QuotientTensor W U) : QuotientTensor U W := by
  obtain ⟨p,s,h⟩ := h
  exact ⟨sᵀ,pᵀ,by simpa using h.reverse⟩

theorem QuotientTensor.map {A : Type*} [CommRing A] (h : QuotientTensor W U) (f : R →+* A) :
    QuotientTensor (fun i j l => f (W i j l)) (fun i j l => f (U i j l)) := by
  obtain ⟨p,s,h⟩ := h
  exact ⟨p.map f,s.map f,h.map f⟩

theorem QuotientTensor.injective (h : QuotientTensor W U) :
    Function.Injective (flatten U).toLin' := by
  obtain ⟨_,_,e⟩ := h.symm
  exact e.injective

theorem QuotientTensor.exact (h : QuotientTensor W U) :
    Function.Exact (flatten W).toLin' (flatten U)ᵀ.toLin' := by
  obtain ⟨_,_,e⟩ := h
  exact e.exact

theorem exists_quotientTensor [IsDomain R] [IsPrincipalIdealRing R]
    (h : ∃ r, r ∘ₗ (flatten W).toLin' = LinearMap.id) :
    ∃ U : Fin a → Fin b → Fin (a * b - c) → R, QuotientTensor W U := by
  obtain ⟨r,hr⟩ := h
  have hm : r.toMatrix' * flatten W = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hr, Matrix.toLin'_one]
  have e := exists_coordinates hm
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at e
  obtain ⟨q,s,hq⟩ := e
  exact ⟨fun i j l => q l (i,j), r.toMatrix', s, hq⟩

theorem exists_quotientTensor_of_injective {K : Type*} [Field K]
    (T : Fin a → Fin b → Fin c → K) (h : Function.Injective (flatten T).toLin') :
    ∃ U : Fin a → Fin b → Fin (a * b - c) → K, QuotientTensor T U :=
  exists_quotientTensor ((flatten T).toLin'.exists_leftInverse_of_injective (ker_eq_bot.mpr h))

end TriangularGinzburg.Mutation
