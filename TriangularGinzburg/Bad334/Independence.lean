module

public import TriangularGinzburg.Bad334.Dual

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334

abbrev Word5 := Fin 3 × Fin 3 × Fin 4 × Fin 3 × Fin 3
abbrev XY (K : Type*) := Fin 3 → Fin 3 → K

variable {K : Type*} [Field K]

def edgeLeft (p : Fin 5 → XY K) : Edge → XY K
  | .inl i => p i
  | .inr (.inl _) => -∑ i, p i
  | .inr (.inr e) => p e.val.1

def edgeRight (p : Fin 5 → XY K) : Edge → XY K
  | .inl _ => -∑ i, p i
  | .inr (.inl j) => p j
  | .inr (.inr e) => p e.val.2

/-- The functions of §4.5 before descending to the quotient by relations. -/
def edgeTensor (p : Fin 5 → XY K) (z : Edge → Fin 4 → K) (e : Edge) : Word5 → K
  | (x,y,k,u,v) => edgeLeft p e x y * z e k * edgeRight p e u v

theorem xy_coordinates (p : Fin 5 → XY K) (hp : LinearIndependent K p) :
    ∃ f : Fin 5 → (XY K →ₗ[K] K), ∀ r i, f r (p i) = if i = r then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hp)
  refine ⟨fun r => (Finsupp.lapply r).comp g, ?_⟩
  intro r i
  have h := LinearMap.congr_fun hg (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at h
  change g (p i) r = _
  rw [h, Finsupp.single_apply]

def xyProjection (f : Fin 5 → (XY K →ₗ[K] K)) :
    (Word5 → K) →ₗ[K] (Fin 5 → Fin 5 → Fin 4 → K) where
  toFun F r s k := f r (fun x y => f s (fun u v => F (x,y,k,u,v)))
  map_add' F G := by
    funext r s k
    simp only [Pi.add_apply, ← map_add]
    apply congrArg (f r)
    funext x y
    exact map_add (f s) (fun u v => F (x,y,k,u,v)) (fun u v => G (x,y,k,u,v))
  map_smul' a F := by
    funext r s k
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    apply congrArg (f r)
    funext x y
    exact map_smul (f s) a (fun u v => F (x,y,k,u,v))

theorem xyProjection_apply (p : Fin 5 → XY K) (z : Edge → Fin 4 → K)
    (f : Fin 5 → (XY K →ₗ[K] K)) (e : Edge) (r s : Fin 5) (k : Fin 4) :
    xyProjection f (edgeTensor p z e) r s k =
      (z e k * f s (edgeRight p e)) * f r (edgeLeft p e) := by
  have inner (x y : Fin 3) :
      f s (fun u v => edgeTensor p z e (x,y,k,u,v)) =
        ((z e k * f s (edgeRight p e)) • edgeLeft p e) x y := by
    change f s ((edgeLeft p e x y * z e k) • edgeRight p e) = _
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_assoc, mul_comm (edgeLeft p e x y)]
  change f r (fun x y => f s (fun u v => edgeTensor p z e (x,y,k,u,v))) = _
  simp_rw [inner]
  exact map_smul (f r) _ (edgeLeft p e)

theorem edge_independent (p : Fin 5 → XY K) (hp : LinearIndependent K p)
    (z : Edge → Fin 4 → K)
    (opp : ∀ (r : Fin 5) (a b : K),
      a • z (.inl r) + b • z (.inr (.inl r)) = 0 → a = 0 ∧ b = 0)
    (hn : ∀ e : OffDiag, z (.inr (.inr e)) ≠ 0) :
    LinearIndependent K (edgeTensor p z) := by
  obtain ⟨f,hf⟩ := xy_coordinates p hp
  apply LinearIndependent.of_comp (xyProjection f)
  suffices ⇑(xyProjection f) ∘ edgeTensor p z = dualTensor z by
    rw [this]
    exact dual_independent z opp hn
  funext e r s k
  rw [Function.comp_apply, xyProjection_apply]
  rcases e with i | j | e
  · by_cases hi : i = r <;> simp [edgeRight, edgeLeft, hf, dualTensor, hi]
  · by_cases hj : j = s <;> simp [edgeRight, edgeLeft, hf, dualTensor, hj]
  · by_cases hi : e.val.1 = r <;> by_cases hj : e.val.2 = s <;>
      simp [edgeRight, edgeLeft, hf, dualTensor, Prod.ext_iff, hi, hj]

end TriangularGinzburg.Bad334
