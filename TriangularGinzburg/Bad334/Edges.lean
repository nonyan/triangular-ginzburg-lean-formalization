module

public import TriangularGinzburg.Bad334.Quotient
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TriangularGinzburg.Bad334

abbrev Six := Option (Fin 5)

def src : Edge → Six
  | .inl i => some i
  | .inr (.inl _) => none
  | .inr (.inr e) => some e.val.1

def dst : Edge → Six
  | .inl _ => none
  | .inr (.inl j) => some j
  | .inr (.inr e) => some e.val.2

theorem distinct (e : Edge) : src e ≠ dst e := by
  rcases e with i|j|p
  · simp [src,dst]
  · simp [src,dst]
  · exact fun h => p.property (Option.some.inj h)

variable {K : Type*} [Field K] (W : Potential counts K)

theorem product_relations (a b : K) (x y u v : Fin 3 → K) (z : Fin 4 → K)
    (h₁ : ∀ l, ∑ i, ∑ j, W i j l * x i * y j = 0)
    (h₂ : ∀ l, ∑ j, ∑ k, W l j k * y j * z k = 0)
    (h₃ : ∀ l, ∑ k, ∑ r, W r l k * u r * z k = 0)
    (h₄ : ∀ l, ∑ r, ∑ s, W r s l * u r * v s = 0) :
    Relations W (fun (i,j,k,r,s) => (a * (x i * y j)) * z k * (b * (u r * v s))) := by
  refine ⟨fun l k r s => ?_, fun i l r s => ?_, fun i j l s => ?_, fun i j k l => ?_⟩
  · rw [← zero_mul (a*z k*b*u r*v s), ← h₁ l]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [← zero_mul (a*x i*b*u r*v s), ← h₂ l]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [← zero_mul (a*x i*y j*b*v s), ← h₃ l]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
  · rw [← zero_mul (a*x i*y j*z k*b), ← h₄ l]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

def outer (x y : Fin 3 → K) : XY K := fun i j => x i * y j

theorem lower_of_pairs (x y : Six → Fin 3 → K) (a : Six → K) (ha : ∀ i, a i ≠ 0)
    (hxy : ∀ t l, ∑ i, ∑ j, W i j l * x t i * y t j = 0)
    (hp : LinearIndependent K (fun i : Fin 5 => outer (x (some i)) (y (some i))))
    (he : a none • outer (x none) (y none) =
      -∑ i : Fin 5, a (some i) • outer (x (some i)) (y (some i)))
    (z : Edge → Fin 4 → K)
    (opp : ∀ (r : Fin 5) (b c : K),
      b • z (.inl r) + c • z (.inr (.inl r)) = 0 → b = 0 ∧ c = 0)
    (hn : ∀ e, z e ≠ 0)
    (hl : ∀ e l, ∑ j, ∑ k, W l j k * y (src e) j * z e k = 0)
    (hr : ∀ e l, ∑ k, ∑ r, W r l k * x (dst e) r * z e k = 0) :
    30 ≤ Module.finrank K (DG.H0corner K W .A .C 5) := by
  let p := fun i : Fin 5 => a (some i) • outer (x (some i)) (y (some i))
  have hi : LinearIndependent K p :=
    hp.units_smul (fun i => Units.mk0 _ (ha (some i)))
  apply corner_ge_thirty W _ (edge_independent p hi z opp fun _ => hn _)
  intro e
  have hL : edgeLeft p e = a (src e) • outer (x (src e)) (y (src e)) := by
    rcases e with i|j|s
    · rfl
    · exact he.symm
    · rfl
  have hR : edgeRight p e = a (dst e) • outer (x (dst e)) (y (dst e)) := by
    rcases e with i|j|s
    · exact he.symm
    · rfl
    · rfl
  unfold edgeTensor
  rw [hL,hR]
  exact product_relations W _ _ _ _ _ _ _ (hxy (src e)) (hl e) (hr e) (hxy (dst e))

end TriangularGinzburg.Bad334
