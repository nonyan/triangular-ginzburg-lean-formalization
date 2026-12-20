module

public import TriangularGinzburg.Koszul.Euler

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Module

variable {q : ArrowCounts} {K : Type*} [Field K] (W : Potential q K)

def Boundary {u v : Vertex} (m : ℕ) (n : ℤ) (a : Chains q K u v) : Prop :=
  ∃ b ∈ piece q K u v m (n-1), d W b = a

def ExactAt (m : ℕ) (n : ℤ) : Prop :=
  ∀ (u v : Vertex) (a : Chains q K u v), a ∈ piece q K u v m n → d W a = 0 →
    Boundary W m n a

def CorrectDimensions : Prop :=
  ∀ u v m, (finrank K (H0corner K W u v m) : ℤ) = H q u v m

theorem exactAt_iff (m j : ℕ) :
    ExactAt W m (-((j+1 : ℕ) : ℤ)) ↔
      ∀ u v, Function.Exact (diff W u v m (j+1)) (diff W u v m j) := by
  constructor
  · intro h u v a
    constructor
    · intro ha
      obtain ⟨b,hb,e⟩ := h u v a.val a.property (congrArg Subtype.val ha)
      rw [show -((j+1 : ℕ) : ℤ) - 1 = -((j+1+1 : ℕ) : ℤ) by omega] at hb
      exact ⟨⟨b,hb⟩,Subtype.ext e⟩
    · rintro ⟨b,rfl⟩
      exact DFunLike.congr_fun (diff_sq W u v m j) b
  · intro h u v a ha e
    obtain ⟨b,hb⟩ := (h u v ⟨a,ha⟩).mp (Subtype.ext e)
    unfold Boundary
    rw [show -((j+1 : ℕ) : ℤ) - 1 = -((j+1+1 : ℕ) : ℤ) by omega]
    exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

theorem regular_induct (hd : CorrectDimensions W)
    (step : ∀ m : ℕ, (∀ l < m, ∀ i : ℤ, i < 0 → ExactAt W l i) →
      ∀ n : ℤ, n ≤ -2 → ExactAt W m n) : GinzburgRegular W := by
  suffices h : ∀ m : ℕ, ∀ n : ℤ, n < 0 → ExactAt W m n from
    fun u v m n hn => h m n hn u v
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hn
    by_cases h : n ≤ -2
    · exact step m ih n h
    have he : n = -((0+1 : ℕ) : ℤ) := by omega
    rw [he, exactAt_iff]
    intro u v
    apply exact_first_of_euler u v m (hd u v m)
    intro j hj
    exact (exactAt_iff W m j).mp (step m ih _ (by omega)) u v

end TriangularGinzburg.DG
