module

public import TriangularGinzburg.Certificate.Rewriting
public import TriangularGinzburg.DG.Weight

/-! Connects Bergman's Diamond Lemma (`Certificate.Rewriting`) to actual Ginzburg regularity
(`DG.GinzburgRegular`) via:
1. Bijection between degree-0 paths in `Path q u v` of weight `m` and valid words of length `m`
   in ordinary arrows `OrdArrow q`.
2. Exact identification `Boundary W m 0 x ↔ embedWord x ∈ jacIdeal W`.
3. `finrank K (H0corner K W u v m) = Nat.card { w // ValidWord q u v w ∧ w.length = m ∧ R.IsNormal w }`.
4. Right-extendability of normal words ⇒ `NoLeftSocle (Reverse.op W)` ⇒ `GinzburgRegular W`
   via `DG.strip_criterion` and `DG.ginzburgRegular_reverse_iff`. -/

@[expose] public section
noncomputable section

namespace TriangularGinzburg.Certificate

open DG DG.Vertex DG.Arrow DG.Path Module Submodule RewriteSystem

private theorem path_degree_nonpos {q : ArrowCounts} {u v : Vertex} (p : Path q u v) : p.degree ≤ 0 := by
  induction p with
  | nil => simp [Path.degree]
  | cons g p ih => simp [Path.degree]; omega

def pathAppend {q : ArrowCounts} {u s v : Vertex} : Path q u s → Path q s v → Path q u v
  | .nil _, r => r
  | .cons g p, r => .cons g (pathAppend p r)

theorem pathAppend_weight {q : ArrowCounts} {u s v : Vertex} (p : Path q u s) (r : Path q s v) :
    (pathAppend p r).weight = p.weight + r.weight := by
  induction p with
  | nil => simp [pathAppend, Path.weight]
  | cons g p ih => simp [pathAppend, Path.weight, ih]; omega

theorem pathAppend_degree {q : ArrowCounts} {u s v : Vertex} (p : Path q u s) (r : Path q s v) :
    (pathAppend p r).degree = p.degree + r.degree := by
  induction p with
  | nil => simp [pathAppend, Path.degree]
  | cons g p ih => simp [pathAppend, Path.degree, ih]; omega

theorem pathAppend_nil {q : ArrowCounts} {u v : Vertex} (p : Path q u v) :
    pathAppend p (.nil _) = p := by
  induction p with
  | nil => rfl
  | cons g p ih => simp [pathAppend, ih]

theorem pathAppend_assoc {q : ArrowCounts} {u s t v : Vertex}
    (p : Path q u s) (r : Path q s t) (w : Path q t v) :
    pathAppend (pathAppend p r) w = pathAppend p (pathAppend r w) := by
  induction p with
  | nil => rfl
  | cons g p ih => simp [pathAppend, ih]

/-! ### 1. Ordinary arrows and valid words -/

/-- Ordinary (degree-0) arrows of the triangular quiver `Q(a,b,c)`. -/
inductive OrdArrow (q : ArrowCounts) where
  | x : Fin q.a → OrdArrow q
  | y : Fin q.b → OrdArrow q
  | z : Fin q.c → OrdArrow q
  deriving DecidableEq

namespace OrdArrow

variable {q : ArrowCounts}

def src : OrdArrow q → Vertex
  | .x _ => .A
  | .y _ => .B
  | .z _ => .C

def tgt : OrdArrow q → Vertex
  | .x _ => .B
  | .y _ => .C
  | .z _ => .A

def toArrow : (a : OrdArrow q) → Arrow q a.src a.tgt
  | .x i => .x i
  | .y j => .y j
  | .z k => .z k

@[simp] theorem toArrow_cost (a : OrdArrow q) : a.toArrow.cost = 0 := by
  cases a <;> rfl

/-- Embed a degree-0 arrow `g : Arrow q u v` into `OrdArrow q`. -/
def ofArrow {u v : Vertex} : (g : Arrow q u v) → g.cost = 0 → OrdArrow q
  | .x i, _ => .x i
  | .y j, _ => .y j
  | .z k, _ => .z k
  | .x' _, h => by simp [Arrow.cost] at h
  | .y' _, h => by simp [Arrow.cost] at h
  | .z' _, h => by simp [Arrow.cost] at h
  | .t _, h => by simp [Arrow.cost] at h

theorem ofArrow_src {u v : Vertex} (g : Arrow q u v) (h : g.cost = 0) :
    (ofArrow g h).src = u := by
  cases g <;> simp [Arrow.cost, ofArrow, src] at h ⊢

theorem ofArrow_tgt {u v : Vertex} (g : Arrow q u v) (h : g.cost = 0) :
    (ofArrow g h).tgt = v := by
  cases g <;> simp [Arrow.cost, ofArrow, tgt] at h ⊢

theorem ofArrow_toArrow (a : OrdArrow q) :
    ofArrow a.toArrow a.toArrow_cost = a := by
  cases a <;> rfl

end OrdArrow

/-- A list of ordinary arrows is valid from `u` to `v` if endpoints match consecutively. -/
def ValidWord (q : ArrowCounts) : Vertex → Vertex → List (OrdArrow q) → Prop
  | u, v, [] => u = v
  | u, v, a :: tl => a.src = u ∧ ValidWord q a.tgt v tl

theorem validWord_append {q : ArrowCounts} {u s v : Vertex} {w₁ w₂ : List (OrdArrow q)}
    (h1 : ValidWord q u s w₁) (h2 : ValidWord q s v w₂) :
    ValidWord q u v (w₁ ++ w₂) := by
  induction w₁ generalizing u with
  | nil => cases h1; exact h2
  | cons a tl ih => exact ⟨h1.1, ih h1.2⟩

theorem validWord_append_iff {q : ArrowCounts} {u v : Vertex} {w₁ w₂ : List (OrdArrow q)} :
    ValidWord q u v (w₁ ++ w₂) ↔ ∃ s, ValidWord q u s w₁ ∧ ValidWord q s v w₂ := by
  induction w₁ generalizing u with
  | nil =>
    constructor
    · intro h; exact ⟨u, rfl, h⟩
    · rintro ⟨s, rfl, h⟩; exact h
  | cons a tl ih =>
    constructor
    · rintro ⟨ha, htl⟩
      obtain ⟨s, h1, h2⟩ := ih.mp htl
      exact ⟨s, ⟨ha, h1⟩, h2⟩
    · rintro ⟨s, ⟨ha, h1⟩, h2⟩
      exact ⟨ha, ih.mpr ⟨s, h1, h2⟩⟩

theorem validWord_unique_tgt {q : ArrowCounts} {u v₁ v₂ : Vertex} {w : List (OrdArrow q)}
    (h1 : ValidWord q u v₁ w) (h2 : ValidWord q u v₂ w) : v₁ = v₂ := by
  induction w generalizing u with
  | nil => exact h1.symm.trans h2
  | cons a tl ih => exact ih h1.2 h2.2

theorem validWord_unique_src {q : ArrowCounts} {u₁ u₂ v₁ v₂ : Vertex} {w : List (OrdArrow q)}
    (hne : w ≠ []) (h1 : ValidWord q u₁ v₁ w) (h2 : ValidWord q u₂ v₂ w) : u₁ = u₂ := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a tl => exact h1.1.symm.trans h2.1

/-- Convert a degree-0 path `p : Path q u v` to a list of ordinary arrows. -/
def pathToWord {q : ArrowCounts} : ∀ {u v : Vertex} (p : Path q u v), p.degree = 0 → List (OrdArrow q)
  | _, _, .nil _, _ => []
  | _, _, .cons g p, h =>
    have hg : g.cost = 0 := by
      have hp := path_degree_nonpos p
      simp only [Path.degree] at h
      omega
    have hp : p.degree = 0 := by
      simp only [Path.degree, hg] at h
      omega
    OrdArrow.ofArrow g hg :: pathToWord p hp

theorem pathToWord_valid {q : ArrowCounts} {u v : Vertex} (p : Path q u v) (h : p.degree = 0) :
    ValidWord q u v (pathToWord p h) := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    have hg : g.cost = 0 := by
      have hp := path_degree_nonpos p
      simp only [Path.degree] at h
      omega
    have hp : p.degree = 0 := by
      simp only [Path.degree, hg] at h
      omega
    exact ⟨OrdArrow.ofArrow_src g hg, by rw [OrdArrow.ofArrow_tgt g hg]; exact ih hp⟩

theorem pathToWord_length {q : ArrowCounts} {u v : Vertex} (p : Path q u v) (h : p.degree = 0) :
    (pathToWord p h).length = p.weight := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    have hg : g.cost = 0 := by
      have hp := path_degree_nonpos p
      simp only [Path.degree] at h
      omega
    have hp : p.degree = 0 := by
      simp only [Path.degree, hg] at h
      omega
    simp only [pathToWord, List.length_cons, Path.weight, hg]
    rw [ih hp]; omega

/-- Convert a valid word back to a degree-0 path. -/
def wordToPath {q : ArrowCounts} : ∀ {u v : Vertex} (w : List (OrdArrow q)), ValidWord q u v w → Path q u v
  | _, _, [], h => h ▸ (.nil _ : Path q _ _)
  | _, _, a :: tl, h => h.1 ▸ (.cons a.toArrow (wordToPath tl h.2))

theorem wordToPath_degree {q : ArrowCounts} {u v : Vertex} (w : List (OrdArrow q))
    (h : ValidWord q u v w) : (wordToPath w h).degree = 0 := by
  induction w generalizing u with
  | nil => cases h; rfl
  | cons a tl ih =>
    rcases h with ⟨rfl, htl⟩
    simp [wordToPath, Path.degree, ih htl]

theorem wordToPath_weight {q : ArrowCounts} {u v : Vertex} (w : List (OrdArrow q))
    (h : ValidWord q u v w) : (wordToPath w h).weight = w.length := by
  induction w generalizing u with
  | nil => cases h; rfl
  | cons a tl ih =>
    rcases h with ⟨rfl, htl⟩
    simp [wordToPath, Path.weight, ih htl]; omega

theorem pathToWord_wordToPath {q : ArrowCounts} {u v : Vertex} (w : List (OrdArrow q))
    (h : ValidWord q u v w) : pathToWord (wordToPath w h) (wordToPath_degree w h) = w := by
  induction w generalizing u with
  | nil => cases h; simp [wordToPath, pathToWord]
  | cons a tl ih =>
    rcases h with ⟨rfl, htl⟩
    simp only [wordToPath, pathToWord, OrdArrow.ofArrow_toArrow, ih htl]

theorem wordToPath_pathToWord {q : ArrowCounts} {u v : Vertex} (p : Path q u v)
    (h : p.degree = 0) : wordToPath (pathToWord p h) (pathToWord_valid p h) = p := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    have hg : g.cost = 0 := by
      have hp := path_degree_nonpos p
      simp only [Path.degree] at h
      omega
    have hp : p.degree = 0 := by
      simp only [Path.degree, hg] at h
      omega
    cases g <;> simp only [Arrow.cost] at hg
    all_goals try omega
    all_goals
      simp only [pathToWord, OrdArrow.ofArrow, wordToPath, OrdArrow.toArrow, OrdArrow.src, OrdArrow.tgt]
      rw [ih hp]

theorem wordToPath_append {q : ArrowCounts} {u s v : Vertex} {w₁ w₂ : List (OrdArrow q)}
    (h1 : ValidWord q u s w₁) (h2 : ValidWord q s v w₂) :
    wordToPath (w₁ ++ w₂) (validWord_append h1 h2) =
      pathAppend (wordToPath w₁ h1) (wordToPath w₂ h2) := by
  induction w₁ generalizing u with
  | nil => cases h1; rfl
  | cons a tl ih =>
    rcases h1 with ⟨rfl, htl⟩
    simp only [List.cons_append, wordToPath, pathAppend, ih htl]

/-! ### 2. Embedding degree-0 chains into `List (OrdArrow q) →₀ K` -/

section IdealBridge

variable {q : ArrowCounts} {K : Type*} [Field K]

/-- Map a chain `x : Chains q K u v` into `List (OrdArrow q) →₀ K` by sending degree-0 paths
to their words and negative-degree paths to `0`. -/
def embedChains (u v : Vertex) : Chains q K u v →ₗ[K] (List (OrdArrow q) →₀ K) :=
  Finsupp.linearCombination K fun p =>
    if h : p.degree = 0 then Finsupp.single (pathToWord p h) 1 else 0

theorem embedChains_basis {u v : Vertex} (p : Path q u v) (h : p.degree = 0) :
    embedChains (K := K) u v (basis p) = Finsupp.single (pathToWord p h) 1 := by
  simp [embedChains, basis, Finsupp.linearCombination_single, h]

/-- Project `List (OrdArrow q) →₀ K` onto `Chains q K u v` of weight `m` and degree `0`. -/
def projChains (u v : Vertex) (m : ℕ) : (List (OrdArrow q) →₀ K) →ₗ[K] Chains q K u v := by
  classical
  exact Finsupp.linearCombination K fun w =>
    if h : ValidWord q u v w ∧ w.length = m then basis (wordToPath w h.1) else 0

theorem projChains_single_valid {u v : Vertex} {m : ℕ} {w : List (OrdArrow q)}
    (hv : ValidWord q u v w) (hl : w.length = m) (c : K) :
    projChains (K := K) u v m (Finsupp.single w c) = c • basis (wordToPath w hv) := by
  classical
  have he : Finsupp.single w c = c • (Finsupp.single w 1 : List (OrdArrow q) →₀ K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, projChains, Finsupp.linearCombination_single, one_smul, dite_eq_left ⟨hv, hl⟩]

theorem projChains_single_invalid {u v : Vertex} {m : ℕ} {w : List (OrdArrow q)}
    (h : ¬(ValidWord q u v w ∧ w.length = m)) (c : K) :
    projChains (K := K) u v m (Finsupp.single w c) = 0 := by
  have he : Finsupp.single w c = c • (Finsupp.single w 1 : List (OrdArrow q) →₀ K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, projChains, Finsupp.linearCombination_single, one_smul, dite_eq_right h, smul_zero]

theorem projChains_mem {u v : Vertex} {m : ℕ} (z : List (OrdArrow q) →₀ K) :
    projChains (K := K) u v m z ∈ piece q K u v m 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single w c =>
    by_cases h : ValidWord q u v w ∧ w.length = m
    · rw [projChains_single_valid h.1 h.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨wordToPath w h.1,
        ⟨by rw [wordToPath_weight, h.2], wordToPath_degree w h.1⟩, rfl⟩)
    · rw [projChains_single_invalid h]; exact Submodule.zero_mem _

theorem projChains_embedChains {u v : Vertex} {m : ℕ} {x : Chains q K u v}
    (hx : x ∈ piece q K u v m 0) :
    projChains (K := K) u v m (embedChains u v x) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨p, ⟨hw, hd⟩, rfl⟩
    rw [embedChains_basis p hd, projChains_single_valid (pathToWord_valid p hd)
      (by rw [pathToWord_length, hw]), one_smul, wordToPath_pathToWord]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

theorem embedChains_projChains {u v : Vertex} {m : ℕ} {z : List (OrdArrow q) →₀ K}
    (hz : ∀ w ∈ z.support, ValidWord q u v w ∧ w.length = m) :
    embedChains u v (projChains (K := K) u v m z) = z := by
  conv_lhs => rw [← Finsupp.sum_single z]
  conv_rhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have h := hz w hw
  rw [projChains_single_valid h.1 h.2, map_smul, embedChains_basis _ (wordToPath_degree w h.1),
    pathToWord_wordToPath, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem embedChains_left {u s v : Vertex} (a : OrdArrow q) (ha : a.src = u) (ht : a.tgt = s)
    (x : Chains q K s v) :
    embedChains u v (left (ha ▸ ht ▸ a.toArrow) x) =
      mulLR K [a] [] (embedChains s v x) := by
  subst ha; subst ht
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h1 h2 => simp [map_add, h1, h2]
  | single p c =>
    have he : Finsupp.single p c = c • (basis p : Chains q K a.tgt v) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [left_basis]
    by_cases hp : p.degree = 0
    · have hcp : (Path.cons a.toArrow p).degree = 0 := by
        simp [Path.degree, OrdArrow.toArrow_cost, hp]
      rw [embedChains_basis _ hcp, embedChains_basis _ hp, mulLR_single]
      simp [pathToWord, OrdArrow.ofArrow_toArrow]
    · have hcp : (Path.cons a.toArrow p).degree ≠ 0 := by
        simp [Path.degree, OrdArrow.toArrow_cost, hp]
      simp [embedChains, basis, Finsupp.linearCombination_single, hp, hcp]

theorem embedChains_left_cost0 {u s v : Vertex} (g : Arrow q u s) (hg : g.cost = 0)
    (x : Chains q K s v) :
    embedChains u v (left g x) = mulLR K [OrdArrow.ofArrow g hg] [] (embedChains s v x) := by
  cases g with
  | x i => exact embedChains_left (K := K) (.x i) rfl rfl x
  | y j => exact embedChains_left (K := K) (.y j) rfl rfl x
  | z k => exact embedChains_left (K := K) (.z k) rfl rfl x
  | x' _ => simp [Arrow.cost] at hg
  | y' _ => simp [Arrow.cost] at hg
  | z' _ => simp [Arrow.cost] at hg
  | t _ => simp [Arrow.cost] at hg

theorem embedChains_right {u s v : Vertex} (a : OrdArrow q) (ha : a.src = s) (ht : a.tgt = v)
    (x : Chains q K u s) :
    embedChains u v (Reverse.right (ha ▸ ht ▸ a.toArrow) x) =
      mulLR K [] [a] (embedChains u s x) := by
  subst ha; subst ht
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h1 h2 => simp [map_add, h1, h2]
  | single p c =>
    have he : Finsupp.single p c = c • (basis p : Chains q K u a.src) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hrb : Reverse.right a.toArrow (basis p : Chains q K u a.src) = Reverse.push p a.toArrow := by
      simp [Reverse.right, basis, Finsupp.linearCombination_single]
    rw [hrb]
    suffices ∀ {u' s' : Vertex} (p' : Path q u' s') (hs : s' = a.src),
        embedChains u' a.tgt (Reverse.push p' (hs ▸ a.toArrow)) =
          mulLR K [] [a] (embedChains u' s' (basis p')) by
      exact this p rfl
    intro u' s' p'
    induction p' with
    | nil =>
      intro hs; subst hs
      simp only [Reverse.push, OrdArrow.toArrow_cost, OfNat.zero_ne_ofNat, ↓reduceIte, one_smul]
      rw [embedChains_basis _ (by simp [Path.degree, OrdArrow.toArrow_cost]),
        embedChains_basis _ (by simp [Path.degree]), mulLR_single]
      simp [pathToWord, OrdArrow.ofArrow_toArrow]
    | cons g p' ih =>
      intro hs
      simp only [Reverse.push, map_smul]
      by_cases hg : g.cost = 0
      · have hsign : Reverse.sign K (hs ▸ a.toArrow).cost g.cost = 1 := by
          simp [Reverse.sign, hg]
        rw [hsign, one_smul, embedChains_left_cost0 g hg, ih hs]
        have h2 := embedChains_left_cost0 (K := K) g hg (basis p')
        rw [left_basis] at h2
        rw [h2, mulLR_comp, mulLR_comp]
        simp
      · have hdeg1 : (Path.cons g p').degree ≠ 0 := by
          have := path_degree_nonpos p'
          simp [Path.degree]; omega
        have hright_zero : embedChains (K := K) _ a.tgt (left g (Reverse.push (R := K) p' (hs ▸ a.toArrow))) = 0 := by
          generalize (Reverse.push (R := K) p' (hs ▸ a.toArrow)) = y
          induction y using Finsupp.induction_linear with
          | zero => simp
          | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
          | single r d =>
            have hr : (Path.cons g r).degree ≠ 0 := by
              have := path_degree_nonpos r
              simp [Path.degree]; omega
            have he' : Finsupp.single r d = d • (basis r : Chains q K _ a.tgt) := by
              simp [basis, Finsupp.smul_single]
            rw [he', map_smul, map_smul, left_basis]
            simp [embedChains, basis, Finsupp.linearCombination_single, hr]
        rw [hright_zero, smul_zero]
        simp [embedChains, basis, Finsupp.linearCombination_single, hdeg1]

/-! ### 3. Cyclic derivatives and Jacobian ideal -/

def cycDiffX (W : Potential q K) (i : Fin q.a) : List (OrdArrow q) →₀ K :=
  ∑ j : Fin q.b, ∑ k : Fin q.c, W i j k • Finsupp.single [.y j, .z k] 1

def cycDiffY (W : Potential q K) (j : Fin q.b) : List (OrdArrow q) →₀ K :=
  ∑ k : Fin q.c, ∑ i : Fin q.a, W i j k • Finsupp.single [.z k, .x i] 1

def cycDiffZ (W : Potential q K) (k : Fin q.c) : List (OrdArrow q) →₀ K :=
  ∑ i : Fin q.a, ∑ j : Fin q.b, W i j k • Finsupp.single [.x i, .y j] 1

/-- The two-sided Jacobian ideal in `List (OrdArrow q) →₀ K`. -/
def jacIdeal (W : Potential q K) : Submodule K (List (OrdArrow q) →₀ K) :=
  Submodule.span K
    ({ x | ∃ (i : Fin q.a) (p s : List (OrdArrow q)), x = mulLR K p s (cycDiffX W i) } ∪
     { x | ∃ (j : Fin q.b) (p s : List (OrdArrow q)), x = mulLR K p s (cycDiffY W j) } ∪
     { x | ∃ (k : Fin q.c) (p s : List (OrdArrow q)), x = mulLR K p s (cycDiffZ W k) })

/-- The cyclic derivative for a degree `-1` arrow `g : Arrow q u v` (`g.cost = 1`). -/
def cycDiffOfArrow (W : Potential q K) {u v : Vertex} : (g : Arrow q u v) → g.cost = 1 → (List (OrdArrow q) →₀ K)
  | .x' i, _ => cycDiffX W i
  | .y' j, _ => cycDiffY W j
  | .z' k, _ => cycDiffZ W k
  | .x _, h => by simp [Arrow.cost] at h
  | .y _, h => by simp [Arrow.cost] at h
  | .z _, h => by simp [Arrow.cost] at h
  | .t _, h => by simp [Arrow.cost] at h

theorem embedChains_delta_cost1 (W : Potential q K) {u v : Vertex} (g : Arrow q u v) (hg : g.cost = 1)
    (x : Chains q K v w) :
    embedChains u w (delta W g x) =
      ∑ r ∈ (embedChains v w x).support,
        (embedChains v w x r) • mulLR K [] r (cycDiffOfArrow W g hg) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h1 h2 =>
    rw [map_add, map_add, h1, h2]
    have hlin (y : Chains q K v w) :
        ∑ r ∈ (embedChains v w y).support, (embedChains v w y r) • mulLR K [] r (cycDiffOfArrow W g hg) =
          Finsupp.linearCombination K (fun r => mulLR K [] r (cycDiffOfArrow W g hg)) (embedChains v w y) := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hlin, hlin, hlin, map_add, map_add]
  | single p c =>
    have hlin (y : List (OrdArrow q) →₀ K) :
        ∑ r ∈ y.support, (y r) • mulLR K [] r (cycDiffOfArrow W g hg) =
          Finsupp.linearCombination K (fun r => mulLR K [] r (cycDiffOfArrow W g hg)) y := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hlin]
    have he : Finsupp.single p c = c • (basis p : Chains q K v w) := by
      simp [basis, Finsupp.smul_single]
    rw [he, map_smul, map_smul, map_smul, map_smul]
    congr 1
    cases g <;> simp only [Arrow.cost] at hg
    all_goals try omega
    · -- x' i
      simp only [delta, map_sum, map_smul, cycDiffOfArrow, cycDiffX, LinearMap.sum_apply,
        LinearMap.smul_apply]
      by_cases hp : p.degree = 0
      · rw [embedChains_basis _ hp, Finsupp.linearCombination_single, one_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.comp_apply, left_basis, left_basis, mulLR_single]
        have hdeg : (Path.cons (.y j) (.cons (.z k) p)).degree = 0 := by simp [Path.degree, Arrow.cost, hp]
        rw [embedChains_basis _ hdeg]
        simp [pathToWord, OrdArrow.ofArrow]
      · have h0 : embedChains (K := K) _ w (basis p) = 0 := by
          simp [embedChains, basis, Finsupp.linearCombination_single, hp]
        rw [h0, map_zero]
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro k _
        rw [LinearMap.comp_apply, left_basis, left_basis]
        have hdeg : (Path.cons (.y j) (.cons (.z k) p)).degree ≠ 0 := by simp [Path.degree, Arrow.cost, hp]
        simp [embedChains, basis, Finsupp.linearCombination_single, hdeg]
    · -- y' j
      simp only [delta, map_sum, map_smul, cycDiffOfArrow, cycDiffY, LinearMap.sum_apply,
        LinearMap.smul_apply]
      by_cases hp : p.degree = 0
      · rw [embedChains_basis _ hp, Finsupp.linearCombination_single, one_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.comp_apply, left_basis, left_basis, mulLR_single]
        have hdeg : (Path.cons (.z k) (.cons (.x i) p)).degree = 0 := by simp [Path.degree, Arrow.cost, hp]
        rw [embedChains_basis _ hdeg]
        simp [pathToWord, OrdArrow.ofArrow]
      · have h0 : embedChains (K := K) _ w (basis p) = 0 := by
          simp [embedChains, basis, Finsupp.linearCombination_single, hp]
        rw [h0, map_zero]
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro i _
        rw [LinearMap.comp_apply, left_basis, left_basis]
        have hdeg : (Path.cons (.z k) (.cons (.x i) p)).degree ≠ 0 := by simp [Path.degree, Arrow.cost, hp]
        simp [embedChains, basis, Finsupp.linearCombination_single, hdeg]
    · -- z' k
      simp only [delta, map_sum, map_smul, cycDiffOfArrow, cycDiffZ, LinearMap.sum_apply,
        LinearMap.smul_apply]
      by_cases hp : p.degree = 0
      · rw [embedChains_basis _ hp, Finsupp.linearCombination_single, one_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.comp_apply, left_basis, left_basis, mulLR_single]
        have hdeg : (Path.cons (.x i) (.cons (.y j) p)).degree = 0 := by simp [Path.degree, Arrow.cost, hp]
        rw [embedChains_basis _ hdeg]
        simp [pathToWord, OrdArrow.ofArrow]
      · have h0 : embedChains (K := K) _ w (basis p) = 0 := by
          simp [embedChains, basis, Finsupp.linearCombination_single, hp]
        rw [h0, map_zero]
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        rw [LinearMap.comp_apply, left_basis, left_basis]
        have hdeg : (Path.cons (.x i) (.cons (.y j) p)).degree ≠ 0 := by simp [Path.degree, Arrow.cost, hp]
        simp [embedChains, basis, Finsupp.linearCombination_single, hdeg]

theorem mulLR_mem_jacIdeal (W : Potential q K) (p s : List (OrdArrow q))
    {x : List (OrdArrow q) →₀ K} (hx : x ∈ jacIdeal W) :
    mulLR K p s x ∈ jacIdeal W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨i, p', s', rfl⟩ | ⟨j, p', s', rfl⟩) | ⟨k, p', s', rfl⟩
    · rw [mulLR_comp]; exact Submodule.subset_span (Or.inl (Or.inl ⟨i, p ++ p', s' ++ s, rfl⟩))
    · rw [mulLR_comp]; exact Submodule.subset_span (Or.inl (Or.inr ⟨j, p ++ p', s' ++ s, rfl⟩))
    · rw [mulLR_comp]; exact Submodule.subset_span (Or.inr ⟨k, p ++ p', s' ++ s, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem embedChains_d_mem_jacIdeal (W : Potential q K) {u v : Vertex} {m : ℕ}
    {b : Chains q K u v} (hb : b ∈ piece q K u v m (-1)) :
    embedChains u v (d W b) ∈ jacIdeal W := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨p, ⟨hpm, hd⟩, rfl⟩
    clear hpm m b
    rw [d_basis]
    induction p with
    | nil => simp [Path.degree] at hd
    | cons g p' ih =>
      have hp' := path_degree_nonpos p'
      have hg_le : g.cost ≤ 2 := by cases g <;> simp [Arrow.cost]
      simp only [Path.degree] at hd
      have hcases : (g.cost = 0 ∧ p'.degree = -1) ∨ (g.cost = 1 ∧ p'.degree = 0) := by omega
      rcases hcases with ⟨hg0, hp'1⟩ | ⟨hg1, hp'0⟩
      · have hdelta0 : delta W g (basis p') = 0 := by
          cases g <;> simp [Arrow.cost] at hg0 <;> simp [delta]
        rw [dPath, hdelta0, zero_add, hg0, pow_zero, one_smul, embedChains_left_cost0 g hg0]
        exact mulLR_mem_jacIdeal W _ _ (ih hp'1)
      · have hd0 : dPath W p' = 0 := by
          rw [← d_basis]
          have hp'_mem : (basis p' : Chains q K _ _) ∈ piece q K _ _ p'.weight 0 :=
            Submodule.subset_span ⟨p', ⟨rfl, hp'0⟩, rfl⟩
          exact d_zero_degree W ⟨basis p', hp'_mem⟩
        rw [dPath, hd0, map_zero, smul_zero, add_zero, embedChains_delta_cost1 W g hg1]
        apply Submodule.sum_mem
        intro r _
        apply Submodule.smul_mem
        cases g <;> simp only [Arrow.cost] at hg1
        all_goals try omega
        · exact Submodule.subset_span (Or.inl (Or.inl ⟨_, [], r, rfl⟩))
        · exact Submodule.subset_span (Or.inl (Or.inr ⟨_, [], r, rfl⟩))
        · exact Submodule.subset_span (Or.inr ⟨_, [], r, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ ha

/-- Helper: build a degree `-1` path `w₁ ++ [g] ++ w₂` where `w₁, w₂` are valid ordinary words
and `g` is a reverse arrow (`cost = 1`). -/
private def makeDegNeg1 {u v s₁ s₂ : Vertex} (w₁ : List (OrdArrow q)) (h1 : ValidWord q u s₁ w₁)
    (g : Arrow q s₁ s₂) (w₂ : List (OrdArrow q)) (h2 : ValidWord q s₂ v w₂) : Path q u v :=
  pathAppend (wordToPath w₁ h1) (.cons g (wordToPath w₂ h2))

private theorem makeDegNeg1_mem {u v s₁ s₂ : Vertex} (w₁ : List (OrdArrow q)) (h1 : ValidWord q u s₁ w₁)
    (g : Arrow q s₁ s₂) (hg : g.cost = 1) (w₂ : List (OrdArrow q)) (h2 : ValidWord q s₂ v w₂) :
    (basis (makeDegNeg1 w₁ h1 g w₂ h2) : Chains q K u v) ∈
      piece q K u v (w₁.length + 2 + w₂.length) (-1) := by
  apply Submodule.subset_span
  refine ⟨makeDegNeg1 w₁ h1 g w₂ h2, ⟨?_, ?_⟩, rfl⟩
  · simp [makeDegNeg1, pathAppend_weight, Path.weight, wordToPath_weight, hg]; omega
  · simp [makeDegNeg1, pathAppend_degree, Path.degree, wordToPath_degree, hg]

private theorem d_makeDegNeg1 (W : Potential q K) {u v s₁ s₂ : Vertex}
    (w₁ : List (OrdArrow q)) (h1 : ValidWord q u s₁ w₁)
    (g : Arrow q s₁ s₂) (hg : g.cost = 1) (w₂ : List (OrdArrow q)) (h2 : ValidWord q s₂ v w₂) :
    d W (basis (makeDegNeg1 w₁ h1 g w₂ h2)) =
      projChains (K := K) u v (w₁.length + 2 + w₂.length) (mulLR K w₁ w₂ (cycDiffOfArrow W g hg)) := by
  have hmem : d W (basis (makeDegNeg1 w₁ h1 g w₂ h2)) ∈ piece q K u v (w₁.length + 2 + w₂.length) 0 := by
    have := d_mem W (makeDegNeg1_mem (K := K) w₁ h1 g hg w₂ h2)
    simpa using this
  rw [← projChains_embedChains hmem]
  congr 1
  clear hmem
  -- Compute `embedChains u v (d W (basis (makeDegNeg1 w₁ h1 g w₂ h2)))` by induction on `w₁`
  induction w₁ generalizing u with
  | nil =>
    cases h1
    rw [d_basis]
    change embedChains s₁ v (dPath W (.cons g (wordToPath w₂ h2))) = _
    have hd0 : dPath W (wordToPath w₂ h2) = 0 := by
      rw [← d_basis]
      have hw₂_mem : (basis (wordToPath w₂ h2) : Chains q K s₂ v) ∈
          piece q K s₂ v (wordToPath w₂ h2).weight 0 :=
        Submodule.subset_span ⟨wordToPath w₂ h2, ⟨rfl, wordToPath_degree w₂ h2⟩, rfl⟩
      exact d_zero_degree W ⟨basis (wordToPath w₂ h2), hw₂_mem⟩
    rw [dPath, hd0, map_zero, smul_zero, add_zero, embedChains_delta_cost1 W g hg]
    rw [embedChains_basis _ (wordToPath_degree w₂ h2), pathToWord_wordToPath]
    simp
  | cons a tl ih =>
    rcases h1 with ⟨rfl, htl⟩
    rw [d_basis]
    change embedChains a.src v (dPath W (.cons a.toArrow (makeDegNeg1 tl htl g w₂ h2))) = _
    have hda0 : delta W a.toArrow (basis (makeDegNeg1 tl htl g w₂ h2)) = 0 := by
      cases a <;> rfl
    rw [dPath, hda0, zero_add, a.toArrow_cost, pow_zero, one_smul]
    have hleft := embedChains_left (K := K) a rfl rfl (dPath W (makeDegNeg1 tl htl g w₂ h2))
    rw [hleft, ← d_basis, ih htl, mulLR_comp]
    simp

theorem projChains_jacIdeal_boundary (W : Potential q K) {u v : Vertex} {m : ℕ}
    {z : List (OrdArrow q) →₀ K} (hz : z ∈ jacIdeal W) :
    Boundary W m 0 (projChains (K := K) u v m z) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨i, p, s, rfl⟩ | ⟨j, p, s, rfl⟩) | ⟨k, p, s, rfl⟩
    · by_cases hvalid : ValidWord q u .B p ∧ ValidWord q .A v s ∧ p.length + 2 + s.length = m
      · obtain ⟨hp, hs, hm⟩ := hvalid
        subst hm
        refine ⟨basis (makeDegNeg1 p hp (.x' i) s hs),
          makeDegNeg1_mem p hp (.x' i) rfl s hs,
          d_makeDegNeg1 W p hp (.x' i) rfl s hs⟩
      · have hzero : projChains (K := K) u v m (mulLR K p s (cycDiffX W i)) = 0 := by
          simp only [cycDiffX, map_sum, map_smul, mulLR_single]
          apply Finset.sum_eq_zero; intro j _
          apply Finset.sum_eq_zero; intro k _
          rw [projChains_single_invalid, smul_zero]
          rintro ⟨hv, hlen⟩
          obtain ⟨s₁, hp1, hrest⟩ := validWord_append_iff.mp (by simpa [List.append_assoc] using hv)
          rcases hrest with ⟨rfl, _, hs2⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          exact hvalid ⟨hp1, hs2, by omega⟩
        rw [hzero]; exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · by_cases hvalid : ValidWord q u .C p ∧ ValidWord q .B v s ∧ p.length + 2 + s.length = m
      · obtain ⟨hp, hs, hm⟩ := hvalid
        subst hm
        refine ⟨basis (makeDegNeg1 p hp (.y' j) s hs),
          makeDegNeg1_mem p hp (.y' j) rfl s hs,
          d_makeDegNeg1 W p hp (.y' j) rfl s hs⟩
      · have hzero : projChains (K := K) u v m (mulLR K p s (cycDiffY W j)) = 0 := by
          simp only [cycDiffY, map_sum, map_smul, mulLR_single]
          apply Finset.sum_eq_zero; intro k _
          apply Finset.sum_eq_zero; intro i _
          rw [projChains_single_invalid, smul_zero]
          rintro ⟨hv, hlen⟩
          obtain ⟨s₁, hp1, hrest⟩ := validWord_append_iff.mp (by simpa [List.append_assoc] using hv)
          rcases hrest with ⟨rfl, _, hs2⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          exact hvalid ⟨hp1, hs2, by omega⟩
        rw [hzero]; exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · by_cases hvalid : ValidWord q u .A p ∧ ValidWord q .C v s ∧ p.length + 2 + s.length = m
      · obtain ⟨hp, hs, hm⟩ := hvalid
        subst hm
        refine ⟨basis (makeDegNeg1 p hp (.z' k) s hs),
          makeDegNeg1_mem p hp (.z' k) rfl s hs,
          d_makeDegNeg1 W p hp (.z' k) rfl s hs⟩
      · have hzero : projChains (K := K) u v m (mulLR K p s (cycDiffZ W k)) = 0 := by
          simp only [cycDiffZ, map_sum, map_smul, mulLR_single]
          apply Finset.sum_eq_zero; intro i _
          apply Finset.sum_eq_zero; intro j _
          rw [projChains_single_invalid, smul_zero]
          rintro ⟨hv, hlen⟩
          obtain ⟨s₁, hp1, hrest⟩ := validWord_append_iff.mp (by simpa [List.append_assoc] using hv)
          rcases hrest with ⟨rfl, _, hs2⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          exact hvalid ⟨hp1, hs2, by omega⟩
        rw [hzero]; exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | zero => rw [map_zero]; exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨ba, hba, hea⟩ := ha
    obtain ⟨bb, hbb, heb⟩ := hb
    rw [map_add]
    exact ⟨ba + bb, Submodule.add_mem _ hba hbb, by rw [map_add, hea, heb]⟩
  | smul c a _ ha =>
    obtain ⟨ba, hba, hea⟩ := ha
    rw [map_smul]
    exact ⟨c • ba, Submodule.smul_mem _ _ hba, by rw [map_smul, hea]⟩

/-- Exact identification: a degree-0 chain `x ∈ piece q K u v m 0` is a Ginzburg boundary
iff its word image lies in `jacIdeal W`. -/
theorem boundary_iff_mem_jacIdeal (W : Potential q K) {u v : Vertex} {m : ℕ}
    {x : Chains q K u v} (hx : x ∈ piece q K u v m 0) :
    Boundary W m 0 x ↔ embedChains u v x ∈ jacIdeal W := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact embedChains_d_mem_jacIdeal W hb
  · intro hmem
    rw [← projChains_embedChains hx]
    exact projChains_jacIdeal_boundary W hmem

/-! ### 4. Rewriting system ⇒ H⁰ dimension formula and right-socle vanishing ⇒ GinzburgRegular -/

/-- Endpoint preservation for a rewriting system over `OrdArrow q`. -/
def RulesValid (R : RewriteSystem (OrdArrow q)) : Prop :=
  ∀ r ∈ R.rules, ∃ u v : Vertex, ValidWord q u v r.1 ∧ ∀ t ∈ r.2.support, ValidWord q u v t

/-- Right-extendability: every valid normal word can be extended on the right by some ordinary arrow
to remain a normal word. -/
def RightExtendable (R : RewriteSystem (OrdArrow q)) : Prop :=
  ∀ (u v : Vertex) (w : List (OrdArrow q)),
    ValidWord q u v w → R.IsNormal w → ∃ a : OrdArrow q, a.src = v ∧ R.IsNormal (w ++ [a])

/-- The right-socle vanishing condition on `W`: if `right g x` is a boundary for all outgoing
ordinary arrows `g`, then `x` is a boundary. -/
def NoRightSocle (W : Potential q K) : Prop :=
  ∀ u v m (x : Chains q K u v), x ∈ piece q K u v m 0 →
    (∀ w (g : Arrow q v w), g.cost = 0 → Boundary W (m + 1) 0 (Reverse.right g x)) →
    Boundary W m 0 x

theorem noLeftSocle_op_of_noRightSocle (W : Potential q K) (h : NoRightSocle W) :
    NoLeftSocle (Reverse.op W) := by
  cases q with | mk a₀ b₀ c₀ =>
  intro u w m x hx hall
  have hrev_mem : Reverse.rev x ∈ piece ⟨a₀, b₀, c₀⟩ K (Reverse.flip w) (Reverse.flip u) m 0 :=
    Reverse.rev_mem hx
  have hb : Boundary W m 0 (Reverse.rev x) := by
    apply h _ _ m _ hrev_mem
    intro s g hg
    cases u <;> cases g <;> simp only [Arrow.cost, Reverse.flip] at hg ⊢
    all_goals try omega
    · -- u = A (flip u = C), g = z k : C → A; mirror (z' k) = z' k : A → C, dual = z k = mirror (z k)
      rename_i k
      obtain ⟨b, hb_mem, hdb⟩ := hall .C (Reverse.mirror (.z' k)) rfl
      refine ⟨Reverse.rev b, Reverse.rev_mem hb_mem, ?_⟩
      have h1 := Reverse.rev_d (Reverse.op W) b
      rw [hdb, Reverse.rev_left] at h1
      exact h1.symm
    · -- u = B (flip u = B), g = y j : B → C; mirror (y' j) = x' j : B → A, dual = x j = mirror (y j)
      rename_i j
      obtain ⟨b, hb_mem, hdb⟩ := hall .A (Reverse.mirror (.y' j)) rfl
      refine ⟨Reverse.rev b, Reverse.rev_mem hb_mem, ?_⟩
      have h1 := Reverse.rev_d (Reverse.op W) b
      rw [hdb, Reverse.rev_left] at h1
      exact h1.symm
    · -- u = C (flip u = A), g = x i : A → B; mirror (x' i) = y' i : C → B, dual = y i = mirror (x i)
      rename_i i
      obtain ⟨b, hb_mem, hdb⟩ := hall .B (Reverse.mirror (.x' i)) rfl
      refine ⟨Reverse.rev b, Reverse.rev_mem hb_mem, ?_⟩
      have h1 := Reverse.rev_d (Reverse.op W) b
      rw [hdb, Reverse.rev_left] at h1
      exact h1.symm
  obtain ⟨b, hb_mem, hdb⟩ := hb
  cases u <;> cases w
  all_goals
    refine ⟨Reverse.rev b, Reverse.rev_mem hb_mem, ?_⟩
    have h1 := Reverse.rev_d W b
    rw [hdb] at h1
    rw [← h1]
    exact eq_of_heq (Reverse.rev_rev x)

private def revPath {q : ArrowCounts} : ∀ {a b : Vertex},
    Path q a b → Path (Reverse.swap q) (Reverse.flip b) (Reverse.flip a)
  | _, _, .nil _ => .nil _
  | _, _, .cons g p => pathAppend (revPath p) (.cons (Reverse.mirror g) (.nil _))

private theorem revPath_weight {q : ArrowCounts} {a b : Vertex} (p : Path q a b) :
    (revPath p).weight = p.weight := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    simp only [revPath, pathAppend_weight, Path.weight, ih]
    have : (Reverse.mirror g).cost = g.cost := by cases g <;> rfl
    omega

private theorem revPath_degree {q : ArrowCounts} {a b : Vertex} (p : Path q a b) :
    (revPath p).degree = p.degree := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    simp only [revPath, pathAppend_degree, Path.degree, ih]
    have : (Reverse.mirror g).cost = g.cost := by cases g <;> rfl
    omega

private theorem revPath_append {q : ArrowCounts} {a b c : Vertex} (p : Path q a b) (r : Path q b c) :
    revPath (pathAppend p r) = pathAppend (revPath r) (revPath p) := by
  induction p with
  | nil => simp [revPath, pathAppend, pathAppend_nil]
  | cons g p ih => simp [revPath, pathAppend, ih, pathAppend_assoc]

private theorem revPath_inv_aux {a₀ b₀ c₀ : ℕ} : ∀ {a b : Vertex} (p : Path ⟨a₀, b₀, c₀⟩ a b),
    HEq (revPath (revPath p)) p
  | _, _, .nil v => by cases v <;> rfl
  | _, b, .cons g p => by
    have ih := revPath_inv_aux p
    simp only [revPath, revPath_append, pathAppend]
    cases b <;> cases g
    all_goals try (rename_i vt; cases vt)
    all_goals
      have hpeq : revPath (revPath p) = p := eq_of_heq ih
      exact heq_of_eq (congrArg (Path.cons _) hpeq)

private theorem revPath_inv {q : ArrowCounts} {a b : Vertex} (p : Path q a b) :
    HEq (revPath (revPath p)) p := by
  cases q; exact revPath_inv_aux p

private def wpRevEquiv (a₀ b₀ c₀ : ℕ) (u v : Vertex) (m : ℕ) :
    WP ⟨a₀, b₀, c₀⟩ u v m ≃ WP (Reverse.swap ⟨a₀, b₀, c₀⟩) (Reverse.flip v) (Reverse.flip u) m :=
  { toFun := fun p => ⟨revPath p.1, by rw [revPath_weight, p.2]⟩
    invFun := fun p => by
      cases u <;> cases v
      all_goals exact ⟨revPath p.1, by rw [revPath_weight, p.2]⟩
    left_inv := fun p => by
      cases u <;> cases v
      all_goals exact Subtype.ext (eq_of_heq (revPath_inv p.1))
    right_inv := fun p => by
      cases u <;> cases v
      all_goals exact Subtype.ext (eq_of_heq (revPath_inv p.1)) }

theorem H_swap_eq (q : ArrowCounts) (u v : Vertex) (m : ℕ) :
    H (Reverse.swap q) (Reverse.flip v) (Reverse.flip u) m = H q u v m := by
  classical
  cases q with | mk a₀ b₀ c₀ =>
  unfold H
  rw [← Fintype.sum_equiv (wpRevEquiv a₀ b₀ c₀ u v m)]
  intro p
  simp only [wpRevEquiv, Equiv.coe_fn_mk, revPath_degree]

private def revPieceEquiv (a₀ b₀ c₀ : ℕ) (u v : Vertex) (m : ℕ) :
    piece (Reverse.swap ⟨a₀, b₀, c₀⟩) K u v m 0 ≃ₗ[K]
      piece ⟨a₀, b₀, c₀⟩ K (Reverse.flip v) (Reverse.flip u) m 0 :=
  { toFun := fun x => by
      cases u <;> cases v
      all_goals exact ⟨Reverse.rev x.1, Reverse.rev_mem x.2⟩
    invFun := fun y => by
      cases u <;> cases v
      all_goals exact ⟨Reverse.rev y.1, Reverse.rev_mem y.2⟩
    map_add' := fun x y => by cases u <;> cases v <;> exact Subtype.ext (map_add _ _ _)
    map_smul' := fun c x => by cases u <;> cases v <;> exact Subtype.ext (map_smul _ _ _)
    left_inv := fun x => by cases u <;> cases v <;> exact Subtype.ext (eq_of_heq (Reverse.rev_rev x.1))
    right_inv := fun y => by cases u <;> cases v <;> exact Subtype.ext (eq_of_heq (Reverse.rev_rev y.1)) }

/-- Reversal identifies the weight-`m` corners of `J(op W)` and `J(W)`. -/
theorem finrank_H0corner_op (W : Potential q K) (u v : Vertex) (m : ℕ) :
    finrank K (H0corner K (Reverse.op W) u v m) =
      finrank K (H0corner K W (Reverse.flip v) (Reverse.flip u) m) := by
  cases q with | mk a₀ b₀ c₀ =>
  let eH0 : H0corner K (Reverse.op W) u v m ≃ₗ[K]
      H0corner K W (Reverse.flip v) (Reverse.flip u) m := by
    unfold H0corner
    let eP := (coord K (Reverse.swap ⟨a₀, b₀, c₀⟩) u v m 0).symm.trans
      ((revPieceEquiv (K := K) a₀ b₀ c₀ u v m).trans
        (coord K ⟨a₀, b₀, c₀⟩ (Reverse.flip v) (Reverse.flip u) m 0))
    refine Submodule.Quotient.equiv _ _ eP ?_
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, D, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, ⟨b, rfl⟩, rfl⟩
      cases u <;> cases v
      all_goals
        have hb_mem : Reverse.rev ((coord K (Reverse.swap ⟨a₀, b₀, c₀⟩) _ _ m 1).symm b).1 ∈
            piece ⟨a₀, b₀, c₀⟩ K _ _ m (-1) :=
          Reverse.rev_mem ((coord K (Reverse.swap ⟨a₀, b₀, c₀⟩) _ _ m 1).symm b).2
        refine ⟨coord K ⟨a₀, b₀, c₀⟩ _ _ m 1 ⟨_, hb_mem⟩, ?_⟩
        simp only [eP, revPieceEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.coe_coe]
        congr 1
        apply Subtype.ext
        exact (Reverse.rev_d (Reverse.op W) _).symm
    · rintro ⟨b, rfl⟩
      cases u <;> cases v
      all_goals
        have hb_mem : Reverse.rev ((coord K ⟨a₀, b₀, c₀⟩ _ _ m 1).symm b).1 ∈
            piece (Reverse.swap ⟨a₀, b₀, c₀⟩) K _ _ m (-1) :=
          Reverse.rev_mem ((coord K ⟨a₀, b₀, c₀⟩ _ _ m 1).symm b).2
        refine ⟨D K (Reverse.op W) _ _ m 0 (coord K (Reverse.swap ⟨a₀, b₀, c₀⟩) _ _ m 1 ⟨_, hb_mem⟩),
          ⟨_, rfl⟩, ?_⟩
        simp only [D, LinearMap.comp_apply, eP, revPieceEquiv, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe]
        congr 1
        apply Subtype.ext
        change Reverse.rev (d (Reverse.op W) (Reverse.rev _)) = d W _
        have h := Reverse.rev_d W ((coord K ⟨a₀, b₀, c₀⟩ _ _ m 1).symm b).1
        rw [← h]
        exact eq_of_heq (Reverse.rev_rev _)
  exact eH0.finrank_eq

theorem correctDimensions_op (W : Potential q K) (hd : CorrectDimensions W) :
    CorrectDimensions (Reverse.op W) := by
  intro u v m
  have hH : H (Reverse.swap q) u v m = H q (Reverse.flip v) (Reverse.flip u) m := by
    have h1 := H_swap_eq q (Reverse.flip v) (Reverse.flip u) m
    have hf1 : Reverse.flip (Reverse.flip u) = u := by cases u <;> rfl
    have hf2 : Reverse.flip (Reverse.flip v) = v := by cases v <;> rfl
    rw [hf1, hf2] at h1
    exact h1
  rw [hH, ← hd (Reverse.flip v) (Reverse.flip u) m, finrank_H0corner_op]

/-- Main rewriting-to-regularity theorem: if `R` is a confluent, endpoint-preserving monic
rewriting system generating `jacIdeal W`, whose normal words match `H q u v m` in every
endpoint and weight, and every valid normal word is right-extendable, then `GinzburgRegular W`. -/
theorem regular_of_rewriting (W : Potential q K) (R : RewriteSystem (OrdArrow q))
    (hres : R.OverlapsResolved)
    (hideal : R.ruleIdeal K = jacIdeal W)
    (hvalid : RulesValid R)
    (hdim : ∀ u v m, (Nat.card { w : List (OrdArrow q) // ValidWord q u v w ∧ w.length = m ∧ R.IsNormal w } : ℤ) =
      H q u v m)
    (hext : RightExtendable R) : GinzburgRegular W := by
  classical
  obtain ⟨nf, hnf_norm, hnf_ideal, hnf_sub, hnf_supp⟩ := R.diamond_lemma hres K
  -- Helper: `nf` preserves validity of words (since rules preserve endpoints)
  have hnf_valid (u v : Vertex) (w : List (OrdArrow q)) (hw : ValidWord q u v w) :
      ∀ t ∈ (nf (Finsupp.single w 1)).support, ValidWord q u v t := by
    -- Since `Finsupp.single w 1 - nf (single w 1) ∈ R.ruleIdeal K`, project onto valid/invalid words!
    -- Even simpler: let `P` be the submodule of `List (OrdArrow q) →₀ K` supported on `ValidWord q u v`.
    let P : Submodule K (List (OrdArrow q) →₀ K) :=
      Finsupp.supported K K { t : List (OrdArrow q) | ValidWord q u v t }
    have hP_closed : ∀ x ∈ P, nf x ∈ P := by
      -- Induct on `N = R.wordCode w`! Wait: easier — `nf` is a projection onto normal words mod `ruleIdeal`.
      -- Split `z = z_in + z_out` where `z_in ∈ P` and `z_out` is supported on `¬ValidWord q u v`.
      -- Wait: `ruleIdeal` is homogeneous wrt endpoints because every rule preserves endpoints!
      intro x hx
      -- Actually, let `π : (List (OrdArrow q) →₀ K) →ₗ[K] (List (OrdArrow q) →₀ K)` restrict support to `ValidWord q u v`
      let π : (List (OrdArrow q) →₀ K) →ₗ[K] (List (OrdArrow q) →₀ K) :=
        Finsupp.linearCombination K fun t => if ValidWord q u v t then Finsupp.single t 1 else 0
      have hπ_single (t : List (OrdArrow q)) (c : K) :
          π (Finsupp.single t c) = if ValidWord q u v t then Finsupp.single t c else 0 := by
        have he : Finsupp.single t c = c • (Finsupp.single t 1 : List (OrdArrow q) →₀ K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [he, map_smul]
        change c • (Finsupp.linearCombination K (fun t => if ValidWord q u v t then Finsupp.single t 1 else 0)
          (Finsupp.single t 1)) = _
        rw [Finsupp.linearCombination_single, one_smul]
        split_ifs <;> simp [Finsupp.smul_single]
      have hπ_mem (z : List (OrdArrow q) →₀ K) : π z ∈ P := by
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | single t c =>
          rw [hπ_single]
          split_ifs with ht
          · rw [Finsupp.mem_supported]
            intro s hs
            have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs); subst this; exact ht
          · exact Submodule.zero_mem _
      have hπ_of_mem {z : List (OrdArrow q) →₀ K} (hz : z ∈ P) : π z = z := by
        conv_lhs => rw [← Finsupp.sum_single z]
        conv_rhs => rw [← Finsupp.sum_single z]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htv : ValidWord q u v t := (Finsupp.mem_supported K _).mp hz ht
        rw [hπ_single, ite_eq_left htv]
      have hπ_ideal : ∀ z ∈ R.ruleIdeal K, π z ∈ R.ruleIdeal K := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨r, hr, p, s, rfl⟩
          obtain ⟨u₀, v₀, hr1, hr2⟩ := hvalid r hr
          by_cases hps : ValidWord q u u₀ p ∧ ValidWord q v₀ v s
          · have h1 : ValidWord q u v (p ++ r.1 ++ s) :=
              validWord_append (validWord_append hps.1 hr1) hps.2
            have h2 : ∀ t ∈ r.2.support, ValidWord q u v (p ++ t ++ s) :=
              fun t ht => validWord_append (validWord_append hps.1 (hr2 t ht)) hps.2
            have hmemP : mulLR K p s (ruleRel K r) ∈ P := by
              rw [ruleRel, map_sub, mulLR_single]
              apply Submodule.sub_mem
              · rw [Finsupp.mem_supported]
                intro t ht
                have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht); subst this; exact h1
              · rw [← Finsupp.sum_single r.2, Finsupp.sum, map_sum, map_sum]
                apply Submodule.sum_mem
                intro t ht
                rw [castFinsupp_single, mulLR_single]
                rw [Finsupp.mem_supported]
                intro t' ht'
                have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht'); subst this; exact h2 t ht
            rw [hπ_of_mem hmemP]
            exact Submodule.subset_span ⟨r, hr, p, s, rfl⟩
          · have hzero : π (mulLR K p s (ruleRel K r)) = 0 := by
              have hnot (t : List (OrdArrow q)) (ht : ValidWord q u₀ v₀ t) (htlen : t.length = r.1.length) :
                  ¬ ValidWord q u v (p ++ t ++ s) := by
                intro hvv
                obtain ⟨s₁, hp1, hrest⟩ := validWord_append_iff.mp (by simpa [List.append_assoc] using hvv)
                obtain ⟨s₂, ht1, hs2⟩ := validWord_append_iff.mp hrest
                have hne : t ≠ [] := by
                  intro ht0; subst ht0
                  exact (R.lhs_nonempty r hr) (List.eq_nil_of_length_eq_zero htlen.symm)
                have : s₁ = u₀ := validWord_unique_src hne ht1 ht
                subst this
                have : s₂ = v₀ := validWord_unique_tgt ht1 ht
                subst this
                exact hps ⟨hp1, hs2⟩
              rw [ruleRel, map_sub, mulLR_single, map_sub, hπ_single, ite_eq_right (hnot r.1 hr1 rfl)]
              conv_lhs => arg 2; rw [← Finsupp.sum_single r.2]
              rw [Finsupp.sum, map_sum, map_sum, map_sum, zero_sub, neg_eq_zero]
              apply Finset.sum_eq_zero
              intro t ht
              rw [castFinsupp_single, mulLR_single, hπ_single,
                ite_eq_right (hnot t (hr2 t ht) (R.rhs_homog r hr t ht))]
            rw [hzero]; exact Submodule.zero_mem _
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
      -- Now `π (nf x) - nf x` is both normal-supported and in `R.ruleIdeal K`, hence 0!
      have hdiff : π (nf x) - nf x ∈ R.ruleIdeal K := by
        have h1 : x - nf x ∈ R.ruleIdeal K := hnf_sub x
        have h2 : π (x - nf x) ∈ R.ruleIdeal K := hπ_ideal _ h1
        rw [map_sub, hπ_of_mem hx] at h2
        have h3 := Submodule.sub_mem _ h1 h2
        simpa [sub_sub_sub_cancel_left] using h3
      have hnf_fix : ∀ y : List (OrdArrow q) →₀ K, (∀ t ∈ y.support, R.IsNormal t) → nf y = y := by
        intro y hy
        conv_lhs => rw [← Finsupp.sum_single y]
        conv_rhs => rw [← Finsupp.sum_single y]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have he : Finsupp.single t (y t) = (y t) • (Finsupp.single t 1 : List (OrdArrow q) →₀ K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [he, map_smul, hnf_norm t (hy t ht), ← he]
      have hsupp_nf : ∀ t ∈ (nf x).support, R.IsNormal t := by
        intro t ht
        rw [← Finsupp.sum_single x, Finsupp.sum, map_sum] at ht
        have hex : ∃ w ∈ x.support, t ∈ (nf (Finsupp.single w (x w))).support := by
          by_contra hall; push Not at hall
          have h0 : (∑ w ∈ x.support, nf (Finsupp.single w (x w))) t = 0 := by
            rw [Finsupp.finsetSum_apply]
            exact Finset.sum_eq_zero fun w hw => Finsupp.notMem_support_iff.mp (hall w hw)
          exact Finsupp.mem_support_iff.mp ht h0
        obtain ⟨w, _, htw⟩ := hex
        have he : Finsupp.single w (x w) = (x w) • (Finsupp.single w 1 : List (OrdArrow q) →₀ K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [he, map_smul] at htw
        exact (hnf_supp w t (Finsupp.support_smul htw)).1
      have hsupp_π : ∀ t ∈ (π (nf x)).support, R.IsNormal t := by
        intro t ht
        apply hsupp_nf
        have hval : π (nf x) t = if ValidWord q u v t then (nf x) t else 0 := by
          conv_lhs => rw [← Finsupp.sum_single (nf x)]
          rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
          by_cases hmem : t ∈ (nf x).support
          · rw [Finset.sum_eq_single_of_mem t hmem]
            · rw [hπ_single]; split_ifs <;> simp
            · intro s _ hs; rw [hπ_single]; split_ifs <;> simp [Finsupp.single_eq_of_ne hs.symm]
          · rw [Finsupp.notMem_support_iff.mp hmem, ite_self]
            apply Finset.sum_eq_zero; intro s hs
            have hst : s ≠ t := fun h => hmem (h ▸ hs)
            rw [hπ_single]; split_ifs <;> simp [Finsupp.single_eq_of_ne hst.symm]
        rw [Finsupp.mem_support_iff, hval] at ht
        split_ifs at ht with htv
        · exact Finsupp.mem_support_iff.mpr ht
        · exact (ht rfl).elim
      have h0 : π (nf x) - nf x = 0 := by
        have := hnf_ideal _ hdiff
        rwa [map_sub, hnf_fix _ hsupp_π, hnf_fix _ hsupp_nf] at this
      rw [← sub_eq_zero.mp h0]
      exact hπ_mem (nf x)
    have hmem : Finsupp.single w (1 : K) ∈ P := by
      rw [Finsupp.mem_supported]
      intro t ht
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht); subst this; exact hw
    exact (Finsupp.mem_supported K _).mp (hP_closed _ hmem)
  -- Helper: `embedChains u v x` is supported on valid words `u → v` of length `m`
  have hemb_supp (u v : Vertex) (m : ℕ) (x : Chains q K u v) (hx : x ∈ piece q K u v m 0) :
      ∀ w ∈ (embedChains u v x).support, ValidWord q u v w ∧ w.length = m := by
    have hmem_emb : embedChains u v x ∈
        Finsupp.supported K K { s : List (OrdArrow q) | ValidWord q u v s ∧ s.length = m } := by
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨p, ⟨hpw, hpd⟩, rfl⟩
        rw [embedChains_basis p hpd, Finsupp.mem_supported]
        intro s hs
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs); subst this
        exact ⟨pathToWord_valid p hpd, by rw [pathToWord_length, hpw]⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    exact fun w hw => (Finsupp.mem_supported K _).mp hmem_emb hw
  have hCD : CorrectDimensions W := by
    intro u v m
    rw [← hdim u v m]
    congr 1
    let NSet := { w : List (OrdArrow q) // ValidWord q u v w ∧ w.length = m ∧ R.IsNormal w }
    let toNF : DG.C q K u v m 0 →ₗ[K] (NSet →₀ K) :=
      { toFun := fun x =>
          Finsupp.comapDomain Subtype.val (nf (embedChains u v x.1)) (Subtype.val_injective.injOn)
        map_add' := fun x y => by ext w; simp
        map_smul' := fun c x => by ext w; simp }
    have htoNF_apply (x : DG.C q K u v m 0) (w : NSet) :
        toNF x w = nf (embedChains u v x.1) w.1 := rfl
    have hsupp_in (x : DG.C q K u v m 0) (t : List (OrdArrow q))
        (ht : t ∈ (nf (embedChains u v x.1)).support) :
        ValidWord q u v t ∧ t.length = m ∧ R.IsNormal t := by
      have hex : ∃ w ∈ (embedChains u v x.1).support, t ∈ (nf (Finsupp.single w 1)).support := by
        have hsum : nf (embedChains u v x.1) =
            ∑ w ∈ (embedChains u v x.1).support, (embedChains u v x.1 w) • nf (Finsupp.single w 1) := by
          conv_lhs => rw [← Finsupp.sum_single (embedChains u v x.1)]
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have he : Finsupp.single w (embedChains u v x.1 w) =
              (embedChains u v x.1 w) • (Finsupp.single w 1 : List (OrdArrow q) →₀ K) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [he, map_smul]
        rw [hsum] at ht
        by_contra hall; push Not at hall
        have h0 : (∑ w ∈ (embedChains u v x.1).support, (embedChains u v x.1 w) • nf (Finsupp.single w 1)) t = 0 := by
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hall w hw), smul_zero]
        exact Finsupp.mem_support_iff.mp ht h0
      obtain ⟨w, hw, htw⟩ := hex
      have hw_info := hemb_supp u v m x.1 x.2 w hw
      have ⟨hn, hl, _⟩ := hnf_supp w t htw
      exact ⟨hnf_valid u v w hw_info.1 t htw, hl.trans hw_info.2, hn⟩
    have hker : LinearMap.ker toNF = LinearMap.range (diff W u v m 0) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        have hnf0 : nf (embedChains u v x.1) = 0 := by
          ext t
          by_cases ht : t ∈ (nf (embedChains u v x.1)).support
          · have hinfo := hsupp_in x t ht
            have := congrArg (fun f : NSet →₀ K => f ⟨t, hinfo⟩) h0
            simpa [htoNF_apply] using this
          · exact Finsupp.notMem_support_iff.mp ht
        have hmem : embedChains u v x.1 ∈ jacIdeal W := by
          rw [← hideal]
          simpa [hnf0] using hnf_sub (embedChains u v x.1)
        obtain ⟨b, hb, hdb⟩ := (boundary_iff_mem_jacIdeal W x.2).mpr hmem
        exact ⟨⟨b, hb⟩, Subtype.ext hdb⟩
      · rintro ⟨b, rfl⟩
        ext w
        rw [htoNF_apply, Finsupp.zero_apply]
        have hmem : embedChains u v (d W b.1) ∈ R.ruleIdeal K := by
          rw [hideal]; exact embedChains_d_mem_jacIdeal W b.2
        change nf (embedChains u v (d W b.1)) w.1 = 0
        rw [hnf_ideal _ hmem]; rfl
    have hsurj : Function.Surjective toNF := by
      intro f
      let z : List (OrdArrow q) →₀ K := Finsupp.mapDomain Subtype.val f
      refine ⟨⟨projChains u v m z, projChains_mem z⟩, ?_⟩
      ext w
      rw [htoNF_apply]
      have hz_supp : ∀ t ∈ z.support, ValidWord q u v t ∧ t.length = m := by
        intro t ht
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
        exact ⟨s.2.1, s.2.2.1⟩
      rw [embedChains_projChains hz_supp]
      have hnf_z : nf z = z := by
        change nf (Finsupp.mapDomain Subtype.val f) = Finsupp.mapDomain Subtype.val f
        conv_lhs => rw [← Finsupp.sum_single f]
        conv_rhs => rw [← Finsupp.sum_single f]
        rw [Finsupp.sum, Finsupp.mapDomain_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finsupp.mapDomain_single]
        have he : Finsupp.single s.1 (f s) = (f s) • (Finsupp.single s.1 1 : List (OrdArrow q) →₀ K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [he, map_smul, hnf_norm s.1 s.2.2.2, ← he]
      rw [hnf_z]
      change (Finsupp.mapDomain Subtype.val f) w.1 = f w
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply]
      by_cases hw : w ∈ f.support
      · rw [Finset.sum_eq_single_of_mem w hw]
        · rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
        · intro s _ hsw
          rw [Finsupp.mapDomain_single, Finsupp.single_eq_of_ne (fun h => hsw (Subtype.ext h.symm))]
      · rw [Finsupp.notMem_support_iff.mp hw]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hsw : s ≠ w := fun h => hw (h ▸ hs)
        rw [Finsupp.mapDomain_single, Finsupp.single_eq_of_ne (fun h => hsw (Subtype.ext h.symm))]
    let toNF' : P K q u v m 0 →ₗ[K] (NSet →₀ K) :=
      toNF.comp (coord K q u v m 0).symm.toLinearMap
    have hker' : LinearMap.ker toNF' = LinearMap.range (D K W u v m 0) := by
      ext x
      simp only [toNF', LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.mem_range, D]
      constructor
      · intro h0
        have hmem : (coord K q u v m 0).symm x ∈ LinearMap.ker toNF := h0
        rw [hker, LinearMap.mem_range] at hmem
        obtain ⟨b, hb⟩ := hmem
        exact ⟨coord K q u v m 1 b, by simp [hb]⟩
      · rintro ⟨b, rfl⟩
        have hmem : diff W u v m 0 ((coord K q u v m 1).symm b) ∈ LinearMap.ker toNF := by
          rw [hker]; exact ⟨_, rfl⟩
        simpa using hmem
    have hsurj' : Function.Surjective toNF' :=
      hsurj.comp (coord K q u v m 0).symm.surjective
    let eH0 : H0corner K W u v m ≃ₗ[K] (NSet →₀ K) :=
      (Submodule.quotEquivOfEq _ _ hker'.symm).trans (toNF'.quotKerEquivOfSurjective hsurj')
    rw [eH0.finrank_eq]
    have hfin : Finite NSet := by
      have : Finite { p : Path q u v // p.weight = m ∧ p.degree = 0 } :=
        ((finite_bounded q u v m).subset fun _ hp => hp.1.le).to_subtype
      refine Finite.of_injective (fun w : NSet => (⟨wordToPath w.1 w.2.1,
        ⟨by rw [wordToPath_weight, w.2.2.1], wordToPath_degree w.1 w.2.1⟩⟩ :
        { p : Path q u v // p.weight = m ∧ p.degree = 0 })) ?_
      intro w₁ w₂ h
      have hp : wordToPath w₁.1 w₁.2.1 = wordToPath w₂.1 w₂.2.1 := congrArg Subtype.val h
      apply Subtype.ext
      rw [← pathToWord_wordToPath w₁.1 w₁.2.1, ← pathToWord_wordToPath w₂.1 w₂.2.1]
      exact congrArg (fun x : { p : Path q u v // p.degree = 0 } => pathToWord x.1 x.2)
        (Subtype.ext hp : (⟨_, wordToPath_degree w₁.1 w₁.2.1⟩ : { p : Path q u v // p.degree = 0 }) =
          ⟨_, wordToPath_degree w₂.1 w₂.2.1⟩)
    let : Fintype NSet := Fintype.ofFinite NSet
    rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hNRS : NoRightSocle W := by
    intro u v m x hx hall
    rw [boundary_iff_mem_jacIdeal W hx, ← hideal]
    set y := nf (embedChains u v x) with hy_def
    suffices hy0 : y = 0 by
      have := hnf_sub (embedChains u v x)
      rw [← hy_def, hy0, sub_zero] at this
      exact this
    by_contra hy_ne
    have hsupp_ne : y.support.Nonempty := Finsupp.support_nonempty_iff.mpr hy_ne
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := Finset.exists_max_image y.support R.wordCode hsupp_ne
    have hw_info : ∀ w ∈ y.support, ValidWord q u v w ∧ w.length = m ∧ R.IsNormal w := by
      intro t ht
      have hex : ∃ w ∈ (embedChains u v x).support, t ∈ (nf (Finsupp.single w 1)).support := by
        have hsum : y = ∑ w ∈ (embedChains u v x).support, (embedChains u v x w) • nf (Finsupp.single w 1) := by
          conv_lhs => rw [hy_def, ← Finsupp.sum_single (embedChains u v x)]
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have he : Finsupp.single w (embedChains u v x w) =
              (embedChains u v x w) • (Finsupp.single w 1 : List (OrdArrow q) →₀ K) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [he, map_smul]
        rw [hsum] at ht
        by_contra hall'; push Not at hall'
        have h0 : (∑ w ∈ (embedChains u v x).support, (embedChains u v x w) • nf (Finsupp.single w 1)) t = 0 := by
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hall' w hw), smul_zero]
        exact Finsupp.mem_support_iff.mp ht h0
      obtain ⟨w, hw, htw⟩ := hex
      have hw_emb := hemb_supp u v m x hx w hw
      have ⟨hn, hl, _⟩ := hnf_supp w t htw
      exact ⟨hnf_valid u v w hw_emb.1 t htw, hl.trans hw_emb.2, hn⟩
    have ⟨hw₀_val, hw₀_len, hw₀_norm⟩ := hw_info w₀ hw₀_mem
    obtain ⟨a, ha_src, hwa_norm⟩ := hext u v w₀ hw₀_val hw₀_norm
    have hbound := hall a.tgt (ha_src ▸ a.toArrow) (by cases a <;> cases ha_src <;> rfl)
    have hrmem : Reverse.right (ha_src ▸ a.toArrow) x ∈ piece q K u a.tgt (m + 1) 0 := by
      have := Reverse.right_mem (ha_src ▸ a.toArrow) hx
      have hcost : (ha_src ▸ a.toArrow : Arrow q v a.tgt).cost = 0 := by cases a <;> cases ha_src <;> rfl
      simpa [hcost, Nat.add_comm] using this
    have hmul_ideal : mulLR K [] [a] (embedChains u v x) ∈ R.ruleIdeal K := by
      rw [hideal, ← embedChains_right a ha_src rfl x]
      exact (boundary_iff_mem_jacIdeal W hrmem).mp hbound
    have hsub_ideal : mulLR K [] [a] (embedChains u v x - y) ∈ R.ruleIdeal K := by
      have hsub : embedChains u v x - y ∈ R.ruleIdeal K := hnf_sub (embedChains u v x)
      generalize embedChains u v x - y = z at hsub ⊢
      induction hsub using Submodule.span_induction with
      | mem z' hz =>
        rcases hz with ⟨r, hr, p, s, rfl⟩
        rw [mulLR_comp]
        exact Submodule.subset_span ⟨r, hr, [] ++ p, s ++ [a], rfl⟩
      | zero => simp
      | add z₁ z₂ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul c z' _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
    have hy_ideal : mulLR K [] [a] y ∈ R.ruleIdeal K := by
      have := Submodule.sub_mem _ hmul_ideal hsub_ideal
      rwa [map_sub, sub_sub_cancel] at this
    have hnf_ya0 : nf (mulLR K [] [a] y) = 0 := hnf_ideal _ hy_ideal
    have heval : nf (mulLR K [] [a] y) (w₀ ++ [a]) = y w₀ := by
      conv_lhs => rw [← Finsupp.sum_single y]
      rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single_of_mem w₀ hw₀_mem]
      · rw [mulLR_single]
        have he : Finsupp.single ([] ++ w₀ ++ [a]) (y w₀) =
            (y w₀) • (Finsupp.single (w₀ ++ [a]) 1 : List (OrdArrow q) →₀ K) := by
          simp [Finsupp.smul_single]
        rw [he, map_smul, hnf_norm (w₀ ++ [a]) hwa_norm, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro w hw hne
        rw [mulLR_single]
        have he : Finsupp.single ([] ++ w ++ [a]) (y w) =
            (y w) • (Finsupp.single (w ++ [a]) 1 : List (OrdArrow q) →₀ K) := by
          simp [Finsupp.smul_single]
        rw [he, map_smul, Finsupp.smul_apply]
        by_cases hmem' : w₀ ++ [a] ∈ (nf (Finsupp.single (w ++ [a]) 1)).support
        · exfalso
          have hle_code := (hnf_supp (w ++ [a]) (w₀ ++ [a]) hmem').2.2
          have hle_w := hw₀_max w hw
          have hne_code : R.wordCode w ≠ R.wordCode w₀ := fun hc => hne (R.wordCode_injective hc)
          have hlt_w : R.wordCode w < R.wordCode w₀ := lt_of_le_of_ne hle_w hne_code
          have hlen_eq : w.length = w₀.length := (hw_info w hw).2.1.trans hw₀_len.symm
          have hlt_wa := R.wordCode_mul_lt (u := []) (v := [a]) hlen_eq hlt_w
          simp only [List.nil_append] at hlt_wa
          omega
        · rw [Finsupp.notMem_support_iff.mp hmem', smul_zero]
    rw [hnf_ya0, Finsupp.zero_apply] at heval
    exact Finsupp.mem_support_iff.mp hw₀_mem heval.symm
  exact (Reverse.regular_op_iff W).mp
    (strip_criterion (W := Reverse.op W) (correctDimensions_op W hCD) (noLeftSocle_op_of_noRightSocle W hNRS))

end IdealBridge

end TriangularGinzburg.Certificate
