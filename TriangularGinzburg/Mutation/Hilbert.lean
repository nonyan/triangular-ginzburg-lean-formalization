module

public import TriangularGinzburg.DG.HilbertMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Signed path counts under the mutation `c ↦ a b - c`

For `q = Q(a,b,c)` with `c ≤ a b` put `q' = Q(a, b, a b - c)`. We express every entry of the
matrix of signed path counts `H q'` through shifted entries of `H q`. The proof extends `H` by
zero to integer weights, so that the first-arrow and last-arrow recurrences hold uniformly
(with a Kronecker delta at weight `0`), and then checks that the candidate matrix satisfies
the first-arrow recurrence of `q'`. These are purely combinatorial identities. -/

@[expose] public section
noncomputable section
namespace TriangularGinzburg.DG
open Vertex

/-- Extension by zero of a sequence to integer indices. -/
def extZ (f : ℕ → ℤ) (n : ℤ) : ℤ := if n < 0 then 0 else f n.toNat

theorem extZ_of (f : ℕ → ℤ) {n : ℤ} {k : ℕ} (h : n = k) : extZ f n = f k := by
  subst h; simp [extZ]

theorem extZ_neg (f : ℕ → ℤ) {n : ℤ} (h : n < 0) : extZ f n = 0 := by
  simp [extZ, h]

/-- A three-term recurrence on `ℕ` with prescribed initial terms, rewritten uniformly on `ℤ`. -/
theorem extZ_rec (f g h : ℕ → ℤ) (α β : ℤ)
    (h1 : f 1 = α * g 0) (h2 : f 2 = α * g 1 - β * h 0)
    (h3 : ∀ k, f (k + 3) = α * g (k + 2) - β * h (k + 1) + f k) (n : ℤ) :
    extZ f n = α * extZ g (n - 1) - β * extZ h (n - 2) + extZ f (n - 3) +
      (if n = 0 then f 0 else 0) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [extZ_neg f hn, extZ_neg g (by omega), extZ_neg h (by omega), extZ_neg f (by omega)]
    split_ifs <;> omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rcases k with _ | _ | _ | k
  · rw [extZ_of f (k := 0) (by simp), extZ_neg g (by omega), extZ_neg h (by omega),
      extZ_neg f (by omega)]
    simp
  · rw [extZ_of f (k := 1) (by simp), extZ_of g (k := 0) (by simp), extZ_neg h (by omega),
      extZ_neg f (by omega), h1]
    split_ifs <;> omega
  · rw [extZ_of f (k := 2) (by simp), extZ_of g (k := 1) (by omega),
      extZ_of h (k := 0) (by omega), extZ_neg f (by omega), h2]
    split_ifs <;> omega
  · rw [extZ_of f (k := k + 3) (by omega), extZ_of g (k := k + 2) (by omega),
      extZ_of h (k := k + 1) (by omega), extZ_of f (k := k) (by omega), h3]
    split_ifs <;> omega

/-- Signed path counts extended by zero to negative weights. -/
def Hz (q : ArrowCounts) (u v : Vertex) : ℤ → ℤ := extZ (H q u v)

theorem Hz_nat (q : ArrowCounts) (u v : Vertex) (k : ℕ) : Hz q u v k = H q u v k :=
  extZ_of _ rfl

theorem Hz_neg (q : ArrowCounts) (u v : Vertex) {n : ℤ} (h : n < 0) : Hz q u v n = 0 :=
  extZ_neg _ h

/-- The Kronecker term `[n = 0][u = v]`. -/
def dl (u v : Vertex) (n : ℤ) : ℤ := if n = 0 then (if u = v then 1 else 0) else 0

/-- The delta at weight zero. -/
def dz (n : ℤ) : ℤ := if n = 0 then 1 else 0

theorem dl_self (u : Vertex) (n : ℤ) : dl u u n = dz n := by simp [dl, dz]
theorem dl_AB (n : ℤ) : dl A B n = 0 := by simp [dl]
theorem dl_AC (n : ℤ) : dl A Vertex.C n = 0 := by simp [dl]
theorem dl_BA (n : ℤ) : dl B A n = 0 := by simp [dl]
theorem dl_BC (n : ℤ) : dl B Vertex.C n = 0 := by simp [dl]
theorem dl_CA (n : ℤ) : dl Vertex.C A n = 0 := by simp [dl]
theorem dl_CB (n : ℤ) : dl Vertex.C B n = 0 := by simp [dl]

theorem dl_eq (q : ArrowCounts) (u v : Vertex) (n : ℤ) :
    dl u v n = if n = 0 then H q u v 0 else 0 := by
  rw [dl, H_zero]

/-! ### First-arrow recurrences on `ℤ` -/

theorem zFA (q : ArrowCounts) (v : Vertex) (n : ℤ) :
    Hz q A v n = q.a * Hz q B v (n - 1) - q.c * Hz q Vertex.C v (n - 2) + Hz q A v (n - 3) +
      dl A v n := by
  rw [dl_eq q]
  refine extZ_rec _ _ _ _ _ ?_ ?_ ?_ n
  · simpa using firstA q v 0
  · simpa using firstA q v 1
  · intro k; simpa [add_comm 2 k] using firstA q v (k + 2)

theorem zFB (q : ArrowCounts) (v : Vertex) (n : ℤ) :
    Hz q B v n = q.b * Hz q Vertex.C v (n - 1) - q.a * Hz q A v (n - 2) + Hz q B v (n - 3) +
      dl B v n := by
  rw [dl_eq q]
  refine extZ_rec _ _ _ _ _ ?_ ?_ ?_ n
  · simpa using firstB q v 0
  · simpa using firstB q v 1
  · intro k; simpa [add_comm 2 k] using firstB q v (k + 2)

theorem zFC (q : ArrowCounts) (v : Vertex) (n : ℤ) :
    Hz q Vertex.C v n = q.c * Hz q A v (n - 1) - q.b * Hz q B v (n - 2) +
      Hz q Vertex.C v (n - 3) + dl Vertex.C v n := by
  rw [dl_eq q]
  refine extZ_rec _ _ _ _ _ ?_ ?_ ?_ n
  · simpa using firstC q v 0
  · simpa using firstC q v 1
  · intro k; simpa [add_comm 2 k] using firstC q v (k + 2)

/-! ### Last-arrow recurrences -/

/-- The sequence defined by the last-arrow recurrence. -/
def rightSeq (q : ArrowCounts) : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 1
  | 1 => adj q
  | 2 => adj q * adj q - (adj q).transpose
  | n + 3 => rightSeq q (n + 2) * adj q - rightSeq q (n + 1) * (adj q).transpose + rightSeq q n

theorem Hmat_right (q : ArrowCounts) (n : ℕ) :
    Hmat q (n + 3) = Hmat q (n + 2) * adj q - Hmat q (n + 1) * (adj q).transpose + Hmat q n := by
  have h := Hmat_eq_of_right (R := rightSeq q) q rfl rfl rfl (fun _ => rfl)
  rw [← h]; rfl

theorem Hmat_one (q : ArrowCounts) : Hmat q 1 = adj q := by
  have h := Hmat_eq_of_right (R := rightSeq q) q rfl rfl rfl (fun _ => rfl)
  rw [← h]; rfl

theorem Hmat_two (q : ArrowCounts) : Hmat q 2 = adj q * adj q - (adj q).transpose := by
  have h := Hmat_eq_of_right (R := rightSeq q) q rfl rfl rfl (fun _ => rfl)
  rw [← h]; rfl

theorem right_entries (q : ArrowCounts) {X Y Z W : Matrix (Fin 3) (Fin 3) ℤ}
    (h : X = Y * adj q - Z * (adj q).transpose + W) (i : Fin 3) :
    X i 0 = q.c * Y i 2 - q.a * Z i 1 + W i 0 ∧
    X i 1 = q.a * Y i 0 - q.b * Z i 2 + W i 1 ∧
    X i 2 = q.b * Y i 1 - q.c * Z i 0 + W i 2 := by
  subst h
  simp [Matrix.mul_apply, Fin.sum_univ_three, adj]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem vtx_surj (u : Vertex) : ∃ i, vtx i = u := by
  cases u
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem lastRec (q : ArrowCounts) (u : Vertex) :
    (H q u A 1 = q.c * H q u Vertex.C 0 ∧
      H q u B 1 = q.a * H q u A 0 ∧
      H q u Vertex.C 1 = q.b * H q u B 0) ∧
    (H q u A 2 = q.c * H q u Vertex.C 1 - q.a * H q u B 0 ∧
      H q u B 2 = q.a * H q u A 1 - q.b * H q u Vertex.C 0 ∧
      H q u Vertex.C 2 = q.b * H q u B 1 - q.c * H q u A 0) ∧
    ∀ k, (H q u A (k + 3) = q.c * H q u Vertex.C (k + 2) - q.a * H q u B (k + 1) + H q u A k ∧
      H q u B (k + 3) = q.a * H q u A (k + 2) - q.b * H q u Vertex.C (k + 1) + H q u B k ∧
      H q u Vertex.C (k + 3) = q.b * H q u B (k + 2) - q.c * H q u A (k + 1) +
        H q u Vertex.C k) := by
  obtain ⟨i, rfl⟩ := vtx_surj u
  have e1 : Hmat q 1 = Hmat q 0 * adj q - 0 * (adj q).transpose + 0 := by
    rw [Hmat_one, Hmat_zero]; simp
  have e2 : Hmat q 2 = Hmat q 1 * adj q - Hmat q 0 * (adj q).transpose + 0 := by
    rw [Hmat_two, Hmat_one, Hmat_zero]; simp
  refine ⟨?_, ?_, fun k => ?_⟩
  · have := right_entries q e1 i
    simpa [Hmat, vtx] using this
  · have := right_entries q e2 i
    simpa [Hmat, vtx] using this
  · have := right_entries q (Hmat_right q k) i
    simpa [Hmat, vtx] using this

theorem zLA (q : ArrowCounts) (u : Vertex) (n : ℤ) :
    Hz q u A n = q.c * Hz q u Vertex.C (n - 1) - q.a * Hz q u B (n - 2) + Hz q u A (n - 3) +
      dl u A n := by
  rw [dl_eq q]
  exact extZ_rec _ _ _ _ _ (lastRec q u).1.1 (lastRec q u).2.1.1
    (fun k => ((lastRec q u).2.2 k).1) n

theorem zLB (q : ArrowCounts) (u : Vertex) (n : ℤ) :
    Hz q u B n = q.a * Hz q u A (n - 1) - q.b * Hz q u Vertex.C (n - 2) + Hz q u B (n - 3) +
      dl u B n := by
  rw [dl_eq q]
  exact extZ_rec _ _ _ _ _ (lastRec q u).1.2.1 (lastRec q u).2.1.2.1
    (fun k => ((lastRec q u).2.2 k).2.1) n

theorem zLC (q : ArrowCounts) (u : Vertex) (n : ℤ) :
    Hz q u Vertex.C n = q.b * Hz q u B (n - 1) - q.c * Hz q u A (n - 2) +
      Hz q u Vertex.C (n - 3) + dl u Vertex.C n := by
  rw [dl_eq q]
  exact extZ_rec _ _ _ _ _ (lastRec q u).1.2.2 (lastRec q u).2.1.2.2
    (fun k => ((lastRec q u).2.2 k).2.2) n


/-! ### The candidate matrix for `q' = Q(a, b, a b - c)` -/

/-- The candidate signed path counts of the mutated quiver, in terms of those of `q`. -/
def G (q : ArrowCounts) : Vertex → Vertex → ℤ → ℤ
  | A, A, n => Hz q A A n
  | B, A, n => q.b * Hz q A Vertex.C n - Hz q A B (n - 1)
  | Vertex.C, A, n => Hz q A Vertex.C (n + 1)
  | A, B, n => q.a * Hz q A A (n - 1) - Hz q B A (n - 2)
  | B, B, n => Hz q B B n + q.a * q.b * Hz q A Vertex.C (n - 1) - q.a * Hz q A B (n - 2) -
      q.a * Hz q B A (n - 1)
  | Vertex.C, B, n => q.a * Hz q A Vertex.C n - Hz q B Vertex.C (n - 1)
  | A, Vertex.C, n => Hz q Vertex.C A (n - 1)
  | B, Vertex.C, n => q.b * Hz q Vertex.C Vertex.C (n - 1) - Hz q Vertex.C B (n - 2)
  | Vertex.C, Vertex.C, n => Hz q Vertex.C Vertex.C n

/-- Normalisation for the certificates below: evaluate the Kronecker terms, then `ring_nf`
(which also normalises the integer weights inside `Hz`). -/
macro "dl_ring" : tactic =>
  `(tactic| (simp only [dl_self, dl_AB, dl_AC, dl_BA, dl_BC, dl_CA, dl_CB]; ring_nf))

/-! The certificates below were found by solving a linear system over `ℚ[a,b,c]`; they are
checked here by `linear_combination`. -/

set_option linter.unusedSimpArgs false in
/-- The candidate matrix satisfies the first-arrow recurrence of `Q(a,b,ab-c)` at vertex `A`. -/
theorem G_FA (q : ArrowCounts) (v : Vertex) (n : ℤ) :
    G q A v n = q.a * G q B v (n - 1) - ((q.a:ℤ) * q.b - q.c) * G q Vertex.C v (n - 2) +
      G q A v (n - 3) + dl A v n := by
  cases v
  · simp only [G]
    linear_combination (norm := dl_ring)
      - zFA q A (n - 6) + zLA q A (n - 6) + (q.a:ℤ) * zFA q B (n - 5)
      - (q.c:ℤ) * zLA q Vertex.C (n - 5) + (q.a:ℤ) * zLA q B (n - 4)
      - (q.c:ℤ) * zFA q Vertex.C (n - 4) + (q.a:ℤ) * zFA q B (n - 2)
      - (q.c:ℤ) * zLA q Vertex.C (n - 2) + (q.a:ℤ) * zLA q B (n - 1)
      - (q.c:ℤ) * zFA q Vertex.C (n - 1) + zFA q A n
  · simp only [G]
    linear_combination (norm := dl_ring)
      - (q.a:ℤ) * zFA q A (n - 4) + (q.a:ℤ) * zLA q A (n - 4) + (q.a:ℤ) * zFB q B (n - 4)
      - (q.a:ℤ) * zLB q B (n - 4) + (q.a:ℤ)*(q.a:ℤ) * zFA q B (n - 3)
      - (q.a:ℤ)*(q.c:ℤ) * zLA q Vertex.C (n - 3) + (q.a:ℤ)*(q.a:ℤ) * zLB q A (n - 3)
      - (q.a:ℤ)*(q.b:ℤ) * zFB q Vertex.C (n - 3) + (q.a:ℤ)*(q.a:ℤ) * zLA q B (n - 2)
      - zLA q B (n - 2) - (q.a:ℤ)*(q.c:ℤ) * zFA q Vertex.C (n - 2)
      + (q.a:ℤ)*(q.a:ℤ) * zFB q A (n - 2) - (q.a:ℤ)*(q.b:ℤ) * zLB q Vertex.C (n - 2)
      + (q.a:ℤ) * zFA q A (n - 1) - (q.a:ℤ) * zFB q B (n - 1)
  · simp only [G]
    linear_combination (norm := dl_ring)
      zLA q Vertex.C (n - 1)

set_option linter.unusedSimpArgs false in
/-- The candidate matrix satisfies the first-arrow recurrence of `Q(a,b,ab-c)` at vertex `B`. -/
theorem G_FB (q : ArrowCounts) (v : Vertex) (n : ℤ) :
    G q B v n = q.b * G q Vertex.C v (n - 1) - q.a * G q A v (n - 2) + G q B v (n - 3) +
      dl B v n := by
  cases v
  · simp only [G]
    linear_combination (norm := dl_ring)
      (q.a:ℤ) * zFB q B (n - 5) - (q.a:ℤ) * zLB q B (n - 5) + zFA q B (n - 4)
      + (q.a:ℤ)*(q.a:ℤ) * zLB q A (n - 4) - zLB q A (n - 4)
      - (q.a:ℤ)*(q.b:ℤ) * zFB q Vertex.C (n - 4) - (q.b:ℤ) * zFA q Vertex.C (n - 3)
      + (q.a:ℤ)*(q.a:ℤ) * zFB q A (n - 3) - (q.a:ℤ)*(q.b:ℤ) * zLB q Vertex.C (n - 3)
      + (q.c:ℤ) * zLB q Vertex.C (n - 3) + (q.a:ℤ) * zFA q A (n - 2) - (q.a:ℤ) * zFB q B (n - 2)
      - zFA q B (n - 1)
  · simp only [G]
    linear_combination (norm := dl_ring)
      - zFB q B (n - 6) + zLB q B (n - 6) + 2*(q.a:ℤ) * zFA q B (n - 5)
      - 3*(q.a:ℤ) * zLB q A (n - 5) + (q.b:ℤ) * zFB q Vertex.C (n - 5) + (q.a:ℤ) * zLA q B (n - 4)
      - 2*(q.a:ℤ)*(q.b:ℤ) * zFA q Vertex.C (n - 4) - 2*(q.a:ℤ) * zFB q A (n - 4)
      + 2*(q.a:ℤ)*(q.c:ℤ) * zLB q Vertex.C (n - 4) + (q.b:ℤ) * zLB q Vertex.C (n - 4)
      + 2*(q.a:ℤ)*(q.a:ℤ) * zFA q A (n - 3) - (q.a:ℤ)*(q.a:ℤ) * zLA q A (n - 3)
      + (q.a:ℤ)*(q.a:ℤ) * zFB q B (n - 3) - 2*(q.a:ℤ)*(q.a:ℤ) * zLB q B (n - 3)
      - 2*(q.a:ℤ) * zFA q B (n - 2) + (q.a:ℤ)*(q.b:ℤ) * zLA q Vertex.C (n - 2)
      - (q.a:ℤ)*(q.c:ℤ) * zFB q Vertex.C (n - 2) + (q.b:ℤ) * zFB q Vertex.C (n - 2)
      - (q.a:ℤ) * zLA q B (n - 1) + (q.b:ℤ) * zLB q Vertex.C (n - 1) + zFB q B n
  · simp only [G]
    linear_combination (norm := dl_ring)
      - zLB q Vertex.C (n - 2)

set_option linter.unusedSimpArgs false in
/-- The candidate matrix satisfies the first-arrow recurrence of `Q(a,b,ab-c)` at vertex `C`. -/
theorem G_FC (q : ArrowCounts) (v : Vertex) (n : ℤ) :
    G q Vertex.C v n = ((q.a:ℤ) * q.b - q.c) * G q A v (n - 1) - q.b * G q B v (n - 2) +
      G q Vertex.C v (n - 3) + dl Vertex.C v n := by
  cases v
  · simp only [G]
    linear_combination (norm := dl_ring)
      - (q.b:ℤ) * zFA q B (n - 6) + (q.b:ℤ) * zLB q A (n - 6) - 2*(q.a:ℤ) * zFB q Vertex.C (n - 6)
      + 2*(q.a:ℤ) * zLC q B (n - 6) + (q.b:ℤ)*(q.b:ℤ) * zFA q Vertex.C (n - 5)
      - zFA q Vertex.C (n - 5) + 2*(q.a:ℤ)*(q.c:ℤ) * zFB q A (n - 5)
      - (q.b:ℤ)*(q.c:ℤ) * zLB q Vertex.C (n - 5) - 2*(q.a:ℤ)*(q.a:ℤ) * zLC q A (n - 5)
      + zLC q A (n - 5) + (q.a:ℤ)*(q.b:ℤ) * zFA q A (n - 4) - (q.c:ℤ) * zFA q A (n - 4)
      - 2*(q.a:ℤ)*(q.b:ℤ) * zLA q A (n - 4) + 2*(q.c:ℤ) * zLA q A (n - 4)
      - 2*(q.c:ℤ) * zFB q B (n - 4) - (q.a:ℤ)*(q.b:ℤ) * zLB q B (n - 4)
      + 2*(q.c:ℤ) * zLB q B (n - 4) + 2*(q.a:ℤ)*(q.b:ℤ) * zFC q Vertex.C (n - 4)
      - (q.c:ℤ) * zFC q Vertex.C (n - 4) + (q.a:ℤ)*(q.c:ℤ) * zFA q B (n - 3)
      - (q.b:ℤ) * zFA q B (n - 3) - (q.c:ℤ)*(q.c:ℤ) * zLA q Vertex.C (n - 3)
      - (q.a:ℤ)*(q.c:ℤ) * zLB q A (n - 3) + (q.a:ℤ) * zFB q Vertex.C (n - 3)
      + (q.b:ℤ)*(q.c:ℤ) * zFB q Vertex.C (n - 3) + (q.a:ℤ)*(q.c:ℤ) * zLA q B (n - 2)
      + (q.b:ℤ)*(q.b:ℤ) * zFA q Vertex.C (n - 2) - (q.c:ℤ)*(q.c:ℤ) * zFA q Vertex.C (n - 2)
      - (q.a:ℤ)*(q.a:ℤ) * zLC q A (n - 2) + (q.c:ℤ) * zFA q A (n - 1)
      - (q.a:ℤ)*(q.b:ℤ) * zLA q A (n - 1) + (q.a:ℤ)*(q.b:ℤ) * zFC q Vertex.C (n - 1)
      - (q.c:ℤ) * zFC q Vertex.C (n - 1) + (q.a:ℤ) * zFB q Vertex.C n + zFA q Vertex.C (n + 1)
  · simp only [G]
    linear_combination (norm := dl_ring)
      (q.c:ℤ) * zLA q B (n - 6) - 2*(q.a:ℤ) * zFA q Vertex.C (n - 6) - (q.c:ℤ) * zFB q A (n - 6)
      + 2*(q.a:ℤ) * zLC q A (n - 6) - (q.b:ℤ) * zFA q A (n - 5) + (q.a:ℤ)*(q.c:ℤ) * zLA q A (n - 5)
      + (q.b:ℤ) * zLA q A (n - 5) - (q.a:ℤ)*(q.c:ℤ) * zFB q B (n - 5) - (q.b:ℤ) * zFB q B (n - 5)
      + 2*(q.a:ℤ)*(q.c:ℤ) * zLB q B (n - 5) + (q.b:ℤ) * zLB q B (n - 5)
      - 2*(q.a:ℤ)*(q.c:ℤ) * zFC q Vertex.C (n - 5) - (q.a:ℤ)*(q.b:ℤ) * zFA q B (n - 4)
      - (q.a:ℤ)*(q.b:ℤ) * zLB q A (n - 4) + (q.b:ℤ)*(q.b:ℤ) * zFB q Vertex.C (n - 4)
      - (q.c:ℤ)*(q.c:ℤ) * zFB q Vertex.C (n - 4) + zFB q Vertex.C (n - 4)
      + 2*(q.a:ℤ)*(q.a:ℤ) * zLC q B (n - 4) - zLC q B (n - 4) + (q.a:ℤ)*(q.b:ℤ) * zLA q B (n - 3)
      - (q.c:ℤ) * zLA q B (n - 3) + (q.a:ℤ) * zFA q Vertex.C (n - 3)
      - (q.b:ℤ)*(q.c:ℤ) * zFA q Vertex.C (n - 3) - (q.a:ℤ)*(q.b:ℤ) * zFB q A (n - 3)
      + (q.b:ℤ)*(q.b:ℤ) * zLB q Vertex.C (n - 3) + (q.a:ℤ)*(q.c:ℤ) * zLA q A (n - 2)
      - (q.a:ℤ)*(q.c:ℤ) * zFB q B (n - 2) + (q.b:ℤ) * zFB q B (n - 2)
      + (q.a:ℤ)*(q.c:ℤ) * zLB q B (n - 2) - (q.a:ℤ)*(q.c:ℤ) * zFC q Vertex.C (n - 2)
      - (q.b:ℤ) * zFC q Vertex.C (n - 2) - (q.a:ℤ)*(q.b:ℤ) * zFA q B (n - 1)
      + (q.a:ℤ)*(q.b:ℤ) * zLB q A (n - 1) - zFB q Vertex.C (n - 1)
      + (q.a:ℤ)*(q.a:ℤ) * zLC q B (n - 1) + (q.a:ℤ) * zFA q Vertex.C n
  · simp only [G]
    linear_combination (norm := dl_ring)
      zFA q A (n - 6) - zLA q A (n - 6) + zFB q B (n - 6) - zLB q B (n - 6)
      - 2*(q.a:ℤ) * zFA q B (n - 5) + (q.c:ℤ) * zLA q Vertex.C (n - 5) + 2*(q.a:ℤ) * zLB q A (n - 5)
      - (q.b:ℤ) * zFB q Vertex.C (n - 5) - 2*(q.a:ℤ) * zLA q B (n - 4)
      + (q.a:ℤ)*(q.b:ℤ) * zFA q Vertex.C (n - 4) + (q.c:ℤ) * zFA q Vertex.C (n - 4)
      + 2*(q.a:ℤ) * zFB q A (n - 4) - (q.a:ℤ)*(q.c:ℤ) * zLB q Vertex.C (n - 4)
      - (q.b:ℤ) * zLB q Vertex.C (n - 4) - (q.a:ℤ)*(q.a:ℤ) * zFA q A (n - 3)
      + (q.a:ℤ)*(q.a:ℤ) * zLA q A (n - 3) - (q.a:ℤ)*(q.a:ℤ) * zFB q B (n - 3)
      + (q.a:ℤ)*(q.a:ℤ) * zLB q B (n - 3) - (q.a:ℤ)*(q.b:ℤ) * zLA q Vertex.C (n - 2)
      + (q.c:ℤ) * zLA q Vertex.C (n - 2) + (q.a:ℤ)*(q.c:ℤ) * zFB q Vertex.C (n - 2)
      - (q.b:ℤ) * zFB q Vertex.C (n - 2) + (q.c:ℤ) * zFA q Vertex.C (n - 1) + zFC q Vertex.C n

/-- The mutated arrow counts `Q(a, b, a b - c)`. -/
def mutC (q : ArrowCounts) : ArrowCounts := ⟨q.a, q.b, q.a * q.b - q.c⟩

theorem G_neg (q : ArrowCounts) (u v : Vertex) {n : ℤ} (hn : n < 0) : G q u v n = 0 := by
  have h0 : Hz q A Vertex.C (n + 1) = 0 := by
    rcases lt_or_ge (n + 1) 0 with h | h
    · exact Hz_neg _ _ _ h
    · rw [show n + 1 = ((0 : ℕ) : ℤ) by omega, Hz_nat, H_zero]; simp
  cases u <;> cases v <;> simp only [G, h0] <;> simp [Hz_neg _ _ _ hn, Hz_neg _ _ _ (by omega : n
  - 1 < 0),
    Hz_neg _ _ _ (by omega : n - 2 < 0)]

theorem Hz_mutC (q : ArrowCounts) (hc : q.c ≤ q.a * q.b) :
    ∀ n u v, Hz (mutC q) u v n = G q u v n := by
  have hc' : (((q.a * q.b - q.c : ℕ) : ℤ)) = (q.a : ℤ) * q.b - q.c := by
    rw [Nat.cast_sub hc, Nat.cast_mul]
  suffices h : ∀ k : ℕ, ∀ n : ℤ, n < (k : ℤ) → ∀ u v, Hz (mutC q) u v n = G q u v n by
    intro n u v
    rcases lt_or_ge n 0 with hn | hn
    · rw [Hz_neg _ _ _ hn, G_neg _ _ _ hn]
    · exact h (n.toNat + 1) n (by omega) u v
  intro k
  induction k with
  | zero =>
    intro n hn u v
    rw [Hz_neg _ _ _ (by simpa using hn), G_neg _ _ _ (by simpa using hn)]
  | succ k ih =>
    intro n hn u v
    rcases lt_or_ge n k with h | h
    · exact ih n h u v
    have i1 := fun u v => ih (n - 1) (by omega) u v
    have i2 := fun u v => ih (n - 2) (by omega) u v
    have i3 := fun u v => ih (n - 3) (by omega) u v
    cases u
    · rw [zFA, i1, i2, i3, G_FA q v n]
      simp only [mutC, hc']
    · rw [zFB, i1, i2, i3, G_FB q v n]
      simp only [mutC]
    · rw [zFC, i1, i2, i3, G_FC q v n]
      simp only [mutC, hc']

theorem Hz_of (q : ArrowCounts) (u v : Vertex) {n : ℤ} {k : ℕ} (h : n = k) :
    Hz q u v n = H q u v k :=
  extZ_of _ h

/-! ### Main identities -/

variable (q : ArrowCounts) (hc : q.c ≤ q.a * q.b)
include hc

theorem H_mutation_AA (m : ℕ) :
    H ⟨q.a, q.b, q.a * q.b - q.c⟩ A A m = H q A A m := by
  have h := Hz_mutC q hc m A A
  simp only [G, Hz_nat] at h
  exact h

theorem H_mutation_CC (m : ℕ) :
    H ⟨q.a, q.b, q.a * q.b - q.c⟩ Vertex.C Vertex.C m = H q Vertex.C Vertex.C m := by
  have h := Hz_mutC q hc m Vertex.C Vertex.C
  simp only [G, Hz_nat] at h
  exact h

theorem H_mutation_CA (m : ℕ) :
    H ⟨q.a, q.b, q.a * q.b - q.c⟩ Vertex.C A m = H q A Vertex.C (m + 1) := by
  have h := Hz_mutC q hc m Vertex.C A
  simp only [G, Hz_nat] at h
  rw [Hz_of q A Vertex.C (n := (m : ℤ) + 1) (k := m + 1) (by push_cast; ring)] at h
  exact h

theorem H_mutation_AC (m : ℕ) :
    H ⟨q.a, q.b, q.a * q.b - q.c⟩ A Vertex.C (m + 1) = H q Vertex.C A m := by
  have h := Hz_mutC q hc ((m + 1 : ℕ) : ℤ) A Vertex.C
  simp only [G, Hz_nat] at h
  rw [Hz_of q Vertex.C A (n := ((m + 1 : ℕ) : ℤ) - 1) (k := m) (by push_cast; ring)] at h
  exact h

theorem H_mutation_AB (m : ℕ) :
    H ⟨q.a, q.b, q.a * q.b - q.c⟩ A B m = q.b * H q Vertex.C A m - H q B A (m + 1) := by
  have h1 := Hz_mutC q hc m A B
  simp only [G] at h1
  have h2 := zFB q A ((m : ℤ) + 1)
  rw [dl_BA] at h2
  have h : Hz (mutC q) A B m = q.b * Hz q Vertex.C A m - Hz q B A ((m : ℤ) + 1) := by
    linear_combination (norm := ring_nf) h1 + h2
  rw [Hz_nat, Hz_nat, Hz_of q B A (k := m + 1) (by push_cast; ring)] at h
  exact h

theorem H_mutation_CB (m : ℕ) :
    H ⟨q.a, q.b, q.a * q.b - q.c⟩ Vertex.C B m =
      q.b * H q Vertex.C Vertex.C (m + 1) - H q B Vertex.C (m + 2) := by
  have h1 := Hz_mutC q hc m Vertex.C B
  simp only [G] at h1
  have h2 := zFB q Vertex.C ((m : ℤ) + 2)
  rw [dl_BC] at h2
  have h : Hz (mutC q) Vertex.C B m =
      q.b * Hz q Vertex.C Vertex.C ((m : ℤ) + 1) - Hz q B Vertex.C ((m : ℤ) + 2) := by
    linear_combination (norm := ring_nf) h1 + h2
  rw [Hz_nat, Hz_of q Vertex.C Vertex.C (k := m + 1) (by push_cast; ring),
    Hz_of q B Vertex.C (k := m + 2) (by push_cast; ring)] at h
  exact h

end TriangularGinzburg.DG
