module

public import TriangularGinzburg.Koszul.Colon

@[expose] public section
noncomputable section

/-! The coordinate calculations of §7.1. The indices X,Y,Z below stand for
three consecutive slots in the chosen cyclic order, including (X,Z,Y) in
the bridge certificate. -/
namespace TriangularGinzburg.Certificate

open Koszul Submodule Module

variable {X Y Z K : Type*} [Field K]

def space (K : Type*) [Field K] (U : Set X) : Submodule K (X → K) :=
  Submodule.pi Uᶜ (fun _ => ⊥)

theorem mem_space {U : Set X} {v : X → K} : v ∈ space K U ↔ ∀ x, x ∉ U → v x = 0 :=
  Iff.rfl

@[simp] theorem space_univ : space K (Set.univ : Set X) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  simp [mem_space]

@[simp] theorem space_empty : space K (∅ : Set X) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact funext fun x => mem_space.mp hv x (by simp)

section Single
variable [DecidableEq X]

def unitVec (K : Type*) [Field K] (x : X) : X → K := Pi.single x 1

@[simp] theorem unitVec_apply (x i : X) : unitVec K x i = if i = x then 1 else 0 :=
  Pi.single_apply _ _ _

theorem unitVec_mem {x : X} {U : Set X} (hx : x ∈ U) : unitVec K x ∈ space K U := by
  refine mem_space.mpr fun i hi => ?_
  have h : i ≠ x := fun he => hi (he.symm ▸ hx)
  simp [h]

theorem space_insert (J : Set X) (x : X) :
    space K (insert x J) = space K J ⊔ K ∙ unitVec K x := by
  apply le_antisymm
  · intro v hv
    refine Submodule.mem_sup.mpr ⟨v - v x • unitVec K x, ?_, v x • unitVec K x,
      mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
    refine mem_space.mpr fun i hi => ?_
    by_cases h : i = x
    · simp [h]
    · simp [h, mem_space.mp hv i (by simp [h, hi])]
  · apply sup_le
    · exact fun v hv => mem_space.mpr fun i hi =>
        mem_space.mp hv i (fun h => hi (Set.mem_insert_of_mem x h))
    · exact span_le.mpr (Set.singleton_subset_iff.mpr (unitVec_mem (Set.mem_insert _ _)))

theorem space_disjoint {J : Set X} {x : X} (hx : x ∉ J) :
    Disjoint (space K J) (K ∙ unitVec K x) := by
  rw [Submodule.disjoint_def]
  intro v hv hl
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hl
  have hr : r = 0 := by simpa using mem_space.mp hv x hx
  rw [hr, zero_smul]

theorem space_nonzero {U : Set X} (h : U.Nonempty) : space K U ≠ ⊥ := by
  obtain ⟨x,hx⟩ := h
  intro he
  have hzero := unitVec_mem (K := K) hx
  rw [he, Submodule.mem_bot] at hzero
  simpa using congrFun hzero x

end Single

/-- S is a support, while T below supplies actual field coefficients. -/
def imageSet (S : X → Y → Z → Prop) (U : Set X) : Set Z :=
  {z | ∃ x ∈ U, ∃ y, S x y z}

def colonSet (S : X → Y → Z → Prop) (J : Set X) (x : X) : Set Y :=
  {y | ∀ z, S x y z → z ∈ imageSet S J}

variable [Fintype X] [Fintype Y]

def contract (T : X → Y → Z → K) : (X → K) →ₗ[K] (Y → K) →ₗ[K] (Z → K) where
  toFun u := {
    toFun := fun v z => ∑ x, ∑ y, u x * v y * T x y z
    map_add' := by
      intro v w
      funext z
      simp [mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      funext z
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      simp_rw [mul_left_comm (u _) c, mul_assoc] }
  map_add' := by
    intro u v
    ext w z
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    ext v z
    simp [Finset.mul_sum,mul_assoc]

theorem contract_unit [DecidableEq X] (T : X → Y → Z → K) (x : X) (v : Y → K) (z : Z) :
    contract T (unitVec K x) v z = ∑ y, v y * T x y z := by
  simp [contract, ite_mul]

variable {S : X → Y → Z → Prop} {T : X → Y → Z → K}

theorem products_space [Fintype Z]
    (supp : ∀ x y z, T x y z ≠ 0 ↔ S x y z)
    (unique : ∀ x y z z', S x y z → S x y z' → z = z') (U : Set X) :
    products (contract T) (space K U) = space K (imageSet S U) := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u, hu, v, rfl⟩
    refine mem_space.mpr fun z hz => ?_
    change ∑ x, ∑ y, u x * v y * T x y z = 0
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : x ∈ U
    · have h : T x y z = 0 := by
        by_contra ne
        exact hz ⟨x,hx,y,(supp _ _ _).mp ne⟩
      rw [h, mul_zero]
    · rw [mem_space.mp hu x hx, zero_mul, zero_mul]
  · intro v hv
    have sum : v = ∑ z, v z • unitVec K z := by
      funext z
      simp [Finset.sum_apply]
    rw [sum]
    apply Submodule.sum_mem
    intro z _
    by_cases hz : z ∈ imageSet S U
    · obtain ⟨x,hx,y,h⟩ := hz
      have he : contract T (unitVec K x) (unitVec K y) = T x y z • unitVec K z := by
        funext w
        rw [contract_unit]
        by_cases hw : w = z
        · simp [hw, ite_mul]
        · have h0 : T x y w = 0 := by
            by_contra ne
            exact hw (unique _ _ _ _ ((supp _ _ _).mp ne) h)
          simp [hw, h0, ite_mul]
      apply Submodule.smul_mem
      have hm : T x y z • unitVec K z ∈ products (contract T) (space K U) :=
        subset_span ⟨_,unitVec_mem hx,_,he⟩
      simpa [smul_smul, (supp x y z).mpr h] using
        Submodule.smul_mem _ (T x y z)⁻¹ hm
    · rw [mem_space.mp hv _ hz, zero_smul]
      exact Submodule.zero_mem _

theorem products_full [Fintype Z]
    (supp : ∀ x y z, T x y z ≠ 0 ↔ S x y z)
    (unique : ∀ x y z z', S x y z → S x y z' → z = z')
    (all : ∀ z, ∃ x y, S x y z) : products (contract T) ⊤ = ⊤ := by
  have he : imageSet S Set.univ = Set.univ := by
    ext z
    simpa [imageSet] using all z
  simpa [he] using products_space supp unique Set.univ

theorem colon_space [Fintype Z] [DecidableEq X]
    (supp : ∀ x y z, T x y z ≠ 0 ↔ S x y z)
    (unique : ∀ x y z z', S x y z → S x y z' → z = z')
    (inj : ∀ x z y y', S x y z → S x y' z → y = y') (J : Set X) (x : X) :
    space K (colonSet S J x) =
      (products (contract T) (space K J)).comap (contract T (unitVec K x)) := by
  rw [products_space supp unique]
  ext v
  rw [mem_space, mem_comap, mem_space]
  constructor
  · intro hv z hz
    rw [contract_unit]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : T x y z = 0
    · rw [h, mul_zero]
    · rw [hv y (fun hy => hz (hy z ((supp _ _ _).mp h))), zero_mul]
  · intro hv y hy
    by_contra hn
    apply hy
    intro z h
    by_contra hz
    have he := hv z hz
    rw [contract_unit, Finset.sum_eq_single y] at he
    · exact (mul_ne_zero hn ((supp _ _ _).mpr h)) he
    · intro b _ hb
      have h0 : T x b z = 0 := by
        by_contra ne
        exact hb (inj _ _ _ _ ((supp _ _ _).mp ne) h)
      rw [h0, mul_zero]
    · simp

theorem colon_two [Fintype Z] {J : Set X} {x : X} {D : Set Y}
    (supp : ∀ x y z, T x y z ≠ 0 ↔ S x y z)
    (unique : ∀ y z x x', S x y z → S x' y z → x = x')
    (image : imageSet (fun y z x => S x y z) D = {i | J.Nonempty ∨ i ≠ x})
    (v : X → K) :
    v ∈ products (contract fun y z x => T x y z) (space K D) ↔
      J.Nonempty ∨ v x = 0 := by
  rw [products_space (fun y z x => supp x y z) unique, image, mem_space]
  by_cases h : J.Nonempty <;> simp [h]

theorem evaluation_surjective {D : Set Y} (hne : D.Nonempty) (c : K) :
    ∃ u ∈ space K D, ∃ v : Y → K, ∑ y, u y * v y = c := by
  classical
  obtain ⟨y,hy⟩ := hne
  exact ⟨unitVec K y, unitVec_mem hy, fun _ => c, by simp [ite_mul]⟩

theorem colon_dimension [Fintype Z] [DecidableEq X]
    (supp : ∀ x y z, T x y z ≠ 0 ↔ S x y z)
    (unique : ∀ x y z z', S x y z → S x y z' → z = z')
    (inj : ∀ x z y y', S x y z → S x y' z → y = y') (J : Set X) (x : X) :
    finrank K (space K (colonSet S J x)) +
      finrank K (products (contract T) (space K (insert x J))) =
    finrank K (Y → K) + finrank K (products (contract T) (space K J)) := by
  rw [colon_space supp unique inj, space_insert, products_insert]
  let B := products (contract T) (space K J)
  let f := contract T (unitVec K x)
  let U := B ⊔ LinearMap.range f
  have h : B ≤ U := le_sup_left
  have h₁ := (B.mkQ.comp f).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearMap.ker_comp, ker_mkQ] at h₁
  have h₂ := (B.mkQ.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h₂
  have he : U.map B.mkQ = (LinearMap.range f).map B.mkQ := by
    rw [show U = B ⊔ LinearMap.range f from rfl, Submodule.map_sup, mkQ_map_self, bot_sup_eq]
  rw [he] at h₂
  change finrank K (B.comap f) + finrank K U = finrank K (Y → K) + finrank K B
  omega

/-- One step of §7.1 supplies the linear hypotheses of Proposition 5.2
at two successive vertices. Only set conditions involve the support. -/
theorem coordinate_step [Fintype Z] [DecidableEq X]
    (supp : ∀ x y z, T x y z ≠ 0 ↔ S x y z)
    (xy : ∀ x y z z', S x y z → S x y z' → z = z')
    (xz : ∀ x z y y', S x y z → S x y' z → y = y')
    (yz : ∀ y z x x', S x y z → S x' y z → x = x')
    {U J : Set X} {x : X} {D : Set Y}
    (hx : x ∉ J) (hu : U = insert x J) (hd : D = colonSet S J x)
    (hne : D.Nonempty)
    (image : imageSet (fun y z x => S x y z) D = {i | J.Nonempty ∨ i ≠ x}) :
    space K U = space K J ⊔ K ∙ unitVec K x ∧
    Disjoint (space K J) (K ∙ unitVec K x) ∧
    space K D ≠ ⊥ ∧
    space K D = (products (contract T) (space K J)).comap (contract T (unitVec K x)) ∧
    finrank K (space K D) + finrank K (products (contract T) (space K U)) =
      finrank K (Y → K) + finrank K (products (contract T) (space K J)) ∧
    (∀ v, v ∈ products (contract fun y z x => T x y z) (space K D) ↔
      J.Nonempty ∨ v x = 0) ∧
    (∀ c : K, ∃ u ∈ space K D, ∃ v : Y → K, ∑ y, u y * v y = c) := by
  classical
  subst U D
  exact ⟨space_insert J x, space_disjoint hx, space_nonzero hne, colon_space supp xy xz J x,
    colon_dimension supp xy xz J x, colon_two supp yz image, evaluation_surjective hne⟩

end TriangularGinzburg.Certificate
