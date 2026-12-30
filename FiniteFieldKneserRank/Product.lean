import FiniteFieldKneserRank.Bounds
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
namespace FiniteFieldKneserRank.Codes
open Common Bounds
variable {k L : Type} [Field k] [Field L] [Algebra k L] [Finite L]
  [FiniteDimensional k L] [Fintype k] {r : ℕ}
abbrev Word (k : Type) (r : ℕ) := Fin r → k
abbrev Code (k L : Type) [Field k] [Field L] [Algebra k L] (r : ℕ) := L →ₗ[k] Word k r

def Decomp (A B : Code k L r) (C : Fin r → L) : Prop :=
  ∀ x y, ∑ i, (A x i * B y i) • C i = x*y

def supp (w : Word k r) := univ.filter fun i => w i ≠ 0

def part (J : Finset (Fin r)) (B : Code k L r) : L →ₗ[k] (J → k) :=
  LinearMap.pi fun i => (proj i.val).comp B

def out (J : Finset (Fin r)) (δ : Word k r) (C : Fin r → L) : (J → k) →ₗ[k] L where
  toFun w := ∑ i : J, (δ i.val * w i) • C i.val
  map_add' x y := by simp [mul_add,add_smul,sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum, mul_smul, mul_left_comm]

variable {A B : Code k L r} {C : Fin r → L}

lemma split (h : Decomp A B C) {x : L} (nx : x ≠ 0) (J : Finset (Fin r))
    (δ : Word k r) (hj : J ⊆ supp (A x)) (eq : ∀ i ∈ J, A x i = δ i) :
    finrank k (range (LinearMap.id - block (part J B) (out J δ C) x⁻¹)) + finrank k L ≤
      #(supp (A x)) := by
  let T := supp (A x) \ J
  let b := (part J B).prod (part T B)
  let c := (LinearMap.mul k L x⁻¹).comp ((out J δ C).coprod (out T (A x) C))
  have cb (y) : c (b y) = y := by
    let f := fun i => (A x i * B y i) • C i
    have z : (out J δ C) (part J B y) = ∑ i ∈ J, f i := by
      rw [← sum_coe_sort J]
      change (∑ i : J, (δ i.val * B y i.val) • C i.val) = _
      exact sum_congr rfl (fun i _ => by simp [f,eq _ i.property])
    have w : (out T (A x) C) (part T B y) = ∑ i ∈ T, f i := sum_coe_sort T f
    have e : ∑ i ∈ supp (A x), f i = x*y := by
      rw [← h x y]
      unfold supp
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases g : A x i = 0 <;> simp [g,f]
    change x⁻¹ * (out J δ C (part J B y) + out T (A x) C (part T B y)) = y
    rw [z,w,add_comm,sum_sdiff hj,e,inv_mul_cancel_left₀ nx]
  let i := LinearMap.inl k (J → k) (T → k)
  let p := LinearMap.fst k (J → k) (T → k)
  have bd := compress b c cb i p (fun _ => rfl)
  have ci : c.comp i = (LinearMap.mul k L x⁻¹).comp (out J δ C) := by
    apply LinearMap.ext
    intro v
    change x⁻¹*(out J δ C v + out T (A x) C 0) = _
    rw [map_zero,add_zero]
    rfl
  have sz : finrank k ((J → k) × (T → k)) = #(supp (A x)) := by
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe,add_comm]
    exact card_sdiff_add_card_eq_card hj
  rw [ci,sz] at bd
  exact bd

def Distance (A : Code k L r) : Prop := ∀ x, x ≠ 0 → finrank k L ≤ #(supp (A x))

def Test (A : Code k L r) (more : Bool) : Prop :=
  ∀ (J : Finset (Fin r)) (δ : Word k r) (h : ℕ), h < #J →
    (∀ i ∈ J, δ i ≠ 0) → ∀ X : Finset L,
    (∀ x ∈ X, (∀ i ∈ J, A x i = δ i) ∧ #(supp (A x)) ≤ finrank k L + h) →
    Old k (J → k) (finrank k L) (#J - h) #X ∧
    (more = true → New k (finrank k L) #J (#J - h) #X)

theorem necessary (h : Decomp A B C) : Distance A ∧ Test A true := by
  constructor
  · intro x hx
    have b := split h hx ∅ (A x) (empty_subset _) (fun _ _ => rfl)
    omega
  · intro J δ t ht nonzero X hx
    have sub (x) (m : x ∈ X) : J ⊆ supp (A x) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by rw [(hx x m).1 _ hi]; exact nonzero _ hi⟩
    have nz (x) (m : x ∈ X) : x ≠ 0 := by
      rintro rfl
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt ht)
      exact (mem_filter.mp (sub 0 m hi)).2 (by simp)
    have size : finrank k (J → k) = #J := by rw [finrank_pi,Fintype.card_coe]
    have v := both X (part J B) (out J δ C) (Nat.sub_pos_of_lt ht)
      (by rw [size]; omega) nz (fun x m => by
        have b := split h (nz x m) J δ (sub x m) (hx x m).1
        have a := (hx x m).2
        rw [size]
        omega)
    rw [size] at v
    exact ⟨v.1,fun _ => v.2⟩

end FiniteFieldKneserRank.Codes
