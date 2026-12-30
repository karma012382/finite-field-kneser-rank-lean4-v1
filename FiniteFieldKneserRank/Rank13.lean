import FiniteFieldKneserRank.WittLink
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
namespace FiniteFieldKneserRank.Ternary
open Codes
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
  {A B : Code F L 12}

lemma normZero (n : finrank F L = 6) (d : Distance A) (x : L) (h : #(supp (A x)) ≤ 8) :
    A x ⬝ᵥ A x = 0 := by
  by_cases nx : x = 0
  · simp [nx]
  have w := small n d nx h
  have sq : ∀ a : F, a*a = (nz a : F) := by decide
  unfold dotProduct
  simp_rw [sq]
  rw [← Nat.cast_sum,← count,w]
  decide

lemma singular (n : finrank F L = 6) (d : Distance A) {x : L}
    (sz : #(supp (A x)) = 6) : ¬Function.Injective (part (supp (A x)) A) := by
  intro inj
  let S := supp (A x)
  let g := part S A
  have sur : Function.Surjective g := (injective_iff_surjective_of_finrank_eq_finrank
    (f:=g) (by rw [n,finrank_pi,Fintype.card_coe,sz])).mp inj
  choose z hz using (fun i : S => sur (fun j => if j = i then 1 else 0))
  have e (i j : S) : A (z i) j.val = if j = i then 1 else 0 := congrFun (hz i) j
  have low (u : L) (i j : S) (h : ∀ t : S, t ≠ i → t ≠ j → A u t.val = 0) :
      A u ⬝ᵥ A u = 0 := by
    apply normZero n d
    have sub : supp (A u) ⊆ insert i.val (insert j.val Sᶜ) := by
      intro t ht
      by_cases mt : t ∈ S
      · by_cases ti : t = i.val
        · simp [ti]
        by_cases tj : t = j.val
        · simp [tj]
        have v := h ⟨t,mt⟩ (fun eq => ti (congrArg Subtype.val eq))
          (fun eq => tj (congrArg Subtype.val eq))
        simp [supp,v] at ht
      · simp [mt]
    have b := card_le_card sub
    have p := card_insert_le i.val (insert j.val Sᶜ)
    have q := card_insert_le j.val Sᶜ
    rw [card_compl,Fintype.card_fin,show #S = 6 from sz] at q
    omega
  have diag (i : S) := low (z i) i i (by intro t h _; simp [e,h])
  have orth (i j : S) : A (z i) ⬝ᵥ A (z j) = 0 := by
    have u := low (z i + z j) i j (by intro t h k; simp [e,h,k])
    rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,diag,diag,
      dotProduct_comm (A (z j)) (A (z i)),zero_add,add_zero] at u
    exact (show ∀ a : F, a+a = 0 → a = 0 by decide) _ u
  have exp : x = ∑ i : S, A x i.val • z i := by
    apply inj
    change g x = g _
    rw [map_sum]
    funext j
    simp [map_smul,hz,mul_ite]
    rfl
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #S by rw [show #S = 6 from sz]; decide)
  let i : S := ⟨j,hj⟩
  have vanish : A x ⬝ᵥ A (z i) = 0 := by
    conv => lhs; lhs; rw [exp,map_sum]
    rw [sum_dotProduct]
    exact sum_eq_zero (fun t _ => by rw [map_smul,smul_dotProduct,orth,smul_zero])
  have o : A (z i) j = 1 := (e i i).trans (ite_eq_left rfl)
  rw [dotProduct,sum_eq_single_of_mem j (mem_univ _) (by
    intro t _ tj
    by_cases mt : t ∈ S
    · have tne : (⟨t,mt⟩ : S) ≠ i := fun h => tj (congrArg Subtype.val h)
      rw [show A (z i) t = 0 from (e _ ⟨t,mt⟩).trans (ite_eq_right tne),mul_zero]
    · have q : A x t = 0 := by simpa [S,supp] using mt
      rw [q,zero_mul]),o,mul_one] at vanish
  simp [S,supp,vanish] at hj

lemma apart (n : finrank F L = 6) (d : Distance B) (p : Hits A B) :
    Disjoint (design A) (design B) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,nx,rfl,s⟩ ⟨y,_,eq,_⟩
  have b : supp (A x) = supp (B y) := compl_injective eq
  have i := proj_inj p nx
  rw [b] at i
  rw [zeros,b,card_compl,Fintype.card_fin] at s
  exact singular n d (by omega) i

theorem noThree (km : Packing) (n : finrank F L = 6) {C : Code F L 12}
    (p : Hits A B) (q : Hits B C) (s : Hits C A) : False :=
  km _ _ _ (witt n (dist p)) (witt n (dist q)) (witt n (dist s))
    (apart n (dist q) p) (apart n (dist s) q) (apart n (dist p) s)

def pad {r : ℕ} (U : Code F L r) : Code F L 12 :=
  LinearMap.pi fun i => if h : i.val < r then (proj (⟨i.val,h⟩ : Fin r)).comp U else 0

lemma lift_hits {r : ℕ} (hr : r ≤ 12) (U V : Code F L r)
    (p : ∀ x : L, x ≠ 0 → ∀ y : L, y ≠ 0 → ∃ i, U x i ≠ 0 ∧ V y i ≠ 0) :
    Hits (pad U) (pad V) := by
  intro x nx y ny
  obtain ⟨i,h,g⟩ := p x nx y ny
  exact ⟨⟨i.val,i.isLt.trans_le hr⟩,by simpa [pad,i.isLt] using And.intro h g⟩

/-- Only the packing number of S(5,6,12) is supplied externally. -/
theorem rank13 [Finite L] (km : Packing) (n : finrank F L = 6) {r : ℕ}
    {U V : Code F L r} {c : Fin r → L} (mul : Decomp U V c) : 13 ≤ r := by
  by_contra! h
  have hr : r ≤ 12 := by omega
  let W : Code F L r := LinearMap.pi fun i => (Algebra.traceForm F L) (c i)
  have eq (x y z : L) : ∑ i, U x i * V y i * W z i = Algebra.trace F L (x*y*z) := by
    rw [← mul x y,sum_mul,map_sum]
    exact sum_congr rfl (fun i _ => by rw [smul_mul_assoc,map_smul]; rfl)
  refine noThree (A:=pad U) (B:=pad V) (C:=pad W) km n
    (lift_hits hr U V ?_) (lift_hits hr V W ?_) (lift_hits hr W U ?_)
  · intro x nx y ny
    by_contra! b
    apply mul_ne_zero nx ny
    rw [← mul x y]
    apply sum_eq_zero
    intro i _
    by_cases u : U x i = 0
    · simp [u]
    · simp [b i u]
  · intro y ny z nz'
    by_contra! b
    apply mul_ne_zero ny nz'
    apply (traceForm_nondegenerate F L).2
    intro x
    rw [Algebra.traceForm_apply,← mul_assoc,← eq]
    apply sum_eq_zero
    intro i _
    by_cases u : V y i = 0
    · simp [u]
    · simp [b i u]
  · intro z nz' x nx
    by_contra! b
    apply mul_ne_zero nz' nx
    apply (traceForm_nondegenerate F L).1
    intro y
    rw [Algebra.traceForm_apply,show z*x*y=x*y*z by ring,← eq]
    apply sum_eq_zero
    intro i _
    by_cases u : W z i = 0
    · simp [u]
    · simp [b i u]

theorem mu36 [Finite L] (km : Packing) (n : finrank F L = 6) : 13 ≤ mu F L := by
  obtain ⟨_,_,_,h⟩ := Nat.sInf_mem (school F L)
  exact rank13 km n h
end FiniteFieldKneserRank.Ternary
