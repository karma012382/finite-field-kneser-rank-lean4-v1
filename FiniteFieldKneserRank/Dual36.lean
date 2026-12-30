import FiniteFieldKneserRank.Rank13
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
namespace FiniteFieldKneserRank.Ternary
open Codes
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
  {A B : Code F L 12}


lemma dual (n : finrank F L = 6) (d : Distance A) (S : Finset Point) (sz : #S = 6)
    (inj : Function.Injective (part S A)) (w : Word F 12) :
    (∀ t, A t ⬝ᵥ w = 0) ↔ w ∈ range A := by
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
  have exp (x : L) : x = ∑ i : S, A x i.val • z i := by
    apply inj
    change g x = g _
    rw [map_sum]
    funext j
    simp [map_smul,hz,mul_ite]
    rfl
  let D : LinearMap.BilinForm F (Word F 12) := dotProductBilin F F
  have nd : D.Nondegenerate := by
    constructor
    · exact fun x e => dotProduct_eq_zero x e
    · exact fun x e => dotProduct_eq_zero x fun y => by rw [dotProduct_comm]; exact e y
  have sub : range A ≤ D.orthogonal (range A) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change A y ⬝ᵥ A x = 0
    conv => lhs; lhs; rw [exp y,map_sum]
    conv => lhs; rhs; rw [exp x,map_sum]
    rw [sum_dotProduct]
    apply sum_eq_zero
    intro i _
    rw [map_smul,smul_dotProduct,dotProduct_sum]
    simp [map_smul,dotProduct_smul,orth]
  have ai : Function.Injective A := by
    intro x y h
    apply inj
    funext i
    exact congrFun h i
  have eq : range A = D.orthogonal (range A) := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [BilinForm.finrank_orthogonal nd,finrank_range_of_inj ai,n,finrank_fin_fun]
  rw [eq]
  exact ⟨fun h _ ⟨u,e⟩ => e ▸ (show D (A u) w = 0 from h u),fun h t => h _ ⟨t,rfl⟩⟩

def Full (A : Code F L 12) (x : L) := ∀ i, A x i ≠ 0

lemma getMin (n : finrank F L = 6) (d : Distance A) (i j : Point) :
    ∃ x, x ≠ 0 ∧ #(supp (A x)) = 6 ∧ A x i = 0 ∧ A x j = 0 := by
  obtain ⟨T,sub,c⟩ := exists_superset_card_eq (s:=({i,j} : Finset Point)) (n:=5)
    (by have p := card_insert_le i ({j} : Finset Point); rw [card_singleton] at p; omega)
    (by rw [Fintype.card_fin]; decide)
  obtain ⟨_,⟨⟨x,nx,rfl,h⟩,s⟩,_⟩ := (witt n d).2 T c
  have t := card_compl_add_card (supp (A x))
  rw [Fintype.card_fin] at t
  unfold zeros at h
  exact ⟨x,nx,by omega,(memZ _ _).mp (s (sub (by simp))),(memZ _ _).mp (s (sub (by simp)))⟩

lemma mate (n : finrank F L = 6) (d : Distance A) {x : L} (h : #(supp (A x)) = 6) :
    ∃ y : L, (∀ i, A x i = 0 ↔ A y i ≠ 0) ∧ Full A (x+y) ∧ Full A (x-y) := by
  have ne := singular n d h
  rw [← ker_eq_bot] at ne
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have sub : supp (A y) ⊆ (supp (A x))ᶜ := by
    intro i hi
    have nz : A y i ≠ 0 := by simpa [supp] using hi
    exact mem_compl.mpr (fun m => nz (congrFun (mem_ker.mp hy) ⟨i,m⟩))
  have eq := eq_of_subset_of_card_le sub (by rw [card_compl,Fintype.card_fin,h]; have := d _ ny; omega)
  have pair (i) : A x i = 0 ↔ A y i ≠ 0 := by
    have u : i ∈ (supp (A x))ᶜ ↔ i ∈ supp (A y) := by rw [eq]
    simpa [supp] using u
  refine ⟨y,pair,fun i => ?_,fun i => ?_⟩ <;>
    by_cases g : A x i = 0
  · simp [g,(pair i).mp g]
  · have t : A y i = 0 := by by_contra a; exact g ((pair i).mpr a)
    simp [g,t]
  · simp [g,(pair i).mp g]
  · have t : A y i = 0 := by by_contra a; exact g ((pair i).mpr a)
    simp [g,t]

lemma notCover (n : finrank F L = 6) (d : Distance A) :
    ∃ u v, Full A u ∧ Full A v ∧ u ≠ v ∧ u ≠ -v ∧
      ∃ w, Full A w ∧ w ≠ u ∧ w ≠ -u ∧ w ≠ v ∧ w ≠ -v := by
  obtain ⟨x,nx,hx,_,_⟩ := getMin n d 0 0
  obtain ⟨y,p,fu,fv⟩ := mate n d hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(supp (A x)) by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(zeros (A x)) by
    rw [zeros,card_compl,Fintype.card_fin]; omega)
  have xi : A x i ≠ 0 := by simpa [supp] using hi
  have yi : A y i = 0 := by by_contra h; exact xi ((p i).mpr h)
  have xj := (memZ _ _).mp hj
  have yj := (p j).mp xj
  have twice : ∀ a : F, a ≠ 0 → a ≠ -a := by decide
  refine ⟨x+y,x-y,fu,fv,?_,?_,?_⟩
  · intro e
    have q := congrArg (fun z => A z j) e
    simp [xj] at q
    exact twice _ yj q
  · intro e
    have q := congrArg (fun z => A z i) e
    simp [yi] at q
    exact twice _ xi q
  · obtain ⟨z,nz',hz,zi,zj⟩ := getMin n d i j
    obtain ⟨t,_,u,v⟩ := mate n d hz
    let T := Submodule.span F {x} ⊔ Submodule.span F {y}
    have tx : x ∈ T := (show Submodule.span F {x} ≤ T from le_sup_left)
      (Submodule.subset_span (Set.mem_singleton _))
    have ty : y ∈ T := (show Submodule.span F {y} ≤ T from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
    have zt : z ∉ T := by
      intro m
      obtain ⟨_,ha,_,hb,rfl⟩ := Submodule.mem_sup.mp m
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
      simp [yi,xi] at zi
      simp [xj,yj] at zj
      simp [zi,zj] at nz'
    by_contra! bad
    have all (w) (fw : Full A w) : w ∈ T := by
      by_cases a : w = x+y
      · rw [a]; exact T.add_mem tx ty
      by_cases b : w = -(x+y)
      · rw [b]; exact T.neg_mem (T.add_mem tx ty)
      by_cases c : w = x-y
      · rw [c]; exact T.sub_mem tx ty
      rw [bad w fw a b c]
      exact T.neg_mem (T.sub_mem tx ty)
    have zz := T.add_mem (all _ u) (all _ v)
    rw [show z+t+(z-t) = (2 : F) • z by rw [two_smul]; abel] at zz
    exact zt ((Submodule.smul_mem_iff T (by decide : (2 : F) ≠ 0)).mp zz)

end FiniteFieldKneserRank.Ternary
