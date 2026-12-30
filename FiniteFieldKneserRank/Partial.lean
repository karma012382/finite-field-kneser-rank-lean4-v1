import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace FiniteFieldKneserRank.Partial
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {r : ℕ} (A : V →ₗ[k] (Fin r → k))

def active (U : Submodule k V) : Finset (Fin r) :=
  univ.filter fun i => ∃ x ∈ U, A x i ≠ 0

lemma remove (U : Submodule k V) {i : Fin r} {x : V} (hx : x ∈ U) (e : A x i ≠ 0) :
    finrank k (U ⊓ ker ((proj i).comp A) : Submodule k V) + 1 = finrank k U ∧
    #(active A (U ⊓ ker ((proj i).comp A))) < #(active A U) := by
  let f : V →ₗ[k] k := (proj i).comp A
  have lt : U ⊓ ker f < U := lt_of_le_not_ge inf_le_left (fun h => e (h hx).2)
  have r1 := Submodule.finrank_lt_finrank_of_lt lt
  have m := U.finrank_sup_add_finrank_inf_eq (ker f)
  have j := (U ⊔ ker f).finrank_le
  have a := f.finrank_range_add_finrank_ker
  have b := (range f).finrank_le
  rw [finrank_self] at b
  refine ⟨show finrank k (U ⊓ ker f : Submodule k V) + 1 = finrank k U by omega,?_⟩
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨_,y,hy,g⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,y,hy.1,g⟩
  · intro sub
    have z := sub (show i ∈ active A U from mem_filter.mpr ⟨mem_univ _,x,hx,e⟩)
    obtain ⟨_,y,hy,g⟩ := mem_filter.mp z
    exact g hy.2

/-- Shorten while avoiding an arbitrary exceptional subspace. -/
theorem shorten (P : Submodule k V) (inj : Function.Injective A) (s : ℕ)
    (U : Submodule k V) (room : finrank k (U ⊓ P : Submodule k V) + s ≤ finrank k U) :
    ∃ W : Submodule k V, finrank k W = s ∧ W ⊓ P = ⊥ ∧
      #(active A W) + finrank k U ≤ #(active A U) + s := by
  by_cases eq : finrank k U = s
  · exact ⟨U,eq,Submodule.finrank_eq_zero.mp (by omega),by omega⟩
  have choose : ∃ x ∈ U, x ≠ 0 ∧ (U ⊓ P ≠ ⊥ → x ∈ P) := by
    by_cases hp : U ⊓ P = ⊥
    · have ne : U ≠ ⊥ := fun h => by have := Submodule.finrank_eq_zero.mpr h; omega
      obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      exact ⟨x,hx,nx,fun h => (h hp).elim⟩
    · obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
      exact ⟨x,hx.1,nx,fun _ => hx.2⟩
  obtain ⟨x,hx,nx,priority⟩ := choose
  have ne : A x ≠ 0 := fun e => nx (inj (e.trans (map_zero A).symm))
  obtain ⟨i,g⟩ := Function.ne_iff.mp ne
  have h : A x i ≠ 0 := g
  let Y := U ⊓ ker ((proj i).comp A)
  have a : finrank k Y + 1 = finrank k U := (remove A U hx h).1
  have b : #(active A Y) < #(active A U) := (remove A U hx h).2
  have le : Y ⊓ P ≤ U ⊓ P := inf_le_inf_right _ inf_le_left
  have room' : finrank k (Y ⊓ P : Submodule k V) + s ≤ finrank k Y := by
    by_cases hp : U ⊓ P = ⊥
    · have e := Submodule.finrank_eq_zero.mpr (bot_unique (le.trans_eq hp))
      omega
    · have smaller : Y ⊓ P < U ⊓ P :=
        lt_of_le_not_ge le (fun k' => h (k' (show x ∈ U ⊓ P from ⟨hx,priority hp⟩)).1.2)
      have := Submodule.finrank_lt_finrank_of_lt smaller
      omega
  obtain ⟨W,dim,ex,cost⟩ := shorten P inj s Y room'
  exact ⟨W,dim,ex,by omega⟩
termination_by finrank k U
decreasing_by exact Nat.lt_of_succ_le a.le

lemma select (P : Submodule k V) (inj : Function.Injective A) {s : ℕ}
    (room : finrank k P + s ≤ finrank k V) :
    ∃ W : Submodule k V, finrank k W = s ∧ W ⊓ P = ⊥ ∧ #(active A W) + finrank k V ≤ r + s := by
  obtain ⟨W,dim,ex,cost⟩ := shorten A P inj s ⊤ (by rw [top_inf_eq,finrank_top]; exact room)
  rw [finrank_top] at cost
  have c := card_le_univ (active A ⊤)
  rw [Fintype.card_fin] at c
  exact ⟨W,dim,ex,by omega⟩

def wt (v : Fin r → k) := #(univ.filter fun i => v i ≠ 0)
lemma mass {W : Submodule k V} {x : V} (hx : x ∈ W) :
    wt (A x) ≤ #(active A W) := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp hi).2⟩

lemma away {P W : Submodule k V} (hp : W ⊓ P = ⊥) {x} (h : x ∈ W) (nx : x ≠ 0) :
    x ∉ P := fun a => nx (show x ∈ (⊥ : Submodule k V) from hp ▸ (show x ∈ W ⊓ P from ⟨h,a⟩))

theorem one (P : Submodule k V) (inj : Function.Injective A)
    (room : finrank k P + 1 ≤ finrank k V)
    (dist : ∀ x ∉ P, finrank k V ≤ wt (A x)) :
    2 * finrank k V ≤ r+1 := by
  obtain ⟨W,e,h,c⟩ := select A P inj room
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ from fun t => by have := Submodule.finrank_eq_zero.mpr t; omega)
  have v := (dist x (away h hx nx)).trans (mass A hx)
  omega

theorem average [Fintype k] [Finite V] (P : Submodule k V) (inj : Function.Injective A)
    {s : ℕ} (room : finrank k P + s ≤ finrank k V)
    (dist : ∀ x ∉ P, finrank k V ≤ wt (A x)) :
    (Fintype.card k ^ s - 1) * finrank k V ≤
      (r + s - finrank k V) * (Fintype.card k ^ s - Fintype.card k ^ (s-1)) := by
  obtain ⟨W,dim,h,c⟩ := select A P inj room
  let _ := Fintype.ofFinite W
  let q := Fintype.card k
  have cardW : Fintype.card W = q ^ s := by rw [Module.card_eq_pow_finrank (K:=k),dim]
  let X := (univ : Finset W).erase 0
  have size : #X = q^s - 1 := by rw [card_erase_of_mem (mem_univ _),card_univ,cardW]
  let t (x : W) (i : Fin r) : ℕ := if A x.val i ≠ 0 then 1 else 0
  have row (x) (hx : x ∈ X) : finrank k V ≤ ∑ i ∈ active A W, t x i := by
    have nx : x.val ≠ 0 := fun e => (mem_erase.mp hx).1 (Subtype.ext e)
    apply le_trans (dist _ (away h x.property nx))
    unfold t
    rw [sum_boole,Nat.cast_id]
    apply card_le_card
    intro i hi
    have b := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x.val,x.property,b⟩,b⟩
  have col (i) : ∑ x ∈ X, t x i ≤ q^s - q^(s-1) := by
    let f : W →ₗ[k] k := ((proj i).comp A).comp W.subtype
    let Z := univ.filter (fun x : W => f x = 0)
    let _ := Fintype.ofFinite (ker f)
    let g : ker f → Z := fun x => ⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
    have ginj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun t : ↥Z => t.val) e)
    have low := Fintype.card_le_of_injective g ginj
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=k)] at low
    have d := f.finrank_range_add_finrank_ker
    have b := (range f).finrank_le
    rw [finrank_self] at b
    have bound : q^(s-1) ≤ #Z :=
      (Nat.pow_le_pow_right Fintype.card_pos (show s-1 ≤ finrank k (ker f) by omega)).trans low
    unfold t
    rw [sum_boole,Nat.cast_id]
    have sub : X.filter (fun x => A x.val i ≠ 0) ⊆ univ.filter (fun x : W => ¬ f x = 0) :=
      fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    have sum := card_filter_add_card_filter_not (s:=univ) (fun x : W => f x = 0)
    rw [card_univ,cardW] at sum
    apply (card_le_card sub).trans
    unfold Z at bound
    omega
  calc
    _ = ∑ _x ∈ X, finrank k V := by rw [sum_const,smul_eq_mul,size]
    _ ≤ ∑ x ∈ X, ∑ i ∈ active A W, t x i := sum_le_sum row
    _ = ∑ i ∈ active A W, ∑ x ∈ X, t x i := sum_comm
    _ ≤ ∑ _i ∈ active A W, (q^s - q^(s-1)) := sum_le_sum (fun i _ => col i)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem binary [Fintype k] [Finite V] (q : Fintype.card k = 2) (P : Submodule k V)
    (inj : Function.Injective A) (room : finrank k P + 2 ≤ finrank k V)
    (dist : ∀ x ∉ P, finrank k V ≤ wt (A x)) :
    5 * finrank k V ≤ 2*r + 4 := by
  have v := average A P inj room dist
  rw [q] at v
  have f := finrank_le_finrank_of_injective (f:=A) inj
  rw [finrank_pi,Fintype.card_fin] at f
  omega

section
variable {R : Type} [Ring R] [Algebra k R] [FiniteDimensional k R] [Finite R] [Fintype k]
    {a b : R →ₗ[k] (Fin r → k)} {c : Fin r → R}

theorem algebraCost (q : Fintype.card k = 2) (P : Submodule k R)
    (units : ∀ x ∉ P, IsUnit x)
    (mul : ∀ x y, ∑ i, (a x i * b y i) • c i = x*y) :
    (finrank k P + 1 ≤ finrank k R → 2 * finrank k R ≤ r+1) ∧
    (finrank k P + 2 ≤ finrank k R → 5 * finrank k R ≤ 2*r+4) := by
  have inj : Function.Injective a := by
    intro x y h
    have e := mul x 1
    rw [h,mul y 1,mul_one,mul_one] at e
    exact e.symm
  have dist (x : R) (nx : x ∉ P) : finrank k R ≤ wt (a x) := by
    let S := univ.filter fun i => a x i ≠ 0
    let g : R →ₗ[k] (S → k) := LinearMap.pi fun i => (proj i.val).comp b
    have gi : Function.Injective g := by
      intro u v e
      apply (units x nx).mul_right_inj.mp
      rw [← mul,← mul x v]
      apply sum_congr rfl
      intro i _
      by_cases z : a x i = 0
      · simp [z]
      · have h : b u i = b v i := congrFun e ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩
        rw [h]
    have l := finrank_le_finrank_of_injective gi
    rw [finrank_pi,Fintype.card_coe] at l
    exact l
  exact ⟨fun h => one a P inj h dist,fun h => binary a q P inj h dist⟩
end

end FiniteFieldKneserRank.Partial
