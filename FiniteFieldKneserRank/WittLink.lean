import FiniteFieldKneserRank.Chain
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
namespace FiniteFieldKneserRank.Ternary
open Codes
abbrev F := ZMod 3
abbrev Point := Fin 12
abbrev Family := Set (Finset Point)
def Witt (D : Family) : Prop :=
  (∀ S ∈ D, #S = 6) ∧ ∀ T : Finset Point, #T = 5 → ∃! S, S ∈ D ∧ T ⊆ S
def Packing : Prop :=
  ∀ D E G : Family, Witt D → Witt E → Witt G →
    Disjoint D E → Disjoint E G → Disjoint G D → False

variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
  {A B : Code F L 12}

def Hits (A B : Code F L 12) := ∀ x : L, x ≠ 0 → ∀ y : L, y ≠ 0 →
  ∃ i, A x i ≠ 0 ∧ B y i ≠ 0

lemma proj_inj (p : Hits A B) {x} (nx : x ≠ 0) :
    Function.Injective (part (supp (A x)) B) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro y e
  by_contra ny
  obtain ⟨i,hi,hj⟩ := p x nx y ny
  have m : i ∈ supp (A x) := by simp [supp,hi]
  exact hj (congrFun e ⟨i,m⟩)

lemma dist (p : Hits A B) : Distance A := by
  intro x nx
  have q := LinearMap.finrank_le_finrank_of_injective (proj_inj p nx)
  rwa [finrank_pi,Fintype.card_coe] at q

def zeros (w : Word F 12) := (supp w)ᶜ
lemma memZ (w : Word F 12) (i) : i ∈ zeros w ↔ w i = 0 := by simp [zeros,supp]
def design (A : Code F L 12) : Family :=
  {S | ∃ x, x ≠ 0 ∧ S = zeros (A x) ∧ #S = 6}

def nz (a : F) : ℕ := if a ≠ 0 then 1 else 0
lemma count (w : Word F 12) : #(supp w) = ∑ i, nz (w i) := by
  unfold nz
  rw [sum_boole, Nat.cast_id]
  simp [supp]
lemma four : ∀ a b : F, nz a + nz b + nz (a+b) + nz (a-b) ≤ 3 := by decide

lemma pencil (n : finrank F L = 6) (d : Distance A) {x y : L}
    (_nx : x ≠ 0) (ind : y ∉ Submodule.span F {x}) {T : Finset Point}
    (hx : T ⊆ zeros (A x)) (hy : T ⊆ zeros (A y)) :
    #(supp (A x)) + 18 ≤ 3 * (12-#T) := by
  have ny : y ≠ 0 := by rintro rfl; exact ind (Submodule.zero_mem _)
  have plus : x + y ≠ 0 := by
    intro h
    exact ind (Submodule.mem_span_singleton.mpr ⟨-1,by rw [neg_one_smul]; exact (eq_neg_of_add_eq_zero_right h).symm⟩)
  have minus : x - y ≠ 0 := fun h => ind (Submodule.mem_span_singleton.mpr
    ⟨1,by rw [one_smul]; exact sub_eq_zero.mp h⟩)
  have w := d _ ny
  have u := d _ plus
  have v := d _ minus
  have all : #(supp (A x)) + #(supp (A y)) + #(supp (A (x+y))) + #(supp (A (x-y))) ≤
      3 * (12-#T) := by
    simp only [count,map_add,map_sub,Pi.add_apply,Pi.sub_apply,← sum_add_distrib]
    calc
      _ ≤ ∑ i : Point, if i ∈ T then 0 else 3 := by
        apply sum_le_sum
        intro i _
        split
        · rename_i h
          simp [(memZ _ i).mp (hx h),(memZ _ i).mp (hy h),nz]
        · exact four _ _
      _ = _ := by
        rw [sum_ite,sum_const_zero,zero_add,sum_const,smul_eq_mul]
        have e : univ.filter (fun i : Point => i ∉ T) = Tᶜ := by ext; simp
        rw [e,card_compl,Fintype.card_fin,mul_comm]
  omega

lemma dimZeros (n : finrank F L = 6) (A : Code F L 12) (T : Finset Point) :
    6 ≤ #T + finrank F (ker (part T A)) := by
  have q := (part T A).finrank_range_add_finrank_ker
  have r := (range (part T A)).finrank_le
  rw [finrank_pi,Fintype.card_coe] at r
  omega

lemma small (n : finrank F L = 6) (d : Distance A) {x} (nx : x ≠ 0)
    (hw : #(supp (A x)) ≤ 8) : #(supp (A x)) = 6 := by
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 4 ≤ #(zeros (A x)) by
    rw [zeros,card_compl,Fintype.card_fin]; omega)
  have notle : ¬ker (part T A) ≤ Submodule.span F {x} := by
    intro h
    have p := Submodule.finrank_mono h
    rw [finrank_span_singleton nx] at p
    have := dimZeros n A T
    omega
  obtain ⟨y,hy,ind⟩ := Set.not_subset.mp (show ¬(ker (part T A) : Set L) ⊆ _ from notle)
  have b := pencil n d nx ind sub (fun i hi =>
    (memZ _ i).mpr (congrFun (mem_ker.mp hy) ⟨i,hi⟩))
  have := d _ nx
  omega

theorem witt (n : finrank F L = 6) (d : Distance A) : Witt (design A) := by
  refine ⟨fun _ ⟨_,_,_,c⟩ => c,?_⟩
  intro T sz
  have q := dimZeros n A T
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show ker (part T A) ≠ ⊥ by
    intro e; have := Submodule.finrank_eq_zero.mpr e; omega)
  have sub : T ⊆ zeros (A x) := fun i hi => (memZ _ i).mpr (congrFun (mem_ker.mp hx) ⟨i,hi⟩)
  have w := card_le_card sub
  rw [zeros,card_compl,Fintype.card_fin] at w
  have s : #(zeros (A x)) = 6 := by
    rw [zeros,card_compl,Fintype.card_fin,small n d nx (by omega)]
  refine ⟨_,⟨⟨x,nx,rfl,s⟩,sub⟩,?_⟩
  rintro _ ⟨⟨y,ny,rfl,_⟩,sy⟩
  have dep : y ∈ Submodule.span F {x} := by
    by_contra h
    have := pencil n d nx h sub sy
    have := d _ nx
    omega
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp dep
  have ha : a ≠ 0 := by intro e; simp [e] at ny
  ext i
  simp [memZ,map_smul,ha]
end FiniteFieldKneserRank.Ternary
