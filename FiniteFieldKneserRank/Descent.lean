import FiniteFieldKneserRank.Transform
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Finite.Extension
noncomputable section
open Module LinearMap Finset
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace FiniteFieldKneserRank.Kneser
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E] [Finite k] [Finite L] [Finite E]
  [FiniteDimensional k L] [FiniteDimensional L E] [FiniteDimensional k E]
  (K : IntermediateField k E)

def extend (A : Submodule k L) : Submodule K E :=
  Submodule.span K (algebraMap L E '' (A : Set L))

lemma emb {A : Submodule k L} {x : L} (hx : x ∈ A) : algebraMap L E x ∈ extend K A :=
  Submodule.subset_span ⟨x,hx,rfl⟩

lemma mult (A B : Submodule k L) : extend K A * extend K B ≤ extend K (A * B) := by
  rw [extend,extend,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  change algebraMap L E x * algebraMap L E y ∈ extend K (A * B)
  rw [← map_mul]
  exact emb _ (Submodule.mul_mem_mul hx hy)

lemma dim (dis : K.LinearDisjoint L) (A : Submodule k L) :
    finrank K (extend K A) = finrank k A := by
  let b := finBasis k A
  let f := IsScalarTower.toAlgHom k L E
  let g := f.toLinearMap.comp A.subtype
  let v := g ∘ b
  have li : LinearIndependent K v := dis.linearIndependent_right'
    (b.linearIndependent.map' A.subtype (ker_eq_bot.mpr A.injective_subtype))
  have eq : extend K A = Submodule.span K (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x,hx,rfl⟩
      change g ⟨x,hx⟩ ∈ (Submodule.span K (Set.range v)).restrictScalars k
      apply (show (⊤ : Submodule k A) ≤ Submodule.comap g
        ((Submodule.span K (Set.range v)).restrictScalars k) from ?_) (Submodule.mem_top (x:=⟨x,hx⟩))
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f:=v) i)
    · rintro _ ⟨i,rfl⟩
      exact emb _ (b i).property
  rw [eq, finrank_span_eq_card li, Fintype.card_fin]

lemma coeff {ι : Type} [Fintype ι] (u : Basis ι k K) (w : Basis ι L E)
    (hw : ∀ i, w i = (u i).val) (A : Submodule k L)
    {z : E} (hz : z ∈ extend K A) (i : ι) : w.coord i z ∈ A := by
  suffices ∀ t : K, w.coord i (t • z) ∈ A by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    intro t
    rw [Algebra.smul_def,mul_comm,← Algebra.smul_def,map_smul]
    have eq : algebraMap K E t = ∑ j, (algebraMap k L (u.repr t j)) • w j := by
      conv => lhs; rw [← u.sum_repr t]
      rw [map_sum]
      apply sum_congr rfl
      intro j _
      rw [hw,Algebra.smul_def,Algebra.smul_def,map_mul,
          ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
      rfl
    rw [eq,map_sum]
    simp [Basis.coord_apply,Finsupp.single_apply]
    exact A.smul_mem _ hy
  | zero => simp
  | add x y _ _ hx hy => intro t; rw [smul_add,map_add]; exact A.add_mem (hx _) (hy _)
  | smul a x _ hx => intro t; rw [← mul_smul]; exact hx _

/-- A generic vector, using the extra basis directions of K. -/
lemma generic (dis : K.LinearDisjoint L) (eq : finrank L E = finrank k K)
    (lg : finrank k L ≤ finrank k K) (B : Submodule k L) (hb : 0 < finrank k B) :
    ∃ b ∈ extend K B, b ≠ 0 ∧ ∀ (P : Submodule k L) (a : L),
      algebraMap L E a * b ∈ extend K P → ∀ y ∈ B, a*y ∈ P := by
  let u := finBasis k K
  have li := dis.linearIndependent_left u.linearIndependent
  let _ : NeZero (finrank k K) := ⟨finrank_pos.ne'⟩
  let w := Basis.mk li (li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,eq])).ge
  have hw (i) : w i = (u i).val := Basis.mk_apply _ _ _
  let v := finBasis k B
  let f := Fin.castLEEmb (B.finrank_le.trans lg)
  let b := ∑ i, (v i).val • w (f i)
  have coord (i) : w.coord (f i) b = (v i).val := by
    unfold b
    rw [map_sum,sum_eq_single i]
    · simp [Basis.coord_apply]
    · intro j _ ne
      simp [Basis.coord_apply,Ne.symm ne]
    · simp
  refine ⟨b,Submodule.sum_mem _ (fun i _ => ?_),?_,?_⟩
  · rw [hw,Algebra.smul_def,mul_comm]
    exact (extend K B).smul_mem (u (f i)) (emb _ (v i).property)
  · intro h
    have q := coord ⟨0,hb⟩
    rw [h,map_zero] at q
    exact v.ne_zero ⟨0,hb⟩ (Subtype.ext q.symm)
  · intro P a ha y hy
    rw [← Algebra.smul_def] at ha
    let g := (LinearMap.mul k L a).comp B.subtype
    have sub : ⊤ ≤ P.comap g := by
      rw [← v.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have c := coeff K u w hw P ha (f i)
      rw [map_smul,coord] at c
      exact c
    exact sub (Submodule.mem_top (x:=(⟨y,hy⟩ : B)))

end FiniteFieldKneserRank.Kneser
