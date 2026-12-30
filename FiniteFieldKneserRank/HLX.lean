import FiniteFieldKneserRank.Kneser
noncomputable section
open Module LinearMap Finset
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
namespace FiniteFieldKneserRank.Kneser
open Common
variable {k L : Type} [Field k] [Field L] [Algebra k L]
  [Finite k] [Finite L] [FiniteDimensional k L]

def sat (H : IntermediateField k L) (U : Submodule k L) : Submodule k L :=
  (Submodule.span H (U : Set L)).restrictScalars k

lemma inc (H : IntermediateField k L) (U : Submodule k L) : U ≤ sat H U :=
  fun _ h => Submodule.subset_span h

lemma multiple (H : IntermediateField k L) (U : Submodule k L) :
    ∃ i, finrank k (sat H U) = i * finrank k H :=
  ⟨finrank H (Submodule.span H (U : Set L)),by
    rw [mul_comm,finrank_mul_finrank]; rfl⟩

lemma closure (U V : Submodule k L) :
    sat (stab (U*V)) U * sat (stab (U*V)) V = U * V := by
  let H := stab (U*V)
  refine le_antisymm (Submodule.mul_le.mpr ?_)
    (Submodule.mul_le.mpr (fun _ hx _ hy => Submodule.mul_mem_mul (inc H U hx) (inc H V hy)))
  intro x hx y hy
  change x ∈ Submodule.span H (U : Set L) at hx
  change y ∈ Submodule.span H (V : Set L) at hy
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact Submodule.mul_mem_mul ha hb
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact (U*V).add_mem hb hc
    | smul t b _ hb => rw [mul_smul_comm]; exact t.property _ hb
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact (U*V).add_mem ha hb
  | smul t a _ ha => rw [smul_mul_assoc]; exact t.property _ ha

lemma stabilized (U V : Submodule k L) (hv : 0 < finrank k V) :
    Nonempty (Stabilized (finrank k L) (finrank k U) (finrank k V) (finrank k (U*V))) := by
  let H := stab (U*V)
  obtain ⟨i,ei⟩ := multiple H U
  obtain ⟨j,ej⟩ := multiple H V
  have ru := Submodule.finrank_mono (inc H U)
  have rv := Submodule.finrank_mono (inc H V)
  have h := actual (sat H U) (sat H V) (hv.trans_le rv)
  rw [ei,ej,show sat H U * sat H V = U*V from closure _ _] at h
  exact ⟨⟨finrank k H,i,j,finrank_pos,⟨_,(finrank_mul_finrank k H L).symm⟩,
    ru.trans_eq ei,rv.trans_eq ej,h⟩⟩

theorem hlx : HLX k L := by
  intro U a v pa _ li
  let V := Submodule.span k (Set.range v)
  have e : finrank k V = a := (finrank_span_eq_card li).trans (Fintype.card_fin _)
  have eq : planeProduct k U v = U*V := by
    unfold planeProduct V
    conv => rhs; lhs; rw [← Submodule.span_eq U]
    rw [Submodule.span_mul_span]
    congr 1
    ext p
    constructor
    · rintro ⟨g,hg,i,rfl⟩; exact ⟨g,hg,v i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨g,hg,_,⟨i,rfl⟩,rfl⟩; exact ⟨g,hg,i,rfl⟩
  have st := stabilized U V (pa.trans_eq e.symm)
  rwa [e,← eq] at st

end FiniteFieldKneserRank.Kneser
