import FiniteFieldKneserRank.Descent
noncomputable section
open Module LinearMap Finset
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
namespace FiniteFieldKneserRank.Kneser
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E] [Finite k] [Finite L] [Finite E]
  [FiniteDimensional k L] [FiniteDimensional L E] [FiniteDimensional k E]
  (K : IntermediateField k E)

lemma field_down (H : IntermediateField K E) (eq : finrank K E = finrank k L) :
    ∃ D : IntermediateField k L, finrank k D = finrank K H ∧
      ∀ x ∈ D, algebraMap L E x ∈ H := by
  let p := ringChar k
  let _ : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (CharP.ringChar_ne_zero_of_finite k)⟩
  let d := finrank K H
  let _ : NeZero d := ⟨finrank_pos.ne'⟩
  let F := FiniteField.Extension k p d
  have fd : finrank k F = d := FiniteField.finrank_extension k p d
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (show finrank k F ∣ finrank k L by
    rw [fd,← eq,← finrank_mul_finrank K H E]; exact dvd_mul_right _ _)
  let G := H.restrictScalars k
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (show finrank k F ∣ finrank k G by
    rw [fd]
    change d ∣ finrank k H
    rw [← finrank_mul_finrank k K H]; exact dvd_mul_left _ _)
  let _ : Algebra F G := j.toAlgebra
  have _ : IsScalarTower k F G := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let _ : Algebra F E := ((IsScalarTower.toAlgHom k G E).comp j).toAlgebra
  have _ : IsScalarTower k F E :=
    IsScalarTower.of_algebraMap_eq' ((IsScalarTower.toAlgHom k G E).comp j).comp_algebraMap.symm
  refine ⟨i.fieldRange,i.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans fd,?_⟩
  rintro _ ⟨x,rfl⟩
  let g := (IsScalarTower.toAlgHom k L E).comp i
  obtain ⟨σ,hσ⟩ := (Normal.algHomEquivAut k E F).symm.surjective g
  change g x ∈ G
  rw [← hσ,Normal.algHomEquivAut_symm_apply]
  exact (j (σ x)).property

lemma large_base (A B : Submodule k L) (hb : 0 < finrank k B)
    (dis : K.LinearDisjoint L) (eq : finrank L E = finrank k K) (lg : finrank k L ≤ finrank k K) :
    finrank k A + finrank k B ≤ finrank k (A * B) + finrank k (stab (A * B)) := by
  have deg : finrank K E = finrank k L := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank k K from finrank_pos)
    rw [finrank_mul_finrank, ← finrank_mul_finrank k L E,eq,mul_comm]
  obtain ⟨b,mem,nz,test⟩ := generic K dis eq lg B hb
  obtain ⟨H,bd,fix⟩ := seed _ _ _ (mult K A B) mem nz
  rw [dim K dis,dim K dis,dim K dis] at bd
  obtain ⟨D,de,inside⟩ := field_down K H deg
  have sub : D.toSubalgebra.toSubmodule ≤ (stab (A*B)).toSubalgebra.toSubmodule := by
    intro z hz w hw
    refine Submodule.mul_induction_on (C := fun t => z * t ∈ A*B) hw ?_ ?_
    · intro a ha y hy
      rw [← mul_assoc]
      apply test _ (z*a) _ y hy
      rw [map_mul]
      exact fix _ (inside z hz) _ (emb K ha)
    · intro x y hx hy; rw [mul_add]; exact (A*B).add_mem hx hy
  rw [← de] at bd
  exact bd.trans (Nat.add_le_add_left (Submodule.finrank_mono sub) _)

/-- Hou–Leung–Xiang with the multiplier field of the product itself. -/
theorem actual (A B : Submodule k L) (hb : 0 < finrank k B) :
    finrank k A + finrank k B ≤ finrank k (A * B) + finrank k (stab (A * B)) := by
  let p := ringChar k
  let _ : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (CharP.ringChar_ne_zero_of_finite k)⟩
  let n := finrank k L
  have pn : 0 < n := finrank_pos
  let _ : NeZero (n*(n+1)) := ⟨by positivity⟩
  let M := FiniteField.Extension k p (n*(n+1))
  have m : finrank k M = n*(n+1) := FiniteField.finrank_extension _ _ _
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show finrank k L ∣ finrank k M by rw [m]; exact dvd_mul_right _ _)
  let _ : Algebra L M := f.toAlgebra
  have _ : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have _ : FiniteDimensional L M := Module.Finite.of_finite
  obtain ⟨g⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show finrank k (FiniteField.Extension k p (n+1)) ∣ finrank k M by
      rw [m,FiniteField.finrank_extension]; exact dvd_mul_left _ _)
  have r : finrank k g.fieldRange = n+1 :=
    g.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans (FiniteField.finrank_extension _ _ _)
  apply large_base g.fieldRange A B hb
  · apply IntermediateField.LinearDisjoint.of_finrank_coprime
    rw [r]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  · rw [r]
    exact Nat.eq_of_mul_eq_mul_left pn ((finrank_mul_finrank k L M).trans m)
  · rw [r]; exact Nat.le_succ n

end FiniteFieldKneserRank.Kneser
