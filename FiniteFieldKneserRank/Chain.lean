import FiniteFieldKneserRank.Product
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace FiniteFieldKneserRank.Codes
variable (k L : Type) [Field k] [Field L] [Algebra k L] [Finite L]
  [FiniteDimensional k L] [Fintype k]

def ranks : Set ℕ := {r | ∃ (A B : Code k L r) (C : Fin r → L), Decomp A B C}
def lengths (strong : Bool) : Set ℕ :=
  {r | ∃ A : Code k L r, Distance A ∧ Test A strong}
def distances : Set ℕ := {r | ∃ A : Code k L r, Distance A}

def mu := sInf (ranks k L)
def Lprime := sInf (lengths k L true)
def Lbasic := sInf (lengths k L false)
def N := sInf (distances k L)

lemma school : (ranks k L).Nonempty := by
  let n := finrank k L
  let b := finBasis k L
  let e := (Fintype.equivFin (Fin n × Fin n)).symm
  refine ⟨_,LinearMap.pi (fun i => b.coord (e i).1),LinearMap.pi (fun i => b.coord (e i).2),
    fun i => b (e i).1 * b (e i).2,?_⟩
  intro x y
  let g (p : Fin n × Fin n) := (b.repr x p.1 * b.repr y p.2) • (b p.1 * b p.2)
  change ∑ i, g (e i) = x*y
  rw [Fintype.sum_equiv e _ g (fun _ => rfl),Fintype.sum_prod_type]
  conv => rhs; lhs; rw [← b.sum_repr x]
  conv => rhs; rhs; rw [← b.sum_repr y]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [g,smul_mul_assoc,mul_smul_comm,mul_smul]
  exact smul_comm _ _ _

lemma lower : ranks k L ⊆ lengths k L true := by
  rintro r ⟨A,B,C,h⟩
  exact ⟨A,necessary h⟩

lemma forget : lengths k L true ⊆ lengths k L false := by
  rintro r ⟨A,d,h⟩
  exact ⟨A,d,fun J δ t ht nz X hx => ⟨(h J δ t ht nz X hx).1,by simp⟩⟩

lemma basic : lengths k L false ⊆ distances k L := by
  rintro r ⟨A,d,_⟩
  exact ⟨A,d⟩

/-- Each minimum is attained, for arbitrary finite field extensions. -/
theorem chain :
    Lprime k L ≤ mu k L ∧ Lbasic k L ≤ Lprime k L ∧ N k L ≤ Lbasic k L := by
  have a := Nat.sInf_mem (school k L)
  have b := Nat.sInf_mem (Set.Nonempty.mono (lower k L) (school k L))
  have c := Nat.sInf_mem (Set.Nonempty.mono (forget k L)
    (Set.Nonempty.mono (lower k L) (school k L)))
  exact ⟨Nat.sInf_le (lower k L a),Nat.sInf_le (forget k L b),Nat.sInf_le (basic k L c)⟩

end FiniteFieldKneserRank.Codes
