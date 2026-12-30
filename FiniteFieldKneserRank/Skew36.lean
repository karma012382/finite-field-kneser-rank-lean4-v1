import FiniteFieldKneserRank.Dual36
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
namespace FiniteFieldKneserRank.Ternary
open Codes
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
  {A B C : Code F L 12}

lemma twoL : (2 : L) ≠ 0 := by
  have f : (2 : F) ≠ 0 := by decide
  simpa only [map_ofNat] using (map_ne_zero (algebraMap F L)).mpr f

lemma neg_same (x : L) (h : x = -x) : x = 0 := by
  apply (mul_eq_zero.mp (show (2 : L)*x = 0 from by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left
  exact twoL

def Anti (Q : LinearMap.BilinForm F L) (z : L) :=
  ∀ x y, Q (z*x) y = - Q x (z*y)

lemma transfer {Q : LinearMap.BilinForm F L} {z : L} (h : Anti Q z)
    (m : ℕ) (x y : L) : Q (z^m*x) y = Q x ((-z)^m*y) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,h,ih,← map_neg,pow_succ,mul_neg,neg_mul,mul_assoc]

lemma skewPower {Q : LinearMap.BilinForm F L} {z : L} (h : Anti Q z)
    (m : ℕ) (odd : Odd m) : Anti Q (z^m) := by
  intro x y
  rw [transfer h,odd.neg_pow,neg_mul,map_neg]

lemma antiFrob [Finite L] (n : finrank F L = 6) {Q : LinearMap.BilinForm F L}
    (nzQ : ∃ x y, Q x y ≠ 0) {z : L} (sk : Anti Q z) : z^27 = -z := by
  let _ := Fintype.ofFinite L
  have _ : CharP L 3 := charP_of_injective_algebraMap (algebraMap F L).injective 3
  have ord : z^729 = z := by
    have e : Fintype.card L = 729 := by rw [Module.card_eq_pow_finrank (K:=F),n,ZMod.card]; rfl
    rw [← e,FiniteField.pow_card]
  let g := z^27+z
  have fg : g^27 = g := by
    have eq : (z^27+z)^27 = (z^27)^27 + z^27 := add_pow_char_pow _ _ 3 3
    unfold g
    rw [eq,← pow_mul,show 27*27=729 by decide,ord,add_comm]
  have sg : Anti Q g := by
    intro x y
    have b := skewPower sk 27 (by exact ⟨13,rfl⟩)
    unfold g
    rw [add_mul,add_mul,map_add,LinearMap.add_apply,map_add,b,sk]
    abel
  apply eq_neg_iff_add_eq_zero.mpr
  change g = 0
  by_contra ng
  have sq : (g^13)^2 = 1 := by
    apply mul_right_cancel₀ ng
    rw [← pow_mul,← pow_succ,show 13*2+1=27 by decide,fg,one_mul]
  obtain ⟨x,y,ne⟩ := nzQ
  have bad := skewPower sg 13 ⟨6,rfl⟩ x y
  have no : ∀ a : F, a ≠ 0 → a ≠ -a := by decide
  rcases sq_eq_one_iff.mp sq with e|e
  · rw [e,one_mul,one_mul] at bad
    exact no _ ne bad
  · rw [e,neg_one_mul,neg_one_mul,map_neg,LinearMap.neg_apply,map_neg,neg_neg] at bad
    exact no _ ne bad.symm

lemma Full.nonzero {u : L} (hu : Full A u) : u ≠ 0 := by
  rintro rfl
  exact hu 0 (by simp)

lemma Qnonzero (h : Hits A B) (self : ∀ w, (∀ t, B t ⬝ᵥ w = 0) ↔ w ∈ range B)
    {u v : L} (hu : Full A u) (hv : Full A v) (ne : u ≠ v) (op : u ≠ -v) :
    ∃ x y, (A u * B x) ⬝ᵥ (A v * B y) ≠ 0 := by
  by_contra! vanish
  obtain ⟨z,hz⟩ := (self (A u * A v * B 1)).mp (by
    intro x
    rw [← vanish x 1]
    apply sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring)
  have zz (i) : B z i = A u i * A v i * B 1 i := congrFun hz i
  have e₁ : z+1 = 0 := by
    by_contra e
    obtain ⟨i,a,b⟩ := h _ (sub_ne_zero.mpr ne) _ e
    rw [map_sub,Pi.sub_apply] at a
    rw [map_add,Pi.add_apply,zz] at b
    exact b ((show ∀ a b c : F, a ≠ 0 → b ≠ 0 → a-b ≠ 0 → a*b*c+c=0 by decide)
      _ _ _ (hu i) (hv i) a)
  have e₂ : z-1 = 0 := by
    by_contra e
    obtain ⟨i,a,b⟩ := h _ (show u+v ≠ 0 from fun t => op (eq_neg_iff_add_eq_zero.mpr t)) _ e
    rw [map_add,Pi.add_apply] at a
    rw [map_sub,Pi.sub_apply,zz] at b
    exact b ((show ∀ a b c : F, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a*b*c-c=0 by decide)
      _ _ _ (hu i) (hv i) a)
  rw [sub_eq_zero.mp e₂,one_add_one_eq_two] at e₁
  exact twoL e₁

end FiniteFieldKneserRank.Ternary
