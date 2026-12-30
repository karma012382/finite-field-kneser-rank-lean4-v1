import FiniteFieldKneserRank.Skew36
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
namespace FiniteFieldKneserRank.Ternary
open Codes
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [Finite L]
  {A B C : Code F L 12}

def mix (a : Word F 12) (B : Code F L 12) : Code F L 12 :=
  (LinearMap.mul F (Word F 12) a).comp B

lemma square (a : Word F 12) (ha : ∀ i, a i ≠ 0) (x y : Word F 12) :
    (a*x) ⬝ᵥ (a*y) = x ⬝ᵥ y := by
  apply sum_congr rfl
  intro i _
  exact (show ∀ u v w : F, u ≠ 0 → u*v*(u*w)=v*w by decide) _ _ _ (ha i)

lemma ratio (n : finrank F L = 6) (p : Hits A B)
    (db : ∀ w, (∀ t, B t ⬝ᵥ w = 0) ↔ w ∈ range B)
    (dc : ∀ w, (∀ t, C t ⬝ᵥ w = 0) ↔ w ∈ range C)
    (eq : ∀ x y z, (A x * B y) ⬝ᵥ C z = Algebra.trace F L (x*y*z))
    {u v : L} (hu : Full A u) (hv : Full A v) (ne : u ≠ v) (op : u ≠ -v) :
    (v/u)^27 = -(v/u) := by
  let β := v/u
  let Q : LinearMap.BilinForm F L := (dotProductBilin F F).compl₁₂ (mix (A u) B) (mix (A v) B)
  have e (x) : A u * B (β*x) - A v * B x ∈ range C := by
    apply (dc _).mp
    intro z
    rw [dotProduct_comm,sub_dotProduct,eq,eq,← mul_assoc u,
      show u*β = v from mul_div_cancel₀ v hu.nonzero, sub_self]
  have self (x y) : B x ⬝ᵥ B y = 0 := (db _).mpr ⟨y,rfl⟩ x
  apply antiFrob (Q:=Q) n (Qnonzero p db hu hv ne op)
  intro x y
  have t := (dc _).mpr (e y)
  obtain ⟨a,ha⟩ := e x
  have f := t a
  rw [ha,sub_dotProduct,dotProduct_sub,dotProduct_sub,square _ hu,square _ hv,self,self,
    dotProduct_comm (A v * B x),sub_zero,zero_sub,sub_eq_zero] at f
  have sym : (A u * B (β*y)) ⬝ᵥ (A v * B x) = (A u * B x) ⬝ᵥ (A v * B (β*y)) := by
    apply sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  rw [sym] at f
  exact neg_eq_iff_eq_neg.mp f

lemma impossible (n : finrank F L = 6) (p : Hits A B) (q : Hits B C) (s : Hits C A)
    (eq : ∀ x y z, (A x * B y) ⬝ᵥ C z = Algebra.trace F L (x*y*z)) : False := by
  obtain ⟨a,na,sa,_,_⟩ := getMin n (dist p) 0 0
  have ac : Hits A C := by
    intro x nx z nz'
    obtain ⟨i,g,h⟩ := s z nz' x nx
    exact ⟨i,h,g⟩
  have db := dual n (dist q) _ sa (proj_inj p na)
  have dc := dual n (dist s) _ sa (proj_inj ac na)
  obtain ⟨u,v,hu,hv,uv,uv',w,hw,wu,wu',wv,wv'⟩ := notCover n (dist p)
  have b := ratio n p db dc eq hu hv uv uv'
  have c := ratio n p db dc eq hw hu wu wu'
  have d := ratio n p db dc eq hw hv wv wv'
  have f : (v/w)^27 = v/w := by
    calc
      _ = (v/u * (u/w))^27 := by rw [div_mul_div_cancel₀ hu.nonzero]
      _ = v/w := by rw [mul_pow,b,c,neg_mul_neg,div_mul_div_cancel₀ hu.nonzero]
  exact div_ne_zero hv.nonzero hw.nonzero (neg_same _ (f.symm.trans d))

theorem direct13 (n : finrank F L = 6) {r : ℕ}
    {U V : Code F L r} {c : Fin r → L} (mul : Decomp U V c) : 13 ≤ r := by
  by_contra! h
  have hr : r ≤ 12 := by omega
  let W : Code F L r := LinearMap.pi fun i => (Algebra.traceForm F L) (c i)
  have eq (x y z : L) : ∑ i, U x i * V y i * W z i = Algebra.trace F L (x*y*z) := by
    rw [← mul x y,sum_mul,map_sum]
    exact sum_congr rfl (fun i _ => by rw [smul_mul_assoc,map_smul]; rfl)
  suffices h : Hits (pad U) (pad V) ∧ Hits (pad V) (pad W) ∧ Hits (pad W) (pad U) by
    have er : r = 12 := by
      by_contra lt
      obtain ⟨_,_,s,_,_⟩ := getMin n (dist h.1) 0 0
      obtain ⟨_,_,fu,_⟩ := mate n (dist h.1) s
      exact fu ⟨r, by omega⟩ (by simp [pad])
    subst r
    have ep (A : Code F L 12) : pad A = A := by
      apply LinearMap.ext
      intro x
      funext i
      simp [pad]
    rw [ep,ep,ep] at h
    exact impossible n h.1 h.2.1 h.2.2 eq
  refine ⟨lift_hits hr U V ?_,lift_hits hr V W ?_,lift_hits hr W U ?_⟩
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

theorem mu36_direct (n : finrank F L = 6) : 13 ≤ mu F L := by
  obtain ⟨_,_,_,h⟩ := Nat.sInf_mem (school F L)
  exact direct13 n h
end FiniteFieldKneserRank.Ternary
