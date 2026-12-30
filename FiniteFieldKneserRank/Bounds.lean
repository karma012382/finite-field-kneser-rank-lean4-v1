import FiniteFieldKneserRank.HLX
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
namespace FiniteFieldKneserRank.Bounds
open Common
variable {k L J : Type} [Field k] [Field L] [Algebra k L] [Finite L]
  [FiniteDimensional k L] [AddCommGroup J] [Module k J] [FiniteDimensional k J]
  [Fintype k] [Fintype J]

lemma mono {n u v x y : ℕ} (ux : u ≤ x) (vy : v ≤ y) : width n u v ≤ width n x y := by
  unfold width
  split
  · apply le_inf'
    intro e he
    apply le_trans (inf'_le _ he)
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.add_le_add
      (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right ux _) _))
      (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right vy _) _))) _)
  · exact le_rfl

def ball (k J : Type) [Field k] [AddCommGroup J] [Module k J]
    [Fintype J] (h : ℕ) : Finset (J →ₗ[k] J) :=
  let _ := Fintype.ofInjective (fun f : J →ₗ[k] J => (f : J → J)) DFunLike.coe_injective
  univ.filter fun f => finrank k (range (LinearMap.id - f)) ≤ h

def Old (k J : Type) [Field k] [AddCommGroup J] [Module k J] [Fintype k] [Fintype J]
    (n d m : ℕ) : Prop :=
  m ≤ #(ball k J (finrank k J - d)) * Fintype.card k ^ (n - width n d d)

def New (k : Type) [Field k] [Fintype k] (n t d m : ℕ) : Prop :=
  ∀ a, 0 < a → a ≤ d →
    m * fall (Fintype.card k) d a ≤ fall (Fintype.card k) t a *
      Fintype.card k ^ (n - width n d a)

def probe (b : L →ₗ[k] J) (c : J →ₗ[k] L) : L →ₗ[k] (J →ₗ[k] J) :=
  (b.compRight k).comp ((c.lcomp k L).comp (LinearMap.mul k L))

lemma traceProd (b : L →ₗ[k] J) (c : J →ₗ[k] L) (U : Submodule k L)
    (hb : ∀ z, b z = 0 ↔ ∀ p ∈ U, Algebra.trace k L (p*z) = 0) (z : L) :
    probe b c z = 0 ↔ ∀ p ∈ U * range c, Algebra.trace k L (p*z) = 0 := by
  constructor
  · intro e p hp
    refine Submodule.mul_induction_on (C:=fun a => Algebra.trace k L (a*z) = 0) hp ?_ ?_
    · rintro a ha _ ⟨y,rfl⟩
      rw [show a*c y*z = a*(z*c y) by ring]
      exact (hb _).mp (DFunLike.congr_fun e y) _ ha
    · intro x y hx hy; rw [add_mul,map_add,hx,hy,add_zero]
  · intro h
    apply LinearMap.ext
    intro y
    apply (hb (z*c y)).mpr
    intro p hp
    rw [show p*(z*c y) = p*c y*z by ring]
    exact h _ (Submodule.mul_mem_mul hp ⟨y,rfl⟩)

theorem both (X : Finset L) (b : L →ₗ[k] J) (c : J →ₗ[k] L)
    {d : ℕ} (pd : 0 < d) (dj : d ≤ finrank k J) (nx : ∀ x ∈ X, x ≠ 0)
    (defect : ∀ x ∈ X, finrank k (range (LinearMap.id - block b c x⁻¹)) + d ≤ finrank k J) :
    Old k J (finrank k L) d #X ∧ New k (finrank k L) (finrank k J) d #X := by
  by_cases hx : X.Nonempty
  · obtain ⟨y,hy⟩ := hx
    let U := (Algebra.traceForm k L).orthogonal (ker b)
    have hb (z : L) : b z = 0 ↔ ∀ p ∈ U, Algebra.trace k L (p*z) = 0 := by
      change z ∈ ker b ↔ z ∈ (Algebra.traceForm k L).orthogonal U
      rw [show (Algebra.traceForm k L).orthogonal U = ker b from
        BilinForm.orthogonal_orthogonal (traceForm_nondegenerate k L)
          (Algebra.traceForm_isSymm k).isRefl _]
    let g := (LinearMap.mul k L y⁻¹).comp c
    have h := fixedRank b g (finrank k J-d) (Nat.le_sub_of_add_le (defect y hy))
    have rg : finrank k (range g) ≤ finrank k (range c) := by
      have sub : range g ≤ range ((LinearMap.mul k L y⁻¹).comp (range c).subtype) := by
        rintro _ ⟨v,rfl⟩
        exact ⟨⟨c v,⟨v,rfl⟩⟩,rfl⟩
      exact (Submodule.finrank_mono sub).trans (finrank_range_le _)
    have tr := (rankTrace b U hb).2
    have du : d ≤ finrank k U := by omega
    have dc : d ≤ finrank k (range c) := by omega
    constructor
    · obtain ⟨st⟩ := Kneser.stabilized U (range c) (pd.trans_le dc)
      have p := compatibility X (probe b c) _ (traceProd b c U hb) _ _ st
        (ball k J (finrank k J - d)) (fun x xx =>
          ⟨nx x xx, by
            let _ := Fintype.ofInjective (fun f : J →ₗ[k] J => (f : J → J)) DFunLike.coe_injective
            unfold ball
            exact mem_filter.mpr ⟨mem_univ _,Nat.le_sub_of_add_le (defect x xx)⟩⟩)
      exact p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos
        (Nat.sub_le_sub_left (mono du dc) _)))
    · intro a pa ad
      have p := frameBound X b c U hb Kneser.hlx (pd.trans_le du) pa ad dj nx defect
      exact p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos
        (Nat.sub_le_sub_left (mono du (le_refl a)) _)))
  · simp [not_nonempty_iff_eq_empty.mp hx, Old, New]

end FiniteFieldKneserRank.Bounds
