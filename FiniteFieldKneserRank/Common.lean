import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace FiniteFieldKneserRank.Common
variable {k L Y M J : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [Finite L]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup J] [Module k J] [FiniteDimensional k J]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

lemma splitDefect (b : L →ₗ[k] M) (c : M →ₗ[k] L)
    (cb : ∀ x, c (b x) = x) :
    finrank k (range (LinearMap.id - b.comp c)) + finrank k L = finrank k M := by
  have eq : range (LinearMap.id - b.comp c) = ker c := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      simp [cb]
    · intro x hx
      exact ⟨x,by simp [mem_ker.mp hx]⟩
  have sr := c.finrank_range_add_finrank_ker
  rw [eq,add_comm]
  rw [range_eq_top.mpr (show Function.Surjective c from fun x => ⟨b x,cb x⟩),
    finrank_top] at sr
  exact sr

lemma compress (b : L →ₗ[k] M) (c : M →ₗ[k] L)
    (cb : ∀ x, c (b x) = x) (i : J →ₗ[k] M) (p : M →ₗ[k] J)
    (pi : ∀ x, p (i x) = x) :
    finrank k (range (LinearMap.id - (p.comp b).comp (c.comp i))) + finrank k L ≤ finrank k M := by
  let D := LinearMap.id - b.comp c
  have sub : range (LinearMap.id - (p.comp b).comp (c.comp i)) ≤
      range (p.comp (range D).subtype) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨D (i x),⟨i x,rfl⟩⟩,by simp [D,pi]⟩
  exact (Nat.add_le_add_right ((Submodule.finrank_mono sub).trans
    (p.comp (range D).subtype).finrank_range_le) _).trans_eq (splitDefect b c cb)

lemma fixedRank (b : L →ₗ[k] J) (c : J →ₗ[k] L) (h : ℕ)
    (defect : finrank k (range (LinearMap.id - b.comp c)) ≤ h) :
    finrank k J ≤ finrank k (range b) + h ∧
    finrank k J ≤ finrank k (range c) + h ∧
    finrank k J ≤ finrank k (ker (LinearMap.id - b.comp c)) + h := by
  let D := LinearMap.id - b.comp c
  have s : ker D ≤ range b := fun x hx => ⟨c x,(sub_eq_zero.mp (show x-b (c x)=0 from hx)).symm⟩
  have u : ker D ≤ range (b.comp (range c).subtype) := by
    intro x hx
    exact ⟨⟨c x,⟨x,rfl⟩⟩,(sub_eq_zero.mp (show x-b (c x)=0 from hx)).symm⟩
  have p := Submodule.finrank_mono s
  have q := (Submodule.finrank_mono u).trans (b.comp (range c).subtype).finrank_range_le
  have l := D.finrank_range_add_finrank_ker
  unfold D at *
  omega

def width (n u v : ℕ) := if h : n ≠ 0 then
  (Nat.divisors n).inf' (show n.divisors.Nonempty from ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,h⟩⟩) (fun e => e*((u+e-1)/e + (v+e-1)/e -1)) else 0


/-- Stabilizer data for the product space after extension to H. -/
structure Stabilized (n u v m : ℕ) where
  e : ℕ
  i : ℕ
  j : ℕ
  pos : 0 < e
  dvd : e ∣ n
  left : u ≤ i*e
  right : v ≤ j*e
  kneser : i*e+j*e ≤ m+e

lemma width_le {n u v m : ℕ} (a : Stabilized n u v m) : width n u v ≤ m := by
  unfold width
  split
  · rename_i h
    apply le_trans (Finset.inf'_le _ (Nat.mem_divisors.mpr ⟨a.dvd,h⟩))
    have L : (u+a.e-1)/a.e ≤ a.i := (Nat.div_le_iff_le_mul a.pos).mpr (by have := a.left; omega)
    have R : (v+a.e-1)/a.e ≤ a.j := (Nat.div_le_iff_le_mul a.pos).mpr (by have := a.right; omega)
    apply le_trans (Nat.mul_le_mul_left a.e (Nat.sub_le_sub_right (Nat.add_le_add L R) 1))
    rw [Nat.mul_sub,Nat.mul_add,Nat.mul_one,mul_comm a.e a.i,mul_comm a.e a.j]
    have := a.kneser
    omega
  · omega

lemma rankTrace (R : L →ₗ[k] Y) (P : Submodule k L)
    (h : ∀ z, R z = 0 ↔ ∀ p ∈ P, Algebra.trace k L (p*z) = 0) :
    finrank k (ker R) = finrank k L - finrank k P ∧
    finrank k (range R) = finrank k P := by
  have eq : ker R = (Algebra.traceForm k L).orthogonal P := by
    ext z; exact h z
  have e := R.finrank_range_add_finrank_ker
  have p := P.finrank_le
  rw [eq,LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate k L)] at e ⊢
  omega

variable [Fintype k]
lemma fibre (X : Finset L) (R : L →ₗ[k] Y) (y : Y)
    (hx : ∀ x ∈ X, x ≠ 0 ∧ R x⁻¹ = y) :
    #X ≤ Fintype.card k ^ finrank k (ker R) := by
  let _ := Fintype.ofFinite L
  by_cases h : X.Nonempty
  · obtain ⟨a,ha⟩ := h
    let g : ↥X → ker R := fun x =>
      ⟨x.val⁻¹ - a⁻¹,by rw [mem_ker,map_sub,(hx _ x.property).2,(hx _ ha).2,sub_self]⟩
    have ginj : Function.Injective g := by
      intro x z eq
      have e : x.val⁻¹ - a⁻¹ = z.val⁻¹ - a⁻¹ := congrArg Subtype.val eq
      exact Subtype.ext (inv_injective (sub_left_inj.mp e))
    have c := Fintype.card_le_of_injective g ginj
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=k) (V:=ker R)] at c
    exact c
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma compatibility (X : Finset L) (R : L →ₗ[k] Y) (P : Submodule k L)
    (tr : ∀ z, R z = 0 ↔ ∀ p ∈ P, Algebra.trace k L (p*z) = 0)
    (u v : ℕ) (st : Stabilized (finrank k L) u v (finrank k P))
    (allowed : Finset Y) (hx : ∀ x ∈ X, x ≠ 0 ∧ R x⁻¹ ∈ allowed) :
    #X ≤ #allowed * Fintype.card k ^ (finrank k L - width (finrank k L) u v) := by
  let S := fun y : Y => X.filter fun x => R x⁻¹ = y
  have sub : X ⊆ allowed.biUnion S := fun x h => mem_biUnion.mpr
    ⟨R x⁻¹,(hx x h).2,mem_filter.mpr ⟨h,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y _
  have b := fibre (S y) R y (by
    intro x h; exact ⟨(hx x (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  rw [(rankTrace R P tr).1] at b
  exact b.trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left (width_le st) _))

lemma incidence {α β : Type} (X : Finset α) (planes : Finset β) (inc : α → β → Prop)
    (lo hi : ℕ) (hlo : ∀ x ∈ X, lo ≤ #(planes.filter (inc x)))
    (hhi : ∀ W ∈ planes, #(X.filter (fun x => inc x W)) ≤ hi) :
    #X * lo ≤ #planes * hi := by
  calc
    _ = ∑ _x ∈ X, lo := by simp
    _ ≤ ∑ x ∈ X, #(planes.filter (inc x)) := sum_le_sum hlo
    _ = ∑ W ∈ planes, #(X.filter (fun x => inc x W)) := by
      have rows (x : α) : #(planes.filter (inc x)) = ∑ W ∈ planes, if inc x W then 1 else 0 := by
        rw [sum_boole,Nat.cast_id]
      have cols (W : β) : #(X.filter fun x => inc x W) = ∑ x ∈ X, if inc x W then 1 else 0 := by
        rw [sum_boole,Nat.cast_id]
      simp_rw [rows,cols]
      rw [sum_comm]
    _ ≤ ∑ _W ∈ planes, hi := sum_le_sum hhi
    _ = _ := by simp

def fall (q d a : ℕ) : ℕ := ∏ i : Fin a, (q^d-q^i.val)

lemma fall_mono {q u v a : ℕ} (pq : 0 < q) (uv : u ≤ v) : fall q u a ≤ fall q v a :=
  prod_le_prod (fun _ _ => Nat.sub_le_sub_right (Nat.pow_le_pow_right pq uv) _)

def planeProduct (k : Type) [Field k] [Algebra k L] (U : Submodule k L) {a : ℕ}
    (v : Fin a → L) : Submodule k L := Submodule.span k {p | ∃ g ∈ U, ∃ i, p = g * v i}

def HLX (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] : Prop :=
  ∀ (U : Submodule k L) (a : ℕ) (v : Fin a → L), 0 < a → 0 < finrank k U →
    LinearIndependent k v →
    Nonempty (Stabilized (finrank k L) (finrank k U) a (finrank k (planeProduct k U v)))

def block (b : L →ₗ[k] J) (c : J →ₗ[k] L) (z : L) := b.comp ((LinearMap.mul k L z).comp c)

lemma frameFiber (X : Finset L) (b : L →ₗ[k] J) (c : J →ₗ[k] L)
    (U : Submodule k L) (hb : ∀ z, b z = 0 ↔ ∀ p ∈ U, Algebra.trace k L (p*z) = 0)
    (hlx : HLX k L) (ub : 0 < finrank k U)
    {a : ℕ} (pa : 0 < a) (v : Fin a → J) (hv : LinearIndependent k v)
    (nx : ∀ x ∈ X, x ≠ 0)
    (fix : ∀ x ∈ X, ∀ i, block b c x⁻¹ (v i) = v i) :
    #X ≤ Fintype.card k ^ (finrank k L - width (finrank k L) (finrank k U) a) := by
  by_cases he : X.Nonempty
  · obtain ⟨y,hy⟩ := he
    let w := c ∘ v
    let f := b.comp (LinearMap.mul k L y⁻¹)
    have li : LinearIndependent k w := by
      apply LinearIndependent.of_comp f
      rw [show (f ∘ w) = v from funext (fix y hy)]
      exact hv
    let P := planeProduct k U w
    obtain ⟨st⟩ := hlx U a w pa ub li
    let R : L →ₗ[k] (Fin a → J) := LinearMap.pi fun i => b.comp (LinearMap.mulRight k (w i))
    have e (z : L) : R z = 0 ↔ ∀ p ∈ P, Algebra.trace k L (p*z) = 0 := by
      constructor
      · intro g
        let t := (Algebra.trace k L).comp (LinearMap.mulRight k z)
        have sub : P ≤ ker t := by
          apply Submodule.span_le.mpr
          rintro _ ⟨d,hd,i,rfl⟩
          change Algebra.trace k L (d*w i*z) = 0
          rw [show d*w i*z=d*(z*w i) by ring]
          exact (hb _).mp (congrFun g i) d hd
        exact fun _ hp => sub hp
      · intro g
        funext i
        apply (hb (z*w i)).mpr
        intro d hd
        rw [show d*(z*w i)=d*w i*z by ring]
        exact g _ (Submodule.subset_span ⟨d,hd,i,rfl⟩)
    have h := fibre X R v (fun x hx => ⟨nx x hx,funext (fix x hx)⟩)
    rw [(rankTrace R P e).1] at h
    exact h.trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left (width_le st) _))
  · simp [not_nonempty_iff_eq_empty.mp he]

variable [Fintype J]
abbrev Frames (k : Type) [Field k] (J : Type) [AddCommGroup J] [Module k J] (a : ℕ) :=
    {v : Fin a → J // LinearIndependent k v}

def insideFrame (D : Submodule k J) {a : ℕ} (v : Frames k J a) := ∀ i, v.val i ∈ D
lemma frameCount (D : Submodule k J) {a : ℕ} (ha : a ≤ finrank k D) :
    fall (Fintype.card k) (finrank k D) a ≤
      #(univ.filter fun v : Frames k J a => insideFrame D v) := by
  let S := univ.filter fun v : Frames k J a => insideFrame D v
  let emb : Frames k D a → ↥S := fun w =>
    ⟨⟨D.subtype ∘ w.val,w.property.map' _ (ker_eq_bot.mpr D.injective_subtype)⟩,
      mem_filter.mpr ⟨mem_univ _,fun i => (w.val i).property⟩⟩
  have inj : Function.Injective emb := by
    intro x y e
    exact Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun t : ↥S => t.val.val i) e))
  have t := Nat.card_le_card_of_injective emb inj
  rw [Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe] at t
  unfold fall
  rw [← card_linearIndependent ha]
  exact t

theorem frameBound (X : Finset L) (b : L →ₗ[k] J) (c : J →ₗ[k] L)
    (U : Submodule k L) (hb : ∀ z, b z = 0 ↔ ∀ p ∈ U, Algebra.trace k L (p*z) = 0)
    (hlx : HLX k L) (ub : 0 < finrank k U)
    {a d : ℕ} (pa : 0 < a) (ad : a ≤ d) (dj : d ≤ finrank k J)
    (nx : ∀ x ∈ X, x ≠ 0)
    (defect : ∀ x ∈ X, finrank k (range (LinearMap.id - block b c x⁻¹)) + d ≤ finrank k J) :
    #X * fall (Fintype.card k) d a ≤ fall (Fintype.card k) (finrank k J) a *
      Fintype.card k ^ (finrank k L - width (finrank k L) (finrank k U) a) := by
  let D := fun x => ker (LinearMap.id - block b c x⁻¹)
  have ce : fall (Fintype.card k) (finrank k J) a = #(univ : Finset (Frames k J a)) := by
    unfold fall
    rw [← card_linearIndependent (ad.trans dj),card_univ,Nat.card_eq_fintype_card]
  rw [ce]
  apply incidence X univ (fun x (v : Frames k J a) => insideFrame (D x) v)
  · intro x hx
    have p := defect x hx
    have t := (LinearMap.id - block b c x⁻¹).finrank_range_add_finrank_ker
    have l : d ≤ finrank k (D x) := by unfold D; omega
    exact (fall_mono Fintype.card_pos l).trans (frameCount (D x) (ad.trans l))
  · intro v _
    apply frameFiber _ b c U hb hlx ub pa v.val v.property
    · intro x hx; exact nx x (mem_filter.mp hx).1
    · intro x hx i
      exact (sub_eq_zero.mp (show v.val i - block b c x⁻¹ (v.val i) = 0 from
        (mem_filter.mp hx).2 i)).symm

end FiniteFieldKneserRank.Common
