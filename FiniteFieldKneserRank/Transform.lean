import FiniteFieldKneserRank.Common
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace FiniteFieldKneserRank.Kneser
variable {k L : Type} [Field k] [Field L] [Algebra k L]
    [Finite L] [FiniteDimensional k L]

/-- The actual multiplier field of a subspace. -/
def stab (P : Submodule k L) : IntermediateField k L where
  carrier := {x | ∀ y ∈ P, x * y ∈ P}
  one_mem' y hy := by simpa using hy
  zero_mem' y _ := by simp
  mul_mem' {x z} hx hz y hy := by rw [mul_assoc]; exact hx _ (hz _ hy)
  add_mem' {x z} hx hz y hy := by rw [add_mul]; exact P.add_mem (hx _ hy) (hz _ hy)
  algebraMap_mem' a y hy := by rw [← Algebra.smul_def]; exact P.smul_mem a hy
  inv_mem' := by
    intro a ha y hy
    by_cases h : a = 0
    · simp [h]
    let f : P → P := fun z => ⟨a*z, ha _ z.property⟩
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val e))
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨y,hy⟩
    rw [← show a*z.val = y from congrArg Subtype.val hz, inv_mul_cancel_left₀ h]
    exact z.property

lemma seed (A B P : Submodule k L) (hp : A * B ≤ P) {b : L} (hb : b ∈ B) (hn : b ≠ 0) :
    ∃ H : IntermediateField k L, finrank k A + finrank k B ≤ finrank k P + finrank k H ∧
      ∀ z ∈ H, ∀ a ∈ A, z * a * b ∈ P := by
  let _ := Fintype.ofFinite L
  let _ : Fintype (Submodule k L) := Fintype.ofInjective (fun X => (X : Set L)) SetLike.coe_injective
  let S := univ.filter fun X : Submodule k L => A ≤ X ∧ ∃ Y : Submodule k L,
    b ∈ Y ∧ X * Y ≤ P ∧ finrank k A + finrank k B ≤ finrank k X + finrank k Y
  obtain ⟨X,hX,mx⟩ := exists_max_image S (fun X => finrank k X)
    ⟨A,mem_filter.mpr ⟨mem_univ _,le_rfl,B,hb,hp,le_rfl⟩⟩
  obtain ⟨sub,Y,by',prod,sz⟩ := (mem_filter.mp hX).2
  have stable (y : L) (hy : y ∈ Y) : b⁻¹ * y ∈ stab X := by
    intro x hx
    by_cases x0 : x = 0
    · simp [x0]
    let f := LinearMap.mul k L (x*b⁻¹)
    have inj : Function.Injective f := fun _ _ e =>
      mul_left_cancel₀ (mul_ne_zero x0 (inv_ne_zero hn)) e
    let Z := Y.map f
    let V := Y ⊓ X.comap f
    have bV : b ∈ V := ⟨by',show x*b⁻¹*b ∈ X by rwa [mul_assoc,inv_mul_cancel₀ hn,mul_one]⟩
    have VZ : V.map f = X ⊓ Z := by
      rw [show V = Y ⊓ X.comap f from rfl,Submodule.map_inf f inj,
        Submodule.map_comap_eq_of_surjective (Finite.surjective_of_injective inj), inf_comm]
    have vol := X.finrank_sup_add_finrank_inf_eq Z
    rw [← VZ, ← (Submodule.equivMapOfInjective f inj V).finrank_eq,
      show finrank k Z = finrank k Y from (Submodule.equivMapOfInjective f inj Y).finrank_eq.symm] at vol
    have pr : (X ⊔ Z) * V ≤ P := by
      apply Submodule.mul_le.mpr
      intro u hu v hv
      obtain ⟨s,hs,t,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
      rw [add_mul,show (f w)*v = (f v)*w by change x*b⁻¹*w*v=x*b⁻¹*v*w; ring]
      exact P.add_mem (Submodule.mul_le.mp prod _ hs _ hv.1) (Submodule.mul_le.mp prod _ hv.2 _ hw)
    have bd := mx (X ⊔ Z) (mem_filter.mpr ⟨mem_univ _,sub.trans le_sup_left,V,bV,pr,sz.trans_eq vol.symm⟩)
    have eq := Submodule.eq_of_le_of_finrank_le (show X ≤ X ⊔ Z from le_sup_left) bd
    have mem : f y ∈ X ⊔ Z := (show Z ≤ X ⊔ Z from le_sup_right) ⟨y,hy,rfl⟩
    rw [← eq] at mem
    rwa [show b⁻¹*y*x=f y by change b⁻¹*y*x=x*b⁻¹*y; ring]
  refine ⟨stab X,?_,fun z hz a ha => Submodule.mul_le.mp prod _ (hz a (sub ha)) _ by'⟩
  let u : X →ₗ[k] P := ((LinearMap.mulRight k b).comp X.subtype).codRestrict P
    (fun x => Submodule.mul_le.mp prod _ x.property _ by')
  let v : Y →ₗ[k] (stab X).toSubalgebra.toSubmodule :=
    ((LinearMap.mul k L b⁻¹).comp Y.subtype).codRestrict _ (fun y => stable _ y.property)
  have ux : finrank k X ≤ finrank k P := LinearMap.finrank_le_finrank_of_injective
    (f:=u) (fun _ _ e => Subtype.ext (mul_right_cancel₀ hn (congrArg Subtype.val e)))
  have vy : finrank k Y ≤ finrank k (stab X) := LinearMap.finrank_le_finrank_of_injective
    (f:=v) (fun _ _ e => Subtype.ext (mul_left_cancel₀ (inv_ne_zero hn) (congrArg Subtype.val e)))
  exact sz.trans (Nat.add_le_add ux vy)

end FiniteFieldKneserRank.Kneser
