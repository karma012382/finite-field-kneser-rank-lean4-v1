import FiniteFieldKneserRank.Chain
noncomputable section
open Module LinearMap Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
namespace FiniteFieldKneserRank.Odd
open Codes
variable {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] {r : ℕ}
variable {A B C : Code k L r}

def gram (A : Code k L r) : L →ₗ[k] Dual k L :=
  (dotProductBilin k k).compl₁₂ A A
def selfRank (A : Code k L r) := finrank k (range (gram A))

structure Cross (A B C : Code k L r) (P : L →ₗ[k] k) : Prop where
  nz : P ≠ 0
  ab : ∀ x y, A x ⬝ᵥ B y = P (x*y)
  ac : ∀ x y, A x ⬝ᵥ C y = P (x*y)
  bc : ∀ x y, B x ⬝ᵥ C y = P (x*y)

variable {P : L →ₗ[k] k}
lemma sep (p : Cross A B C P) (x : L) (h : ∀ t, P (x*t) = 0) : x = 0 := by
  by_contra nx
  apply p.nz
  ext y
  simpa [nx] using h (x⁻¹*y)

lemma inject (two : (2 : k) ≠ 0) (p : Cross A B C P) (x y z : L)
    (e : A x + B y + C z = 0) (a : gram A x = 0) (b : gram B y = 0) (c : gram C z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have yz : y+z = 0 := by
    apply sep p
    intro t
    have l := congrArg (fun v => v ⬝ᵥ A t) e
    have a' : A x ⬝ᵥ A t = 0 := DFunLike.congr_fun a t
    simp only [add_dotProduct,a',zero_add,zero_dotProduct,dotProduct_comm (B y) (A t),
      dotProduct_comm (C z) (A t),p.ab,p.ac] at l
    rwa [mul_comm, mul_add,map_add]
  have xz : x+z = 0 := by
    apply sep p
    intro t
    have l := congrArg (fun v => v ⬝ᵥ B t) e
    have b' : B y ⬝ᵥ B t = 0 := DFunLike.congr_fun b t
    simp only [add_dotProduct,b',add_zero,zero_dotProduct,dotProduct_comm (C z) (B t),p.ab,p.bc] at l
    rwa [add_mul,map_add,mul_comm z]
  have xy : x+y = 0 := by
    apply sep p
    intro t
    have l := congrArg (fun v => v ⬝ᵥ C t) e
    have c' : C z ⬝ᵥ C t = 0 := DFunLike.congr_fun c t
    simp only [add_dotProduct,c',add_zero,zero_dotProduct,p.ac,p.bc] at l
    rwa [add_mul,map_add]
  have e2 : (2 : k) • z = 0 := by
    rw [two_smul]
    linear_combination yz + xz - xy
  have zz := (smul_eq_zero.mp e2).resolve_left two
  simp [zz] at yz xz
  exact ⟨xz,yz,zz⟩

lemma cost {V U : Type} [AddCommGroup V] [AddCommGroup U] [Module k V] [Module k U]
    [FiniteDimensional k V] [FiniteDimensional k U] (f : V →ₗ[k] U) :
    finrank k V ≤ finrank k U + finrank k (ker f) :=
  f.finrank_range_add_finrank_ker.symm.trans_le (Nat.add_le_add_right (range f).finrank_le _)

lemma dims (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module k X] [Module k Y] [Module k Z] [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k Z] :
    finrank k ((X × Y) × Z) = finrank k X + finrank k Y + finrank k Z := by
  rw [finrank_prod,finrank_prod]

/-- The bonus is the dimension of the common image, without a unit-word assumption. -/
theorem rank (two : (2 : k) ≠ 0) (p : Cross A B C P) :
    3 * finrank k L + finrank k (range A ⊓ range B ⊓ range C : Submodule k (Word k r)) ≤
      r + selfRank A + selfRank B + selfRank C := by
  let S := (A.coprod B).coprod C
  let U := ((range (gram A) × range (gram B)) × range (gram C))
  let H := ((gram A).rangeRestrict.prodMap (gram B).rangeRestrict).prodMap (gram C).rangeRestrict

  let W := (range A ⊓ range B ⊓ range C : Submodule k (Word k r))
  let D : LinearMap.BilinForm k (Word k r) := dotProductBilin k k
  have o : S '' (ker H : Set ((L × L) × L)) ⊆
      (D.orthogonal W : Set (Word k r)) := by
    rintro _ ⟨⟨⟨x,y⟩,z⟩,hv,rfl⟩ t ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨c,hc⟩⟩
    have he := mem_ker.mp hv
    have u : gram A x = 0 := congrArg (fun q => q.1.1.val) he
    have v : gram B y = 0 := congrArg (fun q => q.1.2.val) he
    have w : gram C z = 0 := congrArg (fun q => q.2.val) he
    have za : A x ⬝ᵥ t = 0 := ha ▸ (show A x ⬝ᵥ A a = 0 from DFunLike.congr_fun u a)
    have zb : B y ⬝ᵥ t = 0 := hb ▸ (show B y ⬝ᵥ B b = 0 from DFunLike.congr_fun v b)
    have zc : C z ⬝ᵥ t = 0 := hc ▸ (show C z ⬝ᵥ C c = 0 from DFunLike.congr_fun w c)
    change t ⬝ᵥ (A x+B y+C z) = 0
    rw [dotProduct_comm,add_dotProduct,add_dotProduct,za,zb,zc,add_zero,add_zero]
  let g := S.comp (ker H).subtype
  have gi : Function.Injective g := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    rintro ⟨⟨⟨x,y⟩,z⟩,hv⟩ e
    have h := mem_ker.mp hv
    obtain ⟨rfl,rfl,rfl⟩ := inject two p x y z e
      (congrArg (fun u => u.1.1.val) h) (congrArg (fun u => u.1.2.val) h)
      (congrArg (fun u => u.2.val) h)
    rfl
  have sub : range g ≤ D.orthogonal W := by
    rintro _ ⟨x,rfl⟩; exact o ⟨x,x.property,rfl⟩
  have nd : D.Nondegenerate := by
    constructor
    · exact fun x e => dotProduct_eq_zero x e
    · exact fun x e => dotProduct_eq_zero x fun y => by rw [dotProduct_comm]; exact e y
  have b := Submodule.finrank_mono sub
  rw [finrank_range_of_inj gi,BilinForm.finrank_orthogonal nd,finrank_fin_fun] at b
  have hw := W.finrank_le
  rw [finrank_fin_fun] at hw
  have c := cost (V:=((L × L) × L)) (U:=U) H
  simp only [finrank_prod] at c
  have hU : finrank k U = selfRank A + selfRank B + selfRank C :=
    dims (range (gram A)) (range (gram B)) (range (gram C))
  rw [hU] at c
  change 3 * finrank k L + finrank k W ≤ _
  omega

theorem unit (two : (2 : k) ≠ 0) (p : Cross A B C P)
    (a : A 1 = 1) (b : B 1 = 1) (c : C 1 = 1) :
    3 * finrank k L + 1 ≤ r + selfRank A + selfRank B + selfRank C := by
  let W := (range A ⊓ range B ⊓ range C : Submodule k (Word k r))
  have nz : A 1 ≠ 0 := by
    intro e
    apply p.nz
    ext y
    simpa [e] using (p.ab 1 y).symm
  have mem : A 1 ∈ W := ⟨⟨⟨1,rfl⟩,⟨1,b.trans a.symm⟩⟩,⟨1,c.trans a.symm⟩⟩
  have h := Submodule.finrank_mono (show Submodule.span k {A 1} ≤ W from
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))
  rw [finrank_span_singleton nz] at h
  exact (Nat.add_le_add_left h _).trans (rank two p)

namespace Example
abbrev F := ZMod 5
def v : Fin 3 → Fin 4 → F := ![![1,2,3,4],![1,3,4,2],![1,4,2,3]]
def e (i : Fin 3) (x : Bool) : Fin 4 → F := if x then v i else 1
def mon (x y z : Bool) : F := ![4,0,2,3] ⟨(x.toNat+y.toNat+z.toNat) % 4,by omega⟩
theorem noRoot : ∀ t : F, t*t ≠ 3 + 4*t := by decide +kernel
theorem singularSelf : ∀ i, (v i ⬝ᵥ (1 : Fin 4 → F)) = 0 ∧ v i ⬝ᵥ v i = 0 := by decide +kernel
theorem tri : ∀ x y z, (e 0 x * e 1 y) ⬝ᵥ e 2 z = mon x y z := by decide +kernel
end Example
end FiniteFieldKneserRank.Odd
