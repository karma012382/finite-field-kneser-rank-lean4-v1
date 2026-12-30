import FiniteFieldKneserRank.Partial
noncomputable section
open Module Finset
namespace FiniteFieldKneserRank.CurveCost

/-- Numerical consequences of the Weil polynomial, with t roots outside {0,-1}. -/
structure Counts (g : ℕ) where
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ
  n₄ : ℕ
  t : ℕ
  incl₁ : n₁ ≤ n₃
  incl₂ : n₂ ≤ n₄
  energy : 2 * (n₁+n₂) + t ≤ 16 + 8*g
  extreme : t = 0 → ∃ b : ℕ, n₁ = 3+b ∧ n₂+b = 5+4*g ∧
    n₃+5*b = 9 ∧ n₄+8*g = 17+7*b

theorem places {g s : ℕ} (hg : 2 ≤ g) (N : Counts g) (hs : 2*s ≤ N.n₁+N.n₂) :
    s ≤ 3 + 2*g := by
  have e := N.energy
  by_contra h
  obtain ⟨b,a,c,d,f⟩ := N.extreme (by omega)
  have ix := N.incl₁
  have iy := N.incl₂
  omega

variable {k : Type} [Field k] [Fintype k] {ι : Type} (S : Finset ι)
    {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)]
    [∀ i, FiniteDimensional k (R i)] [∀ i, Finite (R i)]
    (P : ∀ i, Submodule k (R i)) (r : ι → ℕ)
    (a b : ∀ i, R i →ₗ[k] (Fin (r i) → k)) (c : ∀ i, Fin (r i) → R i)

def small : Finset ι := S.filter fun i => finrank k (R i) ≤ finrank k (P i) + 2

/-- Sum of separate full local multiplications, allowing arbitrary multiplicities. -/
theorem cost {n g : ℕ} (hg : 2 ≤ g) (N : Counts g) (q : Fintype.card k = 2)
    (units : ∀ i ∈ S, ∀ x ∉ P i, IsUnit x)
    (proper : ∀ i ∈ S, finrank k (P i) < finrank k (R i))
    (mul : ∀ i ∈ S, ∀ x y, ∑ j, (a i x j * b i y j) • c i j = x*y)
    (capacity : 2 * #(small S P) ≤ N.n₁+N.n₂)
    (degree : 2*n+g ≤ (∑ i ∈ S, finrank k (R i)) + 1) :
    4*n ≤ (∑ i ∈ S, r i) + 5 := by
  have low := places hg N capacity
  have line (i) (hi : i ∈ S) : 2 * finrank k (R i) ≤ r i +
      (if finrank k (R i) ≤ finrank k (P i) + 2 then 1 else 0) := by
    obtain ⟨x,y⟩ := Partial.algebraCost (a:=a i) (b:=b i) (c:=c i) q (P i)
      (units i hi) (mul i hi)
    have lt := proper i hi
    split
    · exact x lt
    · have hh := y (by omega)
      omega
  have all := sum_le_sum line
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_boole, Nat.cast_id] at all
  unfold small at low
  omega

end FiniteFieldKneserRank.CurveCost
