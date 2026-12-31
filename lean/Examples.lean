import Sharp

open Finset
open scoped Classical Pointwise
namespace IDSP

def IntegerPowerExamples (p q : ℕ) : Prop :=
  ∀ N : ℕ, ∃ A : Finset ℝ, N ≤ #A ∧ (∀ x ∈ A, 0 < x) ∧
    (max #(A+A) #(A*A))^q ≤ #A^p

theorem ofIntegerPowers {p q : ℕ} {c : ℝ} (hq : 0 < q) (he : (2-c)*q = p)
    (input : IntegerPowerExamples p q) : SmallPairs c := by
  intro n
  obtain ⟨S,hn,_,h⟩ := input n
  refine ⟨S,hn,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hq.ne').mp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), he, Real.rpow_natCast,
    ← Nat.cast_max, ← Nat.cast_pow, ← Nat.cast_pow]
  exact Nat.cast_le.mpr h

/-- Interface for the second conjunct of Yu's positive_bound. -/
theorem fromYu (input : IntegerPowerExamples 1898969 1000000) :
    SmallPairs (101031/1000000) :=
  ofIntegerPowers (by decide) (by norm_num) input

end IDSP
