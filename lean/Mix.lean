import Applications

open Finset
open scoped Classical Pointwise
noncomputable section
namespace IDSP

section
variable {T : Type} [CommMonoid T] (S R : Finset T)

@[to_additive oneSummand]
theorem oneFactor (k : ℕ) :
    (S ∪ R)^(k+1) ⊆ S * (S ∪ R)^k ∪ R^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' _ (k+1), union_mul]
    refine union_subset subset_union_left ?_
    apply Subset.trans (mul_subset_mul_left (s := R) ih)
    rw [mul_union, mul_left_comm R S, ← pow_succ' R]
    exact union_subset_union (mul_subset_mul_left (by
      rw [pow_succ']
      exact mul_subset_mul subset_union_right (Subset.refl _))) (Subset.refl _)

@[to_additive twoSummands]
theorem twoFactors (k : ℕ) :
    (S ∪ R)^(k+2) ⊆ S^2 * (S ∪ R)^k ∪ (S ∪ R) * R^(k+1) := by
  rw [pow_succ' _ (k+1)]
  apply Subset.trans (mul_subset_mul_left (oneFactor S R k))
  rw [mul_union, mul_left_comm _ S, ← pow_succ']
  refine union_subset ?_ subset_union_right
  apply Subset.trans (mul_subset_mul_left (oneFactor S R k))
  rw [mul_union, ← mul_assoc, ← sq]
  exact union_subset_union (Subset.refl _) (mul_subset_mul subset_union_left (Subset.refl _))

theorem mixProduct (k : ℕ) :
    #((S ∪ R)^(k+2)) ≤ #(S*S) * #((S ∪ R)^k) + #(S ∪ R) * #R^(k+1) := by
  have h := twoFactors S R k
  rw [sq] at h
  exact (card_le_card h).trans ((card_union_le _ _).trans (add_le_add
    card_mul_le
    (card_mul_le.trans (Nat.mul_le_mul_left _ card_pow_le))))

end

theorem mixSum {T : Type} [AddCommMonoid T] (S R : Finset T) (k : ℕ) :
    #((k+2) • (S ∪ R)) ≤ #(S+S) * #(k • (S ∪ R)) + #(S ∪ R) * #R^(k+1) := by
  have h := twoSummands S R k
  rw [two_nsmul] at h
  exact (card_le_card h).trans ((card_union_le _ _).trans (add_le_add
    card_add_le
    (card_add_le.trans (Nat.mul_le_mul_left _ card_nsmul_le))))

end IDSP
