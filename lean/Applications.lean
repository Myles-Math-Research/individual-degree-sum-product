import Growth

open Finset
open scoped Classical Pointwise
noncomputable section
namespace IDSP

theorem many_of_joint (hj : Joint) : Many := by
  intro d h hd hh ε hε
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨n,hn⟩ := hj d k hd ε hε
  refine ⟨max n 1, ?_⟩
  intro L _ _ A hA da
  have pos : 0 < (#A : ℝ) := by exact_mod_cast (show 0 < #A by omega)
  have h' := hn L A A (by omega) (Subset.refl _) da
  rw [sub_eq_add_neg, Real.rpow_add pos, Real.rpow_natCast, pow_succ']
  exact h'

theorem two_of_many (hm : Many) : Two := by
  intro d hd ε hε
  obtain ⟨n,hn⟩ := hm d 2 hd le_rfl ε hε
  refine ⟨n, fun L _ _ A ha da => ?_⟩
  simpa only [Nat.cast_ofNat, two_nsmul, sq] using hn L A ha da

theorem fewAt {d k n : ℕ} {δ ε : ℝ}
    (hn : JointAt d k n (ε*k)) (hk : 0 < k) :
    ∀ (L : Type) [Field L] [CharZero L], ∀ A X : Finset L, max n 1 ≤ #A →
      X ⊆ A → (∀ a ∈ X, Low d a) →
      max (#((k+1) • A) : ℝ) (#(A^(k+1)) : ℝ) ≤ (#A : ℝ)^((k:ℝ)+1-δ) →
      (#X : ℝ) ≤ (#A : ℝ)^(1 - δ/k + ε) := by
  intro L _ _ A X ha sub dx small
  have p : 0 < (#A : ℝ) := by exact_mod_cast (show 0 < #A by omega)
  have p' : (0 : ℝ) < k := by exact_mod_cast hk
  have ans := (hn L A X (by omega) sub dx).trans small
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg p.le _) hk.ne').mp
  apply le_of_mul_le_mul_left _ p
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos p (-(ε*k)))
  refine ans.trans_eq ?_
  rw [← Real.rpow_mul_natCast p.le]
  have he : (k : ℝ) + 1 - δ = (1 + (1 - δ / k + ε) * k) + -(ε * k) := by
    field_simp
    ring
  rw [he,Real.rpow_add p, Real.rpow_add p, Real.rpow_one]

/-- A power saving on both (k+1)-fold sets forces a saving δ/k on the low-degree count. -/
theorem few (hj : Joint) (d k : ℕ) (hd : 1 ≤ d) (hk : 0 < k)
    (δ ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (L : Type) [Field L] [CharZero L], ∀ A X : Finset L, n ≤ #A →
      X ⊆ A → (∀ a ∈ X, Low d a) →
      max (#((k+1) • A) : ℝ) (#(A^(k+1)) : ℝ) ≤ (#A : ℝ)^((k:ℝ)+1-δ) →
      (#X : ℝ) ≤ (#A : ℝ)^(1 - δ/k + ε) := by
  obtain ⟨n,hn⟩ := hj d k hd (ε*k) (by positivity)
  exact ⟨_, fewAt hn hk⟩

theorem obstruction_of_joint (hj : Joint) : Obstruction := by
  intro d hd δ ε _ _ hε
  obtain ⟨n,hn⟩ := few hj d 1 hd (by decide) δ ε hε
  refine ⟨n, fun A ha h => ?_⟩
  have he : max (#((1+1) • A) : ℝ) (#(A^(1+1 : ℕ)) : ℝ) ≤
      (#A : ℝ)^((↑(1 : ℕ) : ℝ)+1-δ) := by
    norm_num [two_nsmul, sq]
    exact max_le_iff.mp h
  simpa only [Nat.cast_one,div_one] using
    hn ℝ A (A.filter (Low d)) ha (filter_subset _ _) (fun _ h' => (mem_filter.mp h').2) he

theorem two (input : Common) : Two := two_of_many (many_of_joint (joint (three input)))
theorem many (input : Common) : Many := many_of_joint (joint (three input))
theorem obstruction (input : Common) : Obstruction := obstruction_of_joint (joint (three input))

end IDSP
