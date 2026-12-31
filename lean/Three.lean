import Partners

open Finset Module
open scoped Classical Pointwise
noncomputable section
namespace IDSP

theorem eventuallyPower {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    ∃ n : ℕ, ∀ N : ℕ, n ≤ N → c ≤ (N : ℝ)^κ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((max c 0)^κ⁻¹)
  refine ⟨n, fun N hN => ?_⟩
  have h := Real.rpow_le_rpow (by positivity) (hn.le.trans (Nat.cast_le.mpr hN)) hκ.le
  rw [Real.rpow_inv_rpow (by simp) hκ.ne'] at h
  exact (le_max_left _ _).trans h

/-- Quantitative version. Only the degree of the pivot enters the arithmetic input. -/
theorem threeAt_of_field {d N r : ℕ} {ε κ : ℝ} (hd : 1 ≤ d)
    (hN : 1 < (N : ℝ)) (hr : 0 < r) (hε : 0 < ε) (hκ : 0 < κ)
    (scale : ε/4 = 2 * (Nat.log 2 d + 1 : ℝ) * κ) (rad : 1 ≤ ε/2 * r)
    (largeE : 4 * (E ((d^2)^r) : ℝ) ≤ (N : ℝ)^κ)
    (largeM : 4 * (M d ((d^2)^r) : ℝ) ≤ (N : ℝ)^κ)
    (low : AtField (d/2) N κ) (high : AtField d N (ε/4)) : ThreeAt d N ε := by
  have pos : (0 : ℝ) < N := by linarith
  have hq := Real.one_le_rpow hN.le (show 0 ≤ ε/2 by linarith)
  have hsize : (N : ℝ) ≤ ((N : ℝ) ^ (ε/2))^r := by
    rw [← Real.rpow_mul_natCast pos.le]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hN.le rad)
  refine partners (η := ε/2) hd hr hq hsize ?_ ?_
  · rw [← Real.rpow_add pos, show -ε + ε/2 = -(ε/2) by ring]
  intro K _ _ A B C
  refine galois_reduction ?_ A B C
  intro L _ _ _ A' B' C'
  have budget : κ + 2*κ*(Nat.log 2 d : ℝ) ≤ ε/4 := by
    rw [scale]
    linarith
  have cmp : κ ≤ ε/4 := by
    exact (le_add_of_nonneg_right (by positivity)).trans budget
  refine descent (R := (N : ℝ) ^ (2*κ)) low high
    (Real.rpow_pos_of_pos pos _) (Real.rpow_le_rpow_of_exponent_le hN.le (neg_le_neg cmp))
    (Real.one_le_rpow hN.le (by positivity))
    (Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)) ?_ ?_ A' B' C'
  · rw [← Real.rpow_add pos, show -κ + 2*κ = κ by ring]
    exact largeE
  · calc
      _ ≤ (N : ℝ)^κ * ((N : ℝ)^(2*κ))^(Nat.log 2 d) * (N : ℝ)^(-(ε/2)) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos, ← Real.rpow_add pos]
        exact Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [budget])

theorem three (input : Common) : Three := by
  intro d hd ε hε
  let κ := (ε/4) / (2 * (Nat.log 2 d + 1 : ℝ))
  have hκ : 0 < κ := by unfold κ; positivity
  have scale : ε / 4 = 2 * (Nat.log 2 d + 1 : ℝ) * κ := (mul_div_cancel₀ _ (by positivity)).symm
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / (ε/2))
  have rad : 1 ≤ ε/2 * r := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hr).le
  have pr : 0 < r := by exact_mod_cast (show (0 : ℝ) < r from lt_trans (by positivity) hr)
  obtain ⟨n₁,h₁⟩ := eventuallyPower hκ (4 * (E ((d^2)^r) : ℝ))
  obtain ⟨n₂,h₂⟩ := eventuallyPower hκ (4 * (M d ((d^2)^r) : ℝ))
  obtain ⟨n₃,h₃⟩ := input (d/2) κ hκ
  obtain ⟨n₄,h₄⟩ := input d (ε/4) (by positivity)
  refine ⟨max 2 (max n₁ (max n₂ (max n₃ n₄))), fun N hn => ?_⟩
  have hn' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  exact threeAt_of_field hd hn' pr hε hκ scale rad (h₁ N (by omega)) (h₂ N (by omega))
    (h₃ N (by omega)) (h₄ N (by omega))

end IDSP
