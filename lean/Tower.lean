import Input

/-! Explicit estimates for a changing degree. All towers in this file are on naturals. -/
namespace IDSP

private theorem cube (l : ℕ) : (l+1)^3 ≤ 32*2^l := by
  by_cases h : l < 3
  · have h' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases h' with rfl|rfl|rfl <;> decide
  push Not at h
  induction l, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have nonneg : 0 ≤ ((n:ℤ)-3)^3 + 9*((n:ℤ)-3)^2 + 21*((n:ℤ)-3) + 3 := by
      have : 0 ≤ (n:ℤ)-3 := by omega
      positivity
    have step : (n+1+1)^3 ≤ (n+1)^3*2 := by
      zify
      linarith
    rw [pow_succ 2 n, ← mul_assoc]
    exact step.trans (Nat.mul_le_mul_right _ ih)

theorem seed (K d : ℕ) (hd : 1 ≤ d) :
    K * (Nat.log 2 d + 1)^2 + d/2 ≤ d + K*(64*K)^2 := by
  let l := Nat.log 2 d
  by_cases h : l+1 ≤ 64*K
  · have := Nat.mul_le_mul_left K (Nat.pow_le_pow_left h 2)
    change K*(l+1)^2 + d/2 ≤ _
    omega
  have hb : 64*K * (l+1)^2 ≤ 32*d := calc
    _ ≤ (l+1) * (l+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (l+1)^3 := by ring
    _ ≤ 32*2^l := cube l
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  change K*(l+1)^2 + d/2 ≤ _
  rw [mul_assoc] at hb
  omega

theorem sq_le {n : ℕ} (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : (n+1)^2 ≤ n^2*2 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [sq]
      linarith [Nat.zero_le (m*m)]
    rw [pow_succ 2 n]
    exact step.trans (Nat.mul_le_mul_right _ ih)

private theorem liftMul {x y z : ℕ} (hz : 4 ≤ z) (hx : x ≤ z) (hy : y ≤ z) :
    x*y ≤ 2^z :=
  (Nat.mul_le_mul hx hy).trans (by rw [← sq]; exact sq_le hz)

private theorem liftPow {x y z : ℕ} (hz : 4 ≤ z) (hx : x ≤ z) (hy : y ≤ z) :
    x^y ≤ 2^(2^z) := by
  refine (Nat.pow_le_pow_left (hx.trans Nat.lt_two_pow_self.le) _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (liftMul hz le_rfl hy)

theorem height (h : ℕ) {x : ℕ} : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem charges {d r Q z : ℕ} (hz : 4 ≤ z) (hd : d ≤ z) (hr : r ≤ z)
    (hq : Q ≤ 2^z) :
    (4 * E ((d^2)^r))^Q ≤ tower 9 z ∧ (4 * M d ((d^2)^r))^Q ≤ tower 9 z := by
  let e := (d^2)^r
  have h1 : d^2 ≤ tower 1 z := by rw [sq]; exact liftMul hz hd hd
  have h3 : e ≤ tower 3 z :=
    liftPow (hz.trans (height 1)) h1 (hr.trans (height 1))
  have he : E e ≤ tower 6 z :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (liftPow (hz.trans (height 3)) h3 h3)
  have w : d*e ≤ tower 4 z :=
    liftMul (hz.trans (height 3)) (hd.trans (height 3)) h3
  have w' : 2^(d*e) ≤ tower 5 z := Nat.pow_le_pow_right (by decide : 0 < 2) w
  have hm : M d e ≤ tower 6 z := by
    unfold M
    rw [sq]
    exact liftMul (hz.trans (height 5)) w' w'
  have last (x : ℕ) (hx : x ≤ tower 6 z) : (4*x)^Q ≤ tower 9 z := by
    have h7 : 4*x ≤ tower 7 z := liftMul (hz.trans (height 6)) (hz.trans (height 6)) hx
    have heq : tower 6 (2^z) = tower 7 z := by rfl
    have hex := height 6 (x := 2^z)
    rw [heq] at hex
    exact liftPow (hz.trans (height 7)) h7 (hq.trans hex)
  exact ⟨last _ he,last _ hm⟩

theorem rootBound {x Q N : ℕ} {κ : ℝ} (hN : 1 ≤ N) (hq : 0 < Q)
    (h : x ^ Q ≤ N) (he : 1 / (Q:ℝ) ≤ κ) : (x:ℝ) ≤ (N:ℝ)^κ := by
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) he)
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hq',
    Real.rpow_natCast]
  exact_mod_cast h

end IDSP
