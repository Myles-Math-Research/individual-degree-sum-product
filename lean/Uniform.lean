import Tower

open Finset
open scoped Classical Pointwise

namespace IDSP

def overhead (q : ℕ) : ℕ :=
  let K := 10^9*q^2
  4+q+K+K*(64*K)^2

def Growing : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ d N : ℕ, 1 ≤ d →
    tower 9 (d+C) ≤ N → ThreeAt d N ε

/-- A fixed additive change to the top of the input tower suffices. -/
theorem varying (input : AAC) {ε : ℝ} {q d N : ℕ} (hε : 0 < ε)
    (hq : 8 ≤ ε*q) (hd : 1 ≤ d) (hn : tower 9 (d + overhead q) ≤ N) :
    ThreeAt d N ε := by
  let K := 10^9*q^2
  let z := d + overhead q
  let L := Nat.log 2 d + 1
  let Q := q*L
  let κ := (ε/4) / (2 * (L:ℝ))
  have p : 0 < q := by
    by_contra! h
    norm_num [show q = 0 by omega] at hq
  have lp : 0 < L := Nat.succ_pos _
  have Qp : 0 < Q := Nat.mul_pos p lp
  have κp : 0 < κ := by unfold κ; positivity
  have hz : 4 ≤ z := by dsimp [z, overhead]; omega
  have dz : d+1 ≤ z := by dsimp [z, overhead]; omega
  have qz : q ≤ z := by dsimp [z, overhead]; omega
  have lz : L ≤ z := Nat.add_le_add_right (Nat.log_le_self _ _) 1 |>.trans dz
  have Qz : Q ≤ 2^z := by
    have h : z^2 ≤ 2^z := sq_le hz
    exact (Nat.mul_le_mul qz lz).trans (by rw [← sq]; exact h)
  obtain ⟨e,m⟩ := charges hz (show d ≤ z by omega) qz Qz
  have nz : z ≤ N := (height 9).trans hn
  have Np : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have q' : 0 < (q:ℝ) := by exact_mod_cast p
  have Qsmall : 1 / (Q:ℝ) ≤ κ := by
    unfold Q κ
    rw [Nat.cast_mul]
    field_simp
    linarith
  have high : 1 / (q:ℝ) ≤ ε/4 := by
    rw [div_le_iff₀ q']
    linarith
  have cut (x : ℕ) (h : (4*x)^Q ≤ tower 9 z) : 4 * (x:ℝ) ≤ (N:ℝ)^κ := by
    simpa using rootBound (show 1 ≤ N by omega) Qp (h.trans hn) Qsmall
  have sl : 10^9*Q^2 + d/2 ≤ z := by
    have l := seed K d hd
    rw [show 10^9*Q^2 = K*(Nat.log 2 d + 1)^2 by unfold Q L K; rw [mul_pow,mul_assoc]]
    exact l.trans (Nat.add_le_add_left (by dsimp [overhead, K]; omega) _)
  have sh : 10^9*q^2 + d ≤ z := by dsimp [z, overhead]; omega
  refine quantitative input (n := Q-1) (m := q-1) hd Np p hε κp ?_ ?_ (cut _ e)
    (cut _ m) ?_ ?_ ?_ ?_
  · unfold κ L
    rw [Nat.cast_add, Nat.cast_one]
    exact (mul_div_cancel₀ _ (by positivity)).symm
  · linarith
  · rw [Nat.sub_add_cancel Qp]
    exact (towerMono 9 sl).trans hn
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel Qp, Nat.cast_one]
    exact Qsmall
  · rw [Nat.sub_add_cancel p]
    exact (towerMono 9 sh).trans hn
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel p, Nat.cast_one]
    exact high

theorem growing (input : AAC) : Growing := by
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (8/ε)
  refine ⟨overhead q, fun _ _ hd hn => varying input hε ?_ hd hn⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hε).mp hq).le

theorem aacOfSernau (input : Sernau) : AAC := by
  intro d n F _ _ hd A B C N ha hb hc za zc na nb nc hN
  have le : 700*(n+1)+d ≤ 10^9*(n+1)^2+d := by
    have p : n+1 ≤ (n+1)^2 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 2)
    exact Nat.add_le_add_right (Nat.mul_le_mul (by decide) p) _
  exact reciprocalS input d n F hd A B C N ha hb hc za zc na nb nc
    ((towerMono 9 le).trans hN)

theorem growingJoint (input : Growing) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ d : ℕ, 1 ≤ d → JointAt d k (tower 9 (d+C)) ε := by
  let b := (k : ℝ)+1
  let α := ε/(2*b)
  have p : 0 < α := by unfold α b; positivity
  obtain ⟨c,hc⟩ := input (α/b) (by unfold b; positivity)
  obtain ⟨n,hn⟩ := eventuallyPower p 2
  refine ⟨max 2 (max c n), fun d hd => ?_⟩
  have h := jointAt (k := k) hε (hc d · hd) hn
  intro L _ _ A X ha sub dx
  have big := (height 9).trans ha
  apply h L A X _ sub dx
  exact max_le (by omega) (max_le ((towerMono 9 (by omega)).trans ha) (by omega))

theorem growingFew (input : Growing) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ (δ : ℝ) (L : Type) [Field L] [CharZero L],
      ∀ A X : Finset L, tower 9 (d+C) ≤ #A → X ⊆ A → (∀ a ∈ X, Low d a) →
        max (#((k+1) • A) : ℝ) (#(A^(k+1)) : ℝ) ≤ (#A : ℝ)^((k:ℝ)+1-δ) →
        (#X : ℝ) ≤ (#A : ℝ)^(1 - δ/k + ε) := by
  obtain ⟨C,hC⟩ := growingJoint input k (show 0 < ε*k by positivity)
  refine ⟨C, fun d hd δ L _ _ A X ha => ?_⟩
  have big := (height 9).trans ha
  exact fewAt (hC d hd) hk L A X (max_le ha (by omega))

end IDSP
