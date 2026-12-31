import Three

open Finset
open scoped Classical Pointwise
noncomputable section
namespace IDSP

variable {K : Type} [Field K] [CharZero K] {d k N : ℕ} {ε : ℝ}

theorem chooseSide (h : ThreeAt d N ε) {P : Finset K}
    (hp : P.Nonempty) (zp : 0 ∉ P) (np : #P ≤ N) (dp : ∀ a ∈ P, Low d a) :
    (∀ B : Finset K, B.Nonempty → #B ≤ N →
      (#P * #B : ℝ) * (N : ℝ)^(-ε) < #(P+B)) ∨
    (∀ C : Finset K, C.Nonempty → 0 ∉ C → #C ≤ N →
      (#P * #C : ℝ) * (N : ℝ)^(-ε) < #(P*C)) := by
  by_cases hs : ∀ B : Finset K, B.Nonempty → #B ≤ N →
      (#P * #B : ℝ) * (N : ℝ)^(-ε) < #(P+B)
  · exact Or.inl hs
  push Not at hs
  obtain ⟨B,hb,nb,fail⟩ := hs
  exact Or.inr fun C hc zc nc => (h K P B C hp hb hc zp zc np nb nc dp).resolve_left fail.not_gt

private theorem iterateBound (s : ℕ → ℕ) {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ i < k, q * (s i : ℝ) ≤ s (i+1)) :
    (s 0 : ℝ) * q^k ≤ s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ q]
    exact (mul_le_mul_of_nonneg_left (ih (fun i hi => step i (by omega))) hq).trans
      (step k (Nat.lt_succ_self k))

private theorem omitZero {D : Finset K} (h : 0 ∉ D) (n : ℕ) : 0 ∉ D^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mem_mul]
    rintro ⟨a,ha,b,hb,he⟩
    exact (mul_eq_zero.mp he).elim (fun e => ih (e ▸ ha)) (fun e => h (e ▸ hb))

theorem grow (h : ThreeAt d N ε) {P D : Finset K} (hp : P.Nonempty) (sub : P ⊆ D)
    (zd : 0 ∉ D) (size : #D^(k+1) ≤ N) (dp : ∀ a ∈ P, Low d a) :
    (#D : ℝ) * ((#P : ℝ) * (N : ℝ)^(-ε))^k ≤
      max (#((k+1) • D) : ℝ) (#(D^(k+1)) : ℝ) := by
  have hd := hp.mono sub
  have sp {n : ℕ} (hn : n ≤ k+1) : #D^n ≤ N :=
    (Nat.pow_le_pow_right hd.card_pos hn).trans size
  have np : #P ≤ N := (card_le_card sub).trans (by simpa using sp (n := 1) (by omega))
  let q := (#P : ℝ) * (N : ℝ)^(-ε)
  have hq : 0 ≤ q := by unfold q; positivity
  rcases chooseSide h hp (fun e => zd (sub e)) np dp with hs | hm
  · apply le_max_of_le_left
    have step (i) (hi : i < k) : q * (#((i+1) • D) : ℝ) ≤ #((i+1+1) • D) := by
      have ans := hs _ hd.nsmul (card_nsmul_le.trans (sp (n := i+1) (by omega)))
      unfold q
      rw [mul_right_comm, succ_nsmul' D (i+1)]
      exact ans.le.trans (Nat.cast_le.mpr (card_le_card (add_subset_add sub (Subset.refl _))))
    simpa using iterateBound (k := k) (fun i => #((i+1) • D)) hq step
  · apply le_max_of_le_right
    have step (i) (hi : i < k) : q * (#(D^(i+1)) : ℝ) ≤ #(D^(i+1+1)) := by
      have ans := hm _ hd.pow (omitZero zd (i+1)) (card_pow_le.trans (sp (by omega)))
      unfold q
      rw [mul_right_comm, pow_succ' D (i+1)]
      exact ans.le.trans (Nat.cast_le.mpr (card_le_card (mul_subset_mul sub (Subset.refl _))))
    simpa using iterateBound (k := k) (fun i => #(D^(i+1))) hq step

omit [CharZero K] in
theorem half_erase (A : Finset K) (h : 2 ≤ #A) :
    (A.erase 0).Nonempty ∧ (#A : ℝ) ≤ 2 * #(A.erase 0) := by
  have hc : #A ≤ 2 * #(A.erase 0) := by
    by_cases hz : 0 ∈ A
    · rw [card_erase_of_mem hz]; omega
    · rw [erase_eq_of_notMem hz]; omega
  exact ⟨card_pos.mp (by omega), by exact_mod_cast hc⟩

/-- If a subset X has small individual degrees then each additional slot
contributes essentially |X|, even when A is otherwise unrestricted. -/
def Joint : Prop :=
  ∀ d k : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
    ∀ (K : Type) [Field K] [CharZero K], ∀ A X : Finset K,
      n₀ ≤ #A → X ⊆ A → (∀ x ∈ X, Low d x) →
      (#A : ℝ) * (#X : ℝ)^k * (#A : ℝ)^(-ε) ≤
        max (#((k+1) • A) : ℝ) (#(A^(k+1)) : ℝ)

def JointAt (d k n : ℕ) (ε : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L], ∀ A X : Finset L,
    n ≤ #A → X ⊆ A → (∀ x ∈ X, Low d x) →
    (#A : ℝ) * (#X : ℝ)^k * (#A : ℝ)^(-ε) ≤
      max (#((k+1) • A) : ℝ) (#(A^(k+1)) : ℝ)

theorem jointAt {n₁ n₂ : ℕ} (hε : 0 < ε)
    (three' : ∀ N : ℕ, n₁ ≤ N → ThreeAt d N ((ε / (2*((k:ℝ)+1))) / ((k:ℝ)+1)))
    (two : ∀ N : ℕ, n₂ ≤ N → 2 ≤ (N:ℝ)^(ε/(2*((k:ℝ)+1)))) :
    JointAt d k (max 2 (max n₁ n₂)) ε := by
  let b := (k : ℝ) + 1
  have pb : 0 < b := by unfold b; positivity
  let α := ε/(2*b)
  have pa : 0 < α := by unfold α; positivity
  let η := α/b
  intro L _ _ A X hn sub dx
  have pn : 2 ≤ #A := by omega
  have p : 0 < (#A : ℝ) := by exact_mod_cast (show 0 < #A by omega)
  have pn' : (1 : ℝ) < #A := by exact_mod_cast (show 1 < #A by omega)
  by_cases small : #X ≤ 1
  · apply le_max_of_le_left
    have hx : (#X : ℝ)^k ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast small)
    have hi := Real.rpow_lt_one_of_one_lt_of_neg pn' (neg_neg_of_pos hε)
    exact (mul_le_of_le_one_right (by positivity) hi.le).trans
      ((mul_le_of_le_one_right p.le hx).trans (Nat.cast_le.mpr
        (card_le_card_nsmul (by omega))))
  let D := A.erase 0
  let P := X.erase 0
  have hsub : P ⊆ D := erase_subset_erase _ sub
  have sp : D ⊆ A := erase_subset _ _
  obtain ⟨hp, hp'⟩ := half_erase X (by omega)
  have ha' := (half_erase A pn).2
  have hN : n₁ ≤ #A^(k+1) :=
    (show n₁ ≤ #A by omega).trans (by
      simpa using Nat.pow_le_pow_right (show 0 < #A by omega) (show 1 ≤ k+1 by omega))
  have raw := grow (k := k) (d := d) (ε := η) (three' _ hN) hp hsub (notMem_erase _ _)
    (Nat.pow_le_pow_left (card_le_card sp) _) (fun x h => dx _ (mem_of_mem_erase h))
  have hw : ((↑(#A ^ (k+1)) : ℝ) ^ (-η)) = (#A : ℝ)^(-α) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul p.le, Nat.cast_add, Nat.cast_one,
      mul_neg, show ((k : ℝ)+1) * η = α from mul_div_cancel₀ _ pb.ne']
  rw [hw] at raw
  have h2 := two #A (by omega)
  have fac : (#A : ℝ)^(-(2*α)) = (#A : ℝ)^(-α) * (#A : ℝ)^(-α) := by
    rw [← Real.rpow_add p]; congr 1; ring
  have half (x y : ℝ) (hy : 0 ≤ y) (h : x ≤ 2*y) : x * (#A : ℝ)^(-α) ≤ y := by
    rw [Real.rpow_neg p.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h.trans (by rw [mul_comm y]; gcongr)
  have fac' : ε = 2*α*b := by unfold α; field_simp
  calc
    _ = (#A * (#A : ℝ)^(-(2*α))) * (#X * (#A : ℝ)^(-(2*α)))^k := by
      rw [mul_pow, ← Real.rpow_mul_natCast p.le]
      have he : -ε = -(2*α) + -(2*α) * (k : ℝ) := by rw [fac']; unfold b; ring
      rw [he, Real.rpow_add p]
      ring
    _ ≤ (#D : ℝ) * (#P * (#A : ℝ)^(-α))^k := by
      rw [fac, ← mul_assoc, ← mul_assoc (#X : ℝ)]
      have a0 := Real.rpow_nonneg p.le (-α)
      have h1 : (#A : ℝ) * (#A : ℝ)^(-α) * (#A : ℝ)^(-α) ≤ #D :=
        (mul_le_of_le_one_right (mul_nonneg p.le a0)
          (Real.rpow_lt_one_of_one_lt_of_neg pn' (neg_neg_of_pos pa)).le).trans
          (half _ _ (Nat.cast_nonneg #D) ha')
      have h2' : (#X : ℝ) * (#A : ℝ)^(-α) ≤ #P := half _ _ (Nat.cast_nonneg #P) hp'
      have x0 := mul_nonneg (Nat.cast_nonneg #X) a0
      exact mul_le_mul h1 (pow_le_pow_left₀ (mul_nonneg x0 a0)
        (mul_le_mul_of_nonneg_right h2' a0) _) (pow_nonneg (mul_nonneg x0 a0) _)
          (Nat.cast_nonneg _)
    _ ≤ _ := raw.trans (max_le_max
      (Nat.cast_le.mpr (card_le_card (nsmul_subset_nsmul_left sp)))
      (Nat.cast_le.mpr (card_le_card (pow_subset_pow_left sp))))

theorem joint (input : Three) : Joint := by
  intro d k hd ε hε
  let b := (k : ℝ) + 1
  have pb : 0 < b := by unfold b; positivity
  let α := ε/(2*b)
  have pa : 0 < α := by unfold α; positivity
  let η := α/b
  have pe : 0 < η := by unfold η; positivity
  obtain ⟨n₁,three'⟩ := input d hd η pe
  obtain ⟨n₂,two⟩ := eventuallyPower pa 2
  exact ⟨_, jointAt hε three' two⟩
end IDSP
