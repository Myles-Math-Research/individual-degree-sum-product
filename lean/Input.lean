import Applications

/-! Interfaces to the two published forms. Neither external proof is imported. -/

open Finset Module
open scoped Classical Pointwise
namespace IDSP

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- The ThreeSets conjunct in the readable AAC statements, with threshold parameter. -/
def Reciprocal (threshold : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty →
  0 ∉ A → 0 ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → threshold d n ≤ N →
  Expands (1 / (n + 1 : ℝ)) N A B C

def AAC : Prop := Reciprocal (fun d n => tower 9 (10^9 * (n+1)^2 + d))

/-- The alternate explicit three-set theorem uses the actual field degree. -/
def Sernau : Prop :=
  ∀ (n : ℕ) {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {A B C : Finset K}, A.Nonempty → B.Nonempty → C.Nonempty → 0 ∉ A → 0 ∉ C →
    ∀ {N : ℕ}, #A ≤ N → #B ≤ N → #C ≤ N →
    tower 9 (700 * (n+1) + finrank ℚ K) ≤ N →
      (#A * #B : ℝ) * (N : ℝ)^(-(1 / (n+1) : ℝ)) < #(A+B) ∨
      (#A * #C : ℝ) * (N : ℝ)^(-(1 / (n+1) : ℝ)) < #(A*C)

theorem towerMono (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ h => h
  | succ h ih => exact fun _ _ h' => Nat.pow_le_pow_right (by decide : 0 < 2) (ih h')

theorem reciprocalS (hyp : Sernau) :
    Reciprocal (fun d n => tower 9 (700 * (n+1) + d)) := by
  intro d n K _ _ hk A B C N ha hb hc za zc na nb nc large
  exact hyp n ha hb hc za zc na nb nc
    ((towerMono 9 (Nat.add_le_add_left hk _)).trans large)

theorem fieldOfReciprocal {T : ℕ → ℕ → ℕ} (hyp : Reciprocal T)
    {d n N : ℕ} {ε : ℝ} (large : T d n ≤ N) (hn : 1 ≤ N)
    (he : 1 / (n+1 : ℝ) ≤ ε) : AtField d N ε := by
  intro F _ _ hf A B C ha hb hc za zc na nb nc
  have h := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg he)
  exact (hyp d n F hf A B C N ha hb hc za zc na nb nc large).imp
    (fun hs => lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hs)
    (fun hm => lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hm)

theorem commonOfReciprocal {T : ℕ → ℕ → ℕ} (hyp : Reciprocal T) : Common := by
  intro d ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have h : 1 / (n+1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hε).mp (by linarith)
  exact ⟨max 1 (T d n), fun _ hN => fieldOfReciprocal hyp (by omega) (by omega) h⟩

theorem fromAAC (external : AAC) : Common := commonOfReciprocal external
theorem fromSernau (external : Sernau) : Common := commonOfReciprocal (reciprocalS external)

/-- A finite-size criterion allowing the individual degree to vary. The large
field only pays for a fixed reciprocal exponent at a given target accuracy. -/
theorem quantitative {T : ℕ → ℕ → ℕ} (hyp : Reciprocal T)
    {d N r n m : ℕ} {ε κ : ℝ} (hd : 1 ≤ d)
    (hN : 1 < (N : ℝ)) (hr : 0 < r) (hε : 0 < ε) (hκ : 0 < κ)
    (scale : ε/4 = 2 * (Nat.log 2 d + 1 : ℝ) * κ) (rad : 1 ≤ ε/2 * r)
    (largeE : 4 * (E ((d^2)^r) : ℝ) ≤ (N : ℝ)^κ)
    (largeM : 4 * (M d ((d^2)^r) : ℝ) ≤ (N : ℝ)^κ)
    (low : T (d/2) n ≤ N) (hn : 1 / (n+1 : ℝ) ≤ κ)
    (high : T d m ≤ N) (hm : 1 / (m+1 : ℝ) ≤ ε/4) : ThreeAt d N ε := by
  have hp : 1 ≤ N := Nat.one_le_cast.mp hN.le
  exact threeAt_of_field hd hN hr hε hκ scale rad largeE largeM
    (fieldOfReciprocal hyp low hp hn) (fieldOfReciprocal hyp high hp hm)

end IDSP
