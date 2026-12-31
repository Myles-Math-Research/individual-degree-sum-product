import Mix

open Finset
open scoped Classical Pointwise
noncomputable section
namespace IDSP

/-- The small two-term sets used here are an independent external input. -/
def SmallPairs (c : ℝ) : Prop :=
  ∀ n₀ : ℕ, ∃ S : Finset ℝ, n₀ ≤ #S ∧
    max (#(S+S) : ℝ) (#(S*S) : ℝ) ≤ (#S : ℝ)^(2-c)

private theorem iteration (T : ℕ → ℝ) (k : ℕ) {t y u m : ℝ}
    (ht : 0 < t) (hty : t ≤ y) (hm : 0 ≤ m) (hm' : 2*m ≤ t) (hu : 0 ≤ u)
    (saving : (k = 0 ∧ 2*u ≤ y*t) ∨ 2*u ≤ t^2)
    (h0 : T 0 = 1) (h1 : T 1 = y)
    (step : ∀ i : ℕ, T (i+2) ≤ u*T i + y*m^(i+1)) :
    T (k+2) ≤ y*t^(k+1) := by
  have hy := ht.le.trans hty
  rcases saving with ⟨rfl, h⟩ | h
  · have h' := step 0
    rw [h0, mul_one, pow_one] at h'
    rw [pow_one]
    linarith only [h',h,mul_le_mul_of_nonneg_left hm' hy]
  have half (i : ℕ) : 2*m^(i+1) ≤ t^(i+1) := by
    rw [pow_succ, pow_succ,mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ hm (by linarith) _) hm' (by positivity)
      (pow_nonneg ht.le _)
  have bound (n : ℕ) : T n * t ≤ y*t^n := by
    induction n using Nat.twoStepInduction with
    | zero => simpa [h0] using hty
    | one => simp [h1]
    | more i ih _ =>
      have a := mul_le_mul_of_nonneg_left ih hu
      have b := mul_le_mul_of_nonneg_right h (show 0 ≤ y*t^i by positivity)
      have c := mul_le_mul_of_nonneg_left (half i) (show 0 ≤ y*t by positivity)
      have d := mul_le_mul_of_nonneg_right (step i) ht.le
      rw [pow_succ t] at c
      rw [pow_add]
      linarith only [a,b,c,d]
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc, ← pow_succ]
  exact bound _

private theorem integers (m : ℕ) :
    ∃ R : Finset ℝ, #R = m ∧ ∀ x ∈ R, Low 1 x := by
  refine ⟨(range m).image Nat.cast, ?_, ?_⟩
  · rw [card_image_of_injective _ Nat.cast_injective, card_range]
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact ⟨isIntegral_natCast _, (minpoly.natDegree_eq_one_iff.mpr ⟨(a : ℚ), by simp⟩).le⟩

set_option maxHeartbeats 600000 in
/-- Sharpness at h = k + 2. The loss per extra slot is s = δ/(h−1). -/
theorem sharpness {c s : ℝ} (input : SmallPairs c) (k : ℕ)
    (pos : 0 < s) (hd : s < 1) (hc : (k = 0 ∧ s < c) ∨ 2*s < c) (n₀ : ℕ) :
    ∃ A : Finset ℝ, n₀ ≤ #A ∧
      max (#((k+2) • A) : ℝ) (#(A^(k+2)) : ℝ) ≤ (#A : ℝ)^((k:ℝ)+2-((k:ℝ)+1)*s) ∧
      (#A : ℝ)^(1-s) / 8 ≤ #(A.filter (Low 1)) := by
  let p := 1-s
  have hp : 0 < p := sub_pos.mpr hd
  have hp' : p ≤ 1 := sub_le_self _ pos.le
  let a := if k = 0 then s else 2*s
  have ac : a < c := by
    unfold a
    split <;> rcases hc with ⟨e,h⟩|h <;> first | linarith | omega
  obtain ⟨n₁,h₁⟩ := eventuallyPower hp 4
  obtain ⟨n₂,h₂⟩ := eventuallyPower (sub_pos.mpr ac) 2
  obtain ⟨S,hn,small⟩ := input (max 1 (max n₀ (max n₁ n₂)))
  have hx : 1 ≤ (#S : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hl := h₁ #S (by omega)
  have hu : (#S : ℝ)^p ≤ #S := (Real.rpow_le_rpow_of_exponent_le hx hp').trans_eq
    (Real.rpow_one _)
  obtain ⟨R,hr,dr⟩ := integers ⌊(#S : ℝ)^p/2⌋₊
  have hr' : 2 * (#R : ℝ) ≤ (#S : ℝ)^p := by
    rw [hr]
    linarith only [Nat.floor_le (show 0 ≤ (#S : ℝ)^p/2 by positivity)]
  have lb : (#S : ℝ)^p ≤ 4 * #R := by
    rw [hr]
    linarith only [hl,Nat.lt_floor_add_one ((#S : ℝ)^p/2)]
  have nr : #R ≤ #S := by exact_mod_cast (show (#R : ℝ) ≤ #S by linarith)
  have ns : #S ≤ #(S ∪ R) := card_le_card subset_union_left
  have na : (#(S ∪ R) : ℝ) ≤ 2 * #S := by
    exact_mod_cast ((card_union_le S R).trans (by omega : #S+#R ≤ 2*#S))
  refine ⟨S ∪ R, by omega, ?_, ?_⟩
  · let x := (#S : ℝ)
    let y := (#(S ∪ R) : ℝ)
    have px : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have xy : x ≤ y := Nat.cast_le.mpr ns
    have py := px.trans_le xy
    have save : 2*x^(2-c) ≤ x^(2-a) := by
      apply le_trans (mul_le_mul_of_nonneg_right (h₂ #S (by omega)) (Real.rpow_nonneg px.le _))
      rw [← Real.rpow_add px, show c-a+(2-c) = 2-a by ring]
    have cut : (k = 0 ∧ 2*x^(2-c) ≤ y*x^p) ∨ 2*x^(2-c) ≤ (x^p)^2 := by
      by_cases e : k = 0
      · left
        refine ⟨e,save.trans ?_⟩
        rw [show 2-a = 1+p by simp [a,e,p]; ring, Real.rpow_add px, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right xy (Real.rpow_nonneg px.le _)
      · right
        apply save.trans_eq
        rw [show 2-a = p+p by simp [a,e,p]; ring, Real.rpow_add px, sq]
    have go (T : ℕ → ℝ) (h0 : T 0 = 1) (h1 : T 1 = y)
        (step : ∀ i : ℕ, T (i+2) ≤ x^(2-c)*T i + y*(#R : ℝ)^(i+1)) :
        T (k+2) ≤ y^((k:ℝ)+2-((k:ℝ)+1)*s) := by
      calc
        _ ≤ y*(x^p)^(k+1 : ℕ) := iteration T k (Real.rpow_pos_of_pos px _)
          (hu.trans xy) (Nat.cast_nonneg _) hr' (by positivity) cut h0 h1 step
        _ ≤ y*(y^p)^(k+1 : ℕ) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow px.le xy hp.le) _) py.le
        _ = _ := by
          rw [← Real.rpow_mul_natCast py.le, Nat.cast_add, Nat.cast_one,
            show (k:ℝ)+2-((k:ℝ)+1)*s = 1+p*((k:ℝ)+1) by unfold p; ring,
            Real.rpow_add py, Real.rpow_one]
    have ss := max_le_iff.mp small
    apply max_le
    · apply go (fun i => (#(i • (S ∪ R)) : ℝ)) (by simp) (by simp [y])
      intro i
      have ha := Nat.cast_le (α := ℝ) |>.mpr (mixSum S R i)
      push_cast at ha
      exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_right ss.1 (Nat.cast_nonneg #(i • (S ∪ R)))) _)
    · apply go (fun i => (#((S ∪ R)^i) : ℝ)) (by simp) (by simp [y])
      intro i
      have ha := Nat.cast_le (α := ℝ) |>.mpr (mixProduct S R i)
      push_cast at ha
      exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_right ss.2 (Nat.cast_nonneg #((S ∪ R)^i))) _)
  · have sub : R ⊆ (S ∪ R).filter (Low 1) :=
      fun x hx' => mem_filter.mpr ⟨mem_union_right _ hx', dr x hx'⟩
    apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
    have b := Real.rpow_le_rpow (by positivity) na hp.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at b
    have v := (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      hp').trans_eq (Real.rpow_one _)
    change (#(S ∪ R) : ℝ)^p / 8 ≤ _
    linarith only [b,lb,mul_le_mul_of_nonneg_right v (Real.rpow_nonneg (Nat.cast_nonneg #S) p)]

end IDSP
