import Extract

/-! Stabilizer recovery for disjoint pairs. No normality of the pivot field is needed. -/
open Finset Module IntermediateField
open scoped Classical
noncomputable section
namespace IDSP
variable {L : Type} [Field L] [NumberField L]

def St (x : L) : Subgroup Gal(L/ℚ) := MulAction.stabilizer _ x

@[simp] theorem mem_St {σ : Gal(L/ℚ)} {x : L} : σ ∈ St x ↔ σ x = x := Iff.rfl

theorem st_index [IsGalois ℚ L] (x : L) : (St x).index = (minpoly ℚ x).natDegree := by
  have h : St x = (ℚ⟮x⟯).fixingSubgroup := by
    apply le_antisymm
    · rw [← le_iff_le, adjoin_simple_le_iff, mem_fixedField_iff]
      exact fun _ h => h
    · intro σ hσ
      exact (mem_fixingSubgroup_iff _ _).mp hσ _ (mem_adjoin_simple_self _ _)
  rw [h, ← finrank_eq_fixingSubgroup_index, adjoin.finrank (IsIntegral.of_finite ℚ x)]

variable {H : Subgroup Gal(L/ℚ)} {a b c d : L}

def trH (H : Subgroup Gal(L/ℚ)) (x : L) := ∑ σ : H, σ.val x

theorem tr_sub (H : Subgroup Gal(L/ℚ)) (x y : L) :
    trH H (x - y) = trH H x - trH H y := by simp [trH, sum_sub_distrib]

theorem tr_fix {x : L} (hx : x ∈ fixedField H) :
    trH H x = (Fintype.card H : L) * x := by
  have h : ∀ g : H, g.val x = x := fun g => (mem_fixedField_iff _ _).mp hx _ g.property
  simp [trH, h]

theorem tr_diff {τ : Gal(L/ℚ)} (ht : τ ∈ H) (z : L) :
    trH H (τ z - z) = 0 := by
  rw [tr_sub, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.mulRight (⟨τ, ht⟩ : H)) (fun g : H => g.val z)

theorem recover (ha : St a ≤ H) (good : Good St H a b) {σ : Gal(L/ℚ)} (hs : σ ∈ H) :
    ∃ τ ∈ H, τ a = σ a ∧ τ b = b ∧ τ (σ b) = σ b := by
  obtain ⟨τ, ht, s, h, he⟩ := Subgroup.mem_sup_of_normal_left.mp (good hs)
  have htH : τ ∈ H := by
    simpa [← he] using H.mul_mem hs (H.inv_mem (ha h))
  refine ⟨τ, htH, ?_, mem_St.mp ((St b).normalCore_le ht), ?_⟩
  · rw [← he, AlgEquiv.mul_apply, mem_St.mp h]
  · have h' : (σ⁻¹ * τ * (σ⁻¹)⁻¹) b = b := ht σ⁻¹
    simpa [AlgEquiv.mul_apply] using congrArg σ h'

theorem fix_sum (ha : St a ≤ H) (g : Good St H a b) :
    H ⊓ St (a+b) ≤ St a ⊓ St b := by
  intro σ hs
  obtain ⟨τ, ht, hta, htb, ht'⟩ := recover ha g hs.1
  have hs' := mem_St.mp hs.2
  rw [map_add, ← hta] at hs'
  have hd : τ a - a = b - σ b := by rw [sub_eq_sub_iff_add_eq_add]; exact hs'.trans (add_comm _ _)
  have hfix : τ (τ a - a) = τ a - a := by rw [hd, map_sub, htb, ht']
  have h : τ a = a := by
    by_contra hn
    have e : τ (a / (τ a - a)) - a / (τ a - a) = 1 := by
      rw [map_div₀, hfix, ← sub_div, div_self (sub_ne_zero.mpr hn)]
    have hc := tr_diff ht (a / (τ a - a))
    rw [e, tr_fix (one_mem _), mul_one] at hc
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hc
  rw [h] at hs'
  exact ⟨mem_St.mpr (hta.symm.trans h), mem_St.mpr (add_left_cancel hs')⟩

theorem fix_prod (ha : St a ≤ H) (g : Good St H a b)
    (za : a ≠ 0) (zb : b ≠ 0) (hn : trH H a ≠ 0) :
    H ⊓ St (a*b) ≤ St a ⊓ St b := by
  intro σ hs
  obtain ⟨τ, ht, hta, htb, ht'⟩ := recover ha g hs.1
  have hs' := mem_St.mp hs.2
  rw [map_mul, ← hta] at hs'
  have hd : τ a / a = b / σ b := by
    rw [div_eq_div_iff za ((map_ne_zero σ).mpr zb)]
    exact hs'.trans (mul_comm _ _)
  have hfix : τ (τ a / a - 1) = τ a / a - 1 := by rw [hd, map_sub, map_div₀, htb, ht', map_one]
  have h : τ a = a := by
    by_contra ne
    have hne : τ a / a - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq za).mp ne)
    have e : τ (a / (τ a / a - 1)) - a / (τ a / a - 1) = a := by
      rw [map_div₀, hfix, ← sub_div, div_eq_iff hne, mul_sub, mul_div_cancel₀ _ za, mul_one]
    exact hn (e ▸ tr_diff ht (a / (τ a / a - 1)))
  rw [h] at hs'
  exact ⟨mem_St.mpr (hta.symm.trans h), mem_St.mpr (mul_left_cancel₀ za hs')⟩

end IDSP
