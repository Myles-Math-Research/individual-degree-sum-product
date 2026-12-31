import Rigidity

open Finset Module IntermediateField
open scoped Classical Pointwise
noncomputable section
namespace IDSP

section Separation
variable {F V : Type} [Field F] [Infinite F] [AddCommGroup V] [Module F V]

theorem avoid (F : Type) [Field F] [Infinite F] [Module F V] (s : Finset V)
    (nz : ∀ x ∈ s, x ≠ 0) : ∃ f : V →ₗ[F] F, ∀ x ∈ s, f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f, hf⟩ := ih (fun y hy => nz y (mem_insert_of_mem hy))
    obtain ⟨g, hg⟩ := Projective.exists_dual_ne_zero F (nz x (mem_insert_self _ _))
    obtain ⟨t, ht⟩ := ((insert x s).image (fun y => -(f y) / g y)).exists_notMem
    refine ⟨f + t • g, fun y hy hb => ?_⟩
    change f y + t * g y = 0 at hb
    by_cases hz : g y = 0
    · rcases mem_insert.mp hy with rfl | hy'
      · exact hg hz
      · exact hf _ hy' (by simpa [hz] using hb)
    · apply ht
      refine mem_image.mpr ⟨y, hy, (div_eq_iff hz).mpr ?_⟩
      exact (eq_neg_of_add_eq_zero_right hb).symm

theorem separate (F : Type) [Field F] [Infinite F] [Module F V] (s : Finset V) :
    ∃ f : V →ₗ[F] F, Set.InjOn f ↑s := by
  let D := ((s ×ˢ s).image (fun p => p.1 - p.2)).erase 0
  obtain ⟨f, hf⟩ := avoid F D (fun _ h => (mem_erase.mp h).1)
  refine ⟨f, ?_⟩
  intro x hx y hy he
  by_contra h
  exact hf (x-y) (mem_erase.mpr ⟨sub_ne_zero.mpr h,
    mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩) (by rw [map_sub, he, sub_self])
end Separation

variable {L : Type} [Field L] [NumberField L]
variable {H : Subgroup Gal(L/ℚ)} {a b a' b' : L}

def label (H : Subgroup Gal(L/ℚ)) (a b : L) := (H ⊓ St a, H ⊓ St b)

theorem joint_fixed (ha : St a ≤ H) (g : Good St H a b) {z : L}
    (h₁ : H ⊓ St a ≤ St z) (h₂ : H ⊓ St b ≤ St z) : z ∈ fixedField H := by
  rw [mem_fixedField_iff]
  intro σ hs
  obtain ⟨τ, ht, s, h, he⟩ := Subgroup.mem_sup_of_normal_left.mp (g hs)
  have htH : τ ∈ H := by simpa [← he] using H.mul_mem hs (H.inv_mem (ha h))
  rw [← he, AlgEquiv.mul_apply, mem_St.mp (h₁ ⟨ha h,h⟩),
    mem_St.mp (h₂ ⟨htH,(St b).normalCore_le ht⟩)]

theorem unique_sum (ha : St a ≤ H) (g : Good St H a b)
    (ht : trH H a = 0) (ht' : trH H a' = 0)
    (hl : label H a b = label H a' b') (he : a+b = a'+b') :
    (a,b) = (a',b') := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hl
  have hfix : a - a' ∈ fixedField H := by
    apply joint_fixed ha g
    · intro σ hσ
      have hσ' := h₁ ▸ hσ
      exact mem_St.mpr (by rw [map_sub, mem_St.mp hσ.2, mem_St.mp hσ'.2])
    · rw [show a - a' = b' - b by rw [sub_eq_sub_iff_add_eq_add]; exact he.trans (add_comm _ _)]
      intro σ hσ
      have hσ' := h₂ ▸ hσ
      exact mem_St.mpr (by rw [map_sub, mem_St.mp hσ.2, mem_St.mp hσ'.2])
  have hc := tr_fix hfix
  rw [tr_sub, ht, ht', sub_zero, eq_comm] at hc
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  subst a'
  exact Prod.ext rfl (add_left_cancel he)

theorem project_prod (ha : St a ≤ H) (g : Good St H a b)
    (za : a' ≠ 0) (zb : b ≠ 0)
    (hl : label H a b = label H a' b') (he : a*b = a'*b')
    (f : L →ₗ[fixedField H] fixedField H) : f a * f b = f a' * f b' := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hl
  have hr : a / a' = b' / b := (div_eq_div_iff za zb).mpr (he.trans (mul_comm _ _))
  have hfix : a / a' ∈ fixedField H := by
    apply joint_fixed ha g
    · intro σ hσ
      have hσ' := h₁ ▸ hσ
      exact mem_St.mpr (by rw [map_div₀, mem_St.mp hσ.2, mem_St.mp hσ'.2])
    · rw [hr]
      intro σ hσ
      have hσ' := h₂ ▸ hσ
      exact mem_St.mpr (by rw [map_div₀, mem_St.mp hσ.2, mem_St.mp hσ'.2])
  let r : fixedField H := ⟨a/a', hfix⟩
  have ha' : r • a' = a := div_mul_cancel₀ _ za
  have hb' : r • b = b' := by change a / a' * b = b'; rw [hr, div_mul_cancel₀ _ zb]
  rw [← ha', ← hb', map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_left_comm]

end IDSP
