import Targets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Localize an expansion failure to bounded distance in the collision graph.
This part applies to any binary operation. -/
open Finset
open scoped Classical
noncomputable section
namespace IDSP

variable {K : Type} (op : K → K → K) {A B : Finset K} {t q : ℝ} {r : ℕ}

private theorem exclusive (hb : B.Nonempty)
    (h : (#(image₂ op A B) : ℝ) ≤ t * #B) :
    ∃ U ⊆ B, U.Nonempty ∧ ∀ V W : Finset K, V ⊆ U → W ⊆ U →
      (∀ a ∈ A, ∀ x ∈ V, ∀ b ∈ A, ∀ y ∈ U, op a x = op b y → y ∈ W) →
      (#(image₂ op A V) : ℝ) ≤ t * #W := by
  let D := B.powerset.filter fun U => U.Nonempty ∧ (#(image₂ op A U) : ℝ) ≤ t * #U
  have hD : B ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hb,h⟩
  obtain ⟨U, hu, hmin⟩ := D.exists_min_image card ⟨B,hD⟩
  obtain ⟨hs, hn, he⟩ := mem_filter.mp hu
  have hub := mem_powerset.mp hs
  refine ⟨U, hub, hn, fun V W hv hw hstep => ?_⟩
  by_cases hwe : W.Nonempty
  · have hrest : t * (#(U \ W) : ℝ) ≤ #(image₂ op A (U \ W)) := by
      by_contra! hlt
      have hn' : (U \ W).Nonempty := by
        by_contra! hem
        simp [hem] at hlt
      exact (card_lt_card (sdiff_ssubset hw hwe)).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hub),hn',hlt.le⟩))
    have hdis : Disjoint (image₂ op A V) (image₂ op A (U \ W)) := by
      apply disjoint_left.mpr
      intro z h₁ h₂
      obtain ⟨a,ha,x,hx,rfl⟩ := mem_image₂.mp h₁
      obtain ⟨b,hb',y,hy,eq⟩ := mem_image₂.mp h₂
      exact (mem_sdiff.mp hy).2 (hstep _ ha _ hx _ hb' _ (mem_sdiff.mp hy).1 eq.symm)
    have monotone {Y : Finset K} (hy : Y ⊆ U) : image₂ op A Y ⊆ image₂ op A U := by
      apply image₂_subset_iff.mpr
      exact fun a ha y hY => mem_image₂.mpr ⟨a,ha,y,hy hY,rfl⟩
    have hcard := card_le_card (union_subset (monotone hv) (monotone (sdiff_subset : U \ W ⊆ U)))
    rw [card_union_of_disjoint hdis] at hcard
    have cc : (#(image₂ op A V) : ℝ) + #(image₂ op A (U \ W)) ≤ #(image₂ op A U) := by
      exact_mod_cast hcard
    rw [← card_sdiff_add_card_eq_card hw, Nat.cast_add, mul_add] at he
    linarith only [cc, he, hrest]
  · have hem : image₂ op A V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨a,ha,x,hx,rfl⟩ := mem_image₂.mp hz
      exact hwe ⟨x,hstep _ ha _ hx _ ha _ (hv hx) rfl⟩
    simp [hem, not_nonempty_iff_eq_empty.mp hwe]

theorem localize (hb : B.Nonempty) (h : (#(image₂ op A B) : ℝ) ≤ t * #B)
    (ht : 0 ≤ t) (hq : 1 ≤ q) (hr : 0 < r) (hsize : (#B : ℝ) ≤ q ^ r)
    (norm : K → K → K) (P : ℕ → K → Prop)
    (init : ∀ c ∈ B, P 0 (norm c c))
    (inj : ∀ c ∈ B, Function.Injective (norm c))
    (comm : ∀ c ∈ B, ∀ a x, norm c (op a x) = op a (norm c x))
    (step : ∀ c ∈ B, ∀ i, ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ∀ y ∈ B,
      op a x = op b y → P i (norm c x) → P (i+1) (norm c y))
    (mono : ∀ {i j x}, i ≤ j → P i x → P j x) :
    ∃ V : Finset K, V.Nonempty ∧ #V ≤ #B ∧ (∀ x ∈ V, P r x) ∧
      (#(image₂ op A V) : ℝ) ≤ t * q * #V := by
  obtain ⟨U, hub, ⟨c,hc⟩, small⟩ := exclusive op hb h
  have cb := hub hc
  let ball (i : ℕ) := U.filter fun x => P i (norm c x)
  have hc' (i) : c ∈ ball i := mem_filter.mpr ⟨hc, mono (Nat.zero_le _) (init _ cb)⟩
  have slow : ∃ i < r, (#(ball (i+1)) : ℝ) ≤ q * #(ball i) := by
    by_contra! hfast
    have grow (i : ℕ) (hi : i ≤ r) : q^i ≤ (#(ball i) : ℝ) := by
      induction i with
      | zero =>
        rw [pow_zero]
        exact_mod_cast (show 1 ≤ #(ball 0) from card_pos.mpr ⟨c,hc' 0⟩)
      | succ i ih =>
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
          (hfast i hi).le
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hcard : (#(ball (i+1)) : ℝ) ≤ #B := by
      exact_mod_cast card_le_card ((filter_subset _ U).trans hub : ball (i+1) ⊆ B)
    rw [pow_succ'] at hsize
    exact (hfast i (Nat.lt_succ_self _)).not_ge ((hcard.trans hsize).trans
      (mul_le_mul_of_nonneg_left (grow i (by omega)) (by linarith)))
  obtain ⟨i, hi, hs⟩ := slow
  have ih := inj _ cb
  refine ⟨(ball i).image (norm c), (show (ball i).Nonempty from ⟨c,hc' i⟩).image _, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ ih]
    exact card_le_card ((filter_subset _ U).trans hub)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mono hi.le (mem_filter.mp hy).2
  · have ans := small (ball i) (ball (i+1)) (filter_subset _ _) (filter_subset _ _)
      (fun a ha x hx b hb' y hy eq =>
        mem_filter.mpr ⟨hy,step c cb i a ha b hb' x (hub (mem_filter.mp hx).1) y (hub hy)
          eq (mem_filter.mp hx).2⟩)
    have hh : image₂ op A ((ball i).image (norm c)) = (image₂ op A (ball i)).image (norm c) := by
      rw [image₂_image_right, image_image₂]
      simp only [comm c cb]
    rw [hh, card_image_of_injective _ ih, card_image_of_injective _ ih, mul_assoc]
    exact ans.trans (mul_le_mul_of_nonneg_left hs ht)

end IDSP
