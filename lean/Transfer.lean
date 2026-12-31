import Count

open Finset Module IntermediateField
open scoped Pointwise Classical
noncomputable section
namespace IDSP

def AtField (d N : ℕ) (η : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ A B C : Finset F, A.Nonempty → B.Nonempty → C.Nonempty → 0 ∉ A → 0 ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → Expands η N A B C

private theorem pay {a b x y z m r t u w j : ℝ}
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hu : 0 ≤ u) (hw : 0 ≤ w) (hm : 0 < m) (hr : 0 < r)
    (hs : a ≤ x * t) (hy : x ≤ 2*y)
    (herr : 4*j ≤ u*r) (hdef : 4*m*t*w ≤ u)
    (h : y*b*u < m*z + j*x*b/r) : a*b*w < z := by
  have he : j*x*b/r ≤ x*b*u/4 := by
    rw [div_le_iff₀ hr]
    calc
      _ = (4*j) * (x*b/4) := by ring
      _ ≤ u*r * (x*b/4) := mul_le_mul_of_nonneg_right herr (by positivity)
      _ = _ := by ring
  have hp : m * (a*b*w) ≤ x*b*u/4 := by
    calc
      _ ≤ m * (x*t*b*w) := by gcongr
      _ = (4*m*t*w) * (x*b/4) := by ring
      _ ≤ u * (x*b/4) := mul_le_mul_of_nonneg_right hdef (by positivity)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [h, he, hp, mul_le_mul_of_nonneg_right hy (mul_nonneg hb hu)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem onSelected {d e D N : ℕ} {η ε R T : ℝ} (input : AtField D N η)
    (hr : 1 ≤ R) (hu : (N : ℝ) ^ (-η) < 1)
    (herr : 4 * (E e : ℝ) ≤ (N : ℝ) ^ (-η) * R)
    (hdef : 4 * (M d e : ℝ) * T * (N : ℝ) ^ (-ε) ≤ (N : ℝ) ^ (-η))
    (A B C : Finset L) (_ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (za : 0 ∉ A) (zc : 0 ∉ C) (na : #A ≤ N) (nb : #B ≤ N) (nc : #C ≤ N)
    (da : ∀ a ∈ A, Low d a) (db : ∀ b ∈ B, Low e b) (dc : ∀ c ∈ C, Low e c)
    {H : Subgroup Gal(L/ℚ)} {X : Finset L} (sub : X ⊆ A) (hx : X.Nonempty)
    (hd : H.index ≤ D) (size : (#A : ℝ) ≤ #X * T) (reg : regular St H X R) :
    Expands ε N A B C := by
  have dx : ∀ a ∈ X, (St a).index ≤ d :=
    fun a h => (st_index a).le.trans (da a (sub h)).2
  have hB : ∀ b ∈ B, (St b).index ≤ e := fun b h => (st_index b).le.trans (db b h).2
  have hC : ∀ c ∈ C, (St c).index ≤ e := fun c h => (st_index c).le.trans (dc c h).2
  have hm : 0 < (M d e : ℝ) := by unfold M; positivity
  have hr' : 0 < R := by linarith
  have hs {Y : Finset L} (s : Y ⊆ X) :
      (#(Y+B) : ℝ) ≤ M d e * (#(A+B) : ℝ) := by
    have le := card_le_card (show Y+B ⊆ A+B from add_subset_add (s.trans sub) (Subset.refl B))
    have m1 : 1 ≤ M d e := by unfold M; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact le_trans (by exact_mod_cast le : (#(Y+B) : ℝ) ≤ #(A+B))
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast m1))
  let Y := X.filter fun a => trH H a = 0
  let Z := X.filter fun a => ¬trH H a = 0
  have hy : Y ⊆ X := filter_subset _ _
  have hz : Z ⊆ X := filter_subset _ _
  have part : #Y + #Z = #X := card_filter_add_card_filter_not _
  by_cases big : #X ≤ 2 * #Y
  · left
    have hp : 0 < #Y := by have := hx.card_pos; omega
    have ans := count hr reg hy dx hB (· + ·) Prod.mk
      (fun a b σ h => mem_St.mpr (by rw [map_add, mem_St.mp h.1, mem_St.mp h.2]))
      (fun a h b _ g => fix_sum (reg.1 _ (hy h)) g)
      (fun a h b _ g c h' z _ he hl => unique_sum (reg.1 _ (hy h)) g
        (mem_filter.mp h).2 (mem_filter.mp h').2 hl he)
    rw [image₂_mk_eq_product, card_product, Nat.cast_mul] at ans
    apply pay (by positivity) (by positivity) (by positivity) (by positivity) hm hr'
      size (by exact_mod_cast big : (#X : ℝ) ≤ 2 * #Y) herr hdef
    have pos : 0 < (#Y : ℝ) * #B := by have := hb.card_pos; positivity
    exact (mul_lt_of_lt_one_right pos hu).trans_le
      (ans.trans (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast
        (card_le_card (show Y+B ⊆ A+B from add_subset_add (hy.trans sub) (Subset.refl B)))) hm.le)
        le_rfl))
  · have big' : #X ≤ 2 * #Z := by omega
    have pos : Z.Nonempty := card_pos.mp (by have := hx.card_pos; omega)
    let U := insert (0 : L) (Z ∪ B ∪ C)
    let _ : DecidableEq (fixedField H) := fun x y => Classical.propDecidable (x = y)
    have : Infinite (fixedField H) := Infinite.of_injective (fun n : ℕ => (n : fixedField H)) Nat.cast_injective
    obtain ⟨f, hf⟩ := separate (fixedField H) U
    have iz : Set.InjOn f ↑Z := hf.mono (by intro x h; simp [U, h])
    have ib : Set.InjOn f ↑B := hf.mono (by intro x h; simp [U, h])
    have ic : Set.InjOn f ↑C := hf.mono (by intro x h; simp [U, h])
    have i0 : (0 : L) ∈ U := mem_insert_self _ _
    have nz {T : Finset L} (s : T ⊆ U) (h : 0 ∉ T) : 0 ∉ T.image f := by
      intro hm'
      obtain ⟨x,hx',he⟩ := mem_image.mp hm'
      exact h ((hf (s hx') i0 (he.trans (map_zero f).symm)) ▸ hx')
    have nz' := nz (show Z ⊆ U by intro x h; simp [U,h]) (fun h => za (sub (hz h)))
    have nc' := nz (show C ⊆ U by intro x h; simp [U,h]) zc
    have deg : finrank ℚ (fixedField H) ≤ D := by
      rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
      exact hd
    have ex := input (fixedField H) deg _ _ _ (pos.image f) (hb.image f) (hc.image f) nz' nc'
      (card_image_le.trans ((card_le_card (hz.trans sub)).trans na))
      (card_image_le.trans nb) (card_image_le.trans nc)
    unfold Expands at ex
    rw [card_image_of_injOn iz, card_image_of_injOn ib, card_image_of_injOn ic] at ex
    rcases ex with he | he
    · left
      apply pay (by positivity) (by positivity) (by positivity) (by positivity) hm hr'
        size (by exact_mod_cast big' : (#X : ℝ) ≤ 2 * #Z) herr hdef
      rw [← image_add f] at he
      apply he.trans_le
      exact le_trans (by exact_mod_cast (card_image_le (s := Z+B) (f := f)) :
        (#((Z+B).image f) : ℝ) ≤ #(Z+B)) ((hs hz).trans (le_add_of_nonneg_right (by positivity)))
    · right
      apply pay (by positivity) (by positivity) (by positivity) (by positivity) hm hr'
        size (by exact_mod_cast big' : (#X : ℝ) ≤ 2 * #Z) herr hdef
      have ans := count hr reg hz dx hC (· * ·) (fun a c => f a * f c)
        (fun a c σ h => mem_St.mpr (by rw [map_mul, mem_St.mp h.1, mem_St.mp h.2]))
        (fun a h c hc' g => fix_prod (reg.1 _ (hz h)) g
          (fun e => za (e ▸ sub (hz h))) (fun e => zc (e ▸ hc')) (mem_filter.mp h).2)
        (fun a h c hc' g a' ha' c' _ he' hl => project_prod (reg.1 _ (hz h)) g
          (fun e => za (e ▸ sub (hz ha'))) (fun e => zc (e ▸ hc')) hl he' f)
      change _ < (#(image₂ (· * ·) (Z.image f) (C.image f)) : ℝ) at he
      rw [image₂_image_left, image₂_image_right] at he
      refine he.trans_le (ans.trans (add_le_add ?_ le_rfl))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast
        (card_le_card (show Z*C ⊆ A*C from mul_subset_mul (hz.trans sub) (Subset.refl C)))) hm.le

theorem descent {d e N : ℕ} {η μ ε R : ℝ}
    (low : AtField (d/2) N η) (high : AtField d N μ)
    (pos : 0 < (N : ℝ)^(-μ)) (cmp : (N : ℝ)^(-μ) ≤ (N : ℝ)^(-η))
    (hr : 1 ≤ R) (hu : (N : ℝ) ^ (-η) < 1)
    (herr : 4 * (E e : ℝ) ≤ (N : ℝ) ^ (-η) * R)
    (hdef : 4 * (M d e : ℝ) * R ^ (Nat.log 2 d) * (N : ℝ) ^ (-ε) ≤ (N : ℝ) ^ (-μ))
    (A B C : Finset L) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (za : 0 ∉ A) (zc : 0 ∉ C) (na : #A ≤ N) (nb : #B ≤ N) (nc : #C ≤ N)
    (da : ∀ a ∈ A, Low d a) (db : ∀ b ∈ B, Low e b) (dc : ∀ c ∈ C, Low e c) :
    Expands ε N A B C := by
  have hA : ∀ a ∈ A, (St a).index ≤ d := fun a h => (st_index a).le.trans (da a h).2
  obtain ⟨H,X,sub,hx,hd,size,reg⟩ := extract St A ha hA hr
  have dx : ∀ a ∈ X, (St a).index ≤ d := fun a h => hA a (sub h)
  by_cases h : H.index ≤ d / 2
  · exact onSelected low hr hu herr (hdef.trans cmp) A B C ha hb hc za zc na nb nc da db dc
      sub hx h size reg
  · let R' := max 1 (4 * (E e : ℝ) / (N : ℝ)^(-μ))
    have le : 4 * (E e : ℝ) ≤ (N : ℝ)^(-μ) * R' := by
      rw [mul_comm ((N : ℝ)^(-μ)), ← div_le_iff₀ pos]
      exact le_max_right _ _
    exact onSelected high (le_max_left _ _) (cmp.trans_lt hu) le hdef
      A B C ha hb hc za zc na nb nc da db dc sub hx hd size
      (large_index_regular (lt_of_not_ge h) dx reg.1 R')
end IDSP
