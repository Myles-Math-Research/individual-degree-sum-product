import Projection

/-! Count projected outcomes, keeping the price of all exceptional pairs. -/
open Finset Module IntermediateField
open scoped Pointwise Classical
noncomputable section
namespace IDSP

def E (e : ℕ) := 2 ^ (e ^ e)
def M (d e : ℕ) := (2 ^ (d*e)) ^ 2

theorem switch_image {X Y Z : Type} [DecidableEq Y] [DecidableEq Z] {s : Finset X} {f : X → Y} {g : X → Z}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    #(s.image g) ≤ #(s.image f) := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨x, -⟩ := hn
    have h' : ∀ y, ∃ z, y ∈ s.image f → z ∈ s ∧ f z = y := by
      intro y
      by_cases hy : y ∈ s.image f
      · obtain ⟨z,hz,he⟩ := mem_image.mp hy
        exact ⟨z,fun _ => ⟨hz,he⟩⟩
      · exact ⟨x,fun h => (hy h).elim⟩
    choose q hq using h'
    refine card_le_card_of_surjOn (fun y => g (q y)) ?_
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hc := mem_image_of_mem f hw
    exact ⟨f w, hc, h _ (hq _ hc).1 _ hw (hq _ hc).2⟩
  · simp [not_nonempty_iff_eq_empty.mp hn]

variable {L : Type} [Field L] [NumberField L] {H : Subgroup Gal(L/ℚ)}
variable {X A B : Finset L} {R : ℝ} {d e : ℕ}

theorem bad_total (hr : 1 ≤ R) (reg : regular St H X R) (hA : A ⊆ X)
    (he : ∀ b ∈ B, (St b).index ≤ e) :
    (#((A ×ˢ B).filter (fun p => ¬Good St H p.1 p.2)) : ℝ) * R ≤
      E e * (#X : ℝ) * #B := by
  let D (b : L) := X.filter fun a => ¬ Good St H a b
  let T (b : L) := (D b) ×ˢ ({b} : Finset L)
  have hsub : ((A ×ˢ B).filter fun p => ¬ Good St H p.1 p.2) ⊆ B.biUnion T := by
    rintro ⟨a,b⟩ hp
    obtain ⟨h,hg⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_biUnion.mpr ⟨b,hb,mem_product.mpr ⟨mem_filter.mpr ⟨hA ha,hg⟩,mem_singleton_self _⟩⟩
  calc
    _ ≤ (∑ b ∈ B, (#(T b) : ℝ)) * R := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ b ∈ B, (#(D b) : ℝ) * R := by simp [T, sum_mul]
    _ ≤ ∑ _b ∈ B, (E e : ℝ) * #X :=
      sum_le_sum fun b hb => bad_column St hr reg b (he b hb)
    _ = _ := by simp [mul_comm]

theorem count (hr : 1 ≤ R) (reg : regular St H X R) (hA : A ⊆ X)
    (hd : ∀ a ∈ X, (St a).index ≤ d) (he : ∀ b ∈ B, (St b).index ≤ e)
    (op : L → L → L) {Z : Type} [DecidableEq Z] (out : L → L → Z)
    (hs : ∀ a b, St a ⊓ St b ≤ St (op a b))
    (fixes : ∀ a ∈ A, ∀ b ∈ B, Good St H a b → H ⊓ St (op a b) ≤ St a ⊓ St b)
    (eqv : ∀ a ∈ A, ∀ b ∈ B, Good St H a b → ∀ c ∈ A, ∀ z ∈ B,
      op a b = op c z → label H a b = label H c z → out a b = out c z) :
    (#(image₂ out A B) : ℝ) ≤ M d e * (#(image₂ op A B) : ℝ) + E e * (#X : ℝ) * #B / R := by
  let s := (A ×ˢ B).filter fun p => Good St H p.1 p.2
  let t := (A ×ˢ B).filter fun p => ¬ Good St H p.1 p.2
  let f (p : L × L) := (op p.1 p.2, label H p.1 p.2)
  let u (p : L × L) := out p.1 p.2
  have hd' : #(s.image u) ≤ #(s.image f) := by
    apply switch_image
    rintro ⟨a,b⟩ hp ⟨c,z⟩ hq h
    obtain ⟨hab,hg⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hz⟩ := mem_product.mp (mem_filter.mp hq).1
    exact eqv a ha b hb hg c hc z hz (congrArg Prod.fst h) (congrArg Prod.snd h)
  have bound : #(s.image f) ≤ M d e * #(image₂ op A B) := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ _ ?_
    · intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_image₂.mpr ⟨_,ha,_,hb,rfl⟩
    intro y hy
    let J := H ⊓ St y
    have hj : J.index ≤ d*e := by
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hy
      have hle : St a ⊓ St b ≤ H ⊓ St (op a b) :=
        le_inf (inf_le_left.trans (reg.1 a (hA ha))) (hs a b)
      exact (Subgroup.index_antitone hle).trans (Subgroup.index_inf_le.trans
        (Nat.mul_le_mul (hd _ (hA ha)) (he _ hb)))
    have hcard : #(above J) ≤ 2 ^ (d*e) :=
      (card_above J).trans (Nat.pow_le_pow_right (by decide) hj)
    refine le_trans ?_ (show #((above J) ×ˢ (above J)) ≤ M d e by
      rw [card_product, M, sq]; exact Nat.mul_le_mul hcard hcard)
    apply card_le_card_of_injOn Prod.snd
    · intro v hv
      obtain ⟨h,hy'⟩ := mem_filter.mp hv
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hab,hg⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change op a b = y at hy'
      have hle : J ≤ St a ⊓ St b := by unfold J; rw [← hy']; exact fixes _ ha _ hb hg
      exact mem_product.mpr ⟨mem_above.mpr (le_inf inf_le_left (hle.trans inf_le_left)),
        mem_above.mpr (le_inf inf_le_left (hle.trans inf_le_right))⟩
    · intro x hx z hz h
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) h
  have hsub : image₂ out A B ⊆ s.image u ∪ t.image u := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hy
    have hp : (a,b) ∈ A ×ˢ B := mem_product.mpr ⟨ha,hb⟩
    by_cases h : Good St H a b
    · exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨hp,h⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨hp,h⟩,rfl⟩)
  have hnat := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (hd'.trans bound) (card_image_le (s := t) (f := u)))
  refine (show (#(image₂ out A B) : ℝ) ≤ M d e * (#(image₂ op A B) : ℝ) + #t by
    exact_mod_cast hnat).trans ?_
  exact add_le_add le_rfl ((le_div_iff₀ (by linarith : 0 < R)).mpr (bad_total hr reg hA he))
end IDSP
