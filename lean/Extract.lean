import Targets
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A one-sided selection argument in a finite group. -/
open Finset
open scoped Classical
noncomputable section
namespace IDSP
variable {G X : Type} [Group G] [Finite G]

private theorem finiteSubs (G : Type) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun U : Subgroup G => (U : Set G)) (fun _ _ h => SetLike.coe_injective h)

def above (U : Subgroup G) : Finset (Subgroup G) :=
  have _ := finiteSubs G
  haveI := Fintype.ofFinite (Subgroup G)
  univ.filter (U ≤ ·)

@[simp] theorem mem_above {U V : Subgroup G} : V ∈ above U ↔ U ≤ V := by
  simp [above]

theorem card_above (U : Subgroup G) : #(above U) ≤ 2 ^ U.index := by
  let _ := Fintype.ofFinite (G ⧸ U)
  let f (V : Subgroup G) := (fun g : G => (g : G ⧸ U)) '' (V : Set G)
  have back (V : Subgroup G) (hV : V ∈ above U) (g : G) :
      (g : G ⧸ U) ∈ f V ↔ g ∈ V := by
    refine ⟨?_, fun hg => ⟨g, hg, rfl⟩⟩
    rintro ⟨y, hy, h⟩
    have hz := mem_above.mp hV (QuotientGroup.eq.mp h)
    simpa using V.mul_mem hy hz
  have hi : Set.InjOn f (↑(above U)) := by
    intro V hV W hW he
    ext g
    rw [← back V hV, ← back W hW, he]
  rw [← card_image_of_injOn hi, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    ← Fintype.card_set]
  exact card_le_univ _

theorem core_bound (U : Subgroup G) {e : ℕ} (hu : U.index ≤ e) :
    U.normalCore.index ≤ e ^ e := by
  let φ := MulAction.toPermHom G (G ⧸ U)
  have hi : Function.Injective (fun p : φ.range => ((p.val) : (G ⧸ U) → G ⧸ U)) := by
    intro p q h
    exact Subtype.ext (Equiv.ext (congrFun h))
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_fun, ← Subgroup.index_eq_card]
  have he : 0 < e := lt_of_lt_of_le (by rw [Subgroup.index_eq_card]; exact Nat.card_pos) hu
  exact (Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right he hu)

def regular (S : X → Subgroup G) (H : Subgroup G) (A : Finset X) (R : ℝ) : Prop :=
  (∀ a ∈ A, S a ≤ H) ∧
    ∀ U : Subgroup G, U < H → (#(A.filter fun a => S a ≤ U) : ℝ) * R ≤ #A

theorem double_index {U H : Subgroup G} (h : U < H) :
    2 * H.index ≤ U.index := by
  have hu : H.index < U.index := Subgroup.index_strictAnti h
  have eq := Subgroup.relIndex_mul_index h.le
  have t : 2 ≤ U.relIndex H := by
    by_contra! h'
    have le := Nat.mul_le_mul_right H.index (show U.relIndex H ≤ 1 by omega)
    omega
  exact (Nat.mul_le_mul_right _ t).trans_eq eq

theorem index_step {U H : Subgroup G} (h : U < H) :
    Nat.log 2 H.index + 1 ≤ Nat.log 2 U.index := by
  have hp : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  rw [← Nat.log_mul_base (by decide : 1 < 2) hp.ne']
  apply Nat.log_mono_right
  rw [Nat.mul_comm]
  exact double_index h

theorem large_index_regular {S : X → Subgroup G} {H : Subgroup G}
    {A : Finset X} {d : ℕ} (high : d / 2 < H.index)
    (hA : ∀ a ∈ A, (S a).index ≤ d) (inside : ∀ a ∈ A, S a ≤ H) (R : ℝ) :
    regular S H A R := by
  refine ⟨inside, fun U hu => ?_⟩
  have empty : A.filter (fun a => S a ≤ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    have := (double_index (h.trans_lt hu)).trans (hA a ha)
    omega
  simp [empty]

theorem extract (S : X → Subgroup G) (A : Finset X) (ha : A.Nonempty)
    {d : ℕ} (hd : ∀ a ∈ A, (S a).index ≤ d) {R : ℝ} (hr : 1 ≤ R) :
    ∃ (H : Subgroup G) (X' : Finset X), X' ⊆ A ∧ X'.Nonempty ∧ H.index ≤ d ∧
      (#A : ℝ) ≤ #X' * R ^ (Nat.log 2 d) ∧ regular S H X' R := by
  let B (U : Subgroup G) := A.filter fun a => S a ≤ U
  have _ := finiteSubs G
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨H, -, hm⟩ := univ.exists_max_image (fun U : Subgroup G => (#(B U) : ℝ) * R ^ (Nat.log 2 U.index))
    univ_nonempty
  have ht : (#A : ℝ) ≤ #(B H) * R ^ (Nat.log 2 H.index) := by
    simpa [B, Subgroup.index_top] using hm ⊤ (mem_univ _)
  have hp : 0 < (#A : ℝ) := by exact_mod_cast ha.card_pos
  have hn : (B H).Nonempty := by
    by_contra! h
    rw [h, card_empty, Nat.cast_zero, zero_mul] at ht
    exact (hp.not_ge ht)
  obtain ⟨a, ha'⟩ := hn
  have hH := (Subgroup.index_antitone (mem_filter.mp ha').2).trans
    (hd a (mem_filter.mp ha').1)
  refine ⟨H, B H, filter_subset _ _, ⟨a, ha'⟩, hH,
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.log_mono_right hH)) (by positivity)),
    fun _ h => (mem_filter.mp h).2, ?_⟩
  intro U hu
  have hf : (B H).filter (fun a => S a ≤ U) ⊆ B U := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hr' : 0 < R := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hr' (Nat.log 2 H.index))
  rw [mul_assoc, ← pow_succ']
  refine le_trans ?_ (hm U (mem_univ _))
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast card_le_card hf
  · exact pow_le_pow_right₀ hr (index_step hu)

def Good (S : X → Subgroup G) (H : Subgroup G) (a b : X) : Prop :=
  H ≤ (S b).normalCore ⊔ S a

theorem bad_column (S : X → Subgroup G) {H : Subgroup G} {A : Finset X}
    {R : ℝ} (hr : 1 ≤ R) (reg : regular S H A R) (b : X) {e : ℕ} (he : (S b).index ≤ e) :
    (#(A.filter fun a => ¬ Good S H a b) : ℝ) * R ≤ (2 ^ (e ^ e) : ℕ) * (#A : ℝ) := by
  let T := (S b).normalCore
  let L := (above T).filter (fun V => ¬ H ≤ V)
  let D (V : Subgroup G) := A.filter fun a => S a ≤ H ⊓ V
  have hs : (A.filter fun a => ¬ Good S H a b) ⊆ L.biUnion D := by
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨T ⊔ S a, mem_filter.mpr ⟨mem_above.mpr le_sup_left, hb⟩,
      mem_filter.mpr ⟨ha, le_inf (reg.1 a ha) le_sup_right⟩⟩
  have hL : #L ≤ 2 ^ (e ^ e) :=
    (card_filter_le _ _).trans ((card_above T).trans
      (Nat.pow_le_pow_right (by decide) (core_bound (S b) he)))
  calc
    _ ≤ (∑ V ∈ L, (#(D V) : ℝ)) * R := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ = ∑ V ∈ L, (#(D V) : ℝ) * R := sum_mul _ _ _
    _ ≤ ∑ _V ∈ L, (#A : ℝ) := by
      refine sum_le_sum fun V hv => reg.2 _ (lt_of_le_of_ne inf_le_left ?_)
      exact fun h => (mem_filter.mp hv).2 (h ▸ (inf_le_right : H ⊓ V ≤ V))
    _ = (#L : ℝ) * #A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
end IDSP
