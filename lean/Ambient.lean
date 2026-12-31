import Transfer

/-! Moving finite lists of algebraic elements into a finite Galois field.
Neither the size nor the degree of that ambient field enters the bound. -/
open Finset Module IntermediateField
open scoped Classical Pointwise
noncomputable section
namespace IDSP
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {d e N : ℕ} {ε : ℝ}

def InstanceBound (d e N : ℕ) (ε : ℝ) (A B C : Finset K) : Prop :=
  A.Nonempty → B.Nonempty → C.Nonempty → 0 ∉ A → 0 ∉ C →
  #A ≤ N → #B ≤ N → #C ≤ N →
  (∀ a ∈ A, Low d a) → (∀ b ∈ B, Low e b) → (∀ c ∈ C, Low e c) → Expands ε N A B C

private theorem low_iff (f : K →ₐ[ℚ] L) (x : K) :
    Low d (f x) ↔ Low d x := by
  unfold Low
  rw [minpoly.algHom_eq f f.injective]
  exact and_congr (isIntegral_algHom_iff f f.injective) Iff.rfl

private theorem transport (f : K →ₐ[ℚ] L) (A B C : Finset K) :
    InstanceBound d e N ε (A.image f) (B.image f) (C.image f) ↔ InstanceBound d e N ε A B C := by
  have zero (s : Finset K) : (0 : L) ∈ s.image f ↔ 0 ∈ s := by
    rw [← map_zero f, mem_image]
    simp
  unfold InstanceBound Expands
  rw [← image_add f, ← image_mul f]
  have cf (X : Finset K) : #(X.image f) = #X := card_image_of_injOn f.injective.injOn
  simp only [image_nonempty, zero, cf, forall_mem_image, low_iff]

theorem galois_reduction
    (p : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], ∀ A B C : Finset F,
      InstanceBound d e N ε A B C)
    (A B C : Finset K) : InstanceBound d e N ε A B C := by
  intro ha hb hc za zc na nb nc da db dc
  let S := A ∪ B ∪ C
  let T := IntermediateField.adjoin ℚ (S : Set K)
  have hs : ∀ x ∈ (S : Set K), IsIntegral ℚ x := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · exact (da _ h).1
      · exact (db _ h).1
    · exact (dc _ h).1
  have : FiniteDimensional ℚ T := finiteDimensional_adjoin hs
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  let V := normalClosure ℚ T (AlgebraicClosure ℚ)
  let _ : NumberField V := NumberField.mk
  have : Normal ℚ V := by
    convert! normalClosure.normal ℚ T (AlgebraicClosure ℚ) using 1
  have : IsGalois ℚ V := IsGalois.mk
  let f : T →ₐ[ℚ] V := (normalClosure.algHomEquiv ℚ T (AlgebraicClosure ℚ)).symm
    IsAlgClosed.lift
  have liftSet (X : Finset K) (hX : X ⊆ S) : ∃ Y : Finset T, Y.image T.val = X := by
    refine ⟨X.preimage T.val T.val.injective.injOn, ?_⟩
    rw [image_preimage]
    exact filter_true_of_mem (fun x hx => ⟨⟨x, subset_adjoin ℚ (S : Set K) (hX hx)⟩, rfl⟩)
  obtain ⟨A',ae⟩ := liftSet A (by intro x hx; simp [S,hx])
  obtain ⟨B',be⟩ := liftSet B (by intro x hx; simp [S,hx])
  obtain ⟨C',ce⟩ := liftSet C (by intro x hx; simp [S,hx])
  have r : InstanceBound d e N ε A' B' C' :=
    (transport f _ _ _).mp (p V _ _ _)
  have r' := (transport T.val _ _ _).mpr r
  erw [ae,be,ce] at r'
  exact r' ha hb hc za zc na nb nc da db dc

theorem combine {a b z : K} (ha : Low d a) (hb : Low e b)
    (hz : z ∈ (ℚ⟮a⟯ ⊔ ℚ⟮b⟯ : IntermediateField ℚ K)) : Low (d*e) z := by
  have := adjoin.finiteDimensional ha.1
  have := adjoin.finiteDimensional hb.1
  have hz' : IsIntegral ℚ z := by
    let T := (ℚ⟮a⟯ ⊔ ℚ⟮b⟯ : IntermediateField ℚ K)
    exact (IsIntegral.of_finite ℚ (⟨z, hz⟩ : T)).map T.val
  refine ⟨hz', ?_⟩
  rw [← adjoin.finrank hz']
  refine (finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)).trans
    ((finrank_sup_le _ _).trans ?_)
  rw [adjoin.finrank ha.1, adjoin.finrank hb.1]
  exact Nat.mul_le_mul ha.2 hb.2

theorem low_shift {a b x : K} {k : ℕ} (ha : Low d a) (hb : Low d b) (hx : Low k x) :
    Low (d^2*k) ((a-b)+x) ∧ Low (d^2*k) ((a/b)*x) := by
  rw [sq]
  have h : a ∈ (ℚ⟮a⟯ ⊔ ℚ⟮b⟯ : IntermediateField ℚ K) :=
    adjoin_simple_le_iff.mp (le_sup_left : ℚ⟮a⟯ ≤ ℚ⟮a⟯ ⊔ ℚ⟮b⟯)
  have h' : b ∈ (ℚ⟮a⟯ ⊔ ℚ⟮b⟯ : IntermediateField ℚ K) :=
    adjoin_simple_le_iff.mp (le_sup_right : ℚ⟮b⟯ ≤ ℚ⟮a⟯ ⊔ ℚ⟮b⟯)
  constructor
  · apply combine (combine ha hb (sub_mem h h')) hx
    exact add_mem (adjoin_simple_le_iff.mp le_sup_left)
      (adjoin_simple_le_iff.mp le_sup_right)
  · apply combine (combine ha hb (div_mem h h')) hx
    exact mul_mem (adjoin_simple_le_iff.mp le_sup_left)
      (adjoin_simple_le_iff.mp le_sup_right)
end IDSP
