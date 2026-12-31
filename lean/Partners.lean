import Ambient
import Localize

/-! Transfer the estimate to arbitrary partners, even transcendental ones. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace IDSP
variable {K : Type} [Field K] [CharZero K]
variable {d r N : ℕ} {ε η q : ℝ}

def ThreeAt (d N : ℕ) (ε : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L], ∀ A B C : Finset L,
  A.Nonempty → B.Nonempty → C.Nonempty → 0 ∉ A → 0 ∉ C →
  #A ≤ N → #B ≤ N → #C ≤ N → (∀ a ∈ A, Low d a) → Expands ε N A B C

theorem partners (hd : 1 ≤ d) (hr : 0 < r) (hq : 1 ≤ q) (hN : (N : ℝ) ≤ q ^ r)
    (hε : (N : ℝ) ^ (-ε) * q = (N : ℝ) ^ (-η))
    (small : ∀ (L : Type) [Field L] [CharZero L], ∀ A B C : Finset L,
      InstanceBound d ((d^2)^r) N η A B C) :
    ThreeAt d N ε := by
  intro L _ _ A B C ha hb hc za zc na nb nc da
  unfold Expands
  by_contra! bad
  let t := (#A : ℝ) * (N : ℝ) ^ (-ε)
  have t0 : 0 ≤ t := by unfold t; positivity
  have hB : (#(image₂ (· + ·) A B) : ℝ) ≤ t * #B := by
    unfold t
    rw [mul_right_comm]
    exact bad.1
  have hC : (#(image₂ (· * ·) A C) : ℝ) ≤ t * #C := by
    unfold t
    rw [mul_right_comm]
    exact bad.2
  have mono {i j : ℕ} {x : L} (h : i ≤ j) (hx : Low ((d^2)^i) x) :
      Low ((d^2)^j) x :=
    ⟨hx.1,hx.2.trans (Nat.pow_le_pow_right (by positivity) h)⟩
  have zero : Low 1 (0 : L) := ⟨isIntegral_zero,by simp⟩
  have one : Low 1 (1 : L) := by
    refine ⟨isIntegral_one, le_of_eq (minpoly.natDegree_eq_one_iff.mpr ?_)⟩
    exact ⟨1,map_one _⟩
  have lowAdd : ∃ V : Finset L, V.Nonempty ∧ #V ≤ #B ∧ (∀ x ∈ V, Low ((d^2)^r) x) ∧
      (#(A+V) : ℝ) ≤ t * q * #V := by
    refine localize (· + ·) hb hB t0 hq hr ((Nat.cast_le.mpr nb).trans hN)
      (fun c x => x-c) (fun i => Low ((d^2)^i)) ?_ ?_ ?_ ?_ (fun h hx => mono h hx)
    · intro c _
      simpa using zero
    · intro c hc' x y h
      exact sub_left_inj.mp h
    · intro c hc' a x
      exact add_sub_assoc a x c
    · intro c _ i a h b h' x _ y _ eq hx
      have eq' : y - c = (a-b) + (x-c) := by
        have he : y = a+x-b := by rw [eq,add_comm,add_sub_cancel_right]
        rw [he]; ring
      rw [eq',pow_succ']
      exact (low_shift (da _ h) (da _ h') hx).1
  have lowMul : ∃ V : Finset L, V.Nonempty ∧ #V ≤ #C ∧
      (∀ x ∈ V, Low ((d^2)^r) x ∧ x ≠ 0) ∧ (#(A*V) : ℝ) ≤ t * q * #V := by
    have nz {x : L} (h : x ∈ C) : x ≠ 0 := fun e => zc (e ▸ h)
    refine localize (· * ·) hc hC t0 hq hr ((Nat.cast_le.mpr nc).trans hN)
      (fun c x => x/c) (fun i x => Low ((d^2)^i) x ∧ x ≠ 0) ?_ ?_ ?_ ?_
      (fun h hx => ⟨mono h hx.1, hx.2⟩)
    · intro c hc'
      rw [div_self (nz hc'), pow_zero]
      exact ⟨one,one_ne_zero⟩
    · intro c hc' x y h
      exact (div_left_inj' (nz hc')).mp h
    · intro c hc' a x
      exact mul_div_assoc a x c
    · intro c hc' i a h b h' x _ y hy eq hx
      have nb' : b ≠ 0 := fun e => za (e ▸ h')
      refine ⟨?_, div_ne_zero (nz hy) (nz hc')⟩
      have eq' : y/c = (a/b)*(x/c) := by
        rw [div_mul_div_comm, eq, mul_div_mul_left _ _ nb']
      rw [eq',pow_succ']
      exact (low_shift (da _ h) (da _ h') hx.1).2
  obtain ⟨V,hv,bv,dv,sv⟩ := lowAdd
  obtain ⟨W,hw,cw,dw,sw⟩ := lowMul
  have hw' : 0 ∉ W := fun h => (dw _ h).2 rfl
  have h := small L A V W ha hv hw za hw' na (bv.trans nb) (cw.trans nc)
    da dv (fun x hx => (dw x hx).1)
  have eq (X : Finset L) : t * q * #X = (#A * #X : ℝ) * (N : ℝ) ^ (-η) := by
    unfold t
    rw [← hε]
    ring
  rw [eq] at sv sw
  exact h.elim (fun h => sv.not_gt h) (fun h => sw.not_gt h)

end IDSP
