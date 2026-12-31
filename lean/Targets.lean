import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement

/-! Independent target statements. Pointwise powers and natural scalar multiples
take all products and sums with repetition. No joint-degree bound on the inputs. -/
open Finset Module
open scoped Pointwise Classical

namespace IDSP

variable {K : Type} [Field K] [CharZero K]

def Low (d : ℕ) (a : K) : Prop :=
  IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ d

def Expands (ε : ℝ) (N : ℕ) (A B C : Finset K) : Prop :=
  (#A * #B : ℝ) * (N : ℝ) ^ (-ε) < #(A + B) ∨
  (#A * #C : ℝ) * (N : ℝ) ^ (-ε) < #(A * C)

/-- The only intended external input, a uniform theorem over a *single* number field. -/
def Common : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ A B C : Finset F, A.Nonempty → B.Nonempty → C.Nonempty → 0 ∉ A → 0 ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → Expands ε N A B C

/-- No degree restrictions on the partners, including transcendental elements. -/
def Three : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
  ∀ (L : Type) [Field L] [CharZero L], ∀ A B C : Finset L,
  A.Nonempty → B.Nonempty → C.Nonempty → 0 ∉ A → 0 ∉ C →
  #A ≤ N → #B ≤ N → #C ≤ N → (∀ a ∈ A, Low d a) → Expands ε N A B C

def Two : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
  ∀ (L : Type) [Field L] [CharZero L], ∀ A : Finset L,
  n₀ ≤ #A → (∀ a ∈ A, Low d a) →
  (#A : ℝ) ^ (2 - ε) ≤ max (#(A + A) : ℝ) (#(A * A) : ℝ)

def Many : Prop :=
  ∀ d h : ℕ, 1 ≤ d → 2 ≤ h → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
  ∀ (L : Type) [Field L] [CharZero L], ∀ A : Finset L,
  n₀ ≤ #A → (∀ a ∈ A, Low d a) →
  (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h • A) : ℝ) (#(A ^ h) : ℝ)

def Obstruction : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ δ ε : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ∃ n₀ : ℕ,
  ∀ A : Finset ℝ, n₀ ≤ #A →
    max (#(A + A) : ℝ) (#(A * A) : ℝ) ≤ (#A : ℝ) ^ (2 - δ) →
    (#(A.filter (Low d)) : ℝ) ≤ (#A : ℝ) ^ (1 - δ + ε)

end IDSP
