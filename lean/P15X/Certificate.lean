module

public import P15X.Softmax

@[expose] public section

/-! A finite rational test on one Boolean choice per item row. -/
noncomputable section
namespace P15X
open Finset
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D]

def signedBit (b : Bool) : ℝ := if b then 1 else -1

theorem bits_cast (b : I → Bool) (x : I → ℚ) :
    (∑ i, signedBit (b i) * (x i : ℝ)) =
    ((∑ i, (if b i then x i else -x i) : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases h : b i <;> simp [signedBit]

/-- The right-hand side has only a finite sign vector and exact rational arithmetic.
No exponential evaluations are required to test a proposed sign vector. -/
theorem rational_iff (X : I → D → ℚ) (hx : Bounded (fun i j => (X i j : ℝ)))
    (R : ℝ) (hR : 0 < R) :
    (∃ f : Row I D → ℝ × ℝ, allowed f ∧
      ∀ y, (∑ j, (y j)^2) ≤ R^2 → acceptable (fun i j => (X i j : ℝ)) f y) ↔
    ∃ b : I → Bool, ∀ j, (∑ i, if b i then X i j else -X i j) = 0 := by
  rw [row_feasible_iff _ hx R hR]
  constructor
  · rintro ⟨ξ,hξ⟩
    let b : I → Bool := fun i => decide (ξ i = 1)
    have he : (fun i => signedBit (b i)) = ξ := by
      funext i
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hξ.1 i) with h|h <;>
        norm_num [signedBit,b,h]
    refine ⟨b, fun j => ?_⟩
    have hh := hξ.2 j
    rw [← he] at hh
    dsimp only at hh
    rw [bits_cast b (fun i => X i j)] at hh
    exact_mod_cast hh
  · rintro ⟨b,hb⟩
    refine ⟨fun i => signedBit (b i), fun i => ?_, fun j => ?_⟩
    · cases h : b i <;> simp [signedBit,h]
    · rw [bits_cast b (fun i => X i j)]
      exact_mod_cast hb j

#print axioms rational_iff
end P15X
