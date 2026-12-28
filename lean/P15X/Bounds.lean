module

public import P15X.Bank

@[expose] public section

/-! Reduction of the two-coordinate absolute error test to a signed sum. -/
noncomputable section
namespace P15X
open Finset Real
variable {I D : Type*} [Fintype I] [Fintype D]

theorem den_pos [Nonempty D] (X : I → D → ℝ) (y : D → ℝ) : 0 < den X y := by
  unfold den
  refine add_pos_of_pos_of_nonneg (sum_pos (fun j _ => ?_) univ_nonempty)
    (sum_nonneg fun i _ => ?_) <;> positivity

theorem num_eq (X : I → D → ℝ) (y : D → ℝ) :
    num X y = (3/20)*den X y + (7/5)*slack y := by
  unfold den num slack
  rw [mul_add, add_right_comm _ _ (7 / 5 * _)]
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem num_half (X : I → D → ℝ) (y : D → ℝ) :
    num X y ≤ (1/2)*den X y := by
  unfold den num
  rw [mul_add, mul_sum, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun i _ => ?_)
  · linarith
  · linarith [exp_pos (dot (X i) y)]

theorem fits_iff [Nonempty D] (X : I → D → ℝ) (σ : Choices I D) (y : D → ℝ) :
    Fits X σ y ↔ |score X σ y| ≤ 14/5 * slack y := by
  have hp := den_pos X y
  have hn := num_eq X y
  have hh := num_half X y
  unfold Fits
  rw [abs_le, abs_le, abs_le]
  constructor
  · rintro ⟨⟨_,hu⟩,⟨_,hv⟩⟩
    field_simp at hu hv
    constructor <;> linarith
  · intro h
    rcases h with ⟨h₁,h₂⟩
    constructor <;> constructor <;> field_simp <;> linarith

#print axioms fits_iff
end P15X
