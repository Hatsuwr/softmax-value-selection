module

public import P15X.Softmax

@[expose] public section

/-! Exact maximum of the two absolute coordinate errors, for any assignment
of the two possible words. The lower and upper estimates use this identity. -/
noncomputable section
namespace P15U
open Finset Real P15X

theorem max_coordinate (a b : ℝ) (ha : 0 ≤ a) :
    max |a + b| |a - b| = a + |b| := by
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    apply max_eq_left
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos hb, abs_of_nonneg (sub_nonneg.mpr (hb.trans ha)), ← sub_eq_add_neg]
    apply max_eq_right
    rw [abs_le]
    constructor <;> linarith

variable {I D : Type*} [Fintype I] [Fintype D] [Nonempty D]

theorem grouped_eq (X : I → D → ℝ) (σ : Choices I D) (y : D → ℝ) :
    max |(den X y + score X σ y)/(2*den X y) - num X y / den X y|
        |(den X y - score X σ y)/(2*den X y) - num X y / den X y| =
    7/20 + (|score X σ y|/2 - (7/5)*slack y) / den X y := by
  have hz := den_pos X y
  have ha : 0 ≤ 1/2 - num X y / den X y :=
    sub_nonneg.mpr ((div_le_iff₀ hz).mpr (num_half X y))
  have hp : (den X y + score X σ y)/(2 * den X y) - num X y / den X y =
      (1/2 - num X y / den X y) + score X σ y / (2 * den X y) := by
    field_simp
    ring
  have hm : (den X y - score X σ y)/(2 * den X y) - num X y / den X y =
      (1/2 - num X y / den X y) - score X σ y / (2 * den X y) := by
    field_simp
    ring
  rw [hp, hm, max_coordinate _ _ ha, abs_div,
      abs_of_pos (show 0 < 2 * den X y by positivity), num_eq]
  field_simp
  ring

theorem error_eq [DecidableEq D] (X : I → D → ℝ) (s : Row I D → ℝ) (y : D → ℝ) :
    max |output X y (fun r => (words s r).1) - output X y original|
        |output X y (fun r => (words s r).2) - output X y original| =
    7/20 + (|score X (grouped s) y|/2 - (7/5)*slack y) / den X y := by
  rw [output_plus, output_minus, output_original, grouped_eq]

end P15U
