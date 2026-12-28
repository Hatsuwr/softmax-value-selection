module

public import P15L.Energy

@[expose] public section

/-! Taylor expansion of the signed score on the individual rows.
Only a coordinate bound on the query is needed for these estimates. -/
noncomputable section
namespace P15L
open Finset Real P15X P15G
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] {X : I → D → ℝ}

private theorem dot_half (j : D) (t : ℝ) (y : D → ℝ) :
    dot (P15X.axis j t) y = t * y j := by
  simp [dot,P15X.axis]

theorem logits_small (hx : Bounded X) {y : D → ℝ} (hy : ∀ j, |y j| ≤ 1)
    (l : Row I D) : |dot (key X l) y| ≤ 1/2 := by
  have z : dot 0 y = 0 := by simp [dot]
  rcases l with (⟨j,(⟨b,c⟩|k)⟩|⟨i,b⟩)
  · cases b <;> simp only [key,dot_half,Bool.false_eq_true,ite_true,ite_false,abs_mul,abs_neg] <;>
      rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] <;> linarith [hy j]
  · norm_num [key,z]
  · cases b
    · norm_num [key,z]
    · exact item_logit hx hy i

/-- The signed sum of row logits recovers the linear term in the expansion. -/
theorem linear_term (X : I → D → ℝ) (s : Row I D → ℝ) (y : D → ℝ) :
    (∑ l, s l * dot (key X l) y) = dot (slope X (grouped s)) y := by
  have z : dot 0 y = 0 := by simp [dot]
  have items : (∑ i, s (itemRow i) * dot (X i) y) =
      ∑ j, (∑ i, s (itemRow i) * X i j) * y j := by
    simp only [dot, mul_sum, sum_mul, ← mul_assoc]
    rw [sum_comm]
  rw [sum_rows]
  simp only [key,plus,minus,idle,itemRow,partnerRow,dot_half,z,
    Bool.false_eq_true,ite_true,ite_false,mul_zero,sum_const_zero,add_zero]
  simp only [itemRow] at items
  rw [items, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [P15G.slope,grouped,plus,minus,itemRow]
  ring

/-- Taylor error is bounded by the sum of the squared row logits. -/
theorem vector_remainder (hx : Bounded X) (s : Row I D → ℝ) (hs : ∀ l, |s l| = 1)
    {y : D → ℝ} (hy : ∀ j, |y j| ≤ 1) :
    |score X (grouped s) y - (score X (grouped s) 0 + dot (slope X (grouped s)) y)| ≤
      (5/4) * ∑ j, y j ^ 2 := by
  rw [← weighted_score, ← weighted_score, ← linear_term]
  unfold weighted
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (bank_energy hx y))
  refine sum_le_sum fun l _ => ?_
  have z : dot (key X l) 0 = 0 := by simp [dot]
  unfold weight
  rw [z,exp_zero,show s l * exp (dot (key X l) y) - (s l * 1 + s l * dot (key X l) y) =
    s l * (exp (dot (key X l) y) - 1 - dot (key X l) y) by ring]
  rw [abs_mul,hs,one_mul]
  exact Real.abs_exp_sub_one_sub_id_le ((logits_small hx hy l).trans (by norm_num))

end P15L
