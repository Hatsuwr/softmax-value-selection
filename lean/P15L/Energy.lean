module

public import P15G.Integral
public import P15X.Softmax

@[expose] public section

/-! Quadratic estimate and denominator control for a vector query.
All norms in the query ball are expressed as sums of squared coordinates. -/
noncomputable section
namespace P15L
open Finset Real P15X P15G
variable {I D : Type*} [Fintype I] [Fintype D] {X : I → D → ℝ}

theorem item_energy (hx : Bounded X) (y : D → ℝ) :
    (∑ i, dot (X i) y ^ 2) ≤ (1/4) * ∑ j, (y j)^2 := by
  have row (i : I) : dot (X i) y ^ 2 ≤ (1/2) * ∑ j, X i j * (y j)^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => √(X i j))
      (fun j => √(X i j) * y j)
    simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hx.nonneg i _)] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right (hx.row i)
      (sum_nonneg fun j _ => mul_nonneg (hx.nonneg i j) (sq_nonneg _)))
  calc
    _ ≤ ∑ i, (1/2) * ∑ j, X i j * (y j)^2 := sum_le_sum fun i _ => row i
    _ = (1/2) * ∑ j, (∑ i, X i j) * (y j)^2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ (1/2) * ∑ j, (1/2) * (y j)^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right (hx.col j) (sq_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

private theorem row_dot [DecidableEq D] (j : D) (t : ℝ) (y : D → ℝ) :
    dot (P15X.axis j t) y = t * y j := by
  simp [dot,P15X.axis]

/-- Sum of squared logits on all individual rows, including repeated anchors. -/
theorem bank_energy [DecidableEq D] (hx : Bounded X) (y : D → ℝ) :
    (∑ l, dot (key X l) y ^ 2) ≤ (5/4) * ∑ j, (y j)^2 := by
  have z : dot 0 y = 0 := by simp [dot]
  rw [sum_rows]
  simp only [key,plus,minus,idle,itemRow,partnerRow,row_dot,z,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,add_zero,
    Bool.false_eq_true,ite_false,ite_true]
  have he : ∀ t : ℝ, (1/2*t)^2 + (1/2*t)^2 + ((-(1/2)*t)^2 + (-(1/2)*t)^2) = t^2 :=
    fun t => by ring
  simp_rw [he]
  linarith [item_energy hx y]

theorem item_logit (hx : Bounded X) {y : D → ℝ} (hy : ∀ j, |y j| ≤ 1) (i : I) :
    |dot (X i) y| ≤ 1/2 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hx.row i))
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (hx.nonneg i j)]
  exact mul_le_of_le_one_right (hx.nonneg i j) (hy j)

theorem vector_den (hx : Bounded X) {y : D → ℝ} (hy : ∀ j, |y j| ≤ 1) :
    den X y ≤ 2 * count I D := by
  unfold den count
  have hp (j : D) : |y j / 2| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (hy j) (by norm_num)
  calc
    _ ≤ (∑ _j : D, (40:ℝ)) + (∑ _i : I, (4:ℝ)) := by
      refine add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun i _ => ?_)
      · linarith [exp_le_two (hp j), exp_le_two (x := -(y j/2)) (by rw [abs_neg]; exact hp j)]
      · linarith [exp_le_two (item_logit hx hy i)]
    _ = _ := by simp; ring

end P15L
