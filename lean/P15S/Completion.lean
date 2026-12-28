module

public import P15S.Compare

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}

theorem match_expansion (X : I → D → ℝ) (ξ : I → ℝ) (b : ℝ) (y : D → ℝ) :
    S X b (matching D ξ) y =
     b*(∑ i, ξ i*dot (X i) y)+∑ i, ξ i*phi (b*dot (X i) y) := by
  rw [S,grouped]
  simp only [logit,matching,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul,
    add_neg_cancel,add_zero,sum_const_zero,zero_add,exp_zero,mul_one]
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [phi]; ring

theorem match_major [Nonempty D] (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2)
    (hr : 0 ≤ R) {ξ : I → ℝ} (hξ : ∀ i, |ξ i|=1) (y : D → ℝ) (hy : Small R y) :
    loss X b (matching D ξ) y ≤ b*ratio X ξ y+5/16*b^2*factor D R := by
  apply compare_above hx hb hu hr y hy hξ
  rw [match_expansion]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (linear_abs X ξ y) hb
  · apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _ => by rw [abs_mul,hξ,abs_of_nonneg (phi_nonneg _),one_mul]

end P15S
