module

public import P15S.Direction

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}
variable {s : Sign I D}

def oddCost (X : I → D → ℝ) (b : ℝ) (s : Sign I D) (y : D → ℝ) :=
  (S X b s y - S X b s (-y))/2

theorem reflected (X : I → D → ℝ) (b : ℝ) (s : Sign I D) (y : D → ℝ) :
    oddCost X b s y = (∑ j, anchor s j * sinh (y j/2)) +
       ∑ i, item s i * sinh (b*dot (X i) y) := by
  have he (i : I) : dot (X i) (-y) = -dot (X i) y := by simp [dot]
  rw [oddCost,S,S,grouped,grouped,add_sub_add_comm,add_div]
  congr 1
  · rw [←sum_sub_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [anchor,logit,Bool.false_eq_true,ite_true,ite_false,sinh_eq,Pi.neg_apply,neg_div,neg_neg]
    ring
  · rw [←sum_sub_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [item,logit,Bool.false_eq_true,ite_true,ite_false,sinh_eq,he,mul_neg]
    ring

theorem aligned (X : I → D → ℝ) (b : ℝ) (t : D → ℝ) (s : Sign I D) :
    (∑ j, anchor s j * sinh (point X b t s j/2)) +
       (∑ i, item s i * (b*dot (X i) (point X b t s))) =
      ∑ j, |coeff X b (t j) s j| := by
  have ht (j : D) : sinh (point X b t s j/2) = sinh (t j/2)*dir (coeff X b (t j) s j) := by
    unfold point dir
    split <;> simp [neg_div,sinh_neg]
  simp only [ht,dot,mul_sum]
  rw [sum_comm (f:=fun i j => item s i * (b*(X i j*point X b t s j))),←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hf : (∑ i, item s i * (b*(X i j*point X b t s j))) =
      b*t j*col X s j*dir (coeff X b (t j) s j) := by
    rw [col,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold point; ring
  rw [hf,←dir_mul (coeff X b (t j) s j)]
  unfold coeff
  ring

theorem residual_identity (X : I → D → ℝ) (b : ℝ) (t : D → ℝ) (s : Sign I D) :
    oddCost X b s (point X b t s) - ∑ j, |coeff X b (t j) s j| =
      ∑ i, item s i * (sinh (b*dot (X i) (point X b t s))-b*dot (X i) (point X b t s)) := by
  rw [reflected,←aligned,add_sub_add_left_eq_sub,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end P15S
