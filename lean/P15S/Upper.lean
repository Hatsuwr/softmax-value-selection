module

public import P15S.Balanced

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}

theorem en_nonneg (y : D → ℝ) : 0 ≤ energy y := sum_nonneg fun _ _ => sq_nonneg _

theorem total_global {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (y : D → ℝ) :
    ∑ j, phi (b*(y j/2)) ≤ 4*b^2*energy y := by
  rw [energy,mul_sum]
  refine sum_le_sum fun j _ => (phi_global hb hu (y j/2)).trans ?_
  have h := half_sinh (|y j/2|)
  rw [cosh_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    show |y j|/2/2=|y j|/4 by ring] at h
  rw [h]
  exact le_of_eq (by ring)

theorem total_ball {b R : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1/2) (y : D → ℝ)
    (hr : 0 ≤ R) (hy : ∑ j, (y j)^2 ≤ R^2) :
    ∑ j, phi (b*(y j/2)) ≤ b^2*R*√(energy y) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => |y j|) (fun j => sinh (|y j|/4))
  simp only [sq_abs] at h
  have hn := en_nonneg y
  have ht : ∑ j, |y j| * sinh (|y j|/4) ≤ R*√(energy y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hn]
    exact h.trans (mul_le_mul_of_nonneg_right hy hn)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg b))
  rw [mul_sum]
  refine sum_le_sum fun j _ => (phi_small hb hu (y j/2)).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),show |y j|/2/2=|y j|/4 by ring]
  exact le_of_eq (by ring)

def factor (D : Type*) [Fintype D] (R : ℝ) := min 1 (R/√(Fintype.card D:ℝ))

theorem yes_bound [Nonempty D] (hx : Bounded X) {ξ : I → ℝ} (hc : Balanced X ξ)
    (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R) (y : D → ℝ) (hy : ∑ j, (y j)^2 ≤ R^2) :
    loss X b (matching D ξ) y ≤ b^2 * factor D R/4 := by
  have hn := en_nonneg y
  have hq : (0:ℝ)<Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hz := den_lower X b y
  rw [loss_eq,div_le_iff₀ (mul_pos (by norm_num) (positiveZ _ _ _))]
  apply (match_cost hx hc b y).trans
  unfold factor
  rcases min_choice (1:ℝ) (R/√(Fintype.card D:ℝ)) with h|h
  · rw [h]
    apply (total_global hb (by linarith) y).trans
    linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg b),mul_nonneg (sq_nonneg b) hq.le]
  · rw [h]
    apply (total_ball hb hu y hr hy).trans
    rw [←mul_div_assoc,div_right_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hE : √(energy y)*√(Fintype.card D:ℝ) ≤ Z X b y / 2 := by
      nlinarith only [hz,sq_nonneg (√(energy y)-√(Fintype.card D:ℝ)),sq_sqrt hn,
        sq_sqrt hq.le,hn,hq]
    linarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ b^2*R by positivity)]

end P15S
