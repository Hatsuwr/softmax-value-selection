module

public import P15S.Size

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}

def errSum (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) := ∑ i, phi (b*dot (X i) y)
def linCost (X : I → D → ℝ) (ξ : I → ℝ) (y : D → ℝ) :=
  ∑ j, |∑ i, ξ i*X i j| * |y j|
def ratio (X : I → D → ℝ) (ξ : I → ℝ) (y : D → ℝ) := linCost X ξ y/(2*Z X 0 y)

theorem linear_size (hx : Bounded X) {ξ : I → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) (y : D → ℝ) :
    linCost X ξ y ≤ budget y := by
  refine sum_le_sum fun j _ => ?_
  have he : |∑ i, ξ i*X i j| ≤ 1/2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (hx.col j)
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (hx.nonneg i j)]
    exact mul_le_of_le_one_left (hx.nonneg _ _) (hξ _)
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (y j))]

theorem linear_abs (X : I → D → ℝ) (ξ : I → ℝ) (y : D → ℝ) :
    |∑ i, ξ i*dot (X i) y| ≤ linCost X ξ y := by
  simp only [dot,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,linCost,←abs_mul]
  exact abs_sum_le_sum_abs _ _

theorem Z_expand (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) :
    Z X b y-Z X 0 y = b*(∑ i, dot (X i) y)+errSum X b y := by
  rw [groupZ,groupZ,add_sub_add_left_eq_sub,←sum_sub_distrib,errSum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [zero_mul,exp_zero,phi]; ring

theorem shift_base (hx : Bounded X) (hb : 0 ≤ b) (y : D → ℝ) :
    |Z X b y-Z X 0 y| ≤ b*budget y+errSum X b y := by
  have h₁ := (linear_abs X (fun _ => 1) y).trans (linear_size hx (fun _ => by norm_num) y)
  simp only [one_mul] at h₁
  have h₂ : 0 ≤ errSum X b y := sum_nonneg fun _ _ => phi_nonneg _
  rw [Z_expand]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg h₂,abs_mul,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hb) le_rfl

theorem Z_shift [Nonempty D] (hx : Bounded X)
    (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R) (y : D → ℝ) (hy : Small R y) :
    |Z X b y-Z X 0 y| ≤ b*factor D R*Z X b y/2 := by
  have ha := mul_le_mul_of_nonneg_left (budget_ball X b y hr hy) hb
  have he := phi_budget hx hb hu hr y hy
  have hd := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg hb (factor_nn D hr))
    (positiveZ X b y).le)
  apply (shift_base hx hb y).trans
  unfold errSum
  linarith only [ha,he,hd]

theorem ratio_lower (X : I → D → ℝ) (ξ : I → ℝ) (y : D → ℝ) :
    0 ≤ ratio X ξ y :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (exp_pos _).le))

theorem ratio_upper [Nonempty D] (hx : Bounded X) {ξ : I → ℝ} (hξ : ∀ i, |ξ i| = 1)
    (y : D → ℝ) : ratio X ξ y ≤ 1/8 := by
  rw [ratio,div_le_iff₀ (mul_pos (by norm_num) (positiveZ _ _ _))]
  linarith only [linear_size hx (fun i => (hξ i).le) y,budget_Z X 0 y]

end P15S
