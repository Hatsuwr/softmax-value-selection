module

public import P15F.Scores

@[expose] public section

/-! The full-mask softmax error of the four-row construction,
in real arithmetic. All keys are unchanged in the comparison. -/
noncomputable section
namespace P15F
open Finset Real P15H

def blockMass (h u v t : ℝ) :=
  exp (h*(u+t)) + exp (h*(u-t)) + exp (h*(u+v)) + exp (h*(u-v))

def blockNum (z : Block) (h u v t : ℝ) :=
    value z.first * exp (h*(u+t)) + value z.second * exp (h*(u-t)) +
    value z.third * exp (h*(u+v)) + value z.fourth * exp (h*(u-v))

theorem exp_range {x : ℝ} (hx : |x| ≤ 1/2) : 1/2 ≤ exp x ∧ exp x ≤ 2 := by
  refine ⟨?_, P15G.exp_le_two hx⟩
  have hl := add_one_le_exp x
  linarith [(abs_le.mp hx).1]

theorem block_range {h u v t : ℝ} (hs : scoresSq h u v t ≤ 1/4) :
    2 ≤ blockMass h u v t ∧ blockMass h u v t ≤ 8 := by
  obtain ⟨ha,hb,hc,hd⟩ := small_scores hs
  unfold blockMass
  constructor <;> linarith [exp_range ha,exp_range hb,exp_range hc,exp_range hd]

def residual (w : Bool) (x : ℝ) :=
  (value w - 3/4) * (exp x - 1 - x)

theorem residual_bound (w : Bool) {x : ℝ} (hx : |x| ≤ 1/2) :
    |residual w x| ≤ 3/4*x^2 := by
  unfold residual
  rw [abs_mul]
  apply mul_le_mul _ (abs_exp_sub_one_sub_id_le (by linarith : |x| ≤ 1))
    (abs_nonneg _) (by norm_num)
  cases w <;> norm_num [value]

theorem block_bound (z : Block) {h u v t : ℝ} (hs : scoresSq h u v t ≤ 1/4) :
    |blockNum z h u v t - 3/4 * blockMass h u v t - offset z - h * linear z u v t| ≤
      3/4 * scoresSq h u v t := by
  obtain ⟨ha,hb,hc,hd⟩ := small_scores hs
  let a := residual z.first (h*(u+t))
  let b := residual z.second (h*(u-t))
  let c := residual z.third (h*(u+v))
  let d := residual z.fourth (h*(u-v))
  have eq : blockNum z h u v t - 3/4 * blockMass h u v t - offset z - h * linear z u v t =
      a + b + c + d := by
    unfold a b c d residual blockMass blockNum offset linear
    ring
  rw [eq,scoresSq]
  have h₁ : |a| ≤ 3/4 * (h*(u+t))^2 := residual_bound _ ha
  have h₂ : |b| ≤ 3/4 * (h*(u-t))^2 := residual_bound _ hb
  have h₃ : |c| ≤ 3/4 * (h*(u+v))^2 := residual_bound _ hc
  have h₄ : |d| ≤ 3/4 * (h*(u-v))^2 := residual_bound _ hd
  linarith only [h₁,h₂,h₃,h₄,abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d]

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ} {h : ℝ}

def mass (E : D → Finset I) (h : ℝ) (u v : I → ℝ) (y : D → ℝ) :=
  ∑ i ∈ used E, blockMass h (u i) (v i) (projection E y i)

def numerator (E : D → Finset I) (z : I → Block) (h : ℝ) (u v : I → ℝ) (y : D → ℝ) :=
  ∑ i ∈ used E, blockNum (z i) h (u i) (v i) (projection E y i)

def loss (E : D → Finset I) (z : I → Block) (h : ℝ) (u v : I → ℝ) (y : D → ℝ) :=
  |numerator E z h u v y / mass E h u v y - 3/4|

def intercept (E : D → Finset I) (z : I → Block) :=
  ∑ i ∈ used E, offset (z i)

def slope (E : D → Finset I) (z : I → Block) (u v : I → ℝ) (y : D → ℝ) :=
  ∑ i ∈ used E, linear (z i) (u i) (v i) (projection E y i)

variable {u v : I → ℝ} {y : D → ℝ}

theorem mass_bounds (fam : FourFamily E B) (hh : 32 * B * h^2 ≤ 1)
    (hq : lengthSq E u v y ≤ 1) :
    rowCount E / 2 ≤ mass E h u v y ∧ mass E h u v y ≤ 2 * rowCount E := by
  have hb (i : I) (hi : i ∈ used E) := block_range (small_block fam hh hq hi)
  constructor
  · calc
      _ = ∑ _i ∈ used E, (2:ℝ) := by rw [sum_const,nsmul_eq_mul,rowCount]; ring
      _ ≤ _ := sum_le_sum fun i hi => (hb i hi).1
  · calc
      _ ≤ ∑ _i ∈ used E, (8:ℝ) := sum_le_sum fun i hi => (hb i hi).2
      _ = _ := by rw [sum_const,nsmul_eq_mul,rowCount]; ring

theorem loss_div (z : I → Block) (hp : 0 < mass E h u v y) :
    loss E z h u v y =
      |numerator E z h u v y - 3/4 * mass E h u v y| / mass E h u v y := by
  rw [loss, div_sub' hp.ne', mul_comm (mass E h u v y), abs_div, abs_of_pos hp]

theorem taylor_bound (fam : FourFamily E B) (hh : 32 * B * h^2 ≤ 1)
    (z : I → Block) (hq : lengthSq E u v y ≤ 1) :
    |numerator E z h u v y - 3/4 * mass E h u v y -
      intercept E z - h*slope E z u v y| ≤ 6 * B * h^2 := by
  unfold numerator mass intercept slope
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ used E, 3/4 * scoresSq h (u i) (v i) (projection E y i) :=
      sum_le_sum fun i hi => block_bound (z i) (small_block fam hh hq hi)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [scores_bound fam h hq]

end P15F
