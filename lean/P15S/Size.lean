module

public import P15S.Upper

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}
def Small (R : ℝ) (y : D → ℝ) := ∑ j, y j^2 ≤ R^2

def budget (y : D → ℝ) := ∑ j, |y j|/2

theorem small_neg {y : D → ℝ} (hy : Small R y) : Small R (-y) := by simpa [Small] using hy

theorem factor_nn (D : Type*) [Fintype D] (hr : 0 ≤ R) : 0 ≤ factor D R :=
   le_min zero_le_one (by positivity)

theorem factor_le (D : Type*) [Fintype D] (R : ℝ) : factor D R ≤ 1 := min_le_left _ _

theorem budget_Z (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) : budget y ≤ Z X b y / 4 := by
  have hc : budget y ≤ ∑ j, cosh (y j/2) := by
    refine sum_le_sum fun j _ => ?_
    have he := P15U.cosh_quadratic (|y j/2|)
    rw [cosh_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    nlinarith [sq_nonneg (|y j|/2-1)]
  have hp : 0 ≤ ∑ i, (exp (b*dot (X i) y)+1) := sum_nonneg fun _ _ => by positivity
  rw [groupZ,←mul_sum]
  linarith

theorem budget_ball [Nonempty D] (X : I → D → ℝ) (b : ℝ) (y : D → ℝ)
    (hr : 0 ≤ R) (hy : Small R y) : budget y ≤ factor D R*Z X b y/4 := by
  rw [factor]
  rcases min_choice (1:ℝ) (R/√(Fintype.card D:ℝ)) with h|h
  · rw [h,one_mul]; exact budget_Z _ _ _
  have hq : (0:ℝ)<Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have ha : (∑ j, |y j|) ≤ √(Fintype.card D:ℝ)*R := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : D => (1:ℝ)) (fun j => |y j|)
    simp only [one_pow,one_mul,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hr,hy⟩) (sqrt_nonneg _))
  have hs : 4*(Fintype.card D:ℝ) ≤ Z X b y :=
    le_trans (by linarith [en_nonneg y]) (den_lower X b y)
  have hm : budget y ≤ √(Fintype.card D:ℝ)*R/2 := by
    simp only [budget,div_eq_mul_inv,←sum_mul]
    linarith
  apply hm.trans
  rw [h,div_mul_eq_mul_div,div_right_comm,le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_left hs hr
  have eq : √(Fintype.card D:ℝ)*R/2*√(Fintype.card D:ℝ) = R*(Fintype.card D:ℝ)/2 := by
    conv => rhs; rw [←Real.sq_sqrt hq.le]
    ring
  rw [eq]
  linarith [mul_nonneg hr hq.le]

theorem phi_budget [Nonempty D] (hx : Bounded X)
    (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R) (y : D → ℝ) (hy : Small R y) :
    ∑ i, phi (b*dot (X i) y) ≤ b^2 * factor D R * Z X b y/2 := by
  have hn := en_nonneg y
  have hq : (0:ℝ)<Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hz := den_lower X b y
  apply (phi_items hx b y).trans
  unfold factor
  rcases min_choice (1:ℝ) (R/√(Fintype.card D:ℝ)) with h|h
  · rw [h]
    apply (total_global hb (by linarith) y).trans
    linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg b),mul_nonneg (sq_nonneg b) hq.le]
  · rw [h]
    apply (total_ball hb hu y hr hy).trans
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_right_comm,le_div_iff₀ (by positivity)]
    have hE : √(energy y)*√(Fintype.card D:ℝ) ≤ Z X b y / 2 := by
      nlinarith only [hz,sq_nonneg (√(energy y)-√(Fintype.card D:ℝ)),sq_sqrt hn,
        sq_sqrt hq.le,hn,hq]
    linarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ b^2*R by positivity)]

end P15S
