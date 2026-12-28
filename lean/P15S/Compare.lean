module

public import P15S.Linear

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}

theorem ratio_abs (X : I → D → ℝ) (ξ : I → ℝ) (y : D → ℝ) :
    ratio X ξ y = ratio X ξ (fun j => |y j|) := by
  have h (z : ℝ) : cosh (|z|/2) = cosh (z/2) := by
    have e := cosh_abs (z/2)
    rwa [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  simp only [ratio,linCost,abs_abs,groupZ,h,zero_mul]

variable [Nonempty D]

theorem replace_den (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    (y : D → ℝ) (hy : Small R y) {ξ : I → ℝ} (hξ : ∀ i, |ξ i| = 1) :
    |b*linCost X ξ y/(2*Z X b y)-b*ratio X ξ y| ≤ b^2*factor D R/16 := by
  have hz := positiveZ X b y
  have hz' := positiveZ X 0 y
  have eq : b*linCost X ξ y/(2*Z X b y)-b*ratio X ξ y =
       b*ratio X ξ y*(Z X 0 y-Z X b y)/Z X b y := by
    rw [ratio]
    field_simp
  have hf := mul_nonneg hb (ratio_lower X ξ y)
  rw [eq,abs_div,abs_mul,abs_of_nonneg hz.le,abs_of_nonneg hf,abs_sub_comm,div_le_iff₀ hz]
  have hu' := mul_le_mul (mul_le_mul_of_nonneg_left (ratio_upper hx hξ y) hb)
    (Z_shift hx hb hu hr y hy) (abs_nonneg _) (by positivity)
  linarith only [hu']

theorem replace_score (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    (y : D → ℝ) (hy : Small R y) : errSum X b y/(2*Z X b y) ≤ b^2*factor D R/4 := by
  rw [div_le_iff₀ (mul_pos (by norm_num) (positiveZ _ _ _)),errSum]
  linarith only [phi_budget hx hb hu hr y hy]

theorem compare_above (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    (y : D → ℝ) (hy : Small R y) {ξ : I → ℝ} (hξ : ∀ i, |ξ i|=1)
    {s : Sign I D} (ha : |S X b s y| ≤ b*linCost X ξ y+errSum X b y) :
    loss X b s y ≤ b*ratio X ξ y+5/16*b^2*factor D R := by
  rw [loss_eq]
  apply (div_le_div_of_nonneg_right ha (mul_pos (by norm_num) (positiveZ _ _ _)).le).trans
  rw [add_div]
  linarith only [replace_score hx hb hu hr y hy,(abs_le.mp (replace_den hx hb hu hr y hy hξ)).2]

theorem compare_below (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    (y : D → ℝ) (hy : Small R y) {ξ : I → ℝ} (hξ : ∀ i, |ξ i|=1)
    {s : Sign I D} (ha : b*linCost X ξ y-errSum X b y ≤ |S X b s y|) :
    b*ratio X ξ y-5/16*b^2*factor D R ≤ loss X b s y := by
  rw [loss_eq]
  apply le_trans _ (div_le_div_of_nonneg_right ha (mul_pos (by norm_num) (positiveZ _ _ _)).le)
  rw [sub_div]
  linarith only [replace_score hx hb hu hr y hy,(abs_le.mp (replace_den hx hb hu hr y hy hξ)).1]

end P15S
