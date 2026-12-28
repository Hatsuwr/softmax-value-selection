module

public import P15S.Compare
public import P15S.Odd

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}
variable {s : Sign I D}

theorem sinh_rem (x : ℝ) : |sinh x-x| ≤ (phi x+phi (-x))/2 := by
  have h := phi_nonneg x
  have g := phi_nonneg (-x)
  unfold phi at *
  rw [sinh_eq,abs_le]
  constructor <;> linarith

theorem odd_rem (X : I → D → ℝ) (b : ℝ) (hs : Units s) (r : D → ℝ) :
    |oddCost X b s (point X b r s) - (∑ j, |coeff X b (r j) s j|)| ≤
      (errSum X b (point X b r s)+errSum X b (-point X b r s))/2 := by
  rw [residual_identity,errSum,errSum,←sum_add_distrib,div_eq_mul_inv,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have e : dot (X i) (-point X b r s) = -dot (X i) (point X b r s) := by simp [dot]
  rw [abs_mul,item,hs,one_mul,e,mul_neg,←div_eq_mul_inv]
  exact sinh_rem _

theorem align_mass (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1) (hs : Units s)
    (r : D → ℝ) (hr : ∀ j, 0 ≤ r j) :
    b * linCost X (item s) r ≤ ∑ j, |coeff X b (r j) s j| := by
  rw [linCost,mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_of_nonneg (hr j)]
  apply le_trans _ (coeff_bound hx hs (hr j) hb hu j)
  exact le_of_eq (by unfold col; ring)

theorem align_hit (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1) (hs : Units s)
    (r : D → ℝ) (hr : ∀ j, 0 ≤ r j) :
    ∃ y : D → ℝ, (∀ j, |y j| = r j) ∧
      b*linCost X (item s) r - errSum X b y ≤ |S X b s y| := by
  let y := point X b r s
  have he : ∀ j, |y j| = r j := point_abs X s b r hr
  have h := (abs_le.mp (odd_rem X b hs r)).1
  have ht := align_mass hx hb hu hs r hr
  have hz : b*linCost X (item s) r - errSum X b y ≤ |S X b s y| ∨
      b*linCost X (item s) r - errSum X b (-y) ≤ |S X b s (-y)| := by
    by_contra! h₁
    unfold oddCost at h
    change -( (errSum X b y+errSum X b (-y))/2) ≤
     (S X b s y-S X b s (-y))/2 - ∑ j, |coeff X b (r j) s j| at h
    linarith only [h₁.1,h₁.2,h,ht,le_abs_self (S X b s y),neg_le_abs (S X b s (-y))]
  rcases hz with h₁|h₁
  · exact ⟨y,he,h₁⟩
  · exact ⟨-y,fun j => by rw [Pi.neg_apply,abs_neg,he],h₁⟩

end P15S
