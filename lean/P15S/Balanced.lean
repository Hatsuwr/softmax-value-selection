module

public import P15S.Bank

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}

def matching (D : Type*) (ξ : I → ℝ) : Sign I D
 | .inl (_,_,bit) => if bit then 1 else -1
 | .inr (i,bit) => if bit then ξ i else -ξ i

omit [Fintype I] [Fintype D] in
theorem matching_units (ξ : I → ℝ) (h : ∀ i, |ξ i| = 1) :
    Units (matching D ξ) := by
  rintro (⟨j,e,r⟩|⟨i,r⟩) <;> cases r <;> simp [matching,h]

theorem match_value {ξ : I → ℝ} (hb : Balanced X ξ) (b : ℝ) (y : D → ℝ) :
    S X b (matching D ξ) y = ∑ i, ξ i * phi (b*dot (X i) y) := by
  have he : ∑ i, ξ i * dot (X i) y = 0 := by
    simp only [dot,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp [←sum_mul,hb.2]
  rw [S,grouped]
  simp only [logit,matching,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul,
    add_neg_cancel,add_zero,sum_const_zero,zero_add,exp_zero,mul_one]
  rw [←sub_zero (∑ i, (ξ i * exp (b*dot (X i) y) + -ξ i)),
      ←mul_zero b,←he,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold phi; ring

theorem phi_items (hx : Bounded X) (b : ℝ) (y : D → ℝ) :
    ∑ i, phi (b*dot (X i) y) ≤ ∑ j, phi (b*(y j/2)) := by
  have h (i : I) : phi (b*dot (X i) y) ≤ ∑ j, 2 * X i j * phi (b*(y j/2)) := by
    have e := phi_dot (X i) (fun j => b*y j) (hx.nonneg i) (hx.row i)
    have he : dot (X i) (fun j => b*y j) = b*dot (X i) y := by
      rw [dot,dot,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he] at e
    simpa only [mul_div_assoc] using e
  apply (sum_le_sum (s:=univ) (fun i _ => h i)).trans
  rw [sum_comm]
  refine sum_le_sum (fun j _ => ?_)
  rw [←sum_mul,←mul_sum]
  exact mul_le_of_le_one_left (phi_nonneg _) (by linarith [hx.col j])

theorem match_cost (hx : Bounded X) {ξ : I → ℝ} (hc : Balanced X ξ) (b : ℝ) (y : D → ℝ) :
    |S X b (matching D ξ) y| ≤ ∑ j, phi (b*(y j/2)) := by
  rw [match_value hc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (phi_items hx b y)
  exact sum_le_sum fun i _ => by rw [abs_mul,hc.1,one_mul,abs_of_nonneg (phi_nonneg _)]

def energy (y : D → ℝ) := ∑ j, sinh (|y j|/4)^2

theorem den_lower (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) :
    4*((Fintype.card D:ℝ)+2*energy y) ≤ Z X b y := by
  have he (z : ℝ) : cosh (z/2)=1+2*sinh (|z|/4)^2 := by
    have h := half_sinh (|z/2|)
    rw [cosh_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      show |z|/2/2=|z|/4 by ring] at h
    linarith
  rw [groupZ]
  simp only [he,←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,energy]
  linarith [sum_nonneg (s:=univ) (fun i _ => (exp_pos (b*dot (X i) y)).le),
    Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end P15S
