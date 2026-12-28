module

public import P15G.Axis
public import P15X.Sufficient
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Upper estimates for imperfect balance. The signed sum keeps its
first-order term, with no requirement of exact item balance. -/
noncomputable section
namespace P15U
open Finset Real P15X

theorem cosh_quadratic (t : ℝ) : t^2 / 2 ≤ cosh t - 1 := by
  have dh (x : ℝ) : HasDerivAt (fun z => sinh z - z) (cosh x - 1) x := by
    apply HasDerivAt.sub _ (hasDerivAt_id' x)
    have h := ((hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).div_const 2
    convert h using 1
    · funext s
      exact sinh_eq _
    · rw [cosh_eq]
      simp only [Pi.neg_apply]
      ring
  have hm : Monotone (fun z : ℝ => sinh z - z) := by
    apply monotone_of_deriv_nonneg (fun x => (dh x).differentiableAt)
    intro x
    rw [(dh x).deriv, cosh_eq]
    linarith [add_one_le_exp x, add_one_le_exp (-x)]
  have hs (x : ℝ) : x^2 ≤ sinh x ^ 2 := by
    rcases le_total 0 x with h|h
    · have hh := hm h
      simp only [sinh_zero] at hh
      nlinarith
    · have hh := hm h
      simp only [sinh_zero] at hh
      nlinarith
  have h := cosh_two_mul (t / 2)
  rw [show 2 * (t/2) = t by ring, cosh_sq] at h
  linarith [hs (t / 2)]

variable {I D : Type*} [Fintype I] [Fintype D]

theorem slack_lower (y : D → ℝ) : (∑ j, (y j)^2)/8 ≤ slack y := by
  rw [div_eq_mul_inv, sum_mul]
  unfold slack
  refine sum_le_sum fun j _ => ?_
  rw [← div_eq_mul_inv, ← cosh_eq]
  linarith [cosh_quadratic (y j/2)]

theorem den_lower (X : I → D → ℝ) (y : D → ℝ) : P15G.count I D / 2 ≤ den X y := by
  have ha : (∑ _j : D, (10:ℝ)) ≤
      ∑ j, (2 * exp (y j / 2) + 2 * exp (-(y j / 2)) + 16) :=
    sum_le_sum fun j _ => by linarith [exp_pos (y j/2), exp_pos (-(y j/2))]
  have hb : (∑ _i : I, (1:ℝ)) ≤ ∑ i, (exp (dot (X i) y) + 1) :=
    sum_le_sum fun i _ => by linarith [exp_pos (dot (X i) y)]
  simp only [sum_const, card_univ, nsmul_eq_mul] at ha hb
  unfold P15G.count den
  linarith

theorem witness_score_linear (X : I → D → ℝ) (ξ : I → ℝ) (y : D → ℝ) :
    score X (witness D ξ) y =
    dot (fun j => ∑ i, ξ i * X i j) y + ∑ i, ξ i * phi (dot (X i) y) := by
  have hz : (∑ b : Fin 16, (if b.val < 8 then (1:ℝ) else -1)) = 0 := by
    norm_num [Fin.sum_univ_succ]
  have hd : dot (fun j => ∑ i, ξ i * X i j) y = ∑ i, ξ i * dot (X i) y := by
    simp only [dot, sum_mul, mul_sum, ← mul_assoc]
    rw [sum_comm]
  simp only [score,witness,hz,add_neg_cancel,zero_mul,add_zero,sum_const_zero,zero_add]
  rw [hd, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold phi; ring

theorem witness_score_bound (X : I → D → ℝ) (hx : Bounded X)
    (ξ : I → ℝ) (hξ : ∀ i, |ξ i| = 1) (y : D → ℝ) :
    |score X (witness D ξ) y| ≤
      √(∑ j, (∑ i, ξ i * X i j)^2) * √(∑ j, (y j)^2) + 2 * slack y := by
  rw [witness_score_linear]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun j => |∑ i, ξ i * X i j|) (fun j => |y j|)
    simp only [sq_abs, ← abs_mul] at h
    exact (abs_sum_le_sum_abs _ _).trans h
  · have h := abs_sum_le_sum_abs (fun i => ξ i * phi (dot (X i) y)) univ
    simp only [abs_mul,hξ,abs_of_nonneg (phi_nonneg _),one_mul] at h
    exact h.trans (phi_sum X hx y)

end P15U
