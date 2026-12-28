module

public import P15S.Hyperbolic

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

theorem half_sinh (u : ℝ) : cosh u-1 = 2*sinh (u/2)^2 := by
  rw [show cosh u = cosh (2*(u/2)) by ring_nf,cosh_two_mul,cosh_sq]
  ring

theorem phi_sinh (b z : ℝ) :
    phi (b*z) ≤ 4*sinh (b*(|z|/2))^2 := by
  rw [←mul_div_assoc]
  have he : cosh (b * |z|) = cosh (b*z) := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,cosh_neg]
  have h := half_sinh (b*|z|)
  rw [he,cosh_eq] at h
  unfold phi
  linarith only [h,add_one_le_exp (-(b*z))]

theorem phi_global {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (z : ℝ) :
    phi (b*z) ≤ 2*b^2*(cosh z-1) := by
  have h := sinh_scale (show 0 ≤ |z|/2 by positivity) hb hu
  have p := self_sinh (show 0 ≤ b*(|z|/2) by positivity)
  have a : 0 ≤ sinh (b*(|z|/2)) := by linarith [show 0 ≤ b*(|z|/2) by positivity]
  have e := pow_le_pow_left₀ a h 2
  apply (phi_sinh b z).trans
  rw [←cosh_abs z,half_sinh]
  linarith only [e]

theorem phi_small {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1/2) (z : ℝ) :
    phi (b*z) ≤ 2*b^2*|z| * sinh (|z|/2) := by
  let u := |z|/4
  have hz : 0 ≤ u := by unfold u; positivity
  have h := sinh_scale hz (show 0 ≤ 2*b by positivity) (by linarith)
  have e : 2*b*u=b*(|z|/2) := by unfold u; ring
  rw [e] at h
  have h₀ := show 0 ≤ b*(|z|/2) by positivity
  have he := pow_le_pow_left₀ (h₀.trans (self_sinh h₀)) h 2
  have ht := mul_le_mul_of_nonneg_left (sinh_bound hz) (hz.trans (self_sinh hz))
  apply (phi_sinh b z).trans
  have h₁ : |z|/2=2*u := by unfold u; ring
  have h₂ : |z|=4*u := by unfold u; ring
  conv => rhs; rw [h₁,sinh_two_mul,h₂]
  linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg b)]

end P15S
