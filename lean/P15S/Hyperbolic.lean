module

public import P15U.Estimates

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

/-! Two radii in the scalar bank. These inequalities hold for arbitrary
real inputs, with no small-query assumption. -/

theorem ds (x : ℝ) : HasDerivAt sinh (cosh x) x := by
  have h := ((hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).div_const 2
  convert h using 1
  · funext s; exact sinh_eq _
  · rw [cosh_eq]; simp only [Pi.neg_apply]; ring

theorem dc (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  have h := ((hasDerivAt_exp x).add (hasDerivAt_id' x).neg.exp).div_const 2
  convert h using 1
  · funext s; exact cosh_eq _
  · rw [sinh_eq]; simp only [Pi.neg_apply]; ring

theorem self_sinh {x : ℝ} (h : 0 ≤ x) : x ≤ sinh x := by
  have h₀ : Monotone (fun z : ℝ => sinh z-z) := by
    have dh (z : ℝ) := (ds z).sub (hasDerivAt_id' z)
    apply monotone_of_deriv_nonneg (fun z => (dh z).differentiableAt)
    intro z
    rw [(dh z).deriv,cosh_eq]
    linarith [add_one_le_exp z,add_one_le_exp (-z)]
  have ht := h₀ h
  simp only [sinh_zero,sub_zero,sub_nonneg] at ht
  exact ht

theorem prod_sinh (x : ℝ) : 0 ≤ x*sinh x := by
  rcases le_total 0 x with h|h
  · exact mul_nonneg h (h.trans (self_sinh h))
  · have hz := self_sinh (neg_nonneg.mpr h)
    rw [sinh_neg] at hz
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

theorem sinh_bound {x : ℝ} (h : 0 ≤ x) : sinh x ≤ x*cosh x := by
  have dh (z : ℝ) : HasDerivAt (fun u => u*cosh u-sinh u) (z*sinh z) z := by
    convert ((hasDerivAt_id' z).mul (dc z)).sub (ds z) using 1
    ring
  have h₀ : Monotone (fun z : ℝ => z*cosh z-sinh z) := by
    apply monotone_of_deriv_nonneg (fun z => (dh z).differentiableAt)
    intro z
    rw [(dh z).deriv]
    exact prod_sinh _
  have ht := h₀ h
  simpa only [zero_mul,sinh_zero,sub_zero,sub_nonneg] using ht

theorem cosh_nondec {z y : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) : cosh z ≤ cosh y := by
  let u := (y+z)/2
  let v := (y-z)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have ht := mul_nonneg (hu.trans (self_sinh hu)) (hv.trans (self_sinh hv))
  have a : y=u+v := by unfold u v; ring
  have b : z=u-v := by unfold u v; ring
  rw [a,b,cosh_sub,cosh_add]
  linarith

theorem sinh_scale {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hu : b ≤ 1) :
    sinh (b*x) ≤ b*sinh x := by
  have dh (z : ℝ) : HasDerivAt (fun u => b*sinh u-sinh (b*u))
      (b*(cosh z-cosh (b*z))) z := by
    have e := (ds (b*z)).comp z ((hasDerivAt_id' z).const_mul b)
    convert ((ds z).const_mul b).sub e using 1
    · rfl
    · ring
  have h₀ : Monotone (fun z : ℝ => b*sinh z-sinh (b*z)) := by
    apply monotone_of_deriv_nonneg (fun z => (dh z).differentiableAt)
    intro z
    rw [(dh z).deriv]
    refine mul_nonneg hb (sub_nonneg.mpr ?_)
    rw [←cosh_abs (b*z),←cosh_abs z,abs_mul,abs_of_nonneg hb]
    exact cosh_nondec (by positivity) (mul_le_of_le_one_left (abs_nonneg _) hu)
  have ht := h₀ hx
  simpa only [mul_zero,sinh_zero,sub_zero,sub_nonneg] using ht

end P15S
