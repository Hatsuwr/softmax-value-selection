module

public import P15X.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! The signed balance certificate gives a successful assignment for every
real query. This direction does not require a radius bound. -/
noncomputable section
namespace P15X
open Finset Real

def phi (t : ℝ) : ℝ := exp t - 1 - t

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by
  unfold phi
  linarith [add_one_le_exp t]

variable {I D : Type*} [Fintype I] [Fintype D]

/-- Jensen's inequality, with the leftover row weight explicitly placed at zero. -/
theorem phi_dot (x y : D → ℝ) (hn : ∀ j, 0 ≤ x j) (hr : ∑ j, x j ≤ 1/2) :
    phi (dot x y) ≤ ∑ j, 2 * x j * phi (y j / 2) := by
  let w : Option D → ℝ := fun k => match k with
    | none => 1 - ∑ j, 2 * x j
    | some j => 2 * x j
  let v : Option D → ℝ := fun k => match k with
    | none => 0
    | some j => y j / 2
  have hw : ∀ k ∈ univ, 0 ≤ w k := by
    intro k _
    cases k with
    | none => simp only [w, ← mul_sum]; linarith
    | some j => exact mul_nonneg (by norm_num) (hn j)
  have ht : ∑ k, w k = 1 := by simp [Fintype.sum_option, w]
  have hj := convexOn_exp.map_sum_le hw ht (p := v) (fun _ _ => Set.mem_univ _)
  simp only [Fintype.sum_option, w, v, smul_eq_mul, exp_zero, mul_zero, zero_add, mul_one] at hj
  have hdot : (∑ j, 2 * x j * (y j / 2)) = dot x y := by
    apply sum_congr rfl
    intro j _
    ring
  rw [hdot] at hj
  have hh : (∑ j, 2 * x j * phi (y j / 2)) =
      (∑ j, 2*x j * exp (y j / 2)) - (∑ j, 2*x j) - dot x y := by
    rw [← hdot, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold phi; ring
  rw [hh]
  unfold phi
  linarith

theorem phi_sum (X : I → D → ℝ) (hx : Bounded X) (y : D → ℝ) :
    ∑ i, phi (dot (X i) y) ≤ 2 * slack y := by
  refine le_trans (sum_le_sum fun i _ => phi_dot (X i) y (hx.nonneg i) (hx.row i)) ?_
  unfold slack
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul, ← mul_sum]
  have hc := hx.col j
  have he := mul_le_mul_of_nonneg_right (show 2 * (∑ i, X i j) ≤ 1 by linarith)
    (phi_nonneg (y j/2))
  unfold phi at he ⊢
  linarith [add_one_le_exp (-(y j / 2))]

def witness (D : Type*) (ξ : I → ℝ) : Choices I D where
  p₁ := fun _ => 1
  p₂ := fun _ => -1
  m₁ := fun _ => 1
  m₂ := fun _ => -1
  zeros := fun _ b => if b.val < 8 then 1 else -1
  item := ξ
  partner := fun i => -ξ i

omit [Fintype I] in
theorem witness_binary (D : Type*) (ξ : I → ℝ) (hξ : ∀ i, |ξ i| = 1) :
    Binary (witness D ξ) := by
  constructor <;> intros <;> simp [witness,hξ]
  split <;> simp

theorem witness_score (X : I → D → ℝ) (ξ : I → ℝ) (hξ : Balanced X ξ) (y : D → ℝ) :
    score X (witness D ξ) y = ∑ i, ξ i * phi (dot (X i) y) := by
  have hz : (∑ b : Fin 16, (if b.val < 8 then (1:ℝ) else -1)) = 0 := by
    norm_num [Fin.sum_univ_succ]
  have hd : (∑ i, ξ i * dot (X i) y) = 0 := by
    simp only [dot, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp [← sum_mul,hξ.2]
  simp only [score,witness,hz,add_neg_cancel,zero_mul,add_zero,sum_const_zero,zero_add]
  rw [← sub_zero (∑ i, (ξ i * exp (dot (X i) y) + -ξ i)), ← hd, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold phi; ring

theorem witness_fits [Nonempty D] (X : I → D → ℝ) (hx : Bounded X)
    (ξ : I → ℝ) (hξ : Balanced X ξ) (y : D → ℝ) :
    Fits X (witness D ξ) y := by
  rw [fits_iff,witness_score X ξ hξ]
  have ha := abs_sum_le_sum_abs (fun i => ξ i * phi (dot (X i) y)) univ
  simp only [abs_mul,hξ.1,abs_of_nonneg (phi_nonneg _),one_mul] at ha
  have hb := ha.trans (phi_sum X hx y)
  linarith [abs_nonneg (∑ i, ξ i * phi (dot (X i) y))]

#print axioms phi_dot
#print axioms witness_fits
end P15X
