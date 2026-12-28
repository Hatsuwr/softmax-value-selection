module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Analytic estimates for the binary-list gap. The axis length is α / 32.
At either witnessing query, one of the two coordinate errors has a strict
lower bound. -/
noncomputable section
namespace P15G
open Finset Real

theorem exp_le_two {x : ℝ} (hx : |x| ≤ 1/2) : exp x ≤ 2 := by
  have h := le_trans (le_abs_self _) (Real.abs_exp_sub_one_le (x := x) (by linarith))
  linarith

theorem slack_le_sq {t : ℝ} (h : |t| ≤ 1) :
    (exp (t/2) + exp (-(t/2)))/2 - 1 ≤ t^2 := by
  have hh : |t/2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h₁ := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le hh)
  have h₂ := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le
    (x := -(t/2)) (by rwa [abs_neg]))
  linarith [sq_nonneg t]

theorem score_lower {S b t α : ℝ} (ht : 0 ≤ t)
    (h : |S - b*t| ≤ 2*t^2) (hb : α ≤ |b|) :
    t*α - 2*t^2 ≤ |S| := by
  have hu := abs_sub_le (b*t) S 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg ht, abs_sub_comm] at hu
  linarith [mul_le_mul_of_nonneg_right hb ht]

/-- The single scalar inequality common to the two witnessing axes. -/
theorem separation {Z F N α S u : ℝ}
    (hz : 0 < Z) (hz' : Z ≤ 2*N)
    (hf : F = (3/20)*Z + (7/5)*u)
    (ha : 0 < α) (ha' : α ≤ 1)
    (h : (1 ≤ |S| ∧ u = 0) ∨
         ((α/32)*α - 2*(α/32)^2 ≤ |S| ∧ u ≤ (α/32)^2)) :
    7/20 + α^2/(256*N) < |(Z + S)/(2*Z) - F/Z| ∨
    7/20 + α^2/(256*N) < |(Z - S)/(2*Z) - F/Z| := by
  have hn : 0 < N := by linarith
  have hs : Z*(α^2/(256*N)) < |S|/2 - (7/5)*u := by
    have hc : Z*(α^2/(256*N)) ≤ α^2/128 := by
      calc
        _ ≤ (2*N)*(α^2/(256*N)) :=
          mul_le_mul_of_nonneg_right hz' (by positivity)
        _ = _ := by field_simp; ring
    rcases h with ⟨l,r⟩ | ⟨l,r⟩
    · nlinarith [mul_le_mul_of_nonneg_right ha' ha.le]
    · linarith [sq_pos_of_pos ha]
  rcases le_total 0 S with hp | hm
  · rw [abs_of_nonneg hp] at hs
    left
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    apply lt_of_mul_lt_mul_right _ hz.le
    rw [sub_mul, div_mul_cancel₀ F hz.ne', show (Z+S)/(2*Z)*Z = (Z+S)/2 by field_simp]
    linarith
  · rw [abs_of_nonpos hm] at hs
    right
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    apply lt_of_mul_lt_mul_right _ hz.le
    rw [sub_mul, div_mul_cancel₀ F hz.ne', show (Z-S)/(2*Z)*Z = (Z-S)/2 by field_simp]
    linarith

#print axioms separation
end P15G
