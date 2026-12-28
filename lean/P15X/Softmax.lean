module

public import P15X.Rows

@[expose] public section

/-! Full-mask softmax with the same keys and two independent possible words
on each row. All sums here are over literal rows, with no compressed inputs. -/
noncomputable section
namespace P15X
open Finset Real

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]

def weight (X : I → D → ℝ) (y : D → ℝ) (r : Row I D) : ℝ :=
  exp (dot (key X r) y)

def weighted (X : I → D → ℝ) (y : D → ℝ) (v : Row I D → ℝ) : ℝ :=
  ∑ r, v r * weight X y r

def output (X : I → D → ℝ) (y : D → ℝ) (v : Row I D → ℝ) : ℝ :=
  weighted X y v / (∑ r, weight X y r)

private theorem axis_dot (j : D) (t : ℝ) (y : D → ℝ) : dot (axis j t) y = t * y j := by
  simp [dot,axis]

omit [DecidableEq D] in
private theorem zero_dot (y : D → ℝ) : dot 0 y = 0 := by simp [dot]

theorem sum_weights (X : I → D → ℝ) (y : D → ℝ) :
    (∑ r, weight X y r) = den X y := by
  rw [sum_rows]
  unfold den
  congr 1
  · apply sum_congr rfl
    intro j _
    simp [weight, key, plus, minus, idle, axis_dot, zero_dot, ← div_eq_inv_mul]
    ring
  · exact sum_congr rfl fun i _ => by simp [weight, key, itemRow, partnerRow, zero_dot]

theorem weighted_original (X : I → D → ℝ) (y : D → ℝ) :
    weighted X y original = num X y := by
  unfold weighted num
  rw [sum_rows,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j _
    simp [original, weight, key, plus, minus, idle, axis_dot, zero_dot, ← div_eq_inv_mul]
  · apply sum_congr rfl
    intro i _
    simp [original,weight,key,itemRow,partnerRow,zero_dot]
    ring

theorem weighted_score (X : I → D → ℝ) (y : D → ℝ) (s : Row I D → ℝ) :
    weighted X y s = score X (grouped s) y := by
  unfold weighted score
  rw [sum_rows]
  congr 1
  · apply sum_congr rfl
    intro j _
    simp [grouped,weight,key,plus,minus,idle,axis_dot,zero_dot, ← div_eq_inv_mul]
    ring
  · exact sum_congr rfl fun i _ => by simp [grouped,weight,key,itemRow,partnerRow,zero_dot]

def allowed (f : Row I D → ℝ × ℝ) : Prop :=
  ∀ r, f r = (1,0) ∨ f r = (0,1)

def words (s : Row I D → ℝ) (r : Row I D) : ℝ × ℝ :=
  ((1 + s r)/2, (1 - s r)/2)

def acceptable (X : I → D → ℝ) (f : Row I D → ℝ × ℝ) (y : D → ℝ) : Prop :=
  |output X y (fun r => (f r).1) - output X y original| ≤ 7/20 ∧
  |output X y (fun r => (f r).2) - output X y original| ≤ 7/20

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem words_allowed (s : Row I D → ℝ) (hs : ∀ r, |s r| = 1) :
    allowed (words s) := by
  intro r
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hs r) with h|h <;> norm_num [words,h]

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem allowed_words (f : Row I D → ℝ × ℝ) (hf : allowed f) :
    ∃ s : Row I D → ℝ, (∀ r, |s r| = 1) ∧ f = words s := by
  refine ⟨fun r => (f r).1 - (f r).2, fun r => ?_, ?_⟩
  · rcases hf r with h|h <;> norm_num [h]
  · funext r
    rcases hf r with h|h <;> norm_num [words,h]

theorem output_plus (X : I → D → ℝ) (s : Row I D → ℝ) (y : D → ℝ) :
    output X y (fun r => (words s r).1) =
      (den X y + score X (grouped s) y)/(2 * den X y) := by
  have h : weighted X y (fun r => (words s r).1) =
      (den X y + score X (grouped s) y)/2 := by
    rw [← sum_weights,← weighted_score]
    unfold weighted
    rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by simp only [words]; ring
  unfold output
  rw [h,sum_weights]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem output_minus (X : I → D → ℝ) (s : Row I D → ℝ) (y : D → ℝ) :
    output X y (fun r => (words s r).2) =
      (den X y - score X (grouped s) y)/(2 * den X y) := by
  have h : weighted X y (fun r => (words s r).2) =
      (den X y - score X (grouped s) y)/2 := by
    rw [← sum_weights,← weighted_score]
    unfold weighted
    rw [← sum_sub_distrib,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by simp only [words]; ring
  unfold output
  rw [h,sum_weights]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem acceptable_iff (X : I → D → ℝ) (s : Row I D → ℝ) (y : D → ℝ) :
    acceptable X (words s) y ↔ Fits X (grouped s) y := by
  unfold acceptable Fits
  rw [output_plus,output_minus]
  simp only [output,weighted_original,sum_weights]

theorem output_original (X : I → D → ℝ) (y : D → ℝ) :
    output X y original = num X y / den X y := by
  simp only [output,weighted_original,sum_weights]

/-- There are independent choices (1,0) and (0,1) on each of the
20·card D + 2·card I rows. Both errors must meet tolerance on the entire
Euclidean ball with a single assignment. -/
theorem row_feasible_iff [Nonempty D] (X : I → D → ℝ) (hx : Bounded X)
    (R : ℝ) (hR : 0 < R) :
    (∃ f : Row I D → ℝ × ℝ, allowed f ∧
      ∀ y, (∑ j, (y j)^2) ≤ R^2 → acceptable X f y) ↔
      ∃ ξ : I → ℝ, Balanced X ξ := by
  rw [← feasible_iff X hx R hR]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨s,hs,rfl⟩ := allowed_words f hf
    exact ⟨grouped s, grouped_binary s hs, fun y hy => (acceptable_iff X s y).mp (h y hy)⟩
  · rintro ⟨σ,hσ,h⟩
    refine ⟨words (expanded σ),words_allowed _ (expanded_binary σ hσ),fun y hy => ?_⟩
    rw [acceptable_iff,grouped_expanded]
    exact h y hy

#print axioms weighted_original
#print axioms row_feasible_iff
#print axioms weighted_score
end P15X
