module

public import P15G.Bounds
public import P15X.Bank

@[expose] public section

/-! Taylor remainders and normalizer bounds on the actual full-mask bank. -/
noncomputable section
namespace P15G
open Finset Real P15X
variable {I D : Type*} [Fintype I] [Fintype D]

def count (I D : Type*) [Fintype I] [Fintype D] : ℝ :=
  20 * (Fintype.card D : ℝ) + 2 * (Fintype.card I : ℝ)

def axis [DecidableEq D] (j : D) (t : ℝ) (k : D) : ℝ := if k = j then t else 0

def slope (X : I → D → ℝ) (σ : Choices I D) (j : D) : ℝ :=
  (σ.p₁ j + σ.p₂ j - (σ.m₁ j + σ.m₂ j)) / 2 + ∑ i, σ.item i * X i j

theorem cell_le {X : I → D → ℝ} (hx : Bounded X) (i : I) (j : D) :
    X i j ≤ 1/2 :=
  (single_le_sum (f := fun k => X k j) (fun k _ => hx.nonneg k j) (mem_univ i)).trans (hx.col j)

theorem cell_mul {X : I → D → ℝ} (hx : Bounded X) (i : I) (j : D)
    {t : ℝ} (ht : |t| ≤ 1) : |X i j * t| ≤ 1/2 := by
  rw [abs_mul, abs_of_nonneg (hx.nonneg i j)]
  exact (mul_le_of_le_one_right (hx.nonneg i j) ht).trans (cell_le hx i j)

theorem item_rem {X : I → D → ℝ} {σ : Choices I D}
    (hx : Bounded X) (hs : Binary σ) (j : D) {t : ℝ} (ht : |t| ≤ 1) :
    |∑ i, σ.item i * (exp (X i j*t) - 1 - X i j*t)| ≤ (1/4)*t^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, X i j * (1/2) * t^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, hs.item i, one_mul]
      refine (Real.abs_exp_sub_one_sub_id_le ((cell_mul hx i j ht).trans (by norm_num))).trans ?_
      rw [mul_pow, pow_two (X i j)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cell_le hx i j) (hx.nonneg i j)) (sq_nonneg t)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
      linarith [hx.col j]

theorem anchor_rem {p m t : ℝ} (hp : |p| ≤ 2) (hm : |m| ≤ 2)
    (ht : |t| ≤ 1) :
    |p * (exp (t/2) - 1 - t/2) + m * (exp (-(t/2)) - 1 - -(t/2))| ≤ t^2 := by
  have h : |t/2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hp (Real.abs_exp_sub_one_sub_id_le h) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hm
    (Real.abs_exp_sub_one_sub_id_le (x := -(t/2)) (by rwa [abs_neg]))
    (abs_nonneg _) (by norm_num)
  linarith

variable [DecidableEq D]

theorem axis_dot (x : D → ℝ) (j : D) (t : ℝ) :
    dot x (axis j t) = x j*t := by
  simp [dot, axis, mul_ite]

theorem axis_delta (f : D → ℝ → ℝ) (j : D) (t : ℝ) :
    (∑ k, f k (axis j t k)) - (∑ k, f k 0) = f j t - f j 0 := by
  rw [← sum_sub_distrib, sum_eq_single j]
  · simp [axis]
  · intro k _ hk
    simp [axis, hk]
  · simp

theorem axis_slack (j : D) {t : ℝ} (ht : |t| ≤ 1) :
    slack (axis j t) ≤ t^2 := by
  unfold slack
  rw [sum_eq_single j]
  · simpa [axis] using slack_le_sq ht
  · intro k _ hk
    simp [axis, hk]
  · simp

theorem axis_den {X : I → D → ℝ} (hx : Bounded X) (j : D) {t : ℝ} (ht : |t| ≤ 1) :
    den X (axis j t) ≤ 2 * count I D := by
  unfold den count
  have hp : ∀ k, |axis j t k / 2| ≤ 1/2 := by
    intro k
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold axis
    split
    · exact ht
    · norm_num
  calc
    _ ≤ (∑ _k : D, (40:ℝ)) + (∑ _i : I, (4:ℝ)) := by
      refine add_le_add (sum_le_sum fun k _ => ?_) (sum_le_sum fun i _ => ?_)
      · linarith [exp_le_two (hp k), exp_le_two (x := -(axis j t k/2)) (by rw [abs_neg]; exact hp k)]
      · rw [axis_dot]
        linarith [exp_le_two (cell_mul hx i j ht)]
    _ = _ := by simp; ring

theorem score_rem {X : I → D → ℝ} {σ : Choices I D}
    (hx : Bounded X) (hs : Binary σ) (j : D) {t : ℝ} (ht : |t| ≤ 1) :
    |score X σ (axis j t) - score X σ 0 - slope X σ j*t| ≤ 2*t^2 := by
  let p := σ.p₁ j + σ.p₂ j
  let m := σ.m₁ j + σ.m₂ j
  have hp : |p| ≤ 2 := (abs_add_le _ _).trans (by rw [hs.p₁, hs.p₂]; norm_num)
  have hm : |m| ≤ 2 := (abs_add_le _ _).trans (by rw [hs.m₁, hs.m₂]; norm_num)
  have hdot (i : I) : dot (X i) 0 = 0 := by simp [dot]
  have eq : score X σ (axis j t) - score X σ 0 - slope X σ j*t =
      (p * (exp (t/2) - 1 - t/2) + m * (exp (-(t/2)) - 1 - -(t/2))) +
       ∑ i, σ.item i * (exp (X i j*t) - 1 - X i j*t) := by
    unfold score slope
    simp only [Pi.zero_apply, hdot, axis_dot]
    rw [add_sub_add_comm, axis_delta (fun k u => (σ.p₁ k + σ.p₂ k) * exp (u / 2) +
            (σ.m₁ k + σ.m₂ k) * exp (-(u / 2)) + ∑ b, σ.zeros k b) j t]
    rw [add_mul (_ / 2), add_sub_add_comm]
    congr 1
    · simp only [zero_div, neg_zero, Real.exp_zero]
      dsimp [p,m]
      ring
    · rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [Real.exp_zero]; ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  linarith [anchor_rem hp hm ht, item_rem hx hs j ht, sq_nonneg t]

#print axioms score_rem
#print axioms axis_den
end P15G
