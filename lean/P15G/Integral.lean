module

public import P15G.Axis

@[expose] public section

/-! Integrality of the signed total and the anchor contribution. -/
noncomputable section
namespace P15G
open Finset Real P15X

private def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

private lemma whole_add {x y : ℝ} (hx : Whole x) (hy : Whole y) :
    Whole (x + y) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨n+m, by simp⟩

private lemma whole_sum {I : Type*} [Fintype I] {f : I → ℝ} (h : ∀ i, Whole (f i)) :
    Whole (∑ i, f i) := by
  refine ⟨∑ i, Classical.choose (h i), ?_⟩
  rw [Int.cast_sum]
  exact sum_congr rfl fun i _ => Classical.choose_spec (h i)

private lemma unit_either {x : ℝ} (hx : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with h | h
  · left; rwa [abs_of_nonneg h] at hx
  · right; rw [abs_of_nonpos h] at hx; linarith

private lemma whole_sign {x : ℝ} (hx : |x| = 1) : Whole x := by
  rcases unit_either hx with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

private lemma half_signs {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) :
    Whole ((x+y)/2) := by
  rcases unit_either hx with rfl | rfl <;> rcases unit_either hy with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

private lemma whole_abs {x : ℝ} (h : Whole x) (h₀ : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨z,rfl⟩ := h
  have hn : z ≠ 0 := by exact_mod_cast h₀
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

variable {I D : Type*} [Fintype I] [Fintype D] {X : I → D → ℝ} {σ : Choices I D}

theorem total_abs (hs : Binary σ) (h₀ : score X σ 0 ≠ 0) : 1 ≤ |score X σ 0| := by
  refine whole_abs ?_ h₀
  simp only [score, dot, Pi.zero_apply, mul_zero, sum_const_zero, zero_div,
    neg_zero, exp_zero, mul_one]
  exact whole_add (whole_sum fun j =>
    whole_add (whole_add (whole_add (whole_sign (hs.p₁ j)) (whole_sign (hs.p₂ j)))
      (whole_add (whole_sign (hs.m₁ j)) (whole_sign (hs.m₂ j))))
      (whole_sum fun b => whole_sign (hs.zeros j b)))
    (whole_sum fun i => whole_add (whole_sign (hs.item i)) (whole_sign (hs.partner i)))

theorem item_upper (hx : Bounded X) (hs : Binary σ) (j : D) :
    |∑ i, σ.item i * X i j| ≤ 1/2 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hx.col j))
  exact sum_le_sum fun i _ => by rw [abs_mul, hs.item i, one_mul, abs_of_nonneg (hx.nonneg i j)]

theorem slope_lower (hx : Bounded X) (hs : Binary σ) (j : D)
    {α : ℝ} (ha : α ≤ 1/2) (h : α ≤ |∑ i, σ.item i * X i j|) :
    α ≤ |slope X σ j| := by
  let A := (σ.p₁ j + σ.p₂ j - (σ.m₁ j + σ.m₂ j)) / 2
  let b := ∑ i, σ.item i * X i j
  change α ≤ |A + b|
  by_cases hz : A = 0
  · rw [hz, zero_add]; exact h
  have hA : Whole A := by
    have hu := half_signs (hs.p₁ j) (hs.p₂ j)
    have hv := half_signs (x := -σ.m₁ j) (y := -σ.m₂ j)
      (by rw [abs_neg,hs.m₁]) (by rw [abs_neg,hs.m₂])
    rw [show A = (σ.p₁ j + σ.p₂ j)/2 + (-σ.m₁ j + -σ.m₂ j)/2 by dsimp [A]; ring]
    exact whole_add hu hv
  have htri : |A| ≤ |A + b| + |b| := by simpa using abs_add_le (A + b) (-b)
  have hb : |b| ≤ 1/2 := item_upper hx hs j
  linarith [whole_abs hA hz]

omit [Fintype D] in
/-- Every nonzero signed sum of a column with entries zero or α is at
least α in absolute value, regardless of how many rows are present. -/
theorem incidence_lower (hs : Binary σ) (j : D) {α : ℝ} (ha : 0 < α)
    (h : ∀ i, X i j = 0 ∨ X i j = α) (hz : (∑ i, σ.item i * X i j) ≠ 0) :
    α ≤ |∑ i, σ.item i * X i j| := by
  have hw : Whole ((∑ i, σ.item i * X i j) / α) := by
    rw [div_eq_mul_inv, sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine whole_sum fun i => ?_
    rcases h i with hh | hh
    · rw [hh,mul_zero,zero_div]; exact ⟨0,by norm_num⟩
    · rw [hh,mul_div_cancel_right₀ _ ha.ne']; exact whole_sign (hs.item i)
  have hd := whole_abs hw (div_ne_zero hz ha.ne')
  rwa [abs_div, abs_of_pos ha, le_div_iff₀ ha, one_mul] at hd

#print axioms total_abs
#print axioms slope_lower
#print axioms incidence_lower
end P15G
