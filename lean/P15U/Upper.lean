module

public import P15U.Error
public import P15U.Estimates

@[expose] public section

/-! Upper bound for the cost of imperfect balance. The choice of words
depends only on the prescribed item signs, not on the query or radius. -/
noncomputable section
namespace P15U
open Finset Real P15X

theorem excess_upper {Z T S N Q u r : ℝ}
    (hz : 0 < Z) (hn : 0 < N) (hden : N/2 ≤ Z)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hq : r ≤ Q)
    (ht : r^2/8 ≤ T) (hs : |S| ≤ u*r + 2*T) :
    (|S|/2 - (7/5)*T)/Z ≤ min (Q*u) (5*u^2/2)/N := by
  have hb : |S|/2 - (7/5)*T ≤ u*r/2 - r^2/20 := by linarith
  have hp : 0 ≤ min (Q*u) (5*u^2/2) :=
    le_min (mul_nonneg (hr.trans hq) hu) (by positivity)
  apply (div_le_iff₀ hz).mpr
  calc
    _ ≤ min (Q*u) (5*u^2/2)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      apply le_min
      · linarith [mul_le_mul_of_nonneg_right hq hu, sq_nonneg r]
      · linarith [sq_nonneg (r - 5*u)]
    _ = min (Q*u) (5*u^2/2)/N * (N/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (div_nonneg hp hn.le)

variable {I D : Type*} [Fintype I] [Fintype D] [Nonempty D]

theorem witness_upper (X : I → D → ℝ) (hx : Bounded X)
    (ξ : I → ℝ) (hξ : ∀ i, |ξ i| = 1) (Q : ℝ) (hQ : 0 < Q)
    (y : D → ℝ) (hy : (∑ j, (y j)^2) ≤ Q^2) :
    let u := √(∑ j, (∑ i, ξ i * X i j)^2)
    (|score X (witness D ξ) y|/2 - (7/5)*slack y) / den X y ≤
      min (Q*u) (5*u^2/2) / P15G.count I D := by
  have hn : 0 < P15G.count I D := by
    unfold P15G.count
    have hd := Fintype.card_pos (α := D)
    positivity
  refine excess_upper (den_pos X y) hn (den_lower X y) (sqrt_nonneg _) (sqrt_nonneg _)
    (sqrt_le_iff.mpr ⟨hQ.le,hy⟩) ?_ (witness_score_bound X hx ξ hξ y)
  rw [sq_sqrt (sum_nonneg fun j _ => sq_nonneg (y j))]
  exact slack_lower y

/-- For arbitrary binary signs on the item rows there is a single allowed
assignment bounding both errors throughout the query ball. The denominator
P15G.count I D is the actual number of tokens. -/
theorem upper [DecidableEq D] (X : I → D → ℝ) (hx : Bounded X)
    (Q : ℝ) (hQ : 0 < Q) (ξ : I → ℝ) (hξ : ∀ i, |ξ i| = 1) :
    ∃ f : Row I D → ℝ × ℝ, allowed f ∧
      ∀ y : D → ℝ, (∑ j, (y j)^2) ≤ Q^2 →
        let u := √(∑ j, (∑ i, ξ i * X i j)^2)
        max |output X y (fun r => (f r).1) - output X y original|
            |output X y (fun r => (f r).2) - output X y original| ≤
          7/20 + min (Q*u) (5*u^2/2) / P15G.count I D := by
  refine ⟨words (expanded (witness D ξ)),
    words_allowed _ (expanded_binary _ (witness_binary _ _ hξ)), ?_⟩
  intro y hy
  rw [error_eq, grouped_expanded]
  exact add_le_add le_rfl (witness_upper X hx ξ hξ Q hQ y hy)

end P15U
