module

public import P15Q.Extrema
public import P15U.Upper
public import P15L.Lower

@[expose] public section

/-! Two-sided bounds on the minimax coordinate error of the full-mask bank. -/
noncomputable section
namespace P15Q
open Finset Real P15X P15G

variable {I D : Type*} [Fintype I] [Fintype D] [Nonempty D] [DecidableEq D]

/-- The lower bound uses a worst query for the chosen assignment.
The upper bound chooses one assignment for the whole ball. -/
theorem quantitative (X : I → D → ℝ) (hx : Bounded X) (Q : ℝ) (hQ : 0 < Q) :
    delta X * min (delta X) Q / (128 * count I D) ≤ optimum X Q - 7/20 ∧
    optimum X Q - 7/20 ≤ min (Q * delta X) (5 * delta X ^ 2 / 2) / count I D := by
  constructor
  · obtain ⟨f, hf, he⟩ := (optimum_attained X Q).1
    obtain ⟨ξ, hξ, y, hy, hl⟩ := P15L.lower hx hQ f hf
    have hu := (delta_attained X).2 ξ hξ
    have h0 := delta_nonneg X
    have hn : 0 < count I D := by
      unfold count
      have := Fintype.card_pos (α := D)
      positivity
    have cmp := mul_le_mul hu (min_le_min_right Q hu) (le_min h0 hQ.le) (h0.trans hu)
    have left := div_le_div_of_nonneg_right cmp (by positivity : 0 ≤ 128 * count I D)
    rw [← he, le_sub_iff_add_le, add_comm]
    exact le_trans (add_le_add le_rfl left)
      (le_trans hl ((worst_attained X Q f).2 y hy))
  · obtain ⟨ξ, hξ, he⟩ := (delta_attained X).1
    obtain ⟨f, hf, h⟩ := P15U.upper X hx Q hQ ξ hξ
    obtain ⟨y, hy, hmax⟩ := (worst_attained X Q f).1
    have hopt := (optimum_attained X Q).2 f hf
    rw [← hmax] at hopt
    rw [← he, sub_le_iff_le_add, add_comm]
    exact hopt.trans (h y hy)

end P15Q
