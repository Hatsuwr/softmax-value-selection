module

public import P15L.Witness
public import P15U.Error

@[expose] public section

/-! A lower error witness for an arbitrary assignment to the actual rows. -/
noncomputable section
namespace P15L
open Finset Real P15X
variable {I D : Type*} [Fintype I] [Fintype D] [Nonempty D] [DecidableEq D]

/-- For every assignment take its own item signs. A query inside the ball
forces a maximum coordinate error above the baseline by at least
u · min(u,Q) / (128 N), where u is the Euclidean signed imbalance. -/
theorem lower {X : I → D → ℝ} {Q : ℝ} (hx : Bounded X) (hQ : 0 < Q)
    (f : Row I D → ℝ × ℝ) (hf : allowed f) :
    ∃ ξ : I → ℝ, (∀ i, |ξ i| = 1) ∧ ∃ y : D → ℝ, (∑ j, (y j)^2) ≤ Q^2 ∧
      (let u := Real.sqrt (∑ j, (∑ i, ξ i * X i j)^2)
       7/20 + u * min u Q / (128 * P15G.count I D) ≤
        max |output X y (fun r => (f r).1) - output X y original|
            |output X y (fun r => (f r).2) - output X y original|) := by
  obtain ⟨s,hs,rfl⟩ := allowed_words f hf
  let a := ∑ j, (∑ i, (grouped s).item i * X i j)^2
  have ha : 0 ≤ a := sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨y,hy,h⟩ := signed_witness hx s hs hQ (sqrt_nonneg a) (sq_sqrt ha)
  refine ⟨(grouped s).item,(grouped_binary s hs).item,y,hy,?_⟩
  rw [P15U.error_eq]
  exact add_le_add_right h _

#print axioms lower
end P15L
