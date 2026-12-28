module

public import P15G.Integral
public import P15X.Bounds

@[expose] public section

/-! Quantitative separation on the full mask with two common words. -/
noncomputable section
namespace P15G
open Finset Real P15X
variable {I D : Type*} [Fintype I] [Fintype D]

def Exceeds (X : I → D → ℝ) (σ : Choices I D) (y : D → ℝ) (α : ℝ) : Prop :=
  7/20 + α^2/(256*count I D) <
    |(den X y + score X σ y)/(2 * den X y) - num X y / den X y| ∨
  7/20 + α^2/(256*count I D) <
    |(den X y - score X σ y)/(2 * den X y) - num X y / den X y|

variable {X : I → D → ℝ} {σ : Choices I D} {α : ℝ}

omit [Fintype I] in
theorem axis_size [DecidableEq D] (j : D) (t : ℝ) :
    ∑ k, (axis j t k)^2 = t^2 := by
  rw [sum_eq_single j]
  · simp [axis]
  · intro k _ hk; simp [axis, hk]
  · simp

/-- Any signed imbalance α or larger on one column (where 0 < α ≤ 1/2)
is witnessed at one of two candidate queries on the same axis.
No integrality hypothesis on the matrix is needed. -/
theorem axis_witness [DecidableEq D] (hx : Bounded X) (hs : Binary σ) (j : D)
    (ha : 0 < α) (hb : α ≤ 1/2)
    (hi : α ≤ |∑ i, σ.item i * X i j|) :
    ∃ t : ℝ, (t = 0 ∨ t = α/32) ∧ Exceeds X σ (axis j t) α := by
  let _ : Nonempty D := ⟨j⟩
  by_cases hz : score X σ 0 = 0
  · have ht : |α/32| ≤ 1 := by rw [abs_of_pos (by positivity : 0 < α/32)]; linarith
    refine ⟨α/32, Or.inr rfl, ?_⟩
    apply separation (den_pos _ _) (axis_den hx j ht) (num_eq _ _) ha (by linarith)
    have h := score_rem hx hs j ht
    rw [hz, sub_zero] at h
    exact Or.inr ⟨score_lower (by positivity) h (slope_lower hx hs j hb hi), axis_slack j ht⟩
  · refine ⟨0, Or.inl rfl, ?_⟩
    apply separation (den_pos _ _) (axis_den hx j (t := 0) (by norm_num)) (num_eq _ _)
      ha (by linarith)
    rw [show axis j 0 = 0 by ext; simp [axis]]
    exact Or.inl ⟨total_abs hs hz, by simp [slack]⟩

/-- An arbitrary finite nonnegative bank with 0-or-α entries, binary
choices and no item balance admits an error witness inside radius α/32. -/
theorem full_mask_gap (hx : Bounded X) (ha : 0 < α) (hb : α ≤ 1/2)
    (hc : ∀ i j, X i j = 0 ∨ X i j = α) (hno : ¬ ∃ ξ, Balanced X ξ)
    (hs : Binary σ) :
    ∃ y : D → ℝ, (∑ k, (y k)^2) ≤ (α/32)^2 ∧ Exceeds X σ y α := by
  classical
  have hn : ¬ ∀ j, ∑ i, σ.item i * X i j = 0 :=
    fun he => hno ⟨σ.item, hs.item, he⟩
  obtain ⟨j,hj⟩ := not_forall.mp hn
  have hi := incidence_lower hs j ha (fun i => hc i j) hj
  obtain ⟨t,ht,h⟩ := axis_witness hx hs j ha hb hi
  refine ⟨axis j t, ?_, h⟩
  rw [axis_size]
  rcases ht with rfl | rfl
  · simp [sq_nonneg]
  · exact le_rfl

#print axioms axis_witness
#print axioms full_mask_gap
end P15G
