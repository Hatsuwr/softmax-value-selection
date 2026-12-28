module

public import P15X.Sufficient
public import P15X.Necessary

@[expose] public section

/-! Signed balance is equivalent to binary feasibility at tolerance 7/20 on
every positive-radius Euclidean ball. The same witness works on all balls. -/
noncomputable section
namespace P15X
open Finset Real Filter Topology
variable {I D : Type*} [Fintype I] [Fintype D] [Nonempty D]

theorem balance_of_ball (X : I → D → ℝ) (hx : Bounded X)
    (σ : Choices I D) (hσ : Binary σ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ y, (∑ j, (y j)^2) ≤ R^2 → Fits X σ y) :
    Balanced X σ.item := by
  classical
  apply balance_of_axis X hx σ hσ
  intro j
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hR) hR] with t ht
  apply hf
  rw [axis_squared]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (show 0 ≤ R + t by linarith [ht.1])]

theorem feasible_iff (X : I → D → ℝ) (hx : Bounded X) (R : ℝ) (hR : 0 < R) :
    (∃ σ : Choices I D, Binary σ ∧ ∀ y, (∑ j, (y j)^2) ≤ R^2 → Fits X σ y) ↔
      ∃ ξ : I → ℝ, Balanced X ξ := by
  constructor
  · rintro ⟨σ,hσ,hf⟩
    exact ⟨σ.item, balance_of_ball X hx σ hσ R hR hf⟩
  · rintro ⟨ξ,hξ⟩
    exact ⟨witness D ξ, witness_binary D ξ hξ.1, fun y _ => witness_fits X hx ξ hξ y⟩

#print axioms feasible_iff
end P15X
