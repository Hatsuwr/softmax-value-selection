module

public import P15Q.Quantitative
public import P15U.Rounding

@[expose] public section

/-! Correctness of the rounded test on the original matrix. The time to
enumerate the reachable sums is a separate question. -/
noncomputable section
namespace P15Q
open Finset Real P15X P15U

variable {I D : Type*} [Fintype I] [Fintype D]

def minimizes (Y : I → D → ℝ) (ξ : I → ℝ) : Prop :=
  (∀ i, |ξ i| = 1) ∧ ∀ χ, (∀ i, |χ i| = 1) → imbalanceSq Y ξ ≤ imbalanceSq Y χ

theorem minimizer_exists (Y : I → D → ℝ) : ∃ ξ, minimizes Y ξ := by
  obtain ⟨ξ, hξ, h⟩ := (delta_attained Y).1
  refine ⟨ξ, hξ, fun χ hχ => ?_⟩
  have cmp : imbalance Y ξ ≤ imbalance Y χ := h.le.trans ((delta_attained Y).2 χ hχ)
  apply (Real.sqrt_le_sqrt_iff (sum_nonneg fun _ _ => sq_nonneg _)).mp
  exact cmp

variable [Nonempty I] [Nonempty D] [DecidableEq D]

/-- Every minimizing signing gives the correct decision under the promise. -/
theorem promise_test (X : I → D → ℝ) (hx : Bounded X)
    (Q η : ℝ) (hQ : 0 < Q) (hη : 0 < η)
    (promise : optimum X Q ≤ 7/20 ∨ 7/20 + η ≤ optimum X Q)
    (ξ : I → ℝ) (hm : minimizes (rounded X (gridScale I D η)) ξ) :
    imbalanceSq X ξ ≤ P15G.count I D * η/5 ↔ optimum X Q ≤ 7/20 := by
  constructor
  · intro ht
    obtain h | h := promise
    · exact h
    obtain ⟨ha,hu⟩ := accepted_upper X hx Q hQ η ξ hm.1 ht
    obtain ⟨y,hy,hy'⟩ := (worst_attained X Q (words (expanded (witness D ξ)))).1
    have hopt := (optimum_attained X Q).2 _ ha
    rw [← hy'] at hopt
    have he : optimum X Q ≤ 7/20 + η/2 := hopt.trans (hu y hy)
    linarith
  · intro he
    obtain ⟨f,hf,hmf⟩ := (optimum_attained X Q).1
    apply rounded_complete X hx Q hQ η hη ξ hm.1 hm.2
    refine ⟨f,hf,fun y hy => ?_⟩
    exact max_le_iff.mp (((worst_attained X Q f).2 y hy).trans (hmf.le.trans he))

end P15Q
