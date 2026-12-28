module

public import P15L.Direction
public import P15L.Remainder

@[expose] public section

/-! Lower bound on the excess above 7/20. The witness is a single query
in the given ball, with no arithmetic constraint on the input matrix. -/
noncomputable section
namespace P15L
open Finset Real P15X P15G
variable {I D : Type*} [Fintype I] [Fintype D] {X : I → D → ℝ}

theorem excess_lower {S Z N T u Q θ : ℝ}
    (hz : 0 < Z) (hz' : Z ≤ 2 * N) (hu : 0 ≤ u) (hq : 0 < Q)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1/16) (hm : min u Q ≤ 16 * (θ*u))
    (hs : θ*u^2 - 2*θ^2*u^2 ≤ |S|) (hT : T ≤ θ^2*u^2) :
    u * min u Q / (128 * N) ≤ (|S|/2 - (7/5)*T) / Z := by
  have hn : 0 < N := by linarith
  apply (le_div_iff₀ hz).mpr
  calc
    _ ≤ u * min u Q / (128 * N) * (2 * N) :=
      mul_le_mul_of_nonneg_left hz' (by positivity)
    _ = u * min u Q / 64 := by field_simp; ring
    _ ≤ θ*u^2/4 := by linarith [mul_le_mul_of_nonneg_left hm hu]
    _ ≤ _ := by
      have hc : θ^2 ≤ θ/16 := by nlinarith [mul_le_mul_of_nonneg_left ht' ht]
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u),mul_nonneg ht (sq_nonneg u)]

theorem signed_witness [Nonempty D] [DecidableEq D] (hx : Bounded X)
    (s : Row I D → ℝ) (hs : ∀ l, |s l| = 1) {Q u : ℝ}
    (hQ : 0 < Q) (hu : 0 ≤ u) (he : u^2 = ∑ j, (∑ i, (grouped s).item i * X i j)^2) :
    ∃ y : D → ℝ, (∑ j, (y j)^2) ≤ Q^2 ∧
      u * min u Q / (128 * count I D) ≤
        (|score X (grouped s) y|/2 - (7/5)*slack y) / den X y := by
  obtain ⟨y,θ,hy,hb,he',ht,ht',hm,hv⟩ :=
    vector_query hx (grouped_binary s hs) hQ hu he
  refine ⟨y,hb,excess_lower (den_pos X y) (vector_den hx hy) hu hQ ht ht' hm ?_ ?_⟩
  · have rem := vector_remainder hx s hs hy
    rw [he',abs_sub_comm] at rem
    have h := (abs_sub_abs_le_abs_sub _ _).trans rem
    linarith [mul_nonneg (sq_nonneg θ) (sq_nonneg u)]
  · rw [← he']
    exact sum_le_sum fun j _ => slack_le_sq (hy j)

end P15L
