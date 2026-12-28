module

public import P15X.Softmax

@[expose] public section

/-! The scalar reduction. Dividing each positive integer by twice the sum
gives a rational one-coordinate key and preserves the equal-partition test.
This theorem concerns exact feasibility, not an inverse-polynomial gap. -/
noncomputable section
namespace P15X
open Finset
variable {I : Type*} [Fintype I]

def scalarKeys (a : I → ℕ) (i : I) (_ : Unit) : ℝ :=
  (a i : ℝ) / (2 * ∑ l, (a l : ℝ))

theorem scalarKeys_rat (a : I → ℕ) (i : I) (j : Unit) :
    scalarKeys a i j = (((a i : ℚ) / (2 * ∑ l, (a l : ℚ)) : ℚ) : ℝ) := by
  simp [scalarKeys]

variable [Nonempty I]

private theorem total_pos (a : I → ℕ) (ha : ∀ i, 0 < a i) : 0 < ∑ i, (a i : ℝ) :=
  sum_pos (fun i _ => by exact_mod_cast ha i) univ_nonempty

theorem scalarKeys_bounded (a : I → ℕ) (ha : ∀ i, 0 < a i) :
    Bounded (scalarKeys a) := by
  have hp := total_pos a ha
  have hz : 0 < 2 * ∑ i, (a i : ℝ) := by positivity
  constructor
  · intro i j
    unfold scalarKeys
    positivity
  · intro i
    simp only [scalarKeys,Fintype.sum_unique]
    rw [div_le_iff₀ hz]
    have hb : (a i : ℝ) ≤ ∑ l, (a l : ℝ) :=
      single_le_sum (f := fun l => (a l : ℝ)) (fun l _ => by positivity) (mem_univ i)
    linarith
  · intro j
    simp only [scalarKeys,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ hz]
    linarith

private theorem scalar_eq (a : I → ℕ) (ha : ∀ i, 0 < a i) (ξ : I → ℝ) :
    (∀ j, ∑ i, ξ i * scalarKeys a i j = 0) ↔ ∑ i, ξ i * (a i : ℝ) = 0 := by
  have hp := total_pos a ha
  simp [scalarKeys,div_eq_mul_inv,← mul_assoc,← sum_mul,hp.ne']

variable [DecidableEq I]

def EqualParts (a : I → ℕ) : Prop :=
  ∃ s : Finset I, (∑ i ∈ s, a i) = ∑ i ∈ sᶜ, a i

def signedCut (s : Finset I) (i : I) : ℝ := if i ∈ s then 1 else -1

omit [Nonempty I] in
theorem cut_iff (a : I → ℕ) (s : Finset I) :
    (∑ i, signedCut s i * (a i : ℝ)) = 0 ↔ (∑ i ∈ s, a i) = ∑ i ∈ sᶜ, a i := by
  have hp : (∑ i ∈ s, signedCut s i * (a i : ℝ)) = ∑ i ∈ s, (a i : ℝ) :=
    sum_congr rfl fun i hi => by simp [signedCut,hi]
  have hm : (∑ i ∈ sᶜ, signedCut s i * (a i : ℝ)) = -(∑ i ∈ sᶜ, (a i : ℝ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [signedCut, mem_compl.mp hi]
  rw [← sum_add_sum_compl s,hp,hm,← sub_eq_add_neg,sub_eq_zero]
  norm_cast

/-- A single key coordinate suffices for the exact equal-partition criterion
on a nonempty finite family of positive natural numbers. -/
theorem partition_iff (a : I → ℕ) (ha : ∀ i, 0 < a i) (R : ℝ) (hR : 0 < R) :
    (∃ f : Row I Unit → ℝ × ℝ, allowed f ∧
      ∀ y, (∑ j, (y j)^2) ≤ R^2 → acceptable (scalarKeys a) f y) ↔
      EqualParts a := by
  rw [row_feasible_iff _ (scalarKeys_bounded a ha) R hR]
  constructor
  · rintro ⟨ξ,hξ⟩
    let s := univ.filter fun i => ξ i = 1
    have he : signedCut s = ξ := by
      funext i
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hξ.1 i) with h|h <;>
        norm_num [signedCut,s,h]
    refine ⟨s,(cut_iff a s).mp ?_⟩
    rw [he]
    exact (scalar_eq a ha ξ).mp hξ.2
  · rintro ⟨s,hs⟩
    refine ⟨signedCut s, fun i => ?_, (scalar_eq a ha _).mpr ((cut_iff a s).mpr hs)⟩
    unfold signedCut
    split <;> norm_num

#print axioms scalarKeys_rat
#print axioms scalarKeys_bounded
#print axioms partition_iff
end P15X
