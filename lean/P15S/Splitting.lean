module

public import P15S.Gap

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

/-! The unperturbed common-binary-list promise up to the external
complexity assumption. Here R is the radius before the final key scaling. -/
open P15H
variable {I D : Type*} [DecidableEq I] [Fintype D] [Nonempty D]
variable {E : D → Finset I} {B : ℕ} {b R ε : ℝ}

theorem splitting_yes (h : FourFamily E B) (yes : splitsAll E)
    (hb : 0 < b) (hu : b ≤ 1/2) (hr : 0 ≤ R) :
    ∃ s : Sign ↥(used E) D, Units s ∧ ∀ y, Small R y →
      loss (matrix E B) b s y ≤ b^2*factor D R/4 := by
  obtain ⟨A,hA⟩ := yes
  let ξ (i : ↥(used E)) := signing A i.val
  have hξ : ∀ i, |ξ i|=1 := by intro i; unfold ξ signing; split <;> norm_num
  have hz : Balanced (matrix E B) ξ := by
    refine ⟨hξ,fun j => ?_⟩
    unfold ξ
    rw [column_sum h,hA]
    norm_num
  exact ⟨matching D ξ,matching_units _ hξ,fun y hy => yes_bound (bounded h) hz hb.le hu hr y hy⟩

omit [Nonempty D] in
theorem total_bad (h : FourFamily E B) (s : Sign ↥(used E) D) (A : Finset I)
    (hi : item s = fun i => signing A i.val)
    (ha : ε * (Fintype.card D : ℝ) ≤
        ((univ.filter (fun j => (E j ∩ A).card ≠ 2)).card : ℝ)) :
    ε/(B:ℝ)*Fintype.card D ≤ ∑ j, |col (matrix E B) s j| := by
  let J := univ.filter (fun j => (E j ∩ A).card ≠ 2)
  calc
    _ ≤ (J.card:ℝ)/(B:ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ha (by positivity)
    _ = ∑ _j ∈ J, (1/(B:ℝ)) := by simp [div_eq_mul_inv]
    _ ≤ ∑ j ∈ J, |col (matrix E B) s j| := by
      apply sum_le_sum
      intro j hj
      rw [col,hi]
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [div_pow,one_pow,sq_abs]
      exact unsplit_sq h A j (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem assignment_test (h : FourFamily E B)
    (hb : 0 < b) (hu : b ≤ 1/2) (hr : 0 ≤ R) (hl : 96*b ≤ ε/(B:ℝ))
    {s : Sign ↥(used E) D} (hs : Units s) :
    ∃ A : Finset I, item s = (fun i => signing A i.val) ∧
       (ε * (Fintype.card D : ℝ) ≤
         ((univ.filter (fun j => (E j ∩ A).card ≠ 2)).card : ℝ) →
       ∃ y, Small R y ∧ ε/(96*B:ℝ)*b*factor D R ≤ loss (matrix E B) b s y) := by
  obtain ⟨A,e⟩ := represent_signs E (item s) (fun i => hs (.inr (i,true)))
  refine ⟨A,e,fun ha => ?_⟩
  have hn : (Fintype.card ↥(used E):ℝ) ≤ 4*Fintype.card D := by
    have hc := count_le h
    unfold P15G.count at hc
    linarith
  have ec : ε/(96*B:ℝ)=ε/(B:ℝ)/96 := by rw [div_div,mul_comm (96:ℝ)]
  rw [ec]
  exact gap_witness (bounded h) hb hu hr hn hs hl (total_bad h s A e ha)

theorem splitting_no (h : FourFamily E B) (no : failsFraction E ε)
    (hb : 0 < b) (hu : b ≤ 1/2) (hr : 0 ≤ R) (hl : 96*b ≤ ε/(B:ℝ))
    {s : Sign ↥(used E) D} (hs : Units s) :
    ∃ y, Small R y ∧ ε/(96*B:ℝ)*b*factor D R ≤ loss (matrix E B) b s y := by
  obtain ⟨A,_,bad⟩ := assignment_test h hb hu hr hl hs
  exact bad (no A)

end P15S
