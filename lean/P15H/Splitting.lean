module

public import P15H.Incidence

@[expose] public section

/-! Splitting the four-sets and bounding the squared discrepancy of the
item rows. Source subsets live on the original ground type, even when some
elements belong to no set. -/
noncomputable section
namespace P15H
open Finset Real P15Q

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ}

def signing (A : Finset I) (i : I) : ℝ := if i ∈ A then 1 else -1

def splitsAll (E : D → Finset I) : Prop :=
  ∃ A : Finset I, ∀ j, (E j ∩ A).card = 2

def failsFraction (E : D → Finset I) (ε : ℝ) : Prop :=
  ∀ A : Finset I, ε * (Fintype.card D : ℝ) ≤
    ((univ.filter (fun j => (E j ∩ A).card ≠ 2)).card : ℝ)

theorem represent_signs (E : D → Finset I) (ξ : ↥(used E) → ℝ)
    (hξ : ∀ i, |ξ i| = 1) :
    ∃ A : Finset I, ξ = (fun i => signing A i.val) := by
  classical
  let A := (used E).filter (fun i => ∃ h : i ∈ used E, ξ ⟨i,h⟩ = 1)
  refine ⟨A, ?_⟩
  funext i
  have ha : i.val ∈ A ↔ ξ i = 1 := by
    unfold A
    rw [mem_filter]
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨i.property,i.property,h⟩⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hξ i) with h|h <;>
    simp [signing,ha,h]

theorem column_sum (h : FourFamily E B) (A : Finset I) (j : D) :
    (∑ i : ↥(used E), signing A i.val * matrix E B i j) =
      (((E j ∩ A).card : ℝ) - 2) / (B : ℝ) := by
  rw [restrict_column]
  have hsum : (∑ a ∈ E j, signing A a) = 2 * ((E j ∩ A).card : ℝ) - 4 := by
    have expand (a : I) : signing A a = 2 * (if a ∈ A then 1 else 0) - 1 := by
      unfold signing
      split <;> norm_num
    simp_rw [expand]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter]
    simp [h.four]
  rw [hsum]
  ring

theorem split_delta (h : FourFamily E B) (yes : splitsAll E) :
    delta (matrix E B) = 0 := by
  obtain ⟨A,hA⟩ := yes
  apply le_antisymm _ (delta_nonneg _)
  have hs (i : ↥(used E)) : |signing A i.val| = 1 := by
    unfold signing
    split <;> norm_num
  apply ((delta_attained (matrix E B)).2 (fun i => signing A i.val) hs).trans
  simp only [imbalance, column_sum h, hA]
  norm_num

theorem unsplit_sq (h : FourFamily E B) (A : Finset I) (j : D)
    (hj : (E j ∩ A).card ≠ 2) :
    1 / (B : ℝ)^2 ≤ (∑ i : ↥(used E), signing A i.val * matrix E B i j)^2 := by
  rw [column_sum h, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  let n := (E j ∩ A).card
  change 1 ≤ ((n : ℝ) - 2)^2
  change n ≠ 2 at hj
  have hcases : n ≤ 1 ∨ 3 ≤ n := by omega
  rcases hcases with hl|hr
  · have hu : (n : ℝ) ≤ 1 := by exact_mod_cast hl
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  · have hu : 3 ≤ (n : ℝ) := by exact_mod_cast hr
    nlinarith [sq_nonneg ((n : ℝ) - 3)]

theorem failed_delta_sq (h : FourFamily E B) {ε : ℝ} (no : failsFraction E ε) :
    ε * (Fintype.card D : ℝ) / (B : ℝ)^2 ≤ delta (matrix E B)^2 := by
  obtain ⟨ξ,hξ,he⟩ := (delta_attained (matrix E B)).1
  obtain ⟨A,rfl⟩ := represent_signs E ξ hξ
  rw [← he]
  unfold imbalance
  rw [sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  let J := univ.filter (fun j => (E j ∩ A).card ≠ 2)
  calc
    _ ≤ (J.card : ℝ) / (B : ℝ)^2 :=
      div_le_div_of_nonneg_right (no A) (sq_nonneg _)
    _ = ∑ _j ∈ J, (1 / (B : ℝ)^2) := by simp [div_eq_mul_inv]
    _ ≤ ∑ j ∈ J, (∑ i : ↥(used E), signing A i.val * matrix E B i j)^2 :=
      sum_le_sum fun j hj => unsplit_sq h A j (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end P15H
