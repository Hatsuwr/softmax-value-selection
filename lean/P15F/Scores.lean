module

public import P15F.Four

@[expose] public section

/-! A global squared-logit bound suffices to control every Taylor remainder.
We make the small-scale assumption 32 B h² ≤ 1 explicit. -/
noncomputable section
namespace P15F
open Finset Real P15H

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ}

/-- Squared query norm in private and incidence coordinates. -/
def lengthSq (E : D → Finset I) (u v : I → ℝ) (y : D → ℝ) :=
  (∑ i ∈ used E, ((u i)^2 + (v i)^2)) + ∑ j, (y j)^2

def rowCount (E : D → Finset I) : ℝ := 4 * ((used E).card : ℝ)

theorem count_bounds [Nonempty D] (fam : FourFamily E B) :
    0 < rowCount E ∧ rowCount E ≤ 16 * (Fintype.card D : ℝ) := by
  obtain ⟨j⟩ := ‹Nonempty D›
  have hsub : E j ⊆ used E := fun i hi => mem_biUnion.mpr ⟨j, mem_univ j, hi⟩
  have lo : 4 ≤ (used E).card := (fam.four j).symm.le.trans (card_le_card hsub)
  have hi : (used E).card ≤ 4 * Fintype.card D :=
    card_biUnion_le.trans (by simp [fam.four, mul_comm])
  have hl : 4 ≤ ((used E).card : ℝ) := by exact_mod_cast lo
  have hu : ((used E).card : ℝ) ≤ 4 * (Fintype.card D : ℝ) := by exact_mod_cast hi
  unfold rowCount
  constructor <;> linarith

theorem projection_energy (fam : FourFamily E B) (y : D → ℝ) :
    (∑ i ∈ used E, (projection E y i)^2) ≤ 4 * B * ∑ j, (y j)^2 := by
  have row (i : I) :
      (projection E y i)^2 ≤
      B * ∑ j ∈ univ.filter (fun j => i ∈ E j), (y j)^2 := by
    let s := univ.filter (fun j => i ∈ E j)
    have b : (s.card : ℝ) ≤ B := by exact_mod_cast fam.degree i
    have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) y
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right b (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ i ∈ used E, B * ∑ j ∈ univ.filter (fun j => i ∈ E j), (y j)^2 :=
      sum_le_sum fun i _ => row i
    _ = _ := by
      rw [← mul_sum, ← incidence_exchange E (fun _ j => (y j)^2)]
      simp only [sum_const,nsmul_eq_mul,fam.four,Nat.cast_ofNat,← mul_sum]
      ring

def scoresSq (h u v t : ℝ) :=
  (h*(u+t))^2 + (h*(u-t))^2 + (h*(u+v))^2 + (h*(u-v))^2

theorem scores_nonneg (h u v t : ℝ) : 0 ≤ scoresSq h u v t := by
  unfold scoresSq
  positivity

theorem scores_bound (fam : FourFamily E B) (h : ℝ) {u v : I → ℝ} {y : D → ℝ}
    (hq : lengthSq E u v y ≤ 1) :
    (∑ i ∈ used E, scoresSq h (u i) (v i) (projection E y i)) ≤ 8 * B * h^2 := by
  have hb : 4 ≤ (B : ℝ) := by exact_mod_cast fam.bound
  have eq (i : I) : scoresSq h (u i) (v i) (projection E y i) =
      h^2 * (4*(u i)^2 + 2*(v i)^2 + 2*(projection E y i)^2) := by
    unfold scoresSq
    ring
  simp only [eq, ← mul_sum, sum_add_distrib]
  rw [mul_comm _ (h^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  unfold lengthSq at hq
  rw [sum_add_distrib] at hq
  have hu : 0 ≤ ∑ i ∈ used E, (u i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i ∈ used E, (v i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [projection_energy fam y,
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_right hb hu, mul_le_mul_of_nonneg_right hb hv,hu,hv]

theorem small_block (fam : FourFamily E B) {h : ℝ} (hh : 32 * B * h^2 ≤ 1)
    {u v : I → ℝ} {y : D → ℝ} (hq : lengthSq E u v y ≤ 1) {i : I} (hi : i ∈ used E) :
    scoresSq h (u i) (v i) (projection E y i) ≤ 1/4 := by
  have hs := scores_bound fam h hq
  refine (single_le_sum (f := fun i => scoresSq h (u i) (v i) (projection E y i))
    (fun _ _ => scores_nonneg _ _ _ _) hi).trans (hs.trans ?_)
  linarith

theorem small_scores {h u v t : ℝ} (hs : scoresSq h u v t ≤ 1/4) :
    |h*(u+t)| ≤ 1/2 ∧ |h*(u-t)| ≤ 1/2 ∧ |h*(u+v)| ≤ 1/2 ∧ |h*(u-v)| ≤ 1/2 := by
  unfold scoresSq at hs
  have h₁ := sq_nonneg (h*(u+t))
  have h₂ := sq_nonneg (h*(u-t))
  have h₃ := sq_nonneg (h*(u+v))
  have h₄ := sq_nonneg (h*(u-v))
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by norm_num) <;>
    rw [sq_abs] <;> linarith

end P15F
