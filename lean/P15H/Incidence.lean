module

public import P15Q.Quantitative

@[expose] public section

/-! The columns are indexed by four-element sets. Repetitions are permitted.
Only elements in their union get an item row and a partner row. -/
noncomputable section
namespace P15H
open Finset P15X

variable {I D : Type*} [DecidableEq I] [Fintype D]

def used (E : D → Finset I) := univ.biUnion E

def matrix (E : D → Finset I) (B : ℕ) (i : ↥(used E)) (j : D) : ℝ :=
  if i.val ∈ E j then 1 / (2 * (B : ℝ)) else 0

structure FourFamily (E : D → Finset I) (B : ℕ) : Prop where
  four : ∀ j, (E j).card = 4
  bound : 4 ≤ B
  degree : ∀ i, (univ.filter (fun j => i ∈ E j)).card ≤ B

variable {E : D → Finset I} {B : ℕ}

theorem count_le (h : FourFamily E B) :
    P15G.count ↥(used E) D ≤ 28 * (Fintype.card D : ℝ) := by
  have hn : Fintype.card ↥(used E) ≤ 4 * Fintype.card D := by
    rw [Fintype.card_coe]
    exact (card_biUnion_le).trans (by simp [h.four, mul_comm])
  have hr : (Fintype.card ↥(used E) : ℝ) ≤ 4 * (Fintype.card D : ℝ) := by exact_mod_cast hn
  unfold P15G.count
  linarith

theorem restrict_column (E : D → Finset I) (B : ℕ) (f : I → ℝ) (j : D) :
    (∑ i : ↥(used E), f i.val * matrix E B i j) = (∑ a ∈ E j, f a) / (2 * (B : ℝ)) := by
  have hsub : E j ⊆ used E := fun i hi => mem_biUnion.mpr ⟨j, mem_univ j, hi⟩
  let g (i : I) := f i * (if i ∈ E j then 1 / (2 * (B : ℝ)) else 0)
  calc
    _ = ∑ a ∈ used E, g a := sum_attach (used E) g
    _ = ∑ a ∈ E j, g a := by
      symm
      exact sum_subset hsub (fun i _ h' => by simp [g,h'])
    _ = _ := by
      rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro a ha
      simp [g, ha, div_eq_mul_inv]

theorem bounded (h : FourFamily E B) : Bounded (matrix E B) := by
  have hb : 4 ≤ (B : ℝ) := by exact_mod_cast h.bound
  have hp : 0 < (B : ℝ) := by linarith
  constructor
  · intro i j
    unfold matrix
    split <;> positivity
  · intro i
    have deg : (((univ.filter (fun j => i.val ∈ E j)).card : ℕ) : ℝ) ≤ B := by
      exact_mod_cast h.degree i.val
    unfold matrix
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro j
    have eq := restrict_column E B (fun _ => 1) j
    simp only [one_mul, sum_const, nsmul_eq_mul, h.four, mul_one] at eq
    rw [eq, div_le_iff₀ (by positivity)]
    norm_num
    linarith

end P15H
