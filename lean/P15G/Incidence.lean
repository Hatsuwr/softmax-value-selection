module

public import P15G.Gap
public import P15X.Sufficient

@[expose] public section

/-! Incidence matrices with at most six nonzero entries in each column. -/
noncomputable section
namespace P15G
open Finset P15X

variable {I D : Type*}

def scale (D : Type*) [Fintype D] : ℝ := 1 / (12 * (Fintype.card D : ℝ))

def Solvable (E : D → Finset I) : Prop :=
  ∃ ξ : I → ℝ, (∀ i, |ξ i| = 1) ∧ ∀ j, ∑ i ∈ E j, ξ i = 0

variable [Fintype D] [Nonempty D]

theorem scale_spec (D : Type*) [Fintype D] [Nonempty D] :
    0 < scale D ∧ 6 * scale D ≤ 1/2 ∧ Fintype.card D * scale D ≤ 1/2 := by
  have h : 1 ≤ (Fintype.card D : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := D))
  have hp : 0 < (Fintype.card D : ℝ) := by linarith
  unfold scale
  refine ⟨by positivity, ?_, ?_⟩ <;> field_simp <;> linarith

variable [DecidableEq I] [Fintype I]

def incidence (E : D → Finset I) (i : I) (j : D) : ℝ :=
  if i ∈ E j then scale D else 0

omit [Fintype D] [Nonempty D] in
theorem restrict_sum (f : I → ℝ) (s : Finset I) (c : ℝ) :
    (∑ i, f i * (if i ∈ s then c else 0)) = (∑ i ∈ s, f i)*c := by
  rw [sum_mul]
  simp only [mul_ite, mul_zero, ← sum_filter]
  rw [show univ.filter (fun i => i ∈ s) = s by ext; simp]

theorem incidence_bounded (E : D → Finset I) (hE : ∀ j, (E j).card ≤ 6) :
    Bounded (incidence E) := by
  obtain ⟨ha,hb,hc⟩ := scale_spec D
  constructor
  · intro i j
    unfold incidence
    split <;> linarith
  · intro i
    calc
      _ ≤ ∑ _j : D, scale D := by
        apply sum_le_sum
        intro j _
        unfold incidence
        split <;> linarith
      _ ≤ _ := by simpa using hc
  · intro j
    have h := restrict_sum (fun _ : I => (1:ℝ)) (E j) (scale D)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at h
    unfold incidence
    rw [h]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hE j) ha.le).trans hb

theorem solvable_iff (E : D → Finset I) : Solvable E ↔ ∃ ξ, Balanced (incidence E) ξ := by
  have hp := (scale_spec D).1.ne'
  unfold Solvable Balanced incidence
  simp_rw [restrict_sum, mul_eq_zero, or_iff_left hp]

theorem incidence_yes {E : D → Finset I} (hE : ∀ j, (E j).card ≤ 6)
    (h : Solvable E) :
    ∃ σ : Choices I D, Binary σ ∧ ∀ y, Fits (incidence E) σ y := by
  obtain ⟨ξ,hξ⟩ := (solvable_iff E).mp h
  exact ⟨witness D ξ, witness_binary D ξ hξ.1,
    witness_fits _ (incidence_bounded E hE) ξ hξ⟩

theorem incidence_no {E : D → Finset I} (hE : ∀ j, (E j).card ≤ 6)
    (h : ¬ Solvable E) {σ : Choices I D} (hs : Binary σ) :
    ∃ y : D → ℝ, (∑ k, (y k)^2) ≤ (scale D / 32)^2 ∧
      Exceeds (incidence E) σ y (scale D) := by
  obtain ⟨ha,hb,_⟩ := scale_spec D
  refine full_mask_gap (incidence_bounded E hE) ha (by linarith) ?_
    (mt (solvable_iff E).mpr h) hs
  intro i j
  unfold incidence
  split <;> simp

#print axioms incidence_bounded
#print axioms incidence_yes
#print axioms incidence_no
end P15G
