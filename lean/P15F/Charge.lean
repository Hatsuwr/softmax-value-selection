module

public import P15H.Splitting

@[expose] public section

/-! A pointwise charge for the fixed-alphabet reduction.  Item assignments
can be defined arbitrarily on unused indices. Only the union of the given
four-sets contributes to the energy. -/
noncomputable section
namespace P15F
open Finset Real P15H

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ} {ε : ℝ}

/-- Squared length of the unscaled gradient. The private cost is a
sum of squares at each item. The remaining coordinates use the raw
incidence matrix, with one column for each set index. -/
def energy (E : D → Finset I) (p x : I → ℝ) : ℝ :=
  (∑ i ∈ used E, p i) + ∑ j, (∑ i ∈ E j, x i)^2

theorem incidence_exchange (E : D → Finset I) (f : I → D → ℝ) :
    (∑ j, ∑ i ∈ E j, f i j) =
      ∑ i ∈ used E, ∑ j ∈ univ.filter (fun j => i ∈ E j), f i j := by
  simp only [sum_filter]
  rw [sum_comm (s := used E)]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  have eq : (used E).filter (fun i => i ∈ E j) = E j := by
    ext i
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨j,mem_univ j,h⟩,h⟩⟩
  rw [eq]

theorem incidence_bound (h : FourFamily E B) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ j, ∑ i ∈ E j, p i) ≤ (B : ℝ) * ∑ i ∈ used E, p i := by
  rw [incidence_exchange E (fun i _ => p i), mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree i) (hp i)

theorem signed_sum (h : FourFamily E B) (A : Finset I) (j : D) :
    (∑ i ∈ E j, signing A i) = 2 * ((E j ∩ A).card : ℝ) - 4 := by
  have eq (i : I) : signing A i = 2 * (if i ∈ A then 1 else 0) - 1 := by
    unfold signing
    split <;> norm_num
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter]
  simp [h.four]

/-- An unsplit set either sees a unit of private energy, or its own
coordinate has magnitude at least two. -/
theorem charge_one (h : FourFamily E B) {A : Finset I} {p x : I → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i ∈ used E, x i ≠ signing A i → 1 ≤ p i)
    (j : D) (hj : (E j ∩ A).card ≠ 2) :
    1 ≤ (∑ i ∈ E j, p i) + (∑ i ∈ E j, x i)^2 / 4 := by
  by_cases good : ∀ i ∈ E j, x i = signing A i
  · rw [sum_congr rfl good, signed_sum h]
    apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => hp i)
    have hs : (E j ∩ A).card ≤ 1 ∨ 3 ≤ (E j ∩ A).card := by omega
    rcases hs with hs|hs
    · have ht : ((E j ∩ A).card : ℝ) ≤ 1 := by exact_mod_cast hs
      nlinarith [sq_nonneg (((E j ∩ A).card : ℝ) - 1)]
    · have ht : 3 ≤ ((E j ∩ A).card : ℝ) := by exact_mod_cast hs
      nlinarith [sq_nonneg (((E j ∩ A).card : ℝ) - 3)]
  · push Not at good
    obtain ⟨i,hi,ne⟩ := good
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (hc i (mem_biUnion.mpr ⟨j,mem_univ j,hi⟩) ne).trans
      (single_le_sum (f := p) (fun a _ => hp a) hi)

/-- Each private energy enters at most B times. -/
theorem charge_total (h : FourFamily E B) {A : Finset I} {p x : I → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i ∈ used E, x i ≠ signing A i → 1 ≤ p i) :
    ((univ.filter (fun j => (E j ∩ A).card ≠ 2)).card : ℝ) ≤
      B * (∑ i ∈ used E, p i) + (∑ j, (∑ i ∈ E j, x i)^2) / 4 := by
  let J := univ.filter (fun j => (E j ∩ A).card ≠ 2)
  calc
    _ = ∑ _j ∈ J, (1 : ℝ) := by simp [J]
    _ ≤ ∑ j ∈ J, ((∑ i ∈ E j, p i) + (∑ i ∈ E j, x i)^2 / 4) :=
      sum_le_sum fun j hj => charge_one h hp hc j (mem_filter.mp hj).2
    _ ≤ ∑ j, ((∑ i ∈ E j, p i) + (∑ i ∈ E j, x i)^2 / 4) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        add_nonneg (sum_nonneg fun i _ => hp i) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      simp only [div_eq_mul_inv, ← sum_mul]
      exact add_le_add (incidence_bound h hp) le_rfl

theorem charge_energy (h : FourFamily E B) {A : Finset I} {p x : I → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i ∈ used E, x i ≠ signing A i → 1 ≤ p i)
    (ha : ε * (Fintype.card D : ℝ) ≤
      ((univ.filter (fun j => (E j ∩ A).card ≠ 2)).card : ℝ)) :
    ε * (Fintype.card D : ℝ) / B ≤ energy E p x := by
  have hb : 4 ≤ (B : ℝ) := by exact_mod_cast h.bound
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < B), energy, mul_comm _ (B : ℝ), mul_add]
  refine (ha.trans (charge_total h hp hc)).trans (add_le_add le_rfl ?_)
  have hs : 0 ≤ ∑ j, (∑ i ∈ E j, x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end P15F
