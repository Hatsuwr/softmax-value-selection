module

public import P15F.Taylor

@[expose] public section

/-! The query follows the gradient or its negative, reinforcing the
constant term. The witness is allowed to depend on the assignment. -/
noncomputable section
namespace P15F
open Finset Real P15H

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ} {h c ε : ℝ}

theorem scaled_gradient (E : D → Finset I) (z : I → Block) (s : ℝ) :
    let u := fun i => s * offset (z i)
    let v := fun i => s * pair (z i)
    let y := fun j => s * coordinate E z j
    lengthSq E u v y = s^2 * energy4 E z ∧ slope E z u v y = s * energy4 E z := by
  dsimp only
  constructor
  · simp only [lengthSq, mul_pow, ← mul_sum, ← mul_add]
    simp only [energy4,energy,cost,coordinate]
  · rw [slope, four_gradient]
    have eq (x : ℝ) : x * (s*x) = s * x^2 := by ring
    simp only [eq, ← mul_sum, ← mul_add]
    simp only [energy4,energy,cost,coordinate]

theorem witness (z : I → Block) (hp : 0 < energy4 E z) (h : ℝ) :
    ∃ (u v : I → ℝ) (y : D → ℝ), lengthSq E u v y = 1 ∧
      h * √(energy4 E z) ≤ |intercept E z + h * slope E z u v y| := by
  let s := √(energy4 E z)
  have hs : 0 < s := sqrt_pos.mpr hp
  have hs2 : s^2 = energy4 E z := sq_sqrt hp.le
  have en : s⁻¹ ^ 2 * energy4 E z = 1 := by
    rw [← hs2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  have prod : s⁻¹ * energy4 E z = s := by
    rw [← hs2, sq, inv_mul_cancel_left₀ hs.ne']
  by_cases e : 0 ≤ intercept E z
  · refine ⟨fun i => s⁻¹ * offset (z i), fun i => s⁻¹ * pair (z i),
      fun j => s⁻¹ * coordinate E z j, (scaled_gradient E z s⁻¹).1.trans en, ?_⟩
    rw [(scaled_gradient E z s⁻¹).2, prod]
    exact (le_add_of_nonneg_left e).trans (le_abs_self _)
  · refine ⟨fun i => -s⁻¹ * offset (z i), fun i => -s⁻¹ * pair (z i),
      fun j => -s⁻¹ * coordinate E z j, ?_, ?_⟩
    · rw [(scaled_gradient E z (-s⁻¹)).1, neg_sq, en]
    · rw [(scaled_gradient E z (-s⁻¹)).2, neg_mul, prod, mul_neg]
      change h * s ≤ _
      apply le_trans _ (neg_le_abs _)
      linarith

variable [Nonempty D]

theorem gap_witness (fam : FourFamily E B) (z : I → Block)
    (hc : 0 < c) (hh : 0 < h) (hs : 32 * B * h^2 ≤ 1) (hr : 12 * B * h ≤ c)
    (he : c^2 * Fintype.card D ≤ energy4 E z) :
    ∃ (u v : I → ℝ) (y : D → ℝ), lengthSq E u v y = 1 ∧
      h*c*√(Fintype.card D : ℝ) / (4 * rowCount E) ≤ loss E z h u v y := by
  have hd : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsqrt : 1 ≤ √(Fintype.card D : ℝ) := by
    exact le_sqrt_of_sq_le (by simpa using hd)
  have lower : c * √(Fintype.card D : ℝ) ≤ √(energy4 E z) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity)]
    exact he
  have hpos : 0 < energy4 E z := lt_of_lt_of_le (by positivity) he
  obtain ⟨u,v,y,hw,hl⟩ := witness z hpos h
  refine ⟨u,v,y,hw,?_⟩
  obtain ⟨hm,hM⟩ := mass_bounds fam hs hw.le
  have hn := (count_bounds fam).1
  have hmpos : 0 < mass E h u v y := lt_of_lt_of_le (by positivity) hm
  let r := numerator E z h u v y - 3/4 * mass E h u v y
  let t := intercept E z + h * slope E z u v y
  have hrt : |r - t| ≤ 6 * B * h^2 := by
    unfold r t
    rw [← sub_sub]
    exact taylor_bound fam hs z hw.le
  have low : h*c*√(Fintype.card D : ℝ)/2 ≤ |r| := by
    have htri : |t| ≤ |r| + |r-t| := by
      simpa [abs_sub_comm r t] using abs_sub_le r (0:ℝ) (r-t)
    have a := mul_le_mul_of_nonneg_left lower hh.le
    have b := mul_le_mul_of_nonneg_right hr hh.le
    have d := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hh.le hc.le)
    change h * √(energy4 E z) ≤ |t| at hl
    linarith only [a,b,d,hl,htri,hrt]
  rw [loss_div z hmpos]
  calc
    _ = (h*c*√(Fintype.card D : ℝ)/2) / (2 * rowCount E) := by ring
    _ ≤ _ := div_le_div₀ (abs_nonneg _) low hmpos hM

end P15F
