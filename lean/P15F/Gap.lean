module

public import P15F.Witness
public import P15F.Paths

@[expose] public section

/-! Fixed-alphabet error gap for the four-row construction. These are
finite real inequalities for a given bounded-occurrence set system. -/
noncomputable section
namespace P15F
open Finset Real P15H

variable {I D : Type*} [DecidableEq I] [Fintype D] [Nonempty D]
variable {E : D → Finset I} {B : ℕ} {h c ε : ℝ}

def budget (E : D → Finset I) (B : ℕ) (h : ℝ) :=
  12 * B * h^2 / rowCount E

def threshold (E : D → Finset I) (c h : ℝ) :=
  h*c*√(Fintype.card D : ℝ) / (4 * rowCount E)

theorem yes_bound (fam : FourFamily E B) (yes : splitsAll E) (hs : 32 * B * h^2 ≤ 1) :
    ∃ z : I → Block, ∀ (u v : I → ℝ) (y : D → ℝ),
      lengthSq E u v y ≤ 1 → loss E z h u v y ≤ budget E B h := by
  obtain ⟨z,hi,_,hg⟩ := four_yes fam yes
  refine ⟨z,?_⟩
  intro u v y hq
  have hn := (count_bounds fam).1
  have hm := (mass_bounds fam hs hq).1
  have hp : 0 < mass E h u v y := lt_of_lt_of_le (by positivity) hm
  have ht := taylor_bound fam hs z hq
  rw [intercept,hi,slope,hg,mul_zero,sub_zero,sub_zero] at ht
  rw [loss_div z hp]
  calc
    _ ≤ 6 * B * h^2 / (rowCount E / 2) := div_le_div₀ (by positivity) ht (by positivity) hm
    _ = _ := by unfold budget; ring

/-- A specific decoded signing with many unsplit sets forces a high-error
query even when another signing would split every set. -/
theorem assignment_bound (fam : FourFamily E B) (z : I → Block)
    (hc : 0 < c) (hcε : c^2 ≤ ε / B)
    (hh : 0 < h) (hs : 32 * B * h^2 ≤ 1) (hr : 12 * B * h ≤ c)
    (ha : ε * (Fintype.card D : ℝ) ≤
      ((univ.filter (fun j =>
        (E j ∩ extract E (fun i => (z i).first)).card ≠ 2)).card : ℝ)) :
    ∃ (u v : I → ℝ) (y : D → ℝ), lengthSq E u v y = 1 ∧
      threshold E c h ≤ loss E z h u v y := by
  apply gap_witness fam z hc hh hs hr
  have he := mul_le_mul_of_nonneg_right hcε (Nat.cast_nonneg (α := ℝ) (Fintype.card D))
  rw [div_mul_eq_mul_div] at he
  exact he.trans (four_assignment fam z ha)

theorem no_bound (fam : FourFamily E B) (no : failsFraction E ε) (z : I → Block)
    (hc : 0 < c) (hcε : c^2 ≤ ε / B)
    (hh : 0 < h) (hs : 32 * B * h^2 ≤ 1) (hr : 12 * B * h ≤ c) :
    ∃ (u v : I → ℝ) (y : D → ℝ), lengthSq E u v y = 1 ∧
      threshold E c h ≤ loss E z h u v y :=
  assignment_bound fam z hc hcε hh hs hr (no _)

/-- Strict separation of upper and lower errors by the square root of
the number of rows, with the scale fixed independently of the set count. -/
theorem separation (fam : FourFamily E B) (hh : 0 < h) (hr : 192 * B * h < c) :
    √(rowCount E) * budget E B h < threshold E c h := by
  obtain ⟨hn,hN⟩ := count_bounds fam
  have hd : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : √(rowCount E) ≤ 4 * √(Fintype.card D : ℝ) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,sq_sqrt hd.le]
    norm_num
    exact hN
  unfold budget threshold
  calc
    _ ≤ 4 * √(Fintype.card D : ℝ) * (12 * B * h^2 / rowCount E) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = h*(192 * B * h)*√(Fintype.card D : ℝ) / (4 * rowCount E) := by ring
    _ < _ := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hh) (by positivity)) (by positivity)

omit [Nonempty D] in
/-- A single small-scale inequality suffices for the aggregate logits
bound as soon as c is at most one. -/
theorem small_scale (fam : FourFamily E B) (hc : c ≤ 1) (hh : 0 < h)
    (hr : 192 * B * h < c) :
    32 * B * h^2 ≤ 1 ∧ 12 * B * h ≤ c := by
  have hb : 4 ≤ (B : ℝ) := by exact_mod_cast fam.bound
  have hl := mul_le_mul_of_nonneg_right hb hh.le
  have hu : h ≤ 1 := by linarith
  have hm : 32 * B * h ≤ 1 := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hm hh.le]
  · linarith

/-- Any assignment achieving the square-root target, tested on the unit
sphere alone, decodes to fewer than εd unsplit sets. -/
theorem decode (fam : FourFamily E B) (z : I → Block)
    (hc : 0 < c) (hcε : c^2 ≤ ε / B) (hc1 : c ≤ 1)
    (hh : 0 < h) (hr : 192 * B * h < c)
    (good : ∀ (u v : I → ℝ) (y : D → ℝ), lengthSq E u v y = 1 →
      loss E z h u v y ≤ √(rowCount E) * budget E B h) :
    ((univ.filter (fun j =>
      (E j ∩ extract E (fun i => (z i).first)).card ≠ 2)).card : ℝ)
        < ε * (Fintype.card D : ℝ) := by
  by_contra! ha
  obtain ⟨hs,ht⟩ := small_scale fam hc1 hh hr
  obtain ⟨u,v,y,hq,hl⟩ := assignment_bound fam z hc hcε hh hs ht ha
  exact (separation fam hh hr).not_ge (hl.trans (good u v y hq))

end P15F
