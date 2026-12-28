module

public import P15H.Splitting

@[expose] public section

/-! Quantitative transfer from the two cases of bounded-occurrence
2-2 set splitting to the full-mask bank of Theorem 5. The source problem's
complexity and the encoding of the reduction are outside these statements. -/
noncomputable section
namespace P15H
open Finset Real P15Q P15X

variable {I D : Type*} [Fintype D]

theorem delta_le [Fintype I] {X : I → D → ℝ} (hx : Bounded X) :
    delta X ≤ √(Fintype.card D : ℝ) / 2 := by
  obtain ⟨ξ, hξ, he⟩ := (delta_attained X).1
  have hc (j : D) : |∑ i, ξ i * X i j| ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ i, |ξ i * X i j| := abs_sum_le_sum_abs _ _
      _ = ∑ i, X i j := by
        apply sum_congr rfl
        intro i _
        rw [abs_mul,hξ,one_mul,abs_of_nonneg (hx.nonneg i j)]
      _ ≤ _ := hx.col j
  rw [← he, imbalance]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _j : D, ((1:ℝ)/2)^2 := by
      apply sum_le_sum
      intro j _
      rw [sq_le_sq, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact hc j
    _ = _ := by
      rw [div_pow (√_), sq_sqrt (by positivity), sum_const, nsmul_eq_mul, card_univ]
      ring

variable [Nonempty D] [DecidableEq D] {Q : ℝ}

/-- This upper bound applies to all matrices satisfying the bank hypotheses,
independently of any set-system representation. -/
theorem upper_scale [Fintype I] {X : I → D → ℝ} (hx : Bounded X) (hQ : 0 < Q) :
    optimum X Q - 7/20 ≤ min (Q / (40 * √(Fintype.card D : ℝ))) (1/32) := by
  let d := (Fintype.card D : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < √d := sqrt_pos.mpr hd
  have hn : 20*d ≤ P15G.count I D := by
    unfold P15G.count
    exact le_add_of_nonneg_right (by positivity)
  have hΔ : delta X ≤ √d / 2 := delta_le hx
  have hΔ2 : delta X ^ 2 ≤ d/4 := by
    have he := pow_le_pow_left₀ (delta_nonneg X) hΔ 2
    rwa [div_pow, sq_sqrt hd.le, show (2:ℝ)^2 = 4 by norm_num] at he
  apply (quantitative X hx Q hQ).2.trans
  calc
    _ ≤ min (Q * (√d/2)) (5 * (d/4) / 2) / (20*d) := by
      exact div_le_div₀ (by positivity)
        (min_le_min (mul_le_mul_of_nonneg_left hΔ hQ.le) (by linarith))
        (by positivity) hn
    _ = _ := by
      rw [← min_div_div_right (by positivity : 0 ≤ 20*d)]
      congr 1
      · change Q * (√d/2) / (20*d) = Q / (40 * √d)
        field_simp
        rw [sq_sqrt hd.le]
        ring
      · field_simp
        ring

variable [DecidableEq I] {E : D → Finset I} {B : ℕ}

/-- One subset splitting all four-sets gives exact attainment of the threshold
for every positive radius. -/
theorem yes_error (h : FourFamily E B) (yes : splitsAll E) (hQ : 0 < Q) :
    optimum (matrix E B) Q = 7/20 := by
  obtain ⟨hl, hu⟩ := quantitative _ (bounded h) Q hQ
  rw [split_delta h yes] at hl hu
  simp only [zero_mul,mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0),min_self] at hl hu
  linarith

/-- If each subset leaves at least fraction ε of the four-sets unsplit,
the excess error has the same dependence on radius and dimension as the
uniform upper bound, up to a factor depending only on ε and B. -/
theorem no_error (h : FourFamily E B) {ε : ℝ} (hε : 0 < ε) (no : failsFraction E ε)
    (hQ : 0 < Q) :
    ε / (3584 * (B : ℝ)^2) * min 1 (Q / √(Fintype.card D : ℝ)) ≤
      optimum (matrix E B) Q - 7/20 := by
  let d := (Fintype.card D : ℝ)
  let t := min 1 (Q / √d)
  let u := delta (matrix E B)
  let N := P15G.count ↥(used E) D
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < √d := sqrt_pos.mpr hd
  have hn : 0 < N := by
    change 0 < 20*d + 2*(Fintype.card ↥(used E) : ℝ)
    positivity
  have ht : 0 ≤ t := le_min (by norm_num) (by positivity)
  have hu : 0 ≤ u := delta_nonneg _
  have hr : u*t ≤ min u Q := by
    refine le_min (mul_le_of_le_one_right hu (min_le_left _ _)) ?_
    have hu' : u ≤ √d/2 := delta_le (bounded h)
    calc
      _ ≤ √d * t := mul_le_mul_of_nonneg_right (by linarith) ht
      _ ≤ Q := (le_div_iff₀' hs).mp (min_le_right _ _)
  have hc : ε * d / (B : ℝ)^2 * t ≤ u * min u Q := by
    calc
      _ ≤ u^2 * t := mul_le_mul_of_nonneg_right (failed_delta_sq h no) ht
      _ = u * (u*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hu
  apply le_trans _ (quantitative _ (bounded h) Q hQ).1
  calc
    _ = (ε * d / (B : ℝ)^2 * t) / (128 * (28*d)) := by
      change ε / (3584 * (B : ℝ)^2) * t = _
      have hb : 0 < (B : ℝ) := by exact_mod_cast (by have := h.bound; omega : 0 < B)
      field_simp
      ring
    _ ≤ _ := by
      change _ ≤ u * min u Q / (128 * N)
      exact div_le_div₀ (by positivity) hc (by positivity)
        (mul_le_mul_of_nonneg_left (count_le h) (by norm_num))

end P15H
