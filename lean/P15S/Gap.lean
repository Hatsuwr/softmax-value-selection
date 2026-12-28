module

public import P15S.First

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}

theorem pulse_small (D : Type*) [Fintype D] [Nonempty D] (hr : 0 ≤ R) :
    Small R (fun _ : D => factor D R) := by
  rw [Small,sum_const,card_univ,nsmul_eq_mul]
  have hq : (0:ℝ)<Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ : factor D R ≤ R/√(Fintype.card D:ℝ) := min_le_right _ _
  have ht := pow_le_pow_left₀ (factor_nn D hr) h₁ 2
  rw [div_pow,sq_sqrt hq.le,le_div_iff₀ hq,mul_comm] at ht
  exact ht

theorem pulse_Z (X : I → D → ℝ) (hn : (Fintype.card I:ℝ) ≤ 4*Fintype.card D)
    (hr : 0 ≤ R) : Z X 0 (fun _ : D => factor D R) ≤ 24*Fintype.card D := by
  have hb : |factor D R/2| ≤ 1/2 := by
    rw [abs_div,abs_of_nonneg (factor_nn D hr),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [factor_le D R]
  have h : cosh (factor D R / 2) ≤ 2 := by
    rw [cosh_eq]
    linarith [P15G.exp_le_two hb,P15G.exp_le_two (x:=-(factor D R / 2)) (by rwa [abs_neg])]
  rw [groupZ]
  simp only [zero_mul,exp_zero,sum_const,card_univ,nsmul_eq_mul]
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card D),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Fintype.card D))]

theorem pulse_ratio [Nonempty D] (X : I → D → ℝ)
    (hn : (Fintype.card I:ℝ) ≤ 4*Fintype.card D) (hr : 0 ≤ R)
    (s : Sign I D) {α : ℝ} (hp : 0 ≤ α) (ha : α*Fintype.card D ≤ ∑ j, |col X s j|) :
    α/48*factor D R ≤ ratio X (item s) (fun _ : D => factor D R) := by
  rw [ratio,le_div_iff₀ (mul_pos (by norm_num) (positiveZ _ _ _))]
  have hf := factor_nn D hr
  simp only [linCost,abs_of_nonneg hf,←sum_mul]
  unfold col at ha
  linarith only [mul_le_mul_of_nonneg_right ha hf,
    mul_le_mul_of_nonneg_left (pulse_Z X hn hr) (mul_nonneg hp hf)]

theorem gap_witness [Nonempty D] (hx : Bounded X) (hb : 0 < b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    (hn : (Fintype.card I:ℝ) ≤ 4*Fintype.card D) {s : Sign I D} (hs : Units s)
    {α : ℝ} (hl : 96*b ≤ α) (ha : α*Fintype.card D ≤ ∑ j, |col X s j|) :
    ∃ y, Small R y ∧ α/96*b*factor D R ≤ loss X b s y := by
  obtain ⟨y,hy,he⟩ := mirror_lower hx hb.le hu hr hs (fun _ => factor D R)
    (fun _ => factor_nn D hr) (pulse_small D hr)
  refine ⟨y,hy,le_trans ?_ he⟩
  have h := pulse_ratio X hn hr s (by linarith : 0 ≤ α) ha
  have hf := factor_nn D hr
  linarith only [mul_le_mul_of_nonneg_left h hb.le,
    mul_le_mul_of_nonneg_left hl (mul_nonneg hb.le hf),mul_nonneg (sq_nonneg b) hf]

end P15S
