module

public import P15U.Upper
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! Rounded signed sums. Completeness holds for every minimizer of the
rounded objective. The upper bound applies to any signing that passes
the test on the original matrix. Enumeration and cost are separate. -/
noncomputable section
namespace P15U
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]

def imbalanceSq (X : I → D → ℝ) (ξ : I → ℝ) : ℝ :=
  ∑ j, (∑ i, ξ i * X i j)^2

def gridScale (I D : Type*) [Fintype I] [Fintype D] (η : ℝ) : ℕ :=
  Fintype.card I * ⌈√(5 * (Fintype.card D : ℝ) / (P15G.count I D * η))⌉₊

def rounded (X : I → D → ℝ) (M : ℕ) : I → D → ℝ :=
  fun i j => (round ((M : ℝ) * X i j) : ℝ)

theorem column_rounding (x a ξ : I → ℝ) (M : ℝ)
    (h : ∀ i, |M*x i - a i| ≤ 1/2) (hs : ∀ i, |ξ i| = 1) :
    (M * (∑ i, ξ i * x i) - ∑ i, ξ i * a i)^2 ≤
      ((Fintype.card I : ℝ)/2)^2 := by
  have he : M * (∑ i, ξ i * x i) - ∑ i, ξ i * a i =
      ∑ i, ξ i * (M*x i - a i) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he, sq_le_sq, abs_of_nonneg (show (0:ℝ) ≤ Fintype.card I / 2 by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, (1/2 : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, hs i, one_mul]
      exact h i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Any nearest rounding convention works, including either choice at ties. -/
theorem rounding_transfer (X A : I → D → ℝ) (M : ℝ)
    (hr : ∀ i j, |M*X i j - A i j| ≤ 1/2)
    (ξ : I → ℝ) (hs : ∀ i, |ξ i| = 1)
    (hbest : ∀ χ, (∀ i, |χ i| = 1) → imbalanceSq A ξ ≤ imbalanceSq A χ)
    (hex : ∃ χ, Balanced X χ) :
    M^2 * imbalanceSq X ξ ≤ (Fintype.card D : ℝ) * (Fintype.card I : ℝ)^2 := by
  obtain ⟨χ,hχ⟩ := hex
  have hχ' : imbalanceSq A χ ≤
      (Fintype.card D : ℝ) * ((Fintype.card I : ℝ)/2)^2 := by
    unfold imbalanceSq
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro j _
    have hh := column_rounding (fun i => X i j) (fun i => A i j) χ M (fun i => hr i j) hχ.1
    simpa only [hχ.2 j, mul_zero, zero_sub, neg_sq] using hh
  have hξ : M^2 * imbalanceSq X ξ ≤
      2 * imbalanceSq A ξ + (Fintype.card D : ℝ) * (2 * ((Fintype.card I : ℝ)/2)^2) := by
    calc
      _ = ∑ j, (M * ∑ i, ξ i * X i j)^2 := by
        unfold imbalanceSq
        rw [mul_sum]
        exact sum_congr rfl fun j _ => (mul_pow _ _ _).symm
      _ ≤ ∑ j, (2 * (∑ i, ξ i * A i j)^2 + 2 * ((Fintype.card I : ℝ)/2)^2) := by
        apply sum_le_sum
        intro j _
        have hh := column_rounding (fun i => X i j) (fun i => A i j) ξ M (fun i => hr i j) hs
        linarith only [hh, sq_nonneg (M * (∑ i, ξ i * X i j) - 2 * ∑ i, ξ i * A i j)]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        rfl
  linarith only [hξ, hbest χ hχ.1, hχ']

theorem gridScale_bound (I D : Type*) [Fintype I] [Fintype D]
    [Nonempty I] [Nonempty D] (η : ℝ) (hη : 0 < η) :
    0 < (gridScale I D η : ℝ) ∧
      5 * (Fintype.card D : ℝ) * (Fintype.card I : ℝ)^2 ≤
        (gridScale I D η : ℝ)^2 * (P15G.count I D * η) := by
  have hi : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < P15G.count I D := by unfold P15G.count; positivity
  let z := 5 * (Fintype.card D : ℝ) / (P15G.count I D * η)
  have hz : 0 < z := by unfold z; positivity
  have hp : 0 < (⌈√z⌉₊ : ℝ) := (sqrt_pos.mpr hz).trans_le (Nat.le_ceil _)
  have hh : z ≤ (⌈√z⌉₊ : ℝ)^2 := by
    simpa only [sq_sqrt hz.le] using
      (sq_le_sq₀ (sqrt_nonneg z) hp.le).mpr (Nat.le_ceil _)
  have h₁ := (div_le_iff₀ (mul_pos hn hη)).mp hh
  unfold gridScale
  rw [Nat.cast_mul]
  refine ⟨mul_pos hi hp, ?_⟩
  rw [mul_pow, mul_comm (5 * _), mul_assoc _ _ (P15G.count I D * η)]
  exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)

variable [Nonempty D] [DecidableEq D]

/-- Any minimizer of the rounded squared imbalance passes the test on the
original matrix if the exact full-mask bank is feasible. -/
theorem rounded_complete [Nonempty I] (X : I → D → ℝ) (hx : Bounded X)
    (Q : ℝ) (hQ : 0 < Q) (η : ℝ) (hη : 0 < η)
    (ξ : I → ℝ) (hs : ∀ i, |ξ i| = 1)
    (hbest : ∀ χ, (∀ i, |χ i| = 1) →
      imbalanceSq (rounded X (gridScale I D η)) ξ ≤
      imbalanceSq (rounded X (gridScale I D η)) χ)
    (hyes : ∃ f : Row I D → ℝ × ℝ, allowed f ∧
      ∀ y, (∑ j, (y j)^2) ≤ Q^2 → acceptable X f y) :
    imbalanceSq X ξ ≤ P15G.count I D * η/5 := by
  obtain ⟨hm,hg⟩ := gridScale_bound I D η hη
  have hh := rounding_transfer X (rounded X (gridScale I D η)) (gridScale I D η)
    (fun i j => abs_sub_round _) ξ hs hbest ((row_feasible_iff X hx Q hQ).mp hyes)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  linarith only [hh,hg]

/-- The actual words selected by an accepted sign vector achieve the
half-gap bound, whether or not this vector minimized the rounded sum. -/
theorem accepted_upper (X : I → D → ℝ) (hx : Bounded X)
    (Q : ℝ) (hQ : 0 < Q) (η : ℝ)
    (ξ : I → ℝ) (hs : ∀ i, |ξ i| = 1)
    (htest : imbalanceSq X ξ ≤ P15G.count I D * η/5) :
    let f := words (expanded (witness D ξ))
    allowed f ∧ ∀ y : D → ℝ, (∑ j, (y j)^2) ≤ Q^2 →
      max |output X y (fun r => (f r).1) - output X y original|
          |output X y (fun r => (f r).2) - output X y original| ≤ 7/20 + η/2 := by
  have hn : 0 < P15G.count I D := by
    unfold P15G.count
    have hd := Fintype.card_pos (α := D)
    positivity
  have hsq : (√(imbalanceSq X ξ))^2 = imbalanceSq X ξ :=
    sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨words_allowed _ (expanded_binary _ (witness_binary _ _ hs)), ?_⟩
  intro y hy
  rw [error_eq, grouped_expanded]
  refine add_le_add le_rfl ((witness_upper X hx ξ hs Q hQ y hy).trans ?_)
  apply (div_le_iff₀ hn).mpr
  refine (min_le_right _ _).trans ?_
  change 5 * (√(imbalanceSq X ξ))^2/2 ≤ η/2 * P15G.count I D
  rw [hsq]
  linarith only [htest]

end P15U
