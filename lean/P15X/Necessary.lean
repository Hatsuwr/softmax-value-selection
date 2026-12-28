module

public import P15X.Bounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! A feasible assignment on any nontrivial query ball forces exact balance.
Only an arbitrarily small interval on each coordinate axis is needed. -/
noncomputable section
namespace P15X
open Finset Real Filter Topology
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]

def axis (j : D) (t : ℝ) : D → ℝ := fun k => if k = j then t else 0

def anchorSlope (σ : Choices I D) (j : D) : ℝ :=
  (σ.p₁ j + σ.p₂ j)/2 - (σ.m₁ j + σ.m₂ j)/2

theorem axis_squared (j : D) (t : ℝ) : (∑ k, axis j t k ^ 2) = t^2 := by
  rw [sum_eq_single j]
  · simp [axis]
  · intro k _ h
    simp [axis,h]
  · simp

theorem dot_axis (x : D → ℝ) (j : D) (t : ℝ) : dot x (axis j t) = x j * t := by
  simp [dot,axis]

theorem slack_axis (j : D) (t : ℝ) :
    slack (axis j t) = (exp (t/2) + exp (-(t/2))) / 2 - 1 := by
  unfold slack
  rw [sum_eq_single j]
  · simp [axis]
  · intro k _ h
    norm_num [axis,h]
  · simp

private theorem ep : HasDerivAt (fun t : ℝ => exp (t/2)) (1/2) 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).div_const (2:ℝ)).exp

private theorem em : HasDerivAt (fun t : ℝ => exp (-(t/2))) (-(1/2)) 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).div_const (2:ℝ)).neg.exp

theorem slack_deriv (j : D) : HasDerivAt (fun t => slack (axis j t)) 0 0 := by
  simp only [slack_axis]
  simpa using (((ep.add em).div_const 2).sub_const 1)

theorem score_deriv (X : I → D → ℝ) (σ : Choices I D) (j : D) :
    HasDerivAt (fun t => score X σ (axis j t))
      (anchorSlope σ j + ∑ i, σ.item i * X i j) 0 := by
  let a (k : D) (t : ℝ) :=
    (σ.p₁ k + σ.p₂ k) * exp (axis j t k / 2) +
      (σ.m₁ k + σ.m₂ k) * exp (-(axis j t k / 2)) + ∑ b, σ.zeros k b
  have ha : HasDerivAt (fun t => ∑ k, a k t) (anchorSlope σ j) 0 := by
    have hk : ∀ k ∈ univ, HasDerivAt (a k) (if k=j then anchorSlope σ j else 0) 0 := by
      intro k _
      by_cases h : k = j
      · subst k
        simp only [a, axis, ite_true,anchorSlope]
        convert (((ep.const_mul (σ.p₁ j + σ.p₂ j)).add
          (em.const_mul (σ.m₁ j + σ.m₂ j))).add_const (∑ b, σ.zeros j b)) using 1
        ring
      · simp only [a, axis, ite_eq_right h]
        exact hasDerivAt_const _ _
    simpa using HasDerivAt.fun_sum hk
  let b (i : I) (t : ℝ) := σ.item i * exp (dot (X i) (axis j t)) + σ.partner i
  have hi : ∀ i ∈ univ, HasDerivAt (b i) (σ.item i * X i j) 0 := by
    intro i _
    simpa [b,dot_axis] using
      ((((hasDerivAt_id' (0:ℝ)).const_mul (X i j)).exp.const_mul
        (σ.item i)).add_const (σ.partner i))
  exact ha.add (HasDerivAt.fun_sum hi)

theorem score_forced [Nonempty D] (X : I → D → ℝ) (σ : Choices I D) (j : D)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Fits X σ (axis j t)) :
    anchorSlope σ j + ∑ i, σ.item i * X i j = 0 := by
  let f (t : ℝ) := (14/5)*slack (axis j t) - score X σ (axis j t)
  have hf0 : f 0 = 0 := by
    have hs := (fits_iff X σ _).mp hf.self_of_nhds
    have hsl : slack (axis j 0) = 0 := by norm_num [slack_axis]
    rw [hsl,mul_zero,abs_nonpos_iff] at hs
    simp [f,hsl,hs]
  have hm : IsLocalMin f 0 := by
    show ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t
    filter_upwards [hf] with t ht
    rw [hf0]
    exact sub_nonneg.mpr ((le_abs_self _).trans ((fits_iff X σ _).mp ht))
  have hd := hm.hasDerivAt_eq_zero
    (((slack_deriv j).const_mul (14/5)).sub (score_deriv X σ j))
  linarith

omit [Fintype D] [DecidableEq D] [Fintype I] in
private theorem anchor_small (σ : Choices I D) (hσ : Binary σ) (j : D)
    (ha : |anchorSlope σ j| ≤ 1 / 2) : anchorSlope σ j = 0 := by
  have h (u : ℝ) (hu : |u| = 1) := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hu
  unfold anchorSlope at *
  rcases h _ (hσ.p₁ j) with hp | hp <;> rcases h _ (hσ.p₂ j) with hq | hq <;>
    rcases h _ (hσ.m₁ j) with hm | hm <;> rcases h _ (hσ.m₂ j) with hn | hn <;>
    norm_num [hp,hq,hm,hn] at ha <;> norm_num [hp,hq,hm,hn]

/-- The original signs on the item rows of *any* feasible assignment
themselves witness exact balance, regardless of all other signs. -/
theorem balance_of_axis [Nonempty D] (X : I → D → ℝ) (hx : Bounded X)
    (σ : Choices I D) (hσ : Binary σ)
    (hf : ∀ j, ∀ᶠ t in 𝓝 (0:ℝ), Fits X σ (axis j t)) :
    Balanced X σ.item := by
  refine ⟨hσ.item, fun j => ?_⟩
  have hsum : |∑ i, σ.item i * X i j| ≤ 1/2 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    simp only [abs_mul,hσ.item,one_mul,abs_of_nonneg (hx.nonneg _ _)]
    exact hx.col j
  have hd := score_forced X σ j (hf j)
  have he : anchorSlope σ j = -(∑ i, σ.item i * X i j) := by linarith
  have hz := anchor_small σ hσ j (by rw [he,abs_neg]; exact hsum)
  linarith

#print axioms score_forced
#print axioms balance_of_axis
end P15X
