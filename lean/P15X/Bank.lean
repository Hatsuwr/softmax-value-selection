module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The binary bank in Theorem 5. Rows with identical keys are grouped in the
denominator and the original numerator. All their binary choices are separate.
Each of the sixteen zero-key rows per axis has unit softmax weight. One has
value one and the rest have value zero, so their total numerator is one. -/
noncomputable section
namespace P15X
open Finset Real

structure Choices (I D : Type*) where
  p₁ : D → ℝ
  p₂ : D → ℝ
  m₁ : D → ℝ
  m₂ : D → ℝ
  zeros : D → Fin 16 → ℝ
  item : I → ℝ
  partner : I → ℝ

variable {I D : Type*}

structure Binary (σ : Choices I D) : Prop where
  p₁ : ∀ j, |σ.p₁ j| = 1
  p₂ : ∀ j, |σ.p₂ j| = 1
  m₁ : ∀ j, |σ.m₁ j| = 1
  m₂ : ∀ j, |σ.m₂ j| = 1
  zeros : ∀ j b, |σ.zeros j b| = 1
  item : ∀ i, |σ.item i| = 1
  partner : ∀ i, |σ.partner i| = 1

variable [Fintype I] [Fintype D]

structure Bounded (X : I → D → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ X i j
  row : ∀ i, ∑ j, X i j ≤ 1/2
  col : ∀ j, ∑ i, X i j ≤ 1/2

def Balanced (X : I → D → ℝ) (ξ : I → ℝ) : Prop :=
  (∀ i, |ξ i| = 1) ∧ ∀ j, ∑ i, ξ i * X i j = 0

def dot (x y : D → ℝ) : ℝ := ∑ j, x j * y j

def den (X : I → D → ℝ) (y : D → ℝ) : ℝ :=
  (∑ j, (2 * exp (y j / 2) + 2 * exp (-(y j / 2)) + 16)) +
    ∑ i, (exp (dot (X i) y) + 1)

def num (X : I → D → ℝ) (y : D → ℝ) : ℝ :=
  (∑ j, (exp (y j / 2) + exp (-(y j / 2)) + 1)) +
    (3/20) * ∑ i, (exp (dot (X i) y) + 1)

def score (X : I → D → ℝ) (σ : Choices I D) (y : D → ℝ) : ℝ :=
  (∑ j, ((σ.p₁ j + σ.p₂ j) * exp (y j / 2) +
     (σ.m₁ j + σ.m₂ j) * exp (-(y j / 2)) + ∑ b, σ.zeros j b)) +
    ∑ i, (σ.item i * exp (dot (X i) y) + σ.partner i)

def slack (y : D → ℝ) : ℝ :=
  ∑ j, ((exp (y j / 2) + exp (-(y j / 2))) / 2 - 1)

/-- Choosing sign +1 gives vector (1,0) and sign −1 gives (0,1).
The original output is the same on both value coordinates. -/
def Fits (X : I → D → ℝ) (σ : Choices I D) (y : D → ℝ) : Prop :=
  |(den X y + score X σ y)/(2 * den X y) - num X y / den X y| ≤ 7/20 ∧
  |(den X y - score X σ y)/(2 * den X y) - num X y / den X y| ≤ 7/20

end P15X
