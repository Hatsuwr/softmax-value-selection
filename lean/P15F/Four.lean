module

public import P15F.Charge

@[expose] public section

/-! The four keys are the positive and negative incidence rows and
the two opposite private rows, all with the common private offset.
The original scalar at each key is three quarters. -/
noncomputable section
namespace P15F
open Finset Real P15H

def value (b : Bool) : ℝ := if b then 1 else 0

structure Block where
  first : Bool
  second : Bool
  third : Bool
  fourth : Bool

/-- Residual on the common private axis. -/
def offset (z : Block) :=
  value z.first + value z.second + value z.third + value z.fourth - 3

def pair (z : Block) := value z.third - value z.fourth
def signed (z : Block) := value z.first - value z.second
def cost (z : Block) := offset z ^ 2 + pair z ^ 2
def castVote (b : Bool) : ℝ := if b then 1 else -1

theorem block_zero (z : Block) :
    (offset z = 0 ∧ pair z = 0) ↔
      z.first ≠ z.second ∧ z.third = true ∧ z.fourth = true := by
  rcases z with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [offset,pair,value]

theorem block_gap (z : Block) :
    signed z ≠ castVote z.first → 1 ≤ cost z := by
  rcases z with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [cost,offset,pair,signed,castVote,value]

/-- Linear term obtained by dotting the four rows against a query.
The input y is the sum of query coordinates on incident sets. -/
def linear (z : Block) (u v y : ℝ) :=
    (value z.first - 3/4)*(u + y) + (value z.second - 3/4)*(u - y)
    + (value z.third - 3/4)*(u + v) + (value z.fourth - 3/4)*(u - v)

theorem linear_formula (z : Block) (u v y : ℝ) :
    linear z u v y = offset z * u + pair z * v + signed z * y := by
  unfold linear offset pair signed
  ring

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ} {ε : ℝ}

/-- Query applied to the unscaled incidence row of item i. -/
def projection (E : D → Finset I) (y : D → ℝ) (i : I) :=
  ∑ j ∈ univ.filter (fun j => i ∈ E j), y j

/-- Set coordinates of the unscaled gradient. -/
def coordinate (E : D → Finset I) (z : I → Block) (j : D) :=
  ∑ i ∈ E j, signed (z i)

def energy4 (E : D → Finset I) (z : I → Block) :=
  energy E (fun i => cost (z i)) (fun i => signed (z i))

theorem four_gradient (E : D → Finset I) (z : I → Block) (u v : I → ℝ) (y : D → ℝ) :
    (∑ i ∈ used E, linear (z i) (u i) (v i) (projection E y i)) =
      (∑ i ∈ used E, (offset (z i) * u i + pair (z i) * v i)) +
      ∑ j, coordinate E z j * y j := by
  simp only [linear_formula, sum_add_distrib, projection, mul_sum, coordinate, sum_mul]
  rw [incidence_exchange E (fun i j => signed (z i) * y j)]

/-- Squared gradient norm obtained by testing on the gradient itself. -/
theorem gradient_self (E : D → Finset I) (z : I → Block) :
    (∑ i ∈ used E, linear (z i) (offset (z i)) (pair (z i))
      (projection E (coordinate E z) i)) = energy4 E z := by
  rw [four_gradient E z (fun i => offset (z i)) (fun i => pair (z i)) (coordinate E z)]
  simp only [energy4,energy,cost,coordinate,sq]

def choose (A : Finset I) (i : I) : Block :=
  ⟨decide (i ∈ A), decide (i ∉ A), true, true⟩

theorem realize (A : Finset I) (i : I) :
    offset (choose A i) = 0 ∧ pair (choose A i) = 0 ∧
      signed (choose A i) = signing A i := by
  by_cases hi : i ∈ A <;> norm_num [choose,offset,pair,signed,value,signing,hi]

/-- Splitting all sets cancels the constant and the entire gradient. -/
theorem four_yes (h : FourFamily E B) (yes : splitsAll E) :
    ∃ z : I → Block, (∑ i ∈ used E, offset (z i)) = 0 ∧ energy4 E z = 0 ∧
      ∀ (u v : I → ℝ) (y : D → ℝ),
        (∑ i ∈ used E, linear (z i) (u i) (v i) (projection E y i)) = 0 := by
  obtain ⟨A,hA⟩ := yes
  have hu (i : I) := (realize A i).1
  have hv (i : I) := (realize A i).2.1
  have hs (i : I) := (realize A i).2.2
  have hz (u v : I → ℝ) (y : D → ℝ) :
      (∑ i ∈ used E, linear (choose A i) (u i) (v i) (projection E y i)) = 0 := by
    rw [four_gradient]
    norm_num [hu,hv,coordinate,hs,signed_sum h,hA]
  refine ⟨choose A, by simp [hu], ?_, hz⟩
  rw [← gradient_self]
  exact hz (fun i => offset (choose A i)) (fun i => pair (choose A i)) _

/-- Decode the first bit at every used item, with no validity assumption. -/
def extract (E : D → Finset I) (f : I → Bool) : Finset I :=
  (used E).filter (fun i => f i = true)

theorem extract_sign (E : D → Finset I) (f : I → Bool) {i : I} (hi : i ∈ used E) :
    signing (extract E f) i = castVote (f i) := by
  simp [extract,signing,castVote,hi]

theorem four_assignment (h : FourFamily E B) (z : I → Block)
    (ha : ε * (Fintype.card D : ℝ) ≤
      ((univ.filter (fun j =>
        (E j ∩ extract E (fun i => (z i).first)).card ≠ 2)).card : ℝ)) :
    ε * (Fintype.card D : ℝ) / B ≤ energy4 E z := by
  refine charge_energy h (A := extract E (fun i => (z i).first))
    (p := fun i => cost (z i)) (x := fun i => signed (z i))
    (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ha
  intro i hi
  rw [extract_sign E _ hi]
  exact block_gap (z i)

/-- No-case bound for every assignment. The source promise is a hypothesis. -/
theorem four_no (h : FourFamily E B) (no : failsFraction E ε) (z : I → Block) :
    ε * (Fintype.card D : ℝ) / B ≤ energy4 E z :=
  four_assignment h z (no _)

end P15F
