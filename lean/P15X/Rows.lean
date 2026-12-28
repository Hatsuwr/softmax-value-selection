module

public import P15X.Equivalence

@[expose] public section

/-! A row-by-row expansion of the bank in the common binary list construction.
The two choices on each row are independent, including rows with a repeated key. -/
noncomputable section
namespace P15X
open Finset Real

/-- For each axis, two copies at each sign and sixteen zero-key anchors.
For each item, the item row and its zero-key partner. -/
abbrev Row (I D : Type*) := (D × ((Bool × Bool) ⊕ Fin 16)) ⊕ (I × Bool)

variable {I D : Type*}

def plus (j : D) (b : Bool) : Row I D := .inl (j,.inl (true,b))
def minus (j : D) (b : Bool) : Row I D := .inl (j,.inl (false,b))
def idle (j : D) (b : Fin 16) : Row I D := .inl (j,.inr b)
def itemRow (i : I) : Row I D := .inr (i,true)
def partnerRow (i : I) : Row I D := .inr (i,false)

def key [DecidableEq D] (X : I → D → ℝ) : Row I D → D → ℝ
  | .inl (j,.inl (b,_)) => axis j (if b then 1/2 else -(1/2))
  | .inl (_,.inr _) => 0
  | .inr (i,true) => X i
  | .inr (_,false) => 0

/-- The two original value coordinates coincide. -/
def original : Row I D → ℝ
  | .inl (_,.inl _) => 1/2
  | .inl (_,.inr b) => if b = 0 then 1 else 0
  | .inr _ => 3/20

def grouped (s : Row I D → ℝ) : Choices I D where
  p₁ := fun j => s (plus j true)
  p₂ := fun j => s (plus j false)
  m₁ := fun j => s (minus j true)
  m₂ := fun j => s (minus j false)
  zeros := fun j b => s (idle j b)
  item := fun i => s (itemRow i)
  partner := fun i => s (partnerRow i)

def expanded (σ : Choices I D) : Row I D → ℝ
  | .inl (j,.inl (true,true)) => σ.p₁ j
  | .inl (j,.inl (true,false)) => σ.p₂ j
  | .inl (j,.inl (false,true)) => σ.m₁ j
  | .inl (j,.inl (false,false)) => σ.m₂ j
  | .inl (j,.inr b) => σ.zeros j b
  | .inr (i,true) => σ.item i
  | .inr (i,false) => σ.partner i

theorem grouped_expanded (σ : Choices I D) : grouped (expanded σ) = σ := rfl

theorem grouped_binary (s : Row I D → ℝ) (hs : ∀ r, |s r| = 1) :
    Binary (grouped s) := by
  constructor <;> intros <;> apply hs

theorem expanded_binary (σ : Choices I D) (hσ : Binary σ) :
    ∀ r, |expanded σ r| = 1 := by
  rintro (⟨j,(⟨b,c⟩|k)⟩|⟨i,b⟩)
  · cases b <;> cases c
    · exact hσ.m₂ j
    · exact hσ.m₁ j
    · exact hσ.p₂ j
    · exact hσ.p₁ j
  · exact hσ.zeros j k
  · cases b
    · exact hσ.partner i
    · exact hσ.item i

variable [Fintype I] [Fintype D]

theorem row_count : Fintype.card (Row I D) =
    20 * Fintype.card D + 2 * Fintype.card I := by
  simp [Row, Fintype.card_sum, Fintype.card_prod]
  ring

theorem sum_rows (f : Row I D → ℝ) :
    ∑ r, f r =
      (∑ j, ((f (plus j true) + f (plus j false)) +
       (f (minus j true) + f (minus j false)) + ∑ b, f (idle j b))) +
      ∑ i, (f (itemRow i) + f (partnerRow i)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    plus, minus, idle, itemRow, partnerRow]

variable [DecidableEq D]

theorem key_squared (X : I → D → ℝ) (hx : Bounded X) (r : Row I D) :
    (∑ j, (key X r j)^2) ≤ (1/2 : ℝ)^2 := by
  rcases r with (⟨j,(⟨b,c⟩|k)⟩|⟨i,b⟩)
  · cases b <;> simp [key,axis_squared]
  · norm_num [key]
  · cases b
    · norm_num [key]
    · simp only [key]
      have ha (j : D) : X i j ≤ 1/2 :=
        le_trans (single_le_sum (f := X i) (fun l _ => hx.nonneg i l) (mem_univ j)) (hx.row i)
      calc
        _ ≤ ∑ j, (1/2) * X i j := by
          apply sum_le_sum
          intro j _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (ha j) (hx.nonneg i j)
        _ ≤ _ := by rw [← mul_sum]; linarith [hx.row i]

#print axioms row_count
#print axioms key_squared
end P15X
