module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! Deterministic rounding in any real inner product space. Input pairs
are the fractional part of a group sum and the feature of that key.
The feature representation and its bounds are supplied by the caller. -/
noncomputable section
namespace P15F
open Real
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def deltaBit (p : ℝ) (b : Bool) : ℝ := if b then 1-p else -p

/-- The squared norm increment for rounding up, minus that for down. -/
def difference (z x : H) (p : ℝ) := 2 * ⟪z,x⟫ + (1-2*p) * ‖x‖^2

def roundUp (z x : H) (p : ℝ) : Bool := decide (p ≠ 0 ∧ difference z x p < 0)

theorem integral_down (z x : H) : roundUp z x 0 = false := by
  simp [roundUp]

theorem increment (z x : H) (t : ℝ) :
    ‖z + t • x‖^2 = ‖z‖^2 + 2*t*⟪z,x⟫ + t^2*‖x‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,norm_eq_abs,mul_pow,sq_abs]
  ring

theorem difference_eq (z x : H) (p : ℝ) :
    difference z x p = ‖z + (1-p) • x‖^2 - ‖z + (-p) • x‖^2 := by
  rw [difference,increment,increment]
  ring

theorem greedy_step (z x : H) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ‖z + deltaBit p (roundUp z x p) • x‖^2 ≤ ‖z‖^2 + p*(1-p)*‖x‖^2 := by
  by_cases eq : p = 0
  · simp [eq,integral_down,deltaBit]
  by_cases ht : difference z x p < 0
  · have up : roundUp z x p = true := by simp [roundUp,eq,ht]
    rw [up,deltaBit,ite_eq_left rfl,increment]
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) ht.le
    unfold difference at h
    linarith only [h]
  · have down : roundUp z x p = false := by simp [roundUp,ht]
    rw [down,deltaBit,ite_eq_right (by decide : false ≠ true),increment]
    have h := mul_nonneg hp (le_of_not_gt ht)
    unfold difference at h
    linarith only [h]

def greedy (z : H) : List (ℝ × H) → List Bool
  | [] => []
  | (p,x) :: xs =>
    let b := roundUp z x p
    b :: greedy (z + deltaBit p b • x) xs

def accumulated (xs : List (ℝ × H)) (bs : List Bool) : H :=
  (xs.zipWith (fun t b => deltaBit t.1 b • t.2) bs).sum

def variance : List (ℝ × H) → ℝ
  | [] => 0
  | (p,x) :: xs => p*(1-p)*‖x‖^2 + variance xs

def active : List (ℝ × H) → ℕ
  | [] => 0
  | (p,_) :: xs => if p = 0 then active xs else active xs + 1

theorem greedy_length (z : H) (xs : List (ℝ × H)) :
    (greedy z xs).length = xs.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons t xs ih =>
    rcases t with ⟨p,x⟩
    simp only [greedy,List.length_cons,ih]

theorem greedy_variance (z : H) (xs : List (ℝ × H))
    (ok : ∀ t ∈ xs, 0 ≤ t.1 ∧ t.1 ≤ 1) :
    ‖z + accumulated xs (greedy z xs)‖^2 ≤ ‖z‖^2 + variance xs := by
  induction xs generalizing z with
  | nil => simp [accumulated,greedy,variance]
  | cons t xs ih =>
    rcases t with ⟨p,x⟩
    have ht := ok (p,x) (List.mem_cons_self)
    have tail := ih (z + deltaBit p (roundUp z x p) • x)
      (fun t he => ok t (List.mem_cons_of_mem _ he))
    have step := greedy_step z x ht.1 ht.2
    simp only [greedy,accumulated,List.zipWith_cons_cons,List.sum_cons,← add_assoc,
      variance] at tail ⊢
    exact tail.trans (add_le_add step le_rfl)

omit [InnerProductSpace ℝ H] in
theorem variance_bound (xs : List (ℝ × H))
    (ok : ∀ t ∈ xs, ‖t.2‖^2 ≤ 4/3) :
    variance xs ≤ (active xs : ℝ)/3 := by
  induction xs with
  | nil => simp [variance,active]
  | cons t xs ih =>
    rcases t with ⟨p,x⟩
    have hx : ‖x‖^2 ≤ 4/3 := ok _ List.mem_cons_self
    have tail := ih (fun t he => ok t (List.mem_cons_of_mem _ he))
    by_cases hp : p = 0
    · simpa [variance,active,hp] using tail
    have hq : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
    rw [variance,active,ite_eq_right hp,Nat.cast_add,Nat.cast_one]
    linarith only [tail,hx,mul_le_mul_of_nonneg_right hq (sq_nonneg ‖x‖)]

theorem greedy_energy (xs : List (ℝ × H))
    (ok : ∀ t ∈ xs, 0 ≤ t.1 ∧ t.1 ≤ 1) (size : ∀ t ∈ xs, ‖t.2‖^2 ≤ 4/3) :
    ‖accumulated xs (greedy 0 xs)‖^2 ≤ (active xs : ℝ)/3 := by
  have h := greedy_variance 0 xs ok
  simp at h
  exact h.trans (variance_bound xs size)

def evaluation (xs : List (ℝ × H)) (bs : List Bool) (y : H) : ℝ :=
  (xs.zipWith (fun t b => deltaBit t.1 b * ⟪t.2,y⟫) bs).sum

theorem evaluation_eq (xs : List (ℝ × H)) (bs : List Bool) (y : H) :
    evaluation xs bs y = ⟪accumulated xs bs,y⟫ := by
  induction xs generalizing bs with
  | nil => simp [evaluation,accumulated]
  | cons t xs ih =>
    cases bs with
    | nil => simp [evaluation,accumulated]
    | cons b bs =>
      simp only [evaluation,accumulated,List.zipWith_cons_cons,List.sum_cons,
        inner_add_left,real_inner_smul_left] at ih ⊢
      rw [ih]

/-- Uniform over all query features satisfying the norm bound. -/
theorem greedy_query (xs : List (ℝ × H))
    (ok : ∀ t ∈ xs, 0 ≤ t.1 ∧ t.1 ≤ 1) (size : ∀ t ∈ xs, ‖t.2‖^2 ≤ 4/3)
    (y : H) (hy : ‖y‖^2 ≤ exp 1) {N Z : ℝ} (hn : 0 < N) (hz : N/2 ≤ Z) :
    |evaluation xs (greedy 0 xs) y| / Z ≤ 2 * √(exp 1 * active xs / 3) / N := by
  rw [evaluation_eq]
  have hb := greedy_energy xs ok size
  have hu : ‖accumulated xs (greedy 0 xs)‖ * ‖y‖ ≤ √(exp 1 * active xs / 3) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    calc
      _ ≤ ((active xs : ℝ)/3) * exp 1 := mul_le_mul hb hy (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ √(exp 1 * active xs / 3) / (N/2) :=
      div_le_div₀ (sqrt_nonneg _) ((abs_real_inner_le_norm _ _).trans hu) (by positivity) hz
    _ = _ := by ring

end P15F
