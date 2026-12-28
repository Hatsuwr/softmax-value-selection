module

public import P15F.Four

@[expose] public section

/-! Common rational originals.  Write the numerator and its complement
as a + 1 and b + 1, so the block size is 3(a+b+2). -/
noncomputable section
namespace P15F
open Finset Real P15H

def digit (x : Bool) : ℕ := if x then 1 else 0

def ones : List Bool → ℕ
  | [] => 0
  | b :: t => digit b + ones t

/-- Squared private energy of the consecutive link differences on x :: t. -/
def pathCost (x : Bool) : List Bool → ℝ
  | [] => 0
  | y :: t => (value x - value y)^2 + pathCost y t

theorem path_nonneg (x : Bool) (t : List Bool) : 0 ≤ pathCost x t := by
  induction t generalizing x with
  | nil => simp [pathCost]
  | cons y t ih => exact add_nonneg (sq_nonneg _) (ih y)

theorem path_constant (x : Bool) (t : List Bool) (h : pathCost x t < 1) :
    digit x + ones t = (t.length + 1) * digit x := by
  induction t generalizing x with
  | nil => simp [ones]
  | cons y t ih =>
    rw [pathCost] at h
    have he : x = y := by
      have hq : (value x - value y)^2 < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (path_nonneg y t)) h
      cases x <;> cases y <;> norm_num [value] at hq <;> rfl
    subst y
    simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_add] at h
    rw [ones, ih x h, List.length_cons, add_mul (t.length + 1) 1, one_mul, add_comm]

theorem path_repeat (x : Bool) (n : ℕ) :
    pathCost x (List.replicate n x) = 0 := by
  induction n with
  | zero => simp [pathCost]
  | succ n ih => simp [List.replicate_succ, pathCost, ih]

/-- The two private paths have 3a+2 and 3b+2 vertices. -/
structure LongBlock (a b : ℕ) where
  first : Bool
  second : Bool
  left : Bool
  right : Bool
  xs : List Bool
  ys : List Bool
  nx : xs.length = 3*a + 1
  ny : ys.length = 3*b + 1

variable {a b : ℕ}

def total (z : LongBlock a b) :=
  digit z.first + digit z.second + (digit z.left + ones z.xs) + (digit z.right + ones z.ys)

def original (a b : ℕ) : ℝ := ((a : ℝ)+1) / ((a : ℝ)+b+2)

def longOffset (z : LongBlock a b) : ℝ := (total z : ℝ) - ↑(3*a+3 : ℕ)

theorem long_offset (z : LongBlock a b) :
    longOffset z = (total z : ℝ) - ↑(4 + z.xs.length + z.ys.length : ℕ) * original a b := by
  rw [longOffset, z.nx, z.ny, original]
  push_cast
  field_simp
  ring

def longSign (z : LongBlock a b) := value z.first - value z.second

def longCost (z : LongBlock a b) :=
  longOffset z ^ 2 + pathCost z.left z.xs + pathCost z.right z.ys

theorem long_nonneg (z : LongBlock a b) : 0 ≤ longCost z :=
  add_nonneg (add_nonneg (sq_nonneg _) (path_nonneg _ _)) (path_nonneg _ _)

/-- The path constraints and the common offset force the first two bits
to be complementary. This remains true when both paths have equal size. -/
theorem long_valid (z : LongBlock a b) (h : longCost z < 1) :
    z.first ≠ z.second ∧ z.left ≠ z.right := by
  have hx := path_nonneg z.left z.xs
  have hy := path_nonneg z.right z.ys
  unfold longCost at h
  have h₀ := sq_nonneg (longOffset z)
  have xl := path_constant z.left z.xs (by linarith)
  have yl := path_constant z.right z.ys (by linarith)
  have sm : total z = 3*a + 3 := by
    have he : ((total z : ℝ) - ↑(3*a+3 : ℕ)) ^ 2 < 1 := by
      change longOffset z ^ 2 < 1
      linarith
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have ha : total z + 1 ≤ 3*a+3 := hl
      have hb : (total z : ℝ) + 1 ≤ ↑(3*a+3 : ℕ) := by exact_mod_cast ha
      nlinarith [sq_nonneg ((total z : ℝ) - ↑(3*a+3 : ℕ) + 1)]
    · have ha : 3*a+3 + 1 ≤ total z := hl
      have hb : (↑(3*a+3 : ℕ) : ℝ) + 1 ≤ total z := by exact_mod_cast ha
      nlinarith [sq_nonneg ((total z : ℝ) - ↑(3*a+3 : ℕ) - 1)]
  rw [total,xl,yl,z.nx,z.ny] at sm
  cases e : z.first <;> cases f : z.second <;> cases g : z.left <;> cases k : z.right <;>
    simp [e,f,g,k,digit] at sm ⊢ <;> omega

theorem long_gap (z : LongBlock a b) :
    longSign z ≠ castVote z.first → 1 ≤ longCost z := by
  intro h
  by_contra! ht
  have hh := (long_valid z ht).1
  apply h
  cases e : z.first <;> cases f : z.second <;>
    simp [e,f] at hh <;> norm_num [e,f,longSign,castVote,value]

variable {I D : Type*} [DecidableEq I] [Fintype D]
variable {E : D → Finset I} {B : ℕ} {ε : ℝ}

def longEnergy (E : D → Finset I) (z : I → LongBlock a b) :=
  energy E (fun i => longCost (z i)) (fun i => longSign (z i))

def longChoose (a b : ℕ) (A : Finset I) (i : I) : LongBlock a b :=
  ⟨decide (i ∈ A), decide (i ∉ A), true, false, List.replicate (3*a+1) true,
    List.replicate (3*b+1) false, List.length_replicate, List.length_replicate⟩

theorem long_realize (a b : ℕ) (A : Finset I) (i : I) :
    longOffset (longChoose a b A i) = 0 ∧ longCost (longChoose a b A i) = 0 ∧
      longSign (longChoose a b A i) = signing A i := by
  have hx := path_constant true (List.replicate (3*a+1) true) (by rw [path_repeat]; norm_num)
  have hy := path_constant false (List.replicate (3*b+1) false) (by rw [path_repeat]; norm_num)
  have he : total (longChoose a b A i) = 3*a + 3 := by
    dsimp only [total, longChoose]
    rw [hx,hy]
    by_cases hi : i ∈ A <;> simp [hi,digit] <;> omega
  have ht : longOffset (longChoose a b A i) = 0 := by rw [longOffset, he, sub_self]
  refine ⟨ht, ?_, ?_⟩
  · rw [longCost, ht]
    simp [longChoose,path_repeat]
  · by_cases hi : i ∈ A <;> norm_num [longSign,longChoose,value,signing,hi]

theorem long_yes (h : FourFamily E B) (yes : splitsAll E) (a b : ℕ) :
    ∃ z : I → LongBlock a b, (∑ i ∈ used E, longOffset (z i)) = 0 ∧ longEnergy E z = 0 := by
  obtain ⟨A,hA⟩ := yes
  refine ⟨longChoose a b A, ?_, ?_⟩
  · simp [fun i => (long_realize a b A i).1]
  · norm_num [longEnergy,energy,fun i => (long_realize a b A i).2.1,
        fun i => (long_realize a b A i).2.2,signed_sum h,hA]

theorem long_assignment (h : FourFamily E B) (z : I → LongBlock a b)
    (ha : ε * (Fintype.card D : ℝ) ≤
      ((univ.filter (fun j =>
        (E j ∩ extract E (fun i => (z i).first)).card ≠ 2)).card : ℝ)) :
    ε * (Fintype.card D : ℝ) / B ≤ longEnergy E z := by
  refine charge_energy h (A := extract E (fun i => (z i).first))
    (p := fun i => longCost (z i)) (x := fun i => longSign (z i))
    (fun i => long_nonneg _) ?_ ha
  intro i hi
  rw [extract_sign E _ hi]
  exact long_gap (z i)

theorem long_no (h : FourFamily E B) (no : failsFraction E ε) (z : I → LongBlock a b) :
    ε * (Fintype.card D : ℝ) / B ≤ longEnergy E z :=
  long_assignment h z (no _)

end P15F
