module

public import P15S.Upper

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*}

def item (s : Sign I D) (i : I) := s (.inr (i,true))

def anchor (s : Sign I D) (j : D) :=
  (s (.inl (j,true,true)) + s (.inl (j,true,false))) -
  (s (.inl (j,false,true)) + s (.inl (j,false,false)))

variable [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {s : Sign I D} {b t R : ℝ}

def col (X : I → D → ℝ) (s : Sign I D) (j : D) := ∑ i, item s i * X i j
def coeff (X : I → D → ℝ) (b t : ℝ) (s : Sign I D) (j : D) :=
  anchor s j * sinh (t/2) + (b*t) * col X s j
def dir (a : ℝ) := if 0 ≤ a then (1:ℝ) else -1
def point (X : I → D → ℝ) (b : ℝ) (t : D → ℝ) (s : Sign I D) :=
  fun j => t j * dir (coeff X b (t j) s j)

theorem dir_abs (a : ℝ) : |dir a|=1 := by unfold dir; split <;> norm_num

theorem dir_mul (a : ℝ) : a*dir a = |a| := by
  unfold dir
  split
  · next h => rw [mul_one,abs_of_nonneg h]
  · next h => rw [mul_neg_one,abs_of_neg (not_le.mp h)]

omit [Fintype D] in
theorem point_abs (X : I → D → ℝ) (s : Sign I D) (b : ℝ) (t : D → ℝ) (ht : ∀ j, 0 ≤ t j) (j : D) :
    |point X b t s j| = t j := by rw [point,abs_mul,dir_abs,mul_one,abs_of_nonneg (ht j)]

omit [Fintype I] [Fintype D] in
theorem anchor_size (hs : Units s) (j : D) :
    anchor s j = 0 ∨ 2 ≤ |anchor s j| := by
  have h (a c : Bool) := (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp (hs (.inl (j,a,c)))
  unfold anchor
  rcases h true true with a|a <;> rcases h true false with d|d <;>
    rcases h false true with e|e <;> rcases h false false with f|f <;>
    norm_num [a,d,e,f]

theorem col_bound (hx : Bounded X) (hs : Units s) (j : D) : |col X s j| ≤ 1/2 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hx.col j))
  refine sum_le_sum (fun i _ => ?_)
  rw [abs_mul,item,hs,one_mul,abs_of_nonneg (hx.nonneg _ _)]

theorem coeff_bound (hx : Bounded X) (hs : Units s) (ht : 0 ≤ t) (hb : 0 ≤ b) (hu : b ≤ 1)
    (j : D) : b*t*|col X s j| ≤ |coeff X b t s j| := by
  have h₀ := self_sinh (show 0 ≤ t/2 by linarith)
  have hp : 0 ≤ sinh (t/2) := by linarith
  have h₁ : |b*t*col X s j|=b*t*|col X s j| := by rw [abs_mul,abs_of_nonneg (mul_nonneg hb ht)]
  rcases anchor_size hs j with h|h
  · rw [coeff,h,zero_mul,zero_add,h₁]
  · have a := mul_le_mul_of_nonneg_right h hp
    have c := mul_le_mul_of_nonneg_left (col_bound hx hs j) (mul_nonneg hb ht)
    have h₂ := abs_sub (coeff X b t s j) (b*t*col X s j)
    rw [show coeff X b t s j-b*t*col X s j = anchor s j*sinh (t/2) by unfold coeff; ring,
      abs_mul,abs_of_nonneg hp,h₁] at h₂
    linarith [mul_le_of_le_one_left ht hu]

end P15S
