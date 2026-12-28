module

public import P15S.Phi
public import P15H.Splitting

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

/-! The single-coordinate bank at radius R before halving the keys.
Two anchors at each signed axis point, and one zero per item. -/
variable {I D : Type*}
abbrev Row (I D : Type*) := (D × Bool × Bool) ⊕ (I × Bool)
abbrev Sign (I D : Type*) := Row I D → ℝ

def Units (s : Sign I D) := ∀ r, |s r| = 1

def code (s : Sign I D) (r : Row I D) := (1+s r)/2

theorem binary_code (s : Sign I D) : Units s ↔ ∀ r, code s r=0 ∨ code s r=1 := by
  constructor
  · intro h r
    unfold code
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h r) with h|h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · intro h r
    apply (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mpr
    rcases h r with hh|hh <;> unfold code at hh
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem encode {v : Row I D → ℝ} (h : ∀ r, v r = 0 ∨ v r = 1) :
    ∃ s, Units s ∧ code s = v := by
  let s r := 2*v r-1
  have hs : code s = v := by funext r; unfold code s; ring
  exact ⟨s,(binary_code _).mpr (by rw [hs]; exact h),hs⟩

variable [Fintype I] [Fintype D]

def logit (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) : Row I D → ℝ
 | .inl (j,plus,_) => if plus then y j/2 else -(y j/2)
 | .inr (i,plus) => if plus then b*dot (X i) y else 0

def Z (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) := ∑ r, exp (logit X b y r)
def S (X : I → D → ℝ) (b : ℝ) (s : Sign I D) (y : D → ℝ) :=
  ∑ r, s r * exp (logit X b y r)
def output (X : I → D → ℝ) (b : ℝ) (v : Row I D → ℝ) (y : D → ℝ) :=
  (∑ r, v r * exp (logit X b y r))/Z X b y
def loss (X : I → D → ℝ) (b : ℝ) (s : Sign I D) (y : D → ℝ) :=
  |output X b (code s) y - output X b (fun _ => 1/2) y|

theorem positiveZ [Nonempty D] (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) : 0 < Z X b y :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem loss_eq (X : I → D → ℝ) (b : ℝ) (s : Sign I D) (y : D → ℝ) :
    loss X b s y = |S X b s y|/(2 * Z X b y) := by
  have hz : 0 ≤ Z X b y := sum_nonneg (fun _ _ => (exp_pos _).le)
  unfold loss output
  rw [←sub_div,←sum_sub_distrib]
  have he r : code s r * exp (logit X b y r) - 1/2 * exp (logit X b y r) =
      (1/2)*(s r * exp (logit X b y r)) := by unfold code; ring
  simp only [he,←mul_sum,abs_div,abs_mul,abs_of_nonneg hz,abs_of_pos (by norm_num : (0:ℝ)<1/2),S]
  ring

theorem grouped {I D : Type*} [Fintype I] [Fintype D] (f : Row I D → ℝ) :
    ∑ r, f r = (∑ j, (f (.inl (j,true,true)) + f (.inl (j,true,false)) +
      (f (.inl (j,false,true)) + f (.inl (j,false,false))))) +
     ∑ i, (f (.inr (i,true)) + f (.inr (i,false))) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]

theorem groupZ (X : I → D → ℝ) (b : ℝ) (y : D → ℝ) :
    Z X b y = (∑ j, 4*cosh (y j/2)) + ∑ i, (exp (b*dot (X i) y)+1) := by
  rw [Z,grouped]
  simp only [logit,Bool.false_eq_true,ite_true,ite_false,exp_zero]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [cosh_eq]; ring)

end P15S
