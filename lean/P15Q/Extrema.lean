module

public import P15X.Softmax
public import P15G.Gap

@[expose] public section

/-! Both extrema for the common binary list. A single assignment of words
must serve the closed Euclidean ball. No discretization of queries is used. -/
noncomputable section
namespace P15Q
open Finset Real P15X

private theorem finite_min {α β : Type*} [Fintype β] [Nonempty β]
    (p : α → Prop) (v : α → ℝ) (f : β → α)
    (hf : ∀ b, p (f b)) (sur : ∀ a, p a → ∃ b, f b = a) :
    let m := sInf {t | ∃ a, p a ∧ v a = t}
    (∃ a, p a ∧ v a = m) ∧ ∀ a, p a → m ≤ v a := by
  obtain ⟨b, _, hb⟩ := univ.exists_min_image (fun b => v (f b)) univ_nonempty
  have least (a : α) (ha : p a) : v (f b) ≤ v a := by
    obtain ⟨c, rfl⟩ := sur a ha
    exact hb c (mem_univ c)
  have low : IsLeast {t | ∃ a, p a ∧ v a = t} (v (f b)) := by
    refine ⟨⟨f b, hf b, rfl⟩, ?_⟩
    rintro _ ⟨a, h, rfl⟩
    exact least a h
  dsimp only
  rw [low.csInf_eq]
  exact ⟨⟨f b, hf b, rfl⟩, least⟩

variable {I D : Type*} [Fintype I] [Fintype D]

def imbalance (X : I → D → ℝ) (ξ : I → ℝ) : ℝ :=
  Real.sqrt (∑ j, (∑ i, ξ i * X i j)^2)

def delta (X : I → D → ℝ) : ℝ :=
  sInf {t | ∃ ξ, (∀ i, |ξ i| = 1) ∧ imbalance X ξ = t}

theorem delta_attained (X : I → D → ℝ) :
    (∃ ξ, (∀ i, |ξ i| = 1) ∧ imbalance X ξ = delta X) ∧
    ∀ ξ, (∀ i, |ξ i| = 1) → delta X ≤ imbalance X ξ := by
  classical
  apply finite_min (fun ξ : I → ℝ => ∀ i, |ξ i| = 1) (imbalance X)
    (fun (b : I → Bool) i => if b i then 1 else -1)
  · intro b i
    dsimp only
    split <;> norm_num
  · intro ξ h
    refine ⟨fun i => decide (ξ i = 1), ?_⟩
    funext i
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h i) with he|he <;> norm_num [he]

theorem delta_nonneg (X : I → D → ℝ) : 0 ≤ delta X := by
  obtain ⟨ξ, _, he⟩ := (delta_attained X).1
  rw [← he]
  exact Real.sqrt_nonneg _

def queries (D : Type*) [Fintype D] (Q : ℝ) : Set (D → ℝ) :=
  {y | (∑ j, (y j)^2) ≤ Q^2}

theorem compact_queries (Q : ℝ) : IsCompact (queries D Q) := by
  have box := isCompact_pi_infinite (ι := D) (X := fun _ => ℝ)
    (s := fun _ => Set.Icc (-|Q|) |Q|) (fun _ => isCompact_Icc)
  apply box.of_isClosed_subset
  · exact isClosed_le (continuous_finsetSum univ fun j _ => (continuous_apply j).pow 2)
      continuous_const
  · intro y h j
    have hle : (y j)^2 ≤ Q^2 := le_trans
      (single_le_sum (f := fun i => (y i)^2) (fun i _ => sq_nonneg _) (mem_univ j)) h
    exact abs_le.mp (abs_le_of_sq_le_sq (by rwa [sq_abs]) (abs_nonneg Q))

variable [DecidableEq D]

def err (X : I → D → ℝ) (f : Row I D → ℝ × ℝ) (y : D → ℝ) : ℝ :=
  max |output X y (fun r => (f r).1) - output X y original|
      |output X y (fun r => (f r).2) - output X y original|

def worst (X : I → D → ℝ) (Q : ℝ) (f : Row I D → ℝ × ℝ) : ℝ :=
  sSup (err X f '' queries D Q)

def optimum (X : I → D → ℝ) (Q : ℝ) : ℝ :=
  sInf {t | ∃ f, allowed f ∧ worst X Q f = t}

theorem optimum_attained (X : I → D → ℝ) (Q : ℝ) :
    (∃ f, allowed f ∧ worst X Q f = optimum X Q) ∧
    ∀ f, allowed f → optimum X Q ≤ worst X Q f := by
  classical
  apply finite_min allowed (worst X Q)
    (fun (b : Row I D → Bool) r => if b r then (1,0) else (0,1))
  · intro b r
    dsimp only
    split <;> simp
  · intro f h
    refine ⟨fun r => decide (f r = (1,0)), ?_⟩
    funext r
    rcases h r with he|he <;> norm_num [he]

variable [Nonempty D]

theorem continuous_output (X : I → D → ℝ) (v : Row I D → ℝ) :
    Continuous (fun y => output X y v) := by
  have h (r : Row I D) : Continuous (fun y => weight X y r) := by
    unfold weight dot
    exact (continuous_finsetSum univ (fun j _ => continuous_const.mul (continuous_apply j))).rexp
  unfold output weighted
  apply Continuous.div
  · exact continuous_finsetSum univ fun r _ => continuous_const.mul (h r)
  · exact continuous_finsetSum univ fun r _ => h r
  · intro y
    change (∑ r, weight X y r) ≠ 0
    rw [sum_weights]
    exact (den_pos X y).ne'

theorem worst_attained (X : I → D → ℝ) (Q : ℝ) (f : Row I D → ℝ × ℝ) :
    (∃ y ∈ queries D Q, err X f y = worst X Q f) ∧
    ∀ y ∈ queries D Q, err X f y ≤ worst X Q f := by
  have ne : (queries D Q).Nonempty := ⟨0, by simpa [queries] using sq_nonneg Q⟩
  have hc : Continuous (err X f) :=
    ((continuous_output X _).sub (continuous_output X original)).abs.max
      ((continuous_output X _).sub (continuous_output X original)).abs
  obtain ⟨y, hy, hm⟩ := (compact_queries Q).exists_isMaxOn ne hc.continuousOn
  have hi : IsGreatest (err X f '' queries D Q) (err X f y) := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hm hz
  unfold worst
  rw [hi.csSup_eq]
  exact ⟨⟨y, hy, rfl⟩, fun _ hz => hm hz⟩

end P15Q
