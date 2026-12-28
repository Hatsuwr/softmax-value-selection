module

public import P15G.Integral
public import P15X.Softmax

@[expose] public section

/-! A radius-restricted query for a binary choice on every row.
The signs of the full slope select a direction with exactly the length
of the item imbalance. Orientation of the query handles a nonzero score
at the origin without any assumption on the anchor choices. -/
noncomputable section
namespace P15L
open Finset Real P15X P15G
variable {I D : Type*} [Fintype I] [Fintype D] {X : I → D → ℝ} {σ : Choices I D}

private theorem vector_direction (hx : Bounded X) (hs : Binary σ) :
    ∃ h : D → ℝ, (∀ j, |h j| ≤ 1/2) ∧
      (∑ j, h j ^ 2) = (∑ j, (∑ i, σ.item i * X i j)^2) ∧
      (∑ j, h j ^ 2) ≤ dot (slope X σ) h := by
  let a (j : D) := ∑ i, σ.item i * X i j
  let h (j : D) := if 0 ≤ slope X σ j then |a j| else -|a j|
  have ab (j : D) : |h j| = |a j| := by
    unfold h
    split <;> simp
  refine ⟨h,fun j => (ab j).le.trans (item_upper hx hs j), ?_, ?_⟩
  · exact sum_congr rfl fun j _ => by rw [← sq_abs (h j), ab j, sq_abs]
  · apply sum_le_sum
    intro j _
    have hb : |a j| ≤ |slope X σ j| := slope_lower hx hs j (item_upper hx hs j) le_rfl
    calc
      _ = |a j| * |a j| := by rw [← sq_abs (h j), ab j, sq]
      _ ≤ |slope X σ j| * |a j| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = _ := by
        unfold h
        split
        next he => rw [abs_of_nonneg he]
        next he => rw [abs_of_neg (lt_of_not_ge he), neg_mul, mul_neg]

private theorem choose_scale {u Q : ℝ} (hQ : 0 < Q) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1/16 ∧ θ * u ≤ Q ∧ min u Q ≤ 16 * (θ * u) := by
  rcases le_total (u/16) Q with small | big
  · refine ⟨1/16,by norm_num,le_rfl,by linarith,?_⟩
    linarith [min_le_left u Q]
  · have hp : 0 < u := by linarith
    refine ⟨Q/u, by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hp.ne']
    · rw [div_mul_cancel₀ _ hp.ne']
      linarith [min_le_right u Q]

private theorem choose_orientation {θ S q v : ℝ} (ht : 0 ≤ θ)
    (hv : v ≤ q) : ∃ a : ℝ, |a| = θ ∧ θ * v ≤ |S + a * q| := by
  rcases le_total 0 S with pos|neg
  · exact ⟨θ,abs_of_nonneg ht,le_trans (by linarith [mul_le_mul_of_nonneg_left hv ht])
      (le_abs_self _)⟩
  · exact ⟨-θ,by rw [abs_neg, abs_of_nonneg ht],
      le_trans (by linarith [mul_le_mul_of_nonneg_left hv ht]) (neg_le_abs _)⟩

/-- The sign and the radius are chosen at once. The statement includes
exact balance, when the zero vector can be used. -/
theorem vector_query (hx : Bounded X) (hs : Binary σ) {Q u : ℝ}
    (hQ : 0 < Q) (hu : 0 ≤ u) (he : u^2 = ∑ j, (∑ i, σ.item i * X i j)^2) :
    ∃ (y : D → ℝ) (θ : ℝ), (∀ j, |y j| ≤ 1) ∧
      (∑ j, y j ^ 2) ≤ Q^2 ∧ (∑ j, y j ^ 2) = θ^2 * u^2 ∧
      0 ≤ θ ∧ θ ≤ 1/16 ∧ min u Q ≤ 16 * (θ*u) ∧
      θ * u^2 ≤ |score X σ 0 + dot (slope X σ) y| := by
  obtain ⟨h,hm,h2,hb⟩ := vector_direction hx hs
  rw [← he] at h2
  rw [h2] at hb
  obtain ⟨θ,ht,ht',hq,hmin⟩ := choose_scale (u := u) hQ
  obtain ⟨a,ha,ha'⟩ := choose_orientation (S := score X σ 0) ht hb
  have eq : (∑ j, (a * h j)^2) = θ^2 * u^2 := by
    simp only [mul_pow,← mul_sum,h2]
    rw [← sq_abs a,ha]
  refine ⟨fun j => a * h j, θ, ?_, ?_, eq, ht, ht', hmin, ?_⟩
  · intro j
    rw [abs_mul, ha]
    linarith [mul_le_mul_of_nonneg_left (hm j) ht]
  · rw [eq, ← mul_pow]
    exact (sq_le_sq₀ (by positivity) hQ.le).mpr hq
  · have hh : dot (slope X σ) (fun j => a * h j) = a * dot (slope X σ) h := by
      unfold dot
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [hh]
    exact ha'

end P15L
