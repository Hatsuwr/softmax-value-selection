module

public import P15S.Completion
public import P15S.Reflect

@[expose] public section

noncomputable section
namespace P15S
open Finset Real P15X

variable {I D : Type*} [Fintype I] [Fintype D]
variable {X : I → D → ℝ} {b t R : ℝ}
variable [Nonempty D]

/-- Query magnitudes for the leading discrepancy coefficient. -/
def tests (X : I → D → ℝ) (ξ : I → ℝ) (R : ℝ) : Set ℝ :=
  {v | ∃ r : D → ℝ, (∀ j, 0 ≤ r j) ∧ Small R r ∧ v = ratio X ξ r}

def K (X : I → D → ℝ) (ξ : I → ℝ) (R : ℝ) := sSup (tests X ξ R)

def caps (X : I → D → ℝ) (b R : ℝ) (ξ : I → ℝ) : Set ℝ :=
  {v | ∃ s : Sign I D, Units s ∧ item s = ξ ∧ ∀ y, Small R y → loss X b s y ≤ v}

def optimum (X : I → D → ℝ) (b R : ℝ) (ξ : I → ℝ) := sInf (caps X b R ξ)

omit [Nonempty D] in
theorem small_zero (D : Type*) [Fintype D] (R : ℝ) : Small R (0 : D → ℝ) := by
  simpa [Small] using sq_nonneg R

omit [Nonempty D] in
theorem test_nonempty (X : I → D → ℝ) (ξ : I → ℝ) (R : ℝ) :
    (tests X ξ R).Nonempty :=
   ⟨_,0,fun _ => le_rfl,small_zero _ _,rfl⟩

theorem ratio_le_K (hx : Bounded X) {ξ : I → ℝ} (hξ : ∀ i, |ξ i|=1)
    {y : D → ℝ} (hy : Small R y) : ratio X ξ y ≤ K X ξ R := by
  have hb : BddAbove (tests X ξ R) := by
    refine ⟨1/8,?_⟩
    rintro _ ⟨r,_,_,rfl⟩
    exact ratio_upper hx hξ r
  exact le_csSup hb ⟨fun i => |y i|,fun _ => abs_nonneg _,
    by simpa only [Small,sq_abs] using hy,ratio_abs _ _ _⟩

theorem cap_upper (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    {ξ : I → ℝ} (hξ : ∀ i, |ξ i|=1) :
    b*K X ξ R+5/16*b^2*factor D R ∈ caps X b R ξ := by
  refine ⟨matching D ξ,matching_units ξ hξ,rfl,fun y hy => ?_⟩
  exact (match_major hx hb hu hr hξ y hy).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ratio_le_K hx hξ hy) hb) le_rfl)

theorem mirror_lower (hx : Bounded X) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    {s : Sign I D} (hs : Units s) (r : D → ℝ) (hn : ∀ j, 0 ≤ r j) (hy : Small R r) :
    ∃ y, Small R y ∧ b*ratio X (item s) r-5/16*b^2*factor D R ≤ loss X b s y := by
  obtain ⟨y,he,h⟩ := align_hit hx hb (by linarith) hs r hn
  have hb' : Small R y := by
    have he' (j : D) : y j^2=r j^2 := by rw [←sq_abs,he]
    simpa only [Small,he'] using (show Small R r from hy)
  have hz : ratio X (item s) y = ratio X (item s) r := by
    rw [ratio_abs]
    simp only [he]
  have hc : linCost X (item s) y=linCost X (item s) r := by
    simp only [linCost,he,abs_of_nonneg (hn _)]
  rw [←hc] at h
  rw [←hz]
  exact ⟨y,hb',compare_below hx hb hu hr y hb' (fun i => hs (.inr (i,true))) h⟩

theorem cap_lower (hx : Bounded X) (hb : 0 < b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    {ξ : I → ℝ} {v : ℝ} (hv : v ∈ caps X b R ξ) :
    b*K X ξ R-5/16*b^2*factor D R ≤ v := by
  obtain ⟨s,hs,rfl,h⟩ := hv
  rw [sub_le_iff_le_add,mul_comm b (K _ _ _),←le_div_iff₀ hb]
  apply csSup_le (test_nonempty X (item s) R)
  rintro _ ⟨r,hn,hy,rfl⟩
  rw [le_div_iff₀ hb,mul_comm,←sub_le_iff_le_add]
  obtain ⟨y,he,ha⟩ := mirror_lower hx hb.le hu hr hs r hn hy
  exact ha.trans (h y he)

/-- For any item signs, uniformly over the radius and dimensions.
The infimum uses the actual scalar softmax errors of every binary
completion of those item signs, including arbitrary zero-key choices. -/
theorem first_order (hx : Bounded X) (hb : 0 < b) (hu : b ≤ 1/2) (hr : 0 ≤ R)
    {ξ : I → ℝ} (hξ : ∀ i, |ξ i|=1) :
    |optimum X b R ξ-b*K X ξ R| ≤ 5/16*b^2*factor D R := by
  have ha := cap_upper hx hb.le hu hr hξ
  have hc : b*K X ξ R-5/16*b^2*factor D R ∈ lowerBounds (caps X b R ξ) :=
    fun _ hv => cap_lower hx hb hu hr hv
  have h₁ : b*K X ξ R-5/16*b^2*factor D R ≤ optimum X b R ξ := le_csInf ⟨_,ha⟩ hc
  have h₂ : optimum X b R ξ ≤ b*K X ξ R+5/16*b^2*factor D R := csInf_le ⟨_,hc⟩ ha
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end P15S
