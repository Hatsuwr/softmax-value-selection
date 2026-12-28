module

public import P15G.Clauses
public import P15X.Softmax

@[expose] public section

/-! Theorem 5, growing key dimension. A finite family of three-literal
clauses with distinct variables maps to a concrete full-mask softmax bank.
The satisfiable case admits one common assignment that works globally.
Every assignment on an unsatisfiable input fails by the stated margin at
a query in the unit ball. Computational complexity theory is outside these
statements. -/
noncomputable section
namespace P15G.Clauses
open Finset P15X

abbrev Token (V C : Type*) := Row (Item V C) (V ⊕ C)

variable {V C : Type*} [Fintype V] [Fintype C]

theorem length_eq (V C : Type*) [Fintype V] [Fintype C] :
    Fintype.card (Token V C) = 24 * Fintype.card (V ⊕ C) + 2 := by
  unfold Token
  rw [row_count]
  simp [Item, Fintype.card_sum,Fintype.card_option,Fintype.card_prod]
  ring

theorem count_eq :
    count (Item V C) (V ⊕ C) = (Fintype.card (Token V C) : ℝ) := by
  unfold Token count
  rw [row_count]
  push_cast
  rfl

variable [DecidableEq V] [DecidableEq C] [Nonempty (V ⊕ C)]

def matrix (q : C → Clause V) : Item V C → V ⊕ C → ℝ := incidence (supports q)

theorem keys_bounded (q : C → Clause V) (r : Token V C) :
    ∑ j, (key (matrix q) r j)^2 ≤ (1/2:ℝ)^2 :=
  key_squared _ (incidence_bounded _ (supports_size q)) r

/-- Every key coordinate is a multiple of 1/(12d), including the anchors. -/
theorem key_denominator (q : C → Clause V) (r : Token V C) (j : V ⊕ C) :
    ∃ z : ℤ, (key (matrix q) r j) * (12 * (Fintype.card (V ⊕ C) : ℝ)) = (z : ℝ) := by
  rcases r with (⟨k, (⟨b,a⟩ | u)⟩ | ⟨i, b⟩)
  · by_cases h : j = k
    · cases b
      · refine ⟨-6 * (Fintype.card (V ⊕ C) : ℤ), ?_⟩
        simp [key, P15X.axis,h]; ring
      · refine ⟨6 * (Fintype.card (V ⊕ C) : ℤ), ?_⟩
        simp [key, P15X.axis,h]; ring
    · exact ⟨0,by simp [key,P15X.axis,h]⟩
  · exact ⟨0,by simp [key]⟩
  · cases b
    · exact ⟨0,by simp [key]⟩
    · simp only [key,matrix,incidence]
      split
      · have hp : 0 < (Fintype.card (V ⊕ C) : ℝ) := by
          exact_mod_cast (Fintype.card_pos (α := V ⊕ C))
        exact ⟨1,by unfold scale; push_cast; field_simp⟩
      · exact ⟨0,by norm_num⟩

omit [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] [Nonempty (V ⊕ C)] in
theorem value_denominator (r : Token V C) :
    ∃ z : ℤ, original r * 20 = (z : ℝ) := by
  rcases r with (⟨k, (⟨b,a⟩ | u)⟩ | ⟨i, b⟩)
  · exact ⟨10, by norm_num [original]⟩
  · by_cases h : u = 0
    · exact ⟨20, by norm_num [original,h]⟩
    · exact ⟨0, by norm_num [original,h]⟩
  · exact ⟨3, by norm_num [original]⟩

theorem yes (q : C → Clause V) (h : Sat q) :
    ∃ f : Token V C → ℝ × ℝ, allowed f ∧ ∀ y, acceptable (matrix q) f y := by
  obtain ⟨σ,hs,hf⟩ := incidence_yes (supports_size q) (sat_to_sol q h)
  refine ⟨words (expanded σ), words_allowed _ (expanded_binary σ hs), fun y => ?_⟩
  exact (acceptable_iff _ _ _).mpr (hf y)

/-- The strict inverse-polynomial gap in the original error metric.
Here α = 1/(12d) for d = number of variables plus number of clauses
and N is the actual number of tokens, 24d + 2. -/
theorem no (q : C → Clause V) (h : ¬ Sat q)
    (f : Token V C → ℝ × ℝ) (hf : allowed f) :
    let α := scale (V ⊕ C)
    let N : ℝ := Fintype.card (Token V C)
    ∃ y : V ⊕ C → ℝ, (∑ j, (y j)^2) ≤ 1 ∧
      (7/20 + α^2/(256*N) <
        |output (matrix q) y (fun r => (f r).1) - output (matrix q) y original| ∨
       7/20 + α^2/(256*N) <
        |output (matrix q) y (fun r => (f r).2) - output (matrix q) y original|) := by
  obtain ⟨s,hs,rfl⟩ := allowed_words f hf
  obtain ⟨y,ht,he⟩ := incidence_no (supports_size q) (mt (sol_to_sat q) h) (grouped_binary _ hs)
  refine ⟨y, ht.trans ?_, ?_⟩
  · obtain ⟨ha,hb,_⟩ := scale_spec (V ⊕ C)
    nlinarith [mul_le_mul_of_nonneg_right hb ha.le]
  · rw [output_plus, output_minus, ← count_eq]
    rw [output_original]
    exact he

#print axioms length_eq
#print axioms keys_bounded
#print axioms key_denominator
#print axioms value_denominator
#print axioms yes
#print axioms no
end P15G.Clauses
