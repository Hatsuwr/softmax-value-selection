module

public import P15G.Incidence

@[expose] public section

/-! Boolean clauses with three distinct variables. -/
noncomputable section
namespace P15G.Clauses
open Finset P15X

variable {V C : Type*}

structure Clause (V : Type*) where
  a : V × Bool
  b : V × Bool
  c : V × Bool
  ab : a.1 ≠ b.1
  ac : a.1 ≠ c.1
  bc : b.1 ≠ c.1

def Good (B : V → Bool) (q : Clause V) : Prop :=
  B q.a.1 = q.a.2 ∨ B q.b.1 = q.b.2 ∨ B q.c.1 = q.c.2

def Sat (q : C → Clause V) : Prop := ∃ B, ∀ l, Good B (q l)

/-- Two literal signs per variable, one reference, two witnesses per clause. -/
abbrev Item (V C : Type*) := (V × Bool) ⊕ Option (C × Bool)

def lit (u : V × Bool) : Item V C := Sum.inl u
def refSign : Item V C := Sum.inr none
def aux (l : C) (b : Bool) : Item V C := Sum.inr (some (l,b))

variable [DecidableEq V] [DecidableEq C]

def supports (q : C → Clause V) : V ⊕ C → Finset (Item V C)
  | .inl v => {lit (v,true), lit (v,false)}
  | .inr l => {lit (q l).a, lit (q l).b, lit (q l).c, refSign, aux l true, aux l false}

theorem supports_size (q : C → Clause V) (j : V ⊕ C) :
    (supports q j).card ≤ 6 := by
  cases j with
  | inl v => simp [supports, lit]
  | inr l =>
    have ab : (q l).a ≠ (q l).b := fun h => (q l).ab (congrArg Prod.fst h)
    have ac : (q l).a ≠ (q l).c := fun h => (q l).ac (congrArg Prod.fst h)
    have bc : (q l).b ≠ (q l).c := fun h => (q l).bc (congrArg Prod.fst h)
    simp [supports,lit,refSign,aux,ab,ac,bc]

theorem var_sum (q : C → Clause V) (v : V) (ξ : Item V C → ℝ) :
    (∑ i ∈ supports q (.inl v), ξ i) = ξ (lit (v,true)) + ξ (lit (v,false)) := by
  simp [supports, lit]

theorem clause_sum (q : C → Clause V) (l : C) (ξ : Item V C → ℝ) :
    (∑ i ∈ supports q (.inr l), ξ i) = ξ (lit (q l).a) + (ξ (lit (q l).b) +
     (ξ (lit (q l).c) + (ξ refSign + (ξ (aux l true) + ξ (aux l false))))) := by
  have ab : (q l).a ≠ (q l).b := fun h => (q l).ab (congrArg Prod.fst h)
  have ac : (q l).a ≠ (q l).c := fun h => (q l).ac (congrArg Prod.fst h)
  have bc : (q l).b ≠ (q l).c := fun h => (q l).bc (congrArg Prod.fst h)
  simp [supports,lit,refSign,aux,ab,ac,bc]

def sign (B : V → Bool) (u : V × Bool) : ℝ :=
  if B u.1 = u.2 then -1 else 1

def completion (B : V → Bool) (q : Clause V) (b : Bool) : ℝ :=
  let w := sign B q.a + sign B q.b + sign B q.c + 1
  if w = 0 then (if b then 1 else -1)
  else if w > 0 then -1 else 1

def assign (q : C → Clause V) (B : V → Bool) : Item V C → ℝ
  | .inl u => sign B u
  | .inr none => 1
  | .inr (some (l,b)) => completion B (q l) b

omit [DecidableEq V] [DecidableEq C] in
theorem assign_sign (q : C → Clause V) (B : V → Bool) (i : Item V C) :
    |assign q B i| = 1 := by
  rcases i with u | (_ | ⟨l,b⟩)
  · simp [assign,sign]; split <;> simp
  · simp [assign]
  · simp [assign,completion]; split <;> split <;> simp

omit [DecidableEq V] in
theorem complete (B : V → Bool) (q : Clause V) (h : Good B q) :
    sign B q.a + (sign B q.b +
      (sign B q.c + (1 + (completion B q true + completion B q false)))) = 0 := by
  unfold Good at h
  by_cases ha : B q.a.1 = q.a.2 <;> by_cases hb : B q.b.1 = q.b.2 <;>
    by_cases hc : B q.c.1 = q.c.2 <;> norm_num [sign,completion,ha,hb,hc]
  simp [ha,hb,hc] at h

theorem sat_to_sol (q : C → Clause V) (h : Sat q) : Solvable (supports q) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨assign q B, assign_sign q B, ?_⟩
  intro j
  cases j with
  | inl v =>
    rw [var_sum]
    cases he : B v <;> simp [assign,lit,sign,he]
  | inr l =>
    rw [clause_sum]
    exact complete B (q l) (hB l)

def read (ξ : Item V C → ℝ) (v : V) : Bool :=
  decide (ξ (lit (v,true)) ≠ ξ refSign)

omit [DecidableEq V] [DecidableEq C] in
theorem false_lit (ξ : Item V C → ℝ) (hs : ∀ i, |ξ i| = 1)
    (hv : ∀ v, ξ (lit (v,true)) + ξ (lit (v,false)) = 0)
    (u : V × Bool) (hf : read ξ u.1 ≠ u.2) : ξ (lit u) = ξ refSign := by
  rcases u with ⟨v, _ | _⟩
  · simp [read] at hf
    have hz : ∀ i, ξ i = 1 ∨ ξ i = -1 := by
      intro i
      rcases le_total 0 (ξ i) with ho | ho
      · left; simpa [abs_of_nonneg ho] using hs i
      · right
        have hu := hs i
        rw [abs_of_nonpos ho] at hu
        linarith
    rcases hz (lit (v,true)) with hu | hu <;> rcases hz refSign with hr | hr <;>
      first | exact absurd (hu.trans hr.symm) hf | linarith [hv v]
  · simpa [read] using hf

theorem sol_to_sat (q : C → Clause V) (h : Solvable (supports q)) : Sat q := by
  obtain ⟨ξ,hs,he⟩ := h
  have hv : ∀ v, ξ (lit (v,true)) + ξ (lit (v,false)) = 0 :=
    fun v => (var_sum q v ξ).symm.trans (he (.inl v))
  refine ⟨read ξ, ?_⟩
  intro l
  by_contra hf
  have ha := false_lit ξ hs hv (q l).a (fun h => hf (Or.inl h))
  have hb := false_lit ξ hs hv (q l).b (fun h => hf (Or.inr (Or.inl h)))
  have hc := false_lit ξ hs hv (q l).c (fun h => hf (Or.inr (Or.inr h)))
  have hall := he (.inr l)
  rw [clause_sum,ha,hb,hc] at hall
  have hu := abs_add_le (ξ (aux l true)) (ξ (aux l false))
  rw [hs,hs, show ξ (aux l true) + ξ (aux l false) = -(4*ξ refSign) by linarith,
    abs_neg,abs_mul,hs] at hu
  norm_num at hu

theorem sat_iff_sol (q : C → Clause V) : Sat q ↔ Solvable (supports q) :=
  ⟨sat_to_sol q, sol_to_sat q⟩

#print axioms sat_iff_sol
end P15G.Clauses
