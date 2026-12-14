import Mathlib

namespace BinaryPMMS

abbrev Literal (α : Type) := α × Bool

def Sat {α : Type} (truth : α → Bool) : List (Literal α) → Prop
  | [] => False
  | literal :: rest => truth literal.1 = literal.2 ∨ Sat truth rest

theorem sat_of_literal {α : Type} {truth : α → Bool} {clause : List (Literal α)}
    {literal : Literal α}
    (hm : literal ∈ clause) (hl : truth literal.1 = literal.2) : Sat truth clause := by
  induction clause with
  | nil => simp at hm
  | cons head tail ih =>
      rcases List.mem_cons.mp hm with rfl | h
      · exact Or.inl hl
      · exact Or.inr (ih h)

theorem strip {α : Type} {truth : α → Bool} {literal : Literal α} {tail : List (Literal α)}
    (known : truth literal.1 = !literal.2) (good : Sat truth (literal :: tail)) :
    Sat truth tail := by
  apply good.resolve_left
  obtain ⟨atom, value⟩ := literal
  cases value <;> simp_all

theorem force {α : Type} {truth : α → Bool} {literal : Literal α} {tail : List (Literal α)}
    (cancel : ¬Sat truth tail) (good : Sat truth (literal :: tail)) : truth literal.1 = literal.2 :=
  good.resolve_right cancel

theorem stripKnown {α : Type} {truth : α → Bool} {atom : α} {polarity : Bool}
    {tail : List (Literal α)} (good : Sat truth ((atom, polarity) :: tail))
    (known : truth atom = !polarity) : Sat truth tail :=
  strip known good

theorem forceHead {α : Type} {truth : α → Bool} {atom : α} {polarity : Bool}
    {tail : List (Literal α)} (good : Sat truth ((atom, polarity) :: tail))
    (cancel : ¬Sat truth tail) : truth atom = polarity :=
  force cancel good

theorem inconsistent {value : Bool} (positive : value = true) (negative : value = false) : False :=
  Bool.noConfusion (positive.symm.trans negative)

theorem contradict_pos {value : Bool} (falseOfTrue : value = true → False) : value = false := by
  cases value <;> simp_all

theorem contradict_neg {value : Bool} (falseOfFalse : value = false → False) : value = true := by
  cases value <;> simp_all

end BinaryPMMS
