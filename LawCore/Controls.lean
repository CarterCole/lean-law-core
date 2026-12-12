import LawCore.Default
import LawCore.Reading
import LawCore.Calc
import LawCore.Basis
import LawCore.Interop

/-!
# Controls: each check finds the fault it is for, and passes the repair

A check that never fails proves nothing. For each check added with
`Default`, `Reading`, `Calc` and `Basis`, this file plants the fault it is
meant to find and shows the check finds it, then repairs the fault and
shows the check passes. These are *negative controls* (the Wales project
calls them false claims the kernel must reject; Lexifina's
`Logic/Controls.lean` does the same for its fault theorems).

Every example here is decided by the kernel (`decide` or `rfl`); none uses
`native_decide`.
-/

namespace LawCore.Controls

open LawCore.Calc

/-! ## Defaults: two exceptions that both apply are a conflict -/

/-- A fee of 50, with two exceptions that overlap above 20: the drafter
wrote them as siblings, so on an amount of 25 the text gives two answers. -/
def overlapping : Default Nat Nat :=
  .mk "fee" [Default.base "fee(b)" (· ≥ 10) (fun _ => 30),
             Default.base "fee(c)" (· ≥ 20) (fun _ => 0)]
    (fun _ => true) (fun _ => 50)

example : overlapping.eval 5 = .value 50 "fee" := by decide
example : overlapping.eval 12 = .value 30 "fee(b)" := by decide
/-- The fault is found. -/
example : overlapping.eval 25 = .conflict "fee(b)" "fee(c)" := by decide

def overlappingConflict : Default.Conflict overlapping (fun _ => True) :=
  ⟨25, trivial, "fee(b)", "fee(c)", by decide⟩

example : ¬ overlapping.ConflictFree (fun _ => True) := overlappingConflict.not_free

/-- The repair: (c) is written as an exception to (b), as the statute means it. -/
def nested : Default Nat Nat :=
  .mk "fee" [.mk "fee(b)" [Default.base "fee(c)" (· ≥ 20) (fun _ => 0)] (· ≥ 10) (fun _ => 30)]
    (fun _ => true) (fun _ => 50)

example : nested.eval 25 = .value 0 "fee(c)" := by decide
/-- The repair passes on every amount up to 100. -/
example : (List.range 100).all (fun x => !(nested.eval x).isConflict) = true := by decide

/-! ## Readings: a result that turns on an open word is not robust -/

/-- "Substantial" damage: is the threshold 500 or 1000? -/
def substantial : OpenTerm String Nat where
  sections := ["§ X(a)"]
  words := "substantial damage"
  readings := [("narrow", 1000), ("broad", 500)]
  nonempty := by decide

/-- 1200 is substantial on every reading. -/
example : substantial.verdict (fun t => decide (1200 ≥ t)) = .yes := by decide
/-- 300 is substantial on none. -/
example : substantial.verdict (fun t => decide (300 ≥ t)) = .no := by decide
/-- 700 depends on the reading: the honest answer is unknown. -/
example : substantial.verdict (fun t => decide (700 ≥ t)) = .unknown := by decide

def divergence700 : Divergence substantial (fun t => decide (700 ≥ t)) :=
  ⟨("narrow", 1000), ("broad", 500), by decide, by decide, by decide⟩

example : substantial.robust (fun t => decide (700 ≥ t)) = false := divergence700.not_robust

/-! ## Calculators: a cliff is found, a smooth schedule passes -/

/-- A benefit of 30 that stops dead at an income of 100. -/
def cliffBenefit (income : Nat) : Nat := if income < 100 then 30 else 0

/-- Income plus benefit: the total a household keeps. -/
def cliffTotal (income : Nat) : Nat := income + cliffBenefit income

/-- The fault is found: at 99 one more unit of income loses 30 of benefit. -/
example : findCliff cliffTotal 150 = some 99 := by decide

example : ¬ Monotone cliffTotal :=
  (Cliff.ofFind (f := cliffTotal) (n := 150) (x := 99) (by decide)).not_monotone

/-- The repair: the benefit phases out one for two between 100 and 160. -/
def phasedBenefit (income : Nat) : Nat := 30 - (income - 100) / 2

def phasedTotal (income : Nat) : Nat := income + phasedBenefit income

/-- The repair passes, for every income, not just a range. -/
theorem phasedTotal_monotone : Monotone phasedTotal := by
  apply monotone_of_step
  intro x
  simp only [phasedTotal, phasedBenefit]
  omega

/-- A tax of one-third, rounded down, never takes more than a dollar of a dollar. -/
theorem third_netMonotone : NetMonotone (fun x => x / 3) :=
  netMonotone_of_step (fun x => Nat.div_le_self x 3) (fun x => by omega)

/-- A differential check: the model against a table an agency published. -/
def published : Oracle Nat Nat :=
  ⟨"control: invented table", [(0, 30), (99, 30), (100, 30), (120, 20), (160, 0)]⟩

example : published.passes phasedBenefit = true := by decide
/-- The cliff model fails the same table. -/
example : published.passes cliffBenefit = false := by decide

/-! ## Basis: judgment is never reported as proved -/

def badFinding : Finding String :=
  { id := "x", claim := "a court would hold the fee unreasonable", basis := .kernel, level := .l4,
    decl := "Foo.bar" }

def goodFinding : Finding String :=
  { id := "x", claim := "a court would hold the fee unreasonable", basis := .reading, level := .l4,
    quote := "a reasonable fee" }

example : badFinding.wellFormed = false := by decide
example : goodFinding.wellFormed = true := by decide

/-! ## Deontic types: false claims are rejected -/

/-- Permission and exemption together do not clash: the act is optional. -/
example : ¬ Force.may.Clash .mayNot := by decide
/-- A duty and an exemption do. -/
example : Force.must.Clash .mayNot := by decide
/-- A weak and a strong permission are one class in `LawCore`. -/
example : Interop.Deontic.toForce (.Pw, true) = Interop.Deontic.toForce (.Ps, true) := rfl
/-- An obligation and a permission are not. -/
example : Interop.Deontic.toForce (.O, true) ≠ Interop.Deontic.toForce (.P, true) := by decide

end LawCore.Controls
