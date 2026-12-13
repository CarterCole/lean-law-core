import LawCore.Day

/-!
# When a reference held

`Ref.ok` checks a citation against the corpus as read: the cited place
exists and is in force *in that data*. A corpus is read for one day, D. The
citing words came into force on another, earlier day, S. A citation that
fails on D may have held on S and broken later, when the target was
repealed; or it may have been broken when it was written.

`Held.of s t` compares S with `t`, the period the cited provision was
printed in the versions read (`none` if no version read prints it):

* `inForce`: in force on S and not ended. Not a fault.
* `endedAfter`: in force on S, ended later. The reference held from S to
  the day before the end, then broke.
* `endedOn`: ended on S itself.
* `endedBefore`: ended before S. The reference was broken when written.
* `startedAfter`: printed only from a day after S.
* `neverPrinted`: no version read prints it.

A period ends on the first day it is no longer in force, as
`InForce.until?` counts it. The kernel decides the case; that `t` and S are
what the official versions say is the data's claim, not the kernel's.

The case names and the two days follow the fault-row columns of VLRS
(https://github.com/checkablelaw/vlrs, core section 10.2): S is
`source_in_force_from`, the end is `target_ended_on`, the case is
`resolution_case`.
-/

namespace LawCore

inductive Held where
  | inForce | endedAfter | endedOn | endedBefore | startedAfter | neverPrinted
  deriving DecidableEq, Repr

/-- How the cited provision stood on `s`, the day the citing words came into force. -/
def Held.of (s : Day) : Option InForce → Held
  | none => .neverPrinted
  | some p =>
    if s < p.since then .startedAfter
    else match p.until? with
      | none => .inForce
      | some e => if s < e then .endedAfter else if e = s then .endedOn else .endedBefore

/-- The reference held when written and broke later. -/
def EndedAfter (s : Day) (t : Option InForce) : Prop := Held.of s t = .endedAfter
/-- The target ended on the day the citing words came into force. -/
def EndedOn (s : Day) (t : Option InForce) : Prop := Held.of s t = .endedOn
/-- The reference was broken when written. -/
def EndedBefore (s : Day) (t : Option InForce) : Prop := Held.of s t = .endedBefore
/-- No version read prints the target. -/
def NeverPrinted (s : Day) (t : Option InForce) : Prop := Held.of s t = .neverPrinted

instance (s : Day) (t : Option InForce) : Decidable (EndedAfter s t) := inferInstanceAs (Decidable (_ = _))
instance (s : Day) (t : Option InForce) : Decidable (EndedOn s t) := inferInstanceAs (Decidable (_ = _))
instance (s : Day) (t : Option InForce) : Decidable (EndedBefore s t) := inferInstanceAs (Decidable (_ = _))
instance (s : Day) (t : Option InForce) : Decidable (NeverPrinted s t) := inferInstanceAs (Decidable (_ = _))

/-- A reference that ended after S was in force on S and is not on the day its target ended. -/
theorem EndedAfter.sound {s : Day} {p : InForce} (h : EndedAfter s (some p)) :
    p.on s = true ∧ ∃ e, p.until? = some e ∧ s < e ∧ p.on e = false := by
  obtain ⟨a, u⟩ := p
  simp only [EndedAfter, Held.of] at h
  by_cases hs : s < a
  · simp [hs] at h
  · have h1 : a ≤ s := Nat.not_lt.mp hs
    simp only [hs, ite_false] at h
    cases u with
    | none => simp at h
    | some e =>
      by_cases hse : s < e
      · have he : ¬ e < e := Nat.lt_irrefl _
        exact ⟨by simp [InForce.on, h1, hse], e, rfl, hse, by simp [InForce.on, he]⟩
      · simp only [hse, ite_false] at h
        split at h <;> simp at h

/-- A reference that ended on or before S was not in force on S. -/
theorem EndedBefore.sound {s : Day} {p : InForce} (h : EndedBefore s (some p) ∨ EndedOn s (some p)) :
    p.on s = false := by
  obtain ⟨a, u⟩ := p
  simp only [EndedBefore, EndedOn, Held.of] at h
  by_cases hs : s < a
  · simp [hs] at h
  · simp only [hs, ite_false] at h
    cases u with
    | none => simp at h
    | some e =>
      by_cases hse : s < e
      · simp [hse] at h
      · simp [InForce.on, hse]

/-! ## Two references from published rechecks -/

namespace Held.Examples

/-- Canada, Budget Implementation Act, 2022, No. 1 (B-9.8595): section 435
cites section 434. Section 435 is in force from 23 June 2022. Section 434
is printed from 23 June 2022 and, from 22 January 2024, is the placeholder
"[Repealed, 2023, c. 29, s. 19]". -/
def s434 : InForce := { since := date 2022 6 23, until? := some (date 2024 1 22) }

example : EndedAfter (date 2022 6 23) (some s434) := by decide
/-- It held to 21 January 2024 and not on 22 January. -/
example : s434.on (date 2024 1 21) = true ∧ s434.on (date 2024 1 22) = false := by decide
/-- Read on 11 December 2026, the corpus finds section 434 not in force: the check on D alone
calls the reference broken, though it held for a year and a half. -/
example : s434.on (date 2026 12 11) = false := by decide
example : ¬ EndedBefore (date 2022 6 23) (some s434) := by decide

/-- Switzerland, Jagdverordnung (SR 922.01): Art. 10a let. f, in force with
these words from 1 February 2025, cites Art. 4bis. Art. 4bis is printed in
the first version Fedlex holds, of 1 March 2018, and is repealed from
1 December 2023. -/
def art4bis : InForce := { since := date 2018 3 1, until? := some (date 2023 12 1) }

example : EndedBefore (date 2025 2 1) (some art4bis) := by decide
example : ¬ EndedAfter (date 2025 2 1) (some art4bis) := by decide

/-- A citing date on the day of the repeal is its own case. -/
example : EndedOn (date 2023 12 1) (some art4bis) := by decide
example : NeverPrinted (date 2025 2 1) none := by decide

end Held.Examples

end LawCore
