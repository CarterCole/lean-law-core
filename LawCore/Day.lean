/-!
# Calendar days

Law changes, and a case is governed by the text in force on some date. A
`Day` is a calendar day the kernel can compute with: `date 2015 9 1` reduces
by `decide`, and so do differences, order and weekdays.

Days are numbered from 1 March of year 0 in the proleptic Gregorian
calendar (H. Hinnant's days-from-civil), so every date a statute or case
names is one.
-/

namespace LawCore

structure Day where
  n : Nat
  deriving DecidableEq, Inhabited

instance : LE Day := ⟨fun a b => a.n ≤ b.n⟩
instance : LT Day := ⟨fun a b => a.n < b.n⟩
instance (a b : Day) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.n ≤ b.n))
instance (a b : Day) : Decidable (a < b) := inferInstanceAs (Decidable (a.n < b.n))

/-- The day `y`-`m`-`d`. -/
def date (y m d : Nat) : Day :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  ⟨era * 146097 + doe⟩

/-- Year, month and day (the inverse of `date`). -/
def Day.ymd (x : Day) : Nat × Nat × Nat :=
  let z := x.n
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  (y, m, d)

/-- Day of the week, Monday `0` to Sunday `6`. -/
def Day.weekday (x : Day) : Nat := (x.n + 2) % 7

/-- `k` days later. -/
def Day.addDays (x : Day) (k : Nat) : Day := ⟨x.n + k⟩

/-- Days from `a` to `b` (zero if `b` is not later). -/
def Day.daysUntil (a b : Day) : Nat := b.n - a.n

instance : Repr Day where
  reprPrec x _ := let (y, m, d) := x.ymd; s!"date {y} {m} {d}"

example : (date 2000 1 1).weekday = 5 := by decide    -- a Saturday
example : (date 2026 12 11).weekday = 4 := by decide  -- a Friday
example : (date 2024 2 29).ymd = (2024, 2, 29) := by decide
example : (date 1900 3 1).ymd = (1900, 3, 1) := by decide
example : (date 2015 9 1).daysUntil (date 2016 9 1) = 366 := by decide

/-- A period a version of a rule is in force: from `since`, and until (not
including) `until?` if it has ended. -/
structure InForce where
  since : Day
  until? : Option Day := none
  deriving DecidableEq, Repr

def InForce.on (p : InForce) (d : Day) : Bool :=
  decide (p.since ≤ d) && match p.until? with
    | none => true
    | some e => decide (d < e)

end LawCore
