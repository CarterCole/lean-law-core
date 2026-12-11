/-!
# Quantities: money and exact amounts

Statutes state amounts exactly and rarely state a rounding rule, so nothing
here rounds.

* `Cents`: money as a whole number of cents, so "$100 or more" and "less
  than $100" meet exactly (Texas).
* `Amount`: an exact rational as numerator and denominator, for rates and
  computed amounts (Canada's tax formulas). Lean core has no arithmetic on
  its own rational type, hence the pair.
-/

namespace LawCore

/-- Money in cents: `$100` is `100_00`. -/
abbrev Cents := Nat

/-- Whole dollars as cents. -/
def usd (dollars : Nat) : Cents := dollars * 100

/-- An exact rational amount, `num / den`. `den` should not be zero;
`Amount.ok` checks it. -/
structure Amount where
  num : Int
  den : Nat := 1
  deriving DecidableEq, Repr, Inhabited

namespace Amount

def ok (a : Amount) : Bool := a.den != 0
def ofInt (n : Int) : Amount := ⟨n, 1⟩
def ofCents (c : Cents) : Amount := ⟨c, 100⟩

/-- Equal as rationals (`1/2` and `2/4` are equal). -/
def eq (a b : Amount) : Bool := a.num * b.den == b.num * a.den
def le (a b : Amount) : Bool := a.num * b.den ≤ b.num * a.den
def add (a b : Amount) : Amount := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def sub (a b : Amount) : Amount := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def mul (a b : Amount) : Amount := ⟨a.num * b.num, a.den * b.den⟩
def min (a b : Amount) : Amount := if a.le b then a else b
def max (a b : Amount) : Amount := if a.le b then b else a
/-- The part of `a` over `b`, or zero ("the amount by which A exceeds B"). -/
def excess (a b : Amount) : Amount := max (ofInt 0) (sub a b)

instance : Add Amount := ⟨add⟩
instance : Sub Amount := ⟨sub⟩
instance : Mul Amount := ⟨mul⟩

example : (Amount.mk 1 2).eq ⟨2, 4⟩ = true := by decide
example : ((Amount.mk 1 2) + ⟨1, 3⟩).eq ⟨5, 6⟩ = true := by decide
example : (excess (ofInt 3) (ofInt 5)).eq (ofInt 0) = true := by decide

end Amount

end LawCore
