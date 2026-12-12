/-!
# Calculators: properties for every input, and checks against another implementation

A rule that computes an amount (a fee, a fine, a tax, a benefit, a
deadline) is tested by examples in most codebases. Lean can do better and
prove a property for *every* input. The Lean Law Map's technique
"calc-properties" covers this; `ValentinStrach/eu-law-lean` proves
compensation is monotone in distance, and `dtsbourg/fr-law-formal` finds
gaps at thresholds.

* `Monotone f`: more in, never less out (a fine that grows with the amount
  stolen). `monotone_of_step` proves it from one step at a time.
* `Cliff f`: a certificate that one more unit in gives less out: the
  "benefit cliff" where earning a dollar more loses more than a dollar.
* `NetMonotone tax`: income after a tax never falls when income rises, so
  the marginal rate never exceeds 100%.
* `StepBounded f k`: one more unit in changes the output by at most `k`.
* `agreeUpTo f g n`: the differential check, "checked against an
  independent implementation" in the map's terms. Run the model and an
  official calculator on the same inputs; `agreeUpTo_sound` turns a
  passing run into a theorem for those inputs.

Amounts are `Nat` (cents, days) so that `decide` can check bounded ranges.
-/

namespace LawCore.Calc

/-- More in, never less out. -/
def Monotone (f : Nat → Nat) : Prop := ∀ x y, x ≤ y → f x ≤ f y

/-- More in, never more out. -/
def Antitone (f : Nat → Nat) : Prop := ∀ x y, x ≤ y → f y ≤ f x

/-- It is enough to check one step at a time. -/
theorem monotone_of_step {f : Nat → Nat} (h : ∀ x, f x ≤ f (x + 1)) : Monotone f := by
  intro x y hxy
  induction hxy with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h _)

theorem antitone_of_step {f : Nat → Nat} (h : ∀ x, f (x + 1) ≤ f x) : Antitone f := by
  intro x y hxy
  induction hxy with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (h _) ih

/-- A step where one more unit in gives less out. -/
structure Cliff (f : Nat → Nat) where
  at_ : Nat
  drop : f (at_ + 1) < f at_

theorem Cliff.not_monotone {f : Nat → Nat} (c : Cliff f) : ¬ Monotone f :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le c.drop (h _ _ (Nat.le_succ _)))

/-- One more unit in changes the output by at most `k`. -/
def StepBounded (f : Nat → Nat) (k : Nat) : Prop :=
  ∀ x, f (x + 1) ≤ f x + k ∧ f x ≤ f (x + 1) + k

/-- Income left after a tax never falls when income rises. The tax may not
exceed the income, so `x - tax x` is plain subtraction. -/
def NetMonotone (tax : Nat → Nat) : Prop :=
  (∀ x, tax x ≤ x) ∧ Monotone (fun x => x - tax x)

/-- If the tax grows by at most one per unit of income, income after tax never falls. -/
theorem netMonotone_of_step {tax : Nat → Nat} (hle : ∀ x, tax x ≤ x)
    (h : ∀ x, tax (x + 1) ≤ tax x + 1) : NetMonotone tax := by
  refine ⟨hle, monotone_of_step fun x => ?_⟩
  have := h x
  have := hle x
  have := hle (x + 1)
  omega

/-- A checked range: `f` is monotone on `0 … n`. Decidable, so `decide`
checks it for a fixed `n`. -/
def monotoneUpTo (f : Nat → Nat) (n : Nat) : Bool :=
  (List.range n).all fun x => decide (f x ≤ f (x + 1))

theorem monotoneUpTo_sound {f : Nat → Nat} {n : Nat} (h : monotoneUpTo f n = true) :
    ∀ x, x < n → f x ≤ f (x + 1) := by
  intro x hx
  have := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa using this

/-- The first step below `n` where `f` drops, if any: a counterexample finder. -/
def findCliff (f : Nat → Nat) (n : Nat) : Option Nat :=
  (List.range n).find? fun x => decide (f (x + 1) < f x)

theorem findCliff_sound {f : Nat → Nat} {n x : Nat} (h : findCliff f n = some x) :
    f (x + 1) < f x := by
  have := List.find?_some h
  simpa using this

/-- Turn a found step into a certificate. -/
def Cliff.ofFind {f : Nat → Nat} {n x : Nat} (h : findCliff f n = some x) : Cliff f :=
  ⟨x, findCliff_sound h⟩

/-! ## Differential checks -/

/-- `f` and `g` agree on every input in `inputs`. `g` is an independent
implementation: an official calculator's output table, PolicyEngine, a
schedule published by an agency. -/
def agreeOn {α β : Type} [DecidableEq β] (f g : α → β) (inputs : List α) : Bool :=
  inputs.all fun x => decide (f x = g x)

theorem agreeOn_sound {α β : Type} [DecidableEq β] {f g : α → β} {inputs : List α}
    (h : agreeOn f g inputs = true) : ∀ x ∈ inputs, f x = g x := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-- Agreement on `0 … n-1`. -/
def agreeUpTo {β : Type} [DecidableEq β] (f g : Nat → β) (n : Nat) : Bool :=
  agreeOn f g (List.range n)

theorem agreeUpTo_sound {β : Type} [DecidableEq β] {f g : Nat → β} {n : Nat}
    (h : agreeUpTo f g n = true) : ∀ x, x < n → f x = g x :=
  fun x hx => agreeOn_sound h x (List.mem_range.mpr hx)

/-- A published table of expected outputs: the form an official calculator's
results take once saved. Each row is an input and the output the
calculator gave. -/
structure Oracle (α β : Type) where
  /-- Where the table came from (agency, URL, date fetched). -/
  source : String
  rows : List (α × β)

/-- Every row of the oracle matches the model. -/
def Oracle.passes {α β : Type} [DecidableEq β] (o : Oracle α β) (f : α → β) : Bool :=
  o.rows.all fun r => decide (f r.1 = r.2)

theorem Oracle.passes_sound {α β : Type} [DecidableEq β] {o : Oracle α β} {f : α → β}
    (h : o.passes f = true) : ∀ r ∈ o.rows, f r.1 = r.2 := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa using this

end LawCore.Calc
