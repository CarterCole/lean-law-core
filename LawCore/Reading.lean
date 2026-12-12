import LawCore.CaseLaw
import LawCore.Verdict

/-!
# Readings: open terms as explicit parameters

Some words a statute does not define and a court has not fixed:
"reasonable", "habitation", "for the purpose of". A formalization that
silently picks one meaning can prove a wrong result with a clean proof. The
Lean Law Map's commentary puts it this way: a proof "can certify a wrong
reading".

The remedy used by `franklinbaldo/leandro` and `MaCeeeee/konflikt-lesarten`,
and in Lexifina's `Logic.Kernel.Reading`, is to make the open word a
*parameter*: write the rule as a function of the reading, list the readings
a court could adopt, and prove results for all of them.

* `OpenTerm R V`: the words, the provisions they occur in, and the named
  candidate readings, each a value of type `V` (a threshold, a predicate on
  facts, a choice between two grades).
* `OpenTerm.robust t f`: the result `f` is the same under every reading.
  Such a result does not depend on the open question and can be stated as
  law.
* `Divergence`: two readings that give different results. The result then
  depends on how a court answers, and the honest answer is `unknown`.
* `OpenTerm.verdict t p`: `yes` if `p` holds under every reading, `no` if
  under none, `unknown` otherwise.

`OpenTerm.toQuestion` turns the term into the `OpenQuestion` of
`LawCore.CaseLaw`, so a court's `Ruling` can later close it.
-/

namespace LawCore

/-- Words a provision uses without fixing their meaning, with the readings
a court could adopt. -/
structure OpenTerm (R V : Type) where
  sections : List R
  /-- The open words, quoted exactly. -/
  words : String
  /-- Named readings. The first is the one the definitions assume. -/
  readings : List (String × V)
  nonempty : readings ≠ []

namespace OpenTerm

variable {R V β : Type}

/-- The reading the definitions assume. -/
def assumed (t : OpenTerm R V) : String × V :=
  match t.readings, t.nonempty with
  | r :: _, _ => r

/-- The same result under every reading. -/
def robust [BEq β] (t : OpenTerm R V) (f : V → β) : Bool :=
  t.readings.all fun r => f r.2 == f t.assumed.2

theorem robust_sound [BEq β] [LawfulBEq β] {t : OpenTerm R V} {f : V → β}
    (h : t.robust f = true) : ∀ r ∈ t.readings, f r.2 = f t.assumed.2 := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  exact eq_of_beq this

/-- Whether `p` holds, given that the reading is open. -/
def verdict (t : OpenTerm R V) (p : V → Bool) : Verdict :=
  if t.readings.all (fun r => p r.2) then .yes
  else if t.readings.all (fun r => !p r.2) then .no
  else .unknown

theorem verdict_yes {t : OpenTerm R V} {p : V → Bool} (h : t.verdict p = .yes) :
    ∀ r ∈ t.readings, p r.2 = true := by
  unfold verdict at h
  split at h
  · rename_i hall; exact fun r hr => List.all_eq_true.mp hall r hr
  · split at h <;> exact Verdict.noConfusion h

theorem verdict_no {t : OpenTerm R V} {p : V → Bool} (h : t.verdict p = .no) :
    ∀ r ∈ t.readings, p r.2 = false := by
  unfold verdict at h
  split at h
  · exact Verdict.noConfusion h
  · split at h
    · rename_i _ hall
      intro r hr
      have := List.all_eq_true.mp hall r hr
      simpa using this
    · exact Verdict.noConfusion h

/-- The open question this term raises, assuming its first reading. -/
def toQuestion (t : OpenTerm R V) : OpenQuestion R where
  sections := t.sections
  question := s!"What does \"{t.words}\" mean here?"
  assumed := t.assumed.1

end OpenTerm

/-- Two readings of an open term that give different results: the result
depends on how a court answers. -/
structure Divergence {R V β : Type} (t : OpenTerm R V) (f : V → β) where
  first : String × V
  second : String × V
  mem₁ : first ∈ t.readings
  mem₂ : second ∈ t.readings
  differ : f first.2 ≠ f second.2

theorem Divergence.not_robust {R V β : Type} [BEq β] [LawfulBEq β] {t : OpenTerm R V}
    {f : V → β} (d : Divergence t f) : t.robust f = false := by
  cases h : t.robust f
  · rfl
  · have s := OpenTerm.robust_sound h
    exact absurd ((s _ d.mem₁).trans (s _ d.mem₂).symm) d.differ

end LawCore
