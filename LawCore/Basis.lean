/-!
# Basis: what each finding rests on, proved apart from read

The Lean Law Map's technique "proved-vs-read" keeps two kinds of claim
apart. The kernel proves facts about the encoded data; it does not prove
that the data says what the statute says, or that a reading is the one a
court would adopt. A finding that rests on a reading is still worth
reporting, but it must say so.

`Basis` is the vocabulary. It follows `franklinbaldo/leandro`'s
`PremiseKind`, which classifies every material premise, plus two kinds of
mechanical result:

* `kernel`: proved by the Lean kernel from the definitions (`rfl`,
  `decide`, a written proof). Nothing else is trusted.
* `compiled`: evaluated by compiled code (`native_decide`, `#eval`,
  `#guard`). Trusts the compiler as well. Lexifina and Austria forbid
  `native_decide` for this reason; Japan uses it. Recording which was used
  lets a reader decide.
* `text`: the official text, quoted exactly and checked against the source
  by a tool.
* `reading`: a person's or a model's reading of the text: what a word
  means, which of two provisions governs.
* `precedent`: what a court held.
* `fact`: a fact of the case or the record, including institutional facts.
* `assumption`: a working assumption with no source yet.

`Stability` is leandro's word for how settled the project thinks a premise
is; it is not the binding force of the source.

Bommarito's ladder (the Lean Law Map's "level"): L1 structure and
references, L2 typed quantities and dates, L3 executable rules, L4 judgment
and legal weight. L4 is never `kernel`; `Finding.level` records which rung
a finding is on so a report can count them.
-/

namespace LawCore

inductive Basis where
  | kernel
  | compiled
  | text
  | reading
  | precedent
  | fact
  | assumption
  deriving DecidableEq, Repr, Inhabited

namespace Basis

/-- Proved: rests on nothing a reader must take on trust except Lean. -/
def proved : Basis → Bool
  | .kernel => true
  | _ => false

/-- Mechanical: computed from the data, whether by the kernel or the compiler. -/
def mechanical : Basis → Bool
  | .kernel | .compiled => true
  | _ => false

theorem mechanical_of_proved {b : Basis} (h : b.proved = true) : b.mechanical = true := by
  cases b <;> simp_all [proved, mechanical]

end Basis

/-- How settled the project holds a premise to be. -/
inductive Stability where
  | stable
  | contested
  | experimental
  | deprecated
  deriving DecidableEq, Repr, Inhabited

/-- Bommarito's ladder of formalization. -/
inductive Level where
  /-- The source text. -/
  | l0
  /-- Outline and cross-references. -/
  | l1
  /-- Typed quantities, dates and definitions. -/
  | l2
  /-- Executable rules and checks on them. -/
  | l3
  /-- Judgment and legal weight: not checkable. -/
  | l4
  deriving DecidableEq, Repr, Inhabited

def Level.rung : Level → Nat
  | .l0 => 0 | .l1 => 1 | .l2 => 2 | .l3 => 3 | .l4 => 4

/-- A claim a project reports, with what it rests on. `R` is the corpus's
type of references. -/
structure Finding (R : Type) where
  id : String
  claim : String
  basis : Basis
  level : Level
  stability : Stability := .stable
  cites : List R := []
  /-- For `text`, `reading` and `precedent`: the words relied on, copied exactly. -/
  quote : String := ""
  /-- The Lean declaration that proves or computes it, for `kernel` and `compiled`. -/
  decl : String := ""

namespace Finding

variable {R : Type}

/-- Proved findings first, everything else after: the two lists a report prints separately. -/
def split (fs : List (Finding R)) : List (Finding R) × List (Finding R) :=
  fs.partition (·.basis.proved)

/-- A proved finding at L4 is a mistake in the report: judgment is not proved. -/
def wellFormed (f : Finding R) : Bool :=
  !(f.basis.proved && f.level == .l4) &&
  (f.basis.mechanical || f.basis == .fact || f.basis == .assumption || f.quote != "") &&
  (!f.basis.mechanical || f.decl != "")

theorem split_fst {fs : List (Finding R)} {f : Finding R} (h : f ∈ (split fs).1) :
    f.basis.proved = true := by
  simp only [split, List.partition_eq_filter_filter, List.mem_filter] at h
  exact h.2

theorem split_snd {fs : List (Finding R)} {f : Finding R} (h : f ∈ (split fs).2) :
    f.basis.proved = false := by
  simp only [split, List.partition_eq_filter_filter, List.mem_filter] at h
  simpa using h.2

/-- The highest rung reached by a proved finding: the level a project can claim. -/
def provedLevel (fs : List (Finding R)) : Nat :=
  ((split fs).1.map (·.level.rung)).foldl Nat.max 0

end Finding

end LawCore
