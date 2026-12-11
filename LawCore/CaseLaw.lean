/-!
# Case law: questions the text leaves open, and the courts' answers

From `texas-law-lean`'s `TxLaw.Rules.Core`, generalized over jurisdiction.

Some questions the words of a statute do not settle: which of two grades
governs, whether two enhancements stack, what "reasonable" means. A rules
file names such a question as an `OpenQuestion` and states the reading its
definitions assume. Until a court's answer is recorded, the assumption is a
stub `theorem q_settled : Settled q := sorry`; a project's checker allows
`sorry` there and nowhere else. `Settled` is opaque, so nothing proves it
by accident and nothing proved elsewhere depends on it.

When a court answers, the stub becomes a `Ruling q`: the citation, the
court's exact words (checked against the opinion text by the project's
tools, not by the kernel), and whether the definitions had to change.
-/

namespace LawCore

/-- A question of interpretation the text does not settle. `R` is the
corpus's type of references to provisions. -/
structure OpenQuestion (R : Type) where
  sections : List R
  question : String
  /-- The answer the definitions assume. -/
  assumed : String

/-- `Settled q`: the courts have answered `q` the way `q.assumed` says.
Opaque: proved only by citing case law. -/
opaque Settled {R : Type} : OpenQuestion R → Prop

/-- Where a court sits in its hierarchy, which decides how far the answer binds. -/
inductive CourtLevel where
  /-- The court of last resort (a state supreme court, the Texas Court of
  Criminal Appeals, the Supreme Court of Canada): binding throughout. -/
  | highest
  /-- An intermediate appellate court: binding in its district or circuit. -/
  | appellate
  | trial
  deriving DecidableEq, Repr, Inhabited

/-- A court's answer to the question `q`. -/
structure Ruling {R : Type} (q : OpenQuestion R) where
  /-- Case name and citation, as a lawyer would cite it. -/
  citation : String
  court : CourtLevel
  /-- Where the opinion text is (a CourtListener id, a CanLII URL, ...). -/
  source : String
  /-- The court's own words that answer the question, copied exactly. -/
  words : String
  /-- The answer, in plain words. -/
  holding : String
  /-- The definitions were rewritten to follow the court. -/
  changed : Bool
  /-- Amendments since the opinion, and why the answer still applies. -/
  currency : String

end LawCore
