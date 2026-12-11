/-!
# Norms: what a provision says someone must, must not, may or need not do

Three vocabularies, one per corpus, grew up separately:

* US (`lean-us-law`, `UsLaw.NKind`): 14 kinds.
* Canada (`lean-canadian-law`, `CaLaw.Rules.RuleKind`): 9 kinds, plus
  `OverrideKind` for "subject to", "notwithstanding" and the like.
* Texas (`texas-law-lean`, `TxLaw.Harris.Kind`): 30 kinds, from reading a
  whole county code.

`Kind` below is their union, with duplicates merged under one name. The
table in the README gives each project's constructor for each shared one.
A project keeps its own finer kinds and maps them here with a function
`toKind : MyKind → LawCore.Kind`, so results from all corpora can be counted
side by side.

`Force` is the deontic core under the kinds (Lexifina's `Logic.Norm`): the
four outcomes and which pairs clash.
-/

namespace LawCore

/-- The four deontic outcomes. -/
inductive Force where
  /-- A duty to act. -/
  | must
  /-- A prohibition. -/
  | mustNot
  /-- A permission to act. -/
  | may
  /-- A permission not to act (an exemption). -/
  | mayNot
  deriving DecidableEq, Repr, Inhabited

/-- Two outcomes that cannot both hold of one act in one case. -/
def Force.Clash : Force → Force → Prop
  | .must, .mustNot | .mustNot, .must => True
  | .must, .mayNot | .mayNot, .must => True
  | .mustNot, .may | .may, .mustNot => True
  | _, _ => False

instance : DecidableRel Force.Clash := fun a b => by
  cases a <;> cases b <;> simp only [Force.Clash] <;> infer_instance

theorem Force.clash_symm {a b : Force} : a.Clash b → b.Clash a := by
  cases a <;> cases b <;> simp [Force.Clash]

theorem Force.clash_irrefl (a : Force) : ¬ a.Clash a := by
  cases a <;> simp [Force.Clash]

/-- What kind of rule a provision states. -/
inductive Kind where
  /-- "shall", "must", "is required to". US `duty`, CA `duty`, TX `obligation`. -/
  | duty
  /-- "shall not", "no person may". All three: `prohibition`. -/
  | prohibition
  /-- "may". All three: `permission`. -/
  | permission
  /-- "is not required to", "does not apply to". All three: `exemption`. -/
  | exemption
  /-- Authority to change legal relations ("is authorized to"). All three: `power`. -/
  | power
  /-- A right held against another. US `right`. -/
  | right
  /-- "means", "includes". All three: `definition`. -/
  | definition
  /-- How to read words or provisions. TX `construction`. -/
  | construction
  /-- To whom or to what a rule applies, or when another rule applies.
  CA `applicationGate`, TX `scope`. -/
  | scope
  /-- Preserves a status or right that another rule would remove. CA `saving`. -/
  | saving
  /-- A punishment or civil penalty. All three: `penalty`. -/
  | penalty
  /-- Steps to follow. US `procedure`, TX `procedure`. -/
  | procedure
  /-- A time limit. TX `deadline`. -/
  | deadline
  /-- A fee or charge. TX `fee`. -/
  | fee
  /-- A technical or performance standard. TX `standard`. -/
  | standard
  /-- Who qualifies. TX `eligibility`. -/
  | eligibility
  /-- Creates a body, office, fund or program. US `establishment`, TX `establishment`. -/
  | establishment
  /-- Membership and procedure of a body. TX `composition`. -/
  | composition
  /-- Spends money. US `appropriation`. -/
  | appropriation
  /-- Liability for harm. TX `liability`. -/
  | liability
  /-- Effective dates, amendment, repeal, severability, validity.
  US `effect`; TX `effective`, `amendment`, `severability`, `validity`. -/
  | effect
  /-- Purpose, findings, policy: no one is bound. US `purpose`, TX `purpose`. -/
  | purpose
  | other
  deriving DecidableEq, Repr, Inhabited

/-- The deontic force a kind carries, where it carries one. -/
def Kind.force? : Kind → Option Force
  | .duty => some .must
  | .prohibition => some .mustNot
  | .permission => some .may
  | .exemption => some .mayNot
  | _ => none

/-- How one provision limits or displaces another. CA `OverrideKind`. -/
inductive OverrideKind where
  | subjectTo
  | notwithstanding
  | forGreaterCertainty
  | exception
  | deeming
  deriving DecidableEq, Repr, Inhabited

/-- An override edge: this rule `kind`s the rule at `target`, in the words `words`. -/
structure Override (R : Type) where
  kind : OverrideKind
  target : R
  words : String
  deriving Repr

/-- One rule read from one provision. `R` is the corpus's type of
references (a `LawCore.Loc`, a section label, ...): the rule's citations
are references the kernel can check, not strings.

Prose is kept where structure would be false precision: `who`, `act`, and
the conditions. A project that types these (Harris's `Party` and `Cond`)
keeps its own `Norm` and maps it to this one for counting. -/
structure Norm (R : Type) where
  id : String
  /-- The provision the rule is read from. -/
  src : R
  kind : Kind
  who : String := ""
  act : String := ""
  /-- All must hold for the rule to apply. -/
  cond : List String := []
  /-- Any one defeats the rule. -/
  except : List String := []
  overrides : List (Override R) := []
  refs : List R := []
  /-- The provision's own words, copied exactly. Checked against the
  official text by the project's tools, not by the kernel. -/
  quote : String
  deriving Repr

end LawCore
