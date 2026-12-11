/-!
# Faults: a shared list of what can be wrong with a text

A subset of Lexifina's `UsLaw.FaultKind` (`lean-us-law`, CC0): the kinds
every corpus can find with the structural and logical checks in this
library. A project that records faults in its `results/` files tags each
with one of these, so faults from different jurisdictions can be counted
together.
-/

namespace LawCore

inductive FaultFamily where
  | reference | numbering | wording | logic | outdated
  deriving DecidableEq, Repr, Inhabited

inductive FaultKind where
  /-- Cites a provision that does not exist. -/
  | danglingRef
  /-- Cites a provision that exists but is repealed, reserved, etc. -/
  | refToInactive
  /-- The words name the right provision but the tag or link points elsewhere. -/
  | wrongReference
  /-- Two provisions with one number. -/
  | duplicateDesignation
  /-- A skipped number in a sequence. -/
  | designationGap
  | wrongWord | missingWord | extraWord | typo
  /-- Two rules give clashing answers in one case. -/
  | contradiction
  /-- No rule answers a case the law means to cover. -/
  | gap
  /-- A rule that can never apply, or a duty that can never be met. -/
  | impossibleRule
  | circularDefinition
  | conflictingDefinition
  /-- A name for a body or office that no longer exists. -/
  | staleName
  | heldUnconstitutional
  deriving DecidableEq, Repr, Inhabited

def FaultKind.family : FaultKind → FaultFamily
  | .danglingRef | .refToInactive | .wrongReference => .reference
  | .duplicateDesignation | .designationGap => .numbering
  | .wrongWord | .missingWord | .extraWord | .typo => .wording
  | .contradiction | .gap | .impossibleRule | .circularDefinition | .conflictingDefinition => .logic
  | .staleName | .heldUnconstitutional => .outdated

end LawCore
