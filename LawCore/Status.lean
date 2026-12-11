/-!
# Status of a provision

What the official compiler records about whether a provision is live law.
The constructors are the US list (OLRC and the Office of the Federal
Register), which is the longest of the three; Canada's "repealed
placeholder" is `repealed`, and a corpus that records nothing (Texas) uses
`inForce` throughout.
-/

namespace LawCore

inductive Status where
  | inForce | repealed | omitted | transferred | renumbered | reserved | vacant | expired | unknown
  deriving DecidableEq, Repr, Inhabited

def Status.live : Status → Bool
  | .inForce => true
  | _ => false

end LawCore
