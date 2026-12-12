import LawCore.Norm
import LawCore.Quantity
import LawCore.Verdict
import LawCore.Default
import LawCore.Basis

/-!
# Interop: the other libraries' types, and proofs that they say the same thing

Several Lean projects for law grew their own words for the same ideas. This
file gives each of their core types an exact *mirror* (same constructors,
same order, same names) and a proved map to `LawCore`. A project that
imports both its own library and this one writes one `cases <;> rfl` to
identify its type with the mirror, and then has every map here for free.

Three kinds of map, by how much survives:

* `Iso α β`: the two types are the same; nothing is lost either way.
* `Embed α β`: every `α` has a `β`, and the `β`s that come from an `α` go
  back. `α` is a sub-vocabulary of `β`.
* `Classify α β`: many-to-one. `α` makes distinctions `β` does not; the
  *equivalence classes* of `α` are the fibres of the map (`Classify.setoid`),
  and `rep` picks a canonical member of each class. What the map forgets is
  stated, not hidden.

Every map that matters also carries a preservation theorem: a clash is a
clash on both sides, a merge is a merge, a priority is a priority.

| Library | Its type | `LawCore` | Map |
|---|---|---|---|
| `lexifina/lean-us-law` (CC0) | `Logic.Norm` | `Force` | `Iso`, clash preserved |
| | `UsLaw.NKind` | `Kind` | `Embed` |
| `richardsondx/lean-canadian-law` | `CaLaw.Rules.RuleKind` | `Kind` | `Embed` |
| | `CaLaw.Rules.OverrideKind` | `OverrideKind` | `Iso` |
| | `CaLaw.Rules.Amount` | `Amount` | `Iso`, equality preserved |
| `Flecart/deontic` | `Deontic.DeonticOp` × polarity | `Force` | `Classify` |
| `santiberis/lean-lex` (MIT) | `LeanLex.Belnap` | `Belnap` | `Iso`, merge preserved |
| | `LeanLex.NormRank` | `Standing.rank` | ranks preserved |
| `franklinbaldo/leandro` (MIT) | `LeanDRO.Audit.PremiseKind` | `Basis` | map; never `proved` |
| | `LeanDRO.Audit.Stability` | `Stability` | `Iso` |
| Catala | default term `⟨e₁…eₙ ∣ j ⊢ c⟩` | `Default` | same semantics |

Mirrors were taken at these commits; `tools/check_mirrors.py` refetches the
upstream files and fails if a constructor list has changed:

* lexifina/lean-us-law `07d1dc15`: `Logic/Kernel/Norm.lean`, `UsLaw/Kernel/Norm.lean`
* richardsondx/lean-canadian-law `37d60637`: `CaLaw/Rules.lean`
* Flecart/deontic `6172fd69`: `Deontic/Basic.lean`
* santiberis/lean-lex `4f3704d9`: `LeanLex/Belnap.lean`, `LeanLex/Bitemporal.lean`
* franklinbaldo/leandro `133e6d03`: `LeanDRO/Audit/Premise.lean`
-/

namespace LawCore.Interop

/-! ## Kinds of map -/

/-- Two types that say the same thing. -/
structure Iso (α β : Type) where
  to : α → β
  inv : β → α
  inv_to : ∀ a, inv (to a) = a
  to_inv : ∀ b, to (inv b) = b

namespace Iso

variable {α β γ : Type}

def symm (e : Iso α β) : Iso β α := ⟨e.inv, e.to, e.to_inv, e.inv_to⟩

def trans (e : Iso α β) (f : Iso β γ) : Iso α γ where
  to := f.to ∘ e.to
  inv := e.inv ∘ f.inv
  inv_to a := by simp [Function.comp, f.inv_to, e.inv_to]
  to_inv c := by simp [Function.comp, e.to_inv, f.to_inv]

theorem to_injective (e : Iso α β) {a a' : α} (h : e.to a = e.to a') : a = a' := by
  rw [← e.inv_to a, h, e.inv_to]

end Iso

/-- `α` is a sub-vocabulary of `β`. -/
structure Embed (α β : Type) where
  to : α → β
  back : β → Option α
  back_to : ∀ a, back (to a) = some a
  to_back : ∀ b a, back b = some a → to a = b

namespace Embed

variable {α β : Type}

def ofIso (e : Iso α β) : Embed α β where
  to := e.to
  back b := some (e.inv b)
  back_to a := by simp [e.inv_to]
  to_back b a h := by cases h; exact e.to_inv b

theorem to_injective (e : Embed α β) {a a' : α} (h : e.to a = e.to a') : a = a' := by
  have := e.back_to a
  rw [h, e.back_to] at this
  exact Option.some.inj this.symm

/-- The terms of `β` with no counterpart in `α`. -/
def Missing (e : Embed α β) (b : β) : Prop := e.back b = none

end Embed

/-- `α` is finer than `β`: many `α`s to one `β`. -/
structure Classify (α β : Type) where
  to : α → β
  /-- The canonical member of each class. -/
  rep : β → α
  to_rep : ∀ b, to (rep b) = b

namespace Classify

variable {α β : Type} (c : Classify α β)

/-- Two terms in the same class: they mean the same once translated. -/
def Same (a a' : α) : Prop := c.to a = c.to a'

theorem same_equivalence : Equivalence c.Same where
  refl _ := rfl
  symm h := h.symm
  trans h h' := h.trans h'

/-- The equivalence classes, as a core `Setoid`: `Quotient c.setoid` is the
type of classes, and it is equivalent to `β`. -/
def setoid : Setoid α := ⟨c.Same, c.same_equivalence⟩

theorem surjective (b : β) : ∃ a, c.to a = b := ⟨c.rep b, c.to_rep b⟩

/-- Every term is in the class of its representative. -/
theorem same_rep (a : α) : c.Same a (c.rep (c.to a)) := (c.to_rep _).symm

def ofIso (e : Iso α β) : Classify α β := ⟨e.to, e.inv, e.to_inv⟩

end Classify

/-! ## Lexifina (`lexifina/lean-us-law`, CC0) -/

namespace Lexifina

/-- Mirror of `Logic.Norm` (`Logic/Kernel/Norm.lean`). -/
inductive Norm where
  | must | mustNot | may | mayNot
  deriving DecidableEq, Repr

/-- Mirror of `Logic.Norm.Clash`. -/
def Norm.Clash : Norm → Norm → Prop
  | .must, .mustNot | .mustNot, .must => True
  | .must, .mayNot | .mayNot, .must => True
  | .mustNot, .may | .may, .mustNot => True
  | _, _ => False

def normIso : Iso Norm Force where
  to | .must => .must | .mustNot => .mustNot | .may => .may | .mayNot => .mayNot
  inv | .must => .must | .mustNot => .mustNot | .may => .may | .mayNot => .mayNot
  inv_to a := by cases a <;> rfl
  to_inv b := by cases b <;> rfl

/-- The two clash tables are the same table. -/
theorem clash_iff (a b : Norm) : a.Clash b ↔ (normIso.to a).Clash (normIso.to b) := by
  cases a <;> cases b <;> exact Iff.rfl

/-- Mirror of `UsLaw.NKind` (`UsLaw/Kernel/Norm.lean`). -/
inductive NKind where
  | duty | prohibition | permission | power | right | exemption | definition | penalty | effect | establishment
  | appropriation | procedure | purpose | other
  deriving DecidableEq, Repr

def nkindEmbed : Embed NKind Kind where
  to
    | .duty => .duty | .prohibition => .prohibition | .permission => .permission | .power => .power
    | .right => .right | .exemption => .exemption | .definition => .definition | .penalty => .penalty
    | .effect => .effect | .establishment => .establishment | .appropriation => .appropriation
    | .procedure => .procedure | .purpose => .purpose | .other => .other
  back
    | .duty => some .duty | .prohibition => some .prohibition | .permission => some .permission
    | .power => some .power | .right => some .right | .exemption => some .exemption
    | .definition => some .definition | .penalty => some .penalty | .effect => some .effect
    | .establishment => some .establishment | .appropriation => some .appropriation
    | .procedure => some .procedure | .purpose => some .purpose | .other => some .other
    | _ => none
  back_to a := by cases a <;> rfl
  to_back b a h := by cases b <;> cases a <;> first | rfl | exact Option.noConfusion h | cases h

/-- A US kind carries the same deontic force once translated. -/
theorem nkind_force (k : NKind) :
    (nkindEmbed.to k).force? = (match k with
      | .duty => some .must | .prohibition => some .mustNot | .permission => some .may
      | .exemption => some .mayNot | _ => none) := by
  cases k <;> rfl

end Lexifina

/-! ## Canada (`richardsondx/lean-canadian-law`) -/

namespace Canada

/-- Mirror of `CaLaw.Rules.RuleKind`. -/
inductive RuleKind where
  | duty | prohibition | permission | power | definition | penalty | exemption | applicationGate | saving
  deriving DecidableEq, Repr

def ruleKindEmbed : Embed RuleKind Kind where
  to
    | .duty => .duty | .prohibition => .prohibition | .permission => .permission | .power => .power
    | .definition => .definition | .penalty => .penalty | .exemption => .exemption
    | .applicationGate => .scope | .saving => .saving
  back
    | .duty => some .duty | .prohibition => some .prohibition | .permission => some .permission
    | .power => some .power | .definition => some .definition | .penalty => some .penalty
    | .exemption => some .exemption | .scope => some .applicationGate | .saving => some .saving
    | _ => none
  back_to a := by cases a <;> rfl
  to_back b a h := by cases b <;> cases a <;> first | rfl | exact Option.noConfusion h | cases h

/-- Mirror of `CaLaw.Rules.OverrideKind`. -/
inductive OverrideKind where
  | subjectTo | notwithstanding | forGreaterCertainty | exception | deeming
  deriving DecidableEq, Repr

def overrideIso : Iso OverrideKind LawCore.OverrideKind where
  to
    | .subjectTo => .subjectTo | .notwithstanding => .notwithstanding
    | .forGreaterCertainty => .forGreaterCertainty | .exception => .exception | .deeming => .deeming
  inv
    | .subjectTo => .subjectTo | .notwithstanding => .notwithstanding
    | .forGreaterCertainty => .forGreaterCertainty | .exception => .exception | .deeming => .deeming
  inv_to a := by cases a <;> rfl
  to_inv b := by cases b <;> rfl

/-- Mirror of `CaLaw.Rules.Amount`. -/
structure Amount where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

/-- Mirror of `CaLaw.Rules.amountEq`. -/
def amountEq (a b : Amount) : Bool := a.num * b.den == b.num * a.den

def amountIso : Iso Amount LawCore.Amount where
  to a := ⟨a.num, a.den⟩
  inv a := ⟨a.num, a.den⟩
  inv_to _ := rfl
  to_inv _ := rfl

/-- Equality of amounts means the same on both sides. -/
theorem amountEq_iff (a b : Amount) : amountEq a b = (amountIso.to a).eq (amountIso.to b) := rfl

end Canada

/-! ## Defeasible deontic logic (`Flecart/deontic`) -/

namespace Deontic

/-- Mirror of `Deontic.DeonticOp`: obligation, prohibition, and generic,
weak and strong permission. -/
inductive DeonticOp where
  | O | F | P | Pw | Ps
  deriving DecidableEq, Repr

/-- A deontic literal, `op(a)` or `op(~a)`: the operator and whether the
literal is positive (`Deontic.Lit.pos`). -/
abbrev DLit := DeonticOp × Bool

/-- `O(~a)` is a prohibition, `F(~a)` a duty, `P(~a)` a permission not to
act. The three permissions differ in how they were derived (weak: nothing
forbids it; strong: a rule grants it); they ask the same of conduct, so
they fall in one class. -/
def toForce : DLit → Force
  | (.O, true) => .must
  | (.O, false) => .mustNot
  | (.F, true) => .mustNot
  | (.F, false) => .must
  | (_, true) => .may
  | (_, false) => .mayNot

def classify : Classify DLit Force where
  to := toForce
  rep | .must => (.O, true) | .mustNot => (.F, true) | .may => (.P, true) | .mayNot => (.P, false)
  to_rep b := by cases b <;> rfl

/-- The class of `may`: exactly the three permissions of the positive literal. -/
theorem class_may (l : DLit) : toForce l = .may ↔ l ∈ [(.P, true), (.Pw, true), (.Ps, true)] := by
  obtain ⟨op, pos⟩ := l
  cases op <;> cases pos <;> decide

/-- The class of `must`: `O(a)` and `F(~a)`. -/
theorem class_must (l : DLit) : toForce l = .must ↔ l ∈ [(.O, true), (.F, false)] := by
  obtain ⟨op, pos⟩ := l
  cases op <;> cases pos <;> decide

/-- Flecart's conflict (`O(a)` against `O(~a)`) is a clash in `LawCore`. -/
theorem obligation_conflict_clashes : (toForce (.O, true)).Clash (toForce (.O, false)) := trivial

/-- Negating the literal is the same as moving the force to the omission. -/
theorem toForce_neg (op : DeonticOp) (pos : Bool) :
    toForce (op, !pos) = (toForce (op, pos)).onOmission := by
  cases op <;> cases pos <;> rfl

end Deontic

/-! ## Paraconsistent norms (`santiberis/lean-lex`, MIT) -/

namespace LeanLex

/-- Mirror of `LeanLex.Belnap`. -/
inductive Belnap where
  | neither | trueVal | falseVal | both
  deriving DecidableEq, Repr

/-- Mirror of `LeanLex.Belnap.merge`, the information join. -/
def Belnap.merge : Belnap → Belnap → Belnap
  | .neither, y => y
  | x, .neither => x
  | .both, _ => .both
  | _, .both => .both
  | .trueVal, .trueVal => .trueVal
  | .falseVal, .falseVal => .falseVal
  | .trueVal, .falseVal => .both
  | .falseVal, .trueVal => .both

def belnapIso : Iso Belnap LawCore.Belnap where
  to | .neither => .neither | .trueVal => .yes | .falseVal => .no | .both => .both
  inv | .neither => .neither | .yes => .trueVal | .no => .falseVal | .both => .both
  inv_to a := by cases a <;> rfl
  to_inv b := by cases b <;> rfl

/-- Merging evidence means the same on both sides. -/
theorem merge_preserved (a b : Belnap) :
    belnapIso.to (a.merge b) = (belnapIso.to a).merge (belnapIso.to b) := by
  cases a <;> cases b <;> rfl

/-- Mirror of `LeanLex.NormRank`. -/
inductive NormRank where
  | administrativeRule | regulation | federalStatute | treaty | constitutional
  deriving DecidableEq, Repr

/-- Mirror of `LeanLex.rankLevel`. -/
def rankLevel : NormRank → Nat
  | .administrativeRule => 1 | .regulation => 2 | .federalStatute => 3 | .treaty => 4 | .constitutional => 5

/-- A lean-lex norm's standing for the canons of priority. -/
def standing (r : NormRank) (specificity : Nat) (publishedAt : Day) : Standing :=
  ⟨rankLevel r, specificity, publishedAt⟩

/-- lean-lex's `defeats` (between opposing norms) is `Standing.Prevails`: lex
superior, then specialis, then posterior, on the same fields. -/
theorem prevails_iff (r₁ r₂ : NormRank) (s₁ s₂ : Nat) (d₁ d₂ : Day) :
    (standing r₁ s₁ d₁).Prevails (standing r₂ s₂ d₂) ↔
      (rankLevel r₂ < rankLevel r₁ ∨
        (rankLevel r₁ = rankLevel r₂ ∧ (s₂ < s₁ ∨ (s₁ = s₂ ∧ d₂ < d₁)))) := Iff.rfl

theorem rankLevel_injective {a b : NormRank} (h : rankLevel a = rankLevel b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end LeanLex

/-! ## Auditable premises (`franklinbaldo/leandro`, MIT) -/

namespace LeanDRO

/-- Mirror of `LeanDRO.Audit.PremiseKind`. -/
inductive PremiseKind where
  | textual | semantic | interpretive | precedent | fact | institutional | assumption
  deriving DecidableEq, Repr

/-- Each premise kind's basis. Semantic and interpretive premises are both
readings; institutional facts are facts. -/
def toBasis : PremiseKind → Basis
  | .textual => .text
  | .semantic | .interpretive => .reading
  | .precedent => .precedent
  | .fact | .institutional => .fact
  | .assumption => .assumption

/-- A premise is never a proof: leandro's premises enter as axioms, and none
of them maps to `kernel` or `compiled`. -/
theorem toBasis_not_mechanical (k : PremiseKind) : (toBasis k).mechanical = false := by
  cases k <;> rfl

/-- The basis kinds a premise can have: everything but the two mechanical ones. -/
def premiseClassify : Classify PremiseKind { b : Basis // b.mechanical = false } where
  to k := ⟨toBasis k, toBasis_not_mechanical k⟩
  rep
    | ⟨.text, _⟩ => .textual
    | ⟨.reading, _⟩ => .interpretive
    | ⟨.precedent, _⟩ => .precedent
    | ⟨.fact, _⟩ => .fact
    | ⟨.assumption, _⟩ => .assumption
    | ⟨.kernel, h⟩ => absurd h (by decide)
    | ⟨.compiled, h⟩ => absurd h (by decide)
  to_rep
    | ⟨.text, _⟩ | ⟨.reading, _⟩ | ⟨.precedent, _⟩ | ⟨.fact, _⟩ | ⟨.assumption, _⟩ => rfl
    | ⟨.kernel, h⟩ => absurd h (by decide)
    | ⟨.compiled, h⟩ => absurd h (by decide)

/-- Mirror of `LeanDRO.Audit.Stability`. -/
inductive Stability where
  | stable | contested | experimental | deprecated
  deriving DecidableEq, Repr

def stabilityIso : Iso Stability LawCore.Stability where
  to | .stable => .stable | .contested => .contested | .experimental => .experimental | .deprecated => .deprecated
  inv | .stable => .stable | .contested => .contested | .experimental => .experimental | .deprecated => .deprecated
  inv_to a := by cases a <;> rfl
  to_inv b := by cases b <;> rfl

end LeanDRO

end LawCore.Interop
