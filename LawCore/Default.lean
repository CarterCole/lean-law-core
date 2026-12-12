import LawCore.Day
import LawCore.Logic

/-!
# Defaults: a rule and its exceptions, as the statute writes them

Statutes are written as a general rule followed by exceptions, and
exceptions to the exceptions: "a person commits an offense if ... ; it is a
defense that ... ; the defense does not apply if ...". Catala (Merigoux,
Chataing and Protzenko, ICFP 2021) showed that this shape has an exact
semantics, the *default calculus*, and that code written in it can follow
the statute one provision at a time instead of folding every exception into
one large `if`. A change to one subsection is then a change to one term.

`Default C α` is Catala's default term `⟨ e₁, …, eₙ | j ⊢ c ⟩` over cases
of type `C` with outcomes in `α`:

* first the exceptions `eᵢ` are heard;
* if exactly one gives an answer, that is the answer;
* if two or more give an answer, that is a **conflict**: the law has two
  exceptions both applying and does not say which wins. Catala stops with
  an error; here `Outcome.conflict` names the two provisions, so a theorem
  can prove a conflict exists, or prove that none can;
* if none gives an answer, the base rule applies when its justification
  `j` holds, giving `c`; otherwise the term is **empty** (it says nothing).

Every term carries the label of the provision it comes from, so every
answer can say which provision produced it.

## Priority between rules (lex superior, specialis, posterior)

`Standing` and `Standing.Prevails` state the three canons of priority used
by `santiberis/lean-lex` and stated generally in Lexifina's
`Logic.Kernel.Resolution`: higher rank wins; at equal rank, the more
specific rule; at equal specificity, the later one.
-/

namespace LawCore

/-- A Catala default term. `label` names the provision (a section, a
subsection, an ordinance). -/
inductive Default (C α : Type) where
  | mk (label : String) (exceptions : List (Default C α)) (just : C → Bool) (cons : C → α)

/-- What a default term gives for one case. -/
inductive Outcome (α : Type) where
  /-- `a`, given by the provision `by_`. -/
  | value (a : α) (by_ : String)
  /-- No provision speaks to this case. -/
  | empty
  /-- Two provisions both apply and neither is an exception to the other. -/
  | conflict (first second : String)
  deriving Repr, DecidableEq

namespace Outcome

variable {α : Type}

/-- Hear two answers at the same level: Catala's rule for sibling exceptions. -/
def join : Outcome α → Outcome α → Outcome α
  | .conflict l m, _ => .conflict l m
  | _, .conflict l m => .conflict l m
  | .empty, o => o
  | o, .empty => o
  | .value _ l, .value _ m => .conflict l m

def value? : Outcome α → Option α
  | .value a _ => some a
  | _ => none

def isConflict : Outcome α → Bool
  | .conflict _ _ => true
  | _ => false

/-- The provision that gave the answer, if one did. -/
def source? : Outcome α → Option String
  | .value _ l => some l
  | _ => none

theorem join_empty_left (o : Outcome α) : join .empty o = o := by cases o <;> rfl

theorem join_empty_right (o : Outcome α) : join o .empty = o := by cases o <;> rfl

/-- Two answers at one level always conflict, even when they agree: the
statute has to say which provision governs. -/
theorem join_values (a b : α) (l m : String) : join (.value a l) (.value b m) = .conflict l m := rfl

end Outcome

namespace Default

variable {C α : Type}

def label : Default C α → String
  | .mk l _ _ _ => l

mutual
/-- Catala's semantics of a default term. -/
def eval : Default C α → C → Outcome α
  | .mk l ex j c, x =>
    match evalAll ex x with
    | .empty => if j x then .value (c x) l else .empty
    | o => o

/-- The exceptions of one term, heard together. -/
def evalAll : List (Default C α) → C → Outcome α
  | [], _ => .empty
  | d :: ds, x => Outcome.join (eval d x) (evalAll ds x)
end

/-- A rule with no exceptions. -/
def base (label : String) (just : C → Bool) (cons : C → α) : Default C α := .mk label [] just cons

/-- A rule that always applies: Catala's `⊤ ⊢ c`, the residual "in any other case". -/
def otherwise (label : String) (cons : C → α) : Default C α := .mk label [] (fun _ => true) cons

/-- When no exception applies, the base rule decides. -/
theorem eval_of_none {l : String} {ex : List (Default C α)} {j : C → Bool} {c : C → α} {x : C}
    (h : evalAll ex x = .empty) :
    eval (.mk l ex j c) x = if j x then .value (c x) l else .empty := by
  rw [eval, h]

/-- When one exception applies, it decides, whatever the base rule says. -/
theorem eval_of_exception {l : String} {ex : List (Default C α)} {j : C → Bool} {c : C → α} {x : C}
    {a : α} {m : String} (h : evalAll ex x = .value a m) :
    eval (.mk l ex j c) x = .value a m := by
  rw [eval, h]

/-- A conflict among the exceptions is the term's outcome: it is never hidden by the base rule. -/
theorem eval_of_conflict {l : String} {ex : List (Default C α)} {j : C → Bool} {c : C → α} {x : C}
    {p q : String} (h : evalAll ex x = .conflict p q) :
    eval (.mk l ex j c) x = .conflict p q := by
  rw [eval, h]

/-- A rule with no exceptions applies exactly when its justification holds. -/
theorem eval_base (l : String) (j : C → Bool) (c : C → α) (x : C) :
    eval (base l j c) x = if j x then .value (c x) l else .empty := by
  simp [base, eval, evalAll]

/-- A term is *conflict-free* on a domain when no case in it reaches a conflict. -/
def ConflictFree (d : Default C α) (dom : C → Prop) : Prop :=
  ∀ x, dom x → (d.eval x).isConflict = false

/-- A term is *total* on a domain when every case in it gets an answer. -/
def Total (d : Default C α) (dom : C → Prop) : Prop :=
  ∀ x, dom x → ∃ a l, d.eval x = .value a l

/-- A certificate that two provisions conflict on a case. -/
structure Conflict (d : Default C α) (dom : C → Prop) where
  case : C
  inDom : dom case
  first : String
  second : String
  eval_eq : d.eval case = .conflict first second

theorem Conflict.not_free {d : Default C α} {dom : C → Prop} (k : Conflict d dom) :
    ¬ d.ConflictFree dom := by
  intro h
  have := h k.case k.inDom
  rw [k.eval_eq] at this
  exact Bool.noConfusion this

/-- A residual rule as the last word makes a term total wherever its
exceptions do not conflict. -/
theorem total_of_otherwise_base (l : String) (ex : List (Default C α)) (c : C → α)
    (dom : C → Prop) (h : ∀ x, dom x → (evalAll ex x).isConflict = false) :
    (Default.mk l ex (fun _ => true) c).Total dom := by
  intro x hx
  have hx' := h x hx
  cases e : evalAll ex x with
  | value a m => exact ⟨a, m, eval_of_exception e⟩
  | empty => exact ⟨c x, l, by rw [eval_of_none e]; rfl⟩
  | conflict p q => rw [e] at hx'; exact Bool.noConfusion hx'

/-- The default term read as a `Rule` of `LawCore.Logic`: it covers a case
when it gives a value there. A `Law` built from such rules can then be
checked for consistency and completeness like any other. -/
def toRule [Inhabited α] (d : Default C α) : Rule C α where
  cite := d.label
  covers x := ∃ a l, d.eval x = .value a l
  yields x := (d.eval x).value?.getD default

end Default

/-! ## Priority -/

/-- Where a rule stands, for the canons of priority. -/
structure Standing where
  /-- Lex superior: a constitution outranks a statute, a statute a rule, a
  rule an ordinance. Larger is higher; a corpus fixes its own scale. -/
  rank : Nat
  /-- Lex specialis: larger is more specific. -/
  specificity : Nat := 0
  /-- Lex posterior: the day the rule was enacted or took effect. -/
  enacted : Day
  deriving Repr, DecidableEq

/-- `a` prevails over `b` by lex superior, then lex specialis, then lex posterior. -/
def Standing.Prevails (a b : Standing) : Prop :=
  b.rank < a.rank ∨
    (a.rank = b.rank ∧ (b.specificity < a.specificity ∨
      (a.specificity = b.specificity ∧ b.enacted < a.enacted)))

instance (a b : Standing) : Decidable (a.Prevails b) := by
  unfold Standing.Prevails; infer_instance

theorem Standing.prevails_irrefl (a : Standing) : ¬ a.Prevails a := by
  intro h
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl a.enacted.n h

theorem Standing.prevails_asymm {a b : Standing} (h : a.Prevails b) : ¬ b.Prevails a := by
  intro h'
  have hr := fun (x y : Nat) (h1 : x < y) (h2 : y < x) => Nat.lt_asymm h1 h2
  rcases h with h | ⟨e, h | ⟨e2, h⟩⟩ <;> rcases h' with h' | ⟨e', h' | ⟨e2', h'⟩⟩
  all_goals first
    | exact hr _ _ h h'
    | (rw [e] at h'; exact Nat.lt_irrefl _ h')
    | (rw [e'] at h; exact Nat.lt_irrefl _ h)
    | (rw [e2] at h'; exact Nat.lt_irrefl _ h')
    | (rw [e2'] at h; exact Nat.lt_irrefl _ h)
    | exact Nat.lt_asymm (show b.enacted.n < a.enacted.n from h) h'

/-- Two rules are *unordered* when no canon settles which prevails: equal
rank, equal specificity, same day. A clash between them is a contradiction
no canon removes (Lexifina's `specific_unordered`). -/
def Standing.Unordered (a b : Standing) : Prop := ¬ a.Prevails b ∧ ¬ b.Prevails a

theorem Standing.unordered_of_eq (a : Standing) : a.Unordered a :=
  ⟨a.prevails_irrefl, a.prevails_irrefl⟩

end LawCore
