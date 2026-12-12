/-!
# Verdicts: yes, no, unknown, and both

A rule that is not given enough facts should say so, not guess. `Verdict`
is the three-valued answer (strong Kleene): `unknown` when the facts do not
settle it. Indonesia's and Japan's tax projects return an explicit Unknown;
the Lean Law Map lists it as the technique "three-valued".

`Belnap` adds a fourth value, `both`, for when the law itself says yes and
no and no canon settles it (an antinomy). This is the bilattice of
`santiberis/lean-lex`: `neither` is a gap, `both` a conflict. Merging the
answers of several provisions is `Belnap.merge`, the information join.

Every operation reduces in the kernel, so `decide` proves facts about them.
-/

namespace LawCore

/-- A three-valued answer. -/
inductive Verdict where
  | yes
  | no
  /-- The facts given do not settle it. -/
  | unknown
  deriving DecidableEq, Repr, Inhabited

namespace Verdict

def ofBool : Bool → Verdict
  | true => .yes
  | false => .no

/-- The answer if known. -/
def toBool? : Verdict → Option Bool
  | .yes => some true
  | .no => some false
  | .unknown => none

def not : Verdict → Verdict
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

/-- Strong Kleene conjunction: one `no` settles it even when the other is unknown. -/
def and : Verdict → Verdict → Verdict
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- Strong Kleene disjunction: one `yes` settles it even when the other is unknown. -/
def or : Verdict → Verdict → Verdict
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

/-- All must hold. -/
def all : List Verdict → Verdict := List.foldr Verdict.and .yes

/-- Any one suffices. -/
def any : List Verdict → Verdict := List.foldr Verdict.or .no

/-- `a` is at most as informative as `b`: `b` settles everything `a` settles, the same way. -/
def Le (a b : Verdict) : Prop := a = .unknown ∨ a = b

instance : DecidableRel Le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem ofBool_toBool (b : Bool) : (ofBool b).toBool? = some b := by cases b <;> rfl

theorem not_not (v : Verdict) : v.not.not = v := by cases v <;> rfl

theorem and_comm (a b : Verdict) : a.and b = b.and a := by cases a <;> cases b <;> rfl

theorem or_comm (a b : Verdict) : a.or b = b.or a := by cases a <;> cases b <;> rfl

/-- De Morgan holds in Kleene logic. -/
theorem not_and (a b : Verdict) : (a.and b).not = a.not.or b.not := by cases a <;> cases b <;> rfl

/-- On known answers the three-valued connectives are the Boolean ones. -/
theorem and_ofBool (a b : Bool) : (ofBool a).and (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl

theorem or_ofBool (a b : Bool) : (ofBool a).or (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- Monotone in information: learning more never reverses a settled answer. -/
theorem and_mono {a a' b b' : Verdict} (ha : Le a a') (hb : Le b b') : Le (a.and b) (a'.and b') := by
  revert ha hb
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

theorem or_mono {a a' b b' : Verdict} (ha : Le a a') (hb : Le b b') : Le (a.or b) (a'.or b') := by
  revert ha hb
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

end Verdict

/-- Four values: what the law says about one question, once every provision is heard. -/
inductive Belnap where
  /-- No provision speaks to it: a gap. -/
  | neither
  | yes
  | no
  /-- Provisions say yes and no, and nothing settles which prevails: an antinomy. -/
  | both
  deriving DecidableEq, Repr, Inhabited

namespace Belnap

def ofBool : Bool → Belnap
  | true => .yes
  | false => .no

/-- Hear one more answer: the information join. -/
def merge : Belnap → Belnap → Belnap
  | .neither, x | x, .neither => x
  | .both, _ | _, .both => .both
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .both

/-- Merge the answers of a list of provisions. -/
def mergeAll (xs : List Bool) : Belnap := xs.foldl (fun acc b => acc.merge (ofBool b)) .neither

/-- A gap or a conflict both leave the question without one answer. -/
def toVerdict : Belnap → Verdict
  | .yes => .yes
  | .no => .no
  | _ => .unknown

/-- A known answer is the same in either lattice. -/
def ofVerdict : Verdict → Belnap
  | .yes => .yes
  | .no => .no
  | .unknown => .neither

theorem merge_comm (a b : Belnap) : a.merge b = b.merge a := by cases a <;> cases b <;> rfl

theorem merge_assoc (a b c : Belnap) : (a.merge b).merge c = a.merge (b.merge c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem merge_idem (a : Belnap) : a.merge a = a := by cases a <;> rfl

theorem merge_neither (a : Belnap) : a.merge .neither = a := by cases a <;> rfl

theorem merge_both (a : Belnap) : a.merge .both = .both := by cases a <;> rfl

theorem toVerdict_ofVerdict (v : Verdict) : (ofVerdict v).toVerdict = v := by cases v <;> rfl

/-- Two provisions that disagree produce `both`, whichever is heard first. -/
theorem merge_disagree (b : Bool) : (ofBool b).merge (ofBool (!b)) = .both := by cases b <;> rfl

end Belnap

end LawCore
