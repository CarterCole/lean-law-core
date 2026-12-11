import LawCore.Nth
import LawCore.Label
import LawCore.Status

/-!
# Structure: bodies, parts, provisions, and references between them

The shape every corpus so far has had: several *bodies* of law (US titles,
Canadian Acts and regulations, Texas codes), each a list of *parts* (chapters),
each a list of *provisions* (sections), each with a list of *subdivisions*
(`(a)`, `(b)(1)(A)`, written as a path such as `"b/1/A"`).

`B` is the corpus's own type of body names (an inductive of code
abbreviations, a string of chapter numbers, ...); a corpus is a function
`B → List Part`.

A `Loc` names a place *and* says where it sits (positions from 0), so
`Loc.ok` checks one entry per level instead of searching. The theorems turn
a `true` answer into the plain statement: the place exists (`Has`), or
exists and is in force (`Live`). `Absent` is the other direction: a
certificate that a key names nothing in a body. `Duplicate` certifies one
key at two places.
-/

namespace LawCore

/-- One provision (a section, an article, a rule). -/
structure Provision where
  key : Nat
  label : String
  heading : String := ""
  status : Status := .inForce
  /-- Every subdivision below the provision, as a path (`"b/1/A"`) with its status. -/
  subs : List (String × Status) := []
  deriving Repr, Inhabited

/-- One part of a body (a chapter, a part, a title). -/
structure Part where
  key : Nat
  label : String
  title : String := ""
  provisions : List Provision
  deriving Repr, Inhabited

namespace Provision

/-- The subdivision `path` exists (`""` is the provision itself). -/
def has (p : Provision) (path : String) : Bool :=
  path == "" || p.subs.any (·.1 == path)

/-- The subdivision `path` exists and is in force, and so is the provision. -/
def live (p : Provision) (path : String) : Bool :=
  p.status.live && (path == "" || p.subs.any fun x => x.1 == path && x.2.live)

theorem has_of_live {p : Provision} {path : String} (h : p.live path = true) : p.has path = true := by
  simp only [live, has, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h ⊢
  obtain ⟨_, h | ⟨x, hx, hp, _⟩⟩ := h
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, hp⟩

end Provision

/-- A place in body `body`: the part at position `part`, the provision at
position `prov` whose key is `key`, and optionally the subdivision at
position `i` of that provision whose path is `path`. -/
structure Loc (B : Type) where
  body : B
  part : Nat
  prov : Nat
  key : Nat
  sub : Option (Nat × String) := none
  deriving Repr

/-- The subdivision path a `Loc` names (`""` for the provision itself). -/
def Loc.path {B : Type} (l : Loc B) : String :=
  match l.sub with
  | none => ""
  | some (_, p) => p

/-- `key` names a provision of body `b` whose subdivision `path` exists. -/
def Has {B : Type} (corpus : B → List Part) (b : B) (key : Nat) (path : String := "") : Prop :=
  ∃ pt ∈ corpus b, ∃ p ∈ pt.provisions, p.key = key ∧ p.has path = true

/-- As `Has`, and the provision and the subdivision are in force. -/
def Live {B : Type} (corpus : B → List Part) (b : B) (key : Nat) (path : String := "") : Prop :=
  ∃ pt ∈ corpus b, ∃ p ∈ pt.provisions, p.key = key ∧ p.live path = true

/-- `key` names a part of body `b`. -/
def HasPart {B : Type} (corpus : B → List Part) (b : B) (key : Nat) : Prop :=
  ∃ pt ∈ corpus b, pt.key = key

theorem Has.of_live {B : Type} {corpus : B → List Part} {b : B} {key : Nat} {path : String}
    (h : Live corpus b key path) : Has corpus b key path := by
  obtain ⟨pt, hpt, p, hp, hk, hl⟩ := h
  exact ⟨pt, hpt, p, hp, hk, Provision.has_of_live hl⟩

/-- The provision a `Loc` points at, if its positions are in range. -/
def Loc.provision? {B : Type} (corpus : B → List Part) (l : Loc B) : Option Provision :=
  match nth (corpus l.body) l.part with
  | none => none
  | some pt => nth pt.provisions l.prov

/-- The subdivision check at the position the `Loc` carries. -/
def Loc.subOk {B : Type} (l : Loc B) (p : Provision) (inForce : Bool) : Bool :=
  match l.sub with
  | none => true
  | some (i, path) =>
    match nth p.subs i with
    | none => false
    | some x => x.1 == path && (!inForce || x.2.live)

/-- The place exists: each position holds what the `Loc` says it holds. -/
def Loc.ok {B : Type} (corpus : B → List Part) (l : Loc B) : Bool :=
  match l.provision? corpus with
  | none => false
  | some p => p.key == l.key && l.subOk p false

/-- The place exists and is in force. -/
def Loc.inForce {B : Type} (corpus : B → List Part) (l : Loc B) : Bool :=
  match l.provision? corpus with
  | none => false
  | some p => p.key == l.key && p.status.live && l.subOk p true

theorem Loc.provision?_mem {B : Type} {corpus : B → List Part} {l : Loc B} {p : Provision}
    (h : l.provision? corpus = some p) : ∃ pt ∈ corpus l.body, p ∈ pt.provisions := by
  unfold provision? at h
  split at h
  · contradiction
  · rename_i pt hpt
    exact ⟨pt, mem_of_nth hpt, mem_of_nth h⟩

theorem Loc.ok_sound {B : Type} {corpus : B → List Part} {l : Loc B}
    (h : l.ok corpus = true) : Has corpus l.body l.key l.path := by
  unfold ok at h
  split at h
  · contradiction
  · rename_i p hp
    obtain ⟨pt, hpt, hmem⟩ := provision?_mem hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨pt, hpt, p, hmem, h.1, ?_⟩
    have hs := h.2
    unfold subOk at hs
    unfold path
    split at hs
    · rename_i hsub
      simp [Provision.has]
    · rename_i i q hsub
      split at hs
      · contradiction
      · rename_i x hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        simp only [Provision.has, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
        exact Or.inr ⟨x, mem_of_nth hx, hs.1⟩

theorem Loc.inForce_sound {B : Type} {corpus : B → List Part} {l : Loc B}
    (h : l.inForce corpus = true) : Live corpus l.body l.key l.path := by
  unfold inForce at h
  split at h
  · contradiction
  · rename_i p hp
    obtain ⟨pt, hpt, hmem⟩ := provision?_mem hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, hst⟩, hs⟩ := h
    refine ⟨pt, hpt, p, hmem, hk, ?_⟩
    unfold subOk at hs
    unfold path
    split at hs
    · rename_i hsub
      simp [Provision.live, hst]
    · rename_i i q hsub
      split at hs
      · contradiction
      · rename_i x hx
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hs
        simp only [Provision.live, hst, Bool.true_and, Bool.or_eq_true, beq_iff_eq,
          List.any_eq_true, Bool.and_eq_true]
        exact Or.inr ⟨x, mem_of_nth hx, hs.1, hs.2⟩

/-- A cross-reference: the words at `src` cite `dst`. -/
structure Ref (B : Type) where
  src : Loc B
  dst : Loc B
  deriving Repr

/-- A sound reference: the citing place exists and the cited place exists and is in force. -/
def Ref.ok {B : Type} (corpus : B → List Part) (r : Ref B) : Bool :=
  r.src.ok corpus && r.dst.inForce corpus

theorem Ref.ok_sound {B : Type} {corpus : B → List Part} {r : Ref B} (h : r.ok corpus = true) :
    Has corpus r.src.body r.src.key r.src.path ∧ Live corpus r.dst.body r.dst.key r.dst.path := by
  simp only [Ref.ok, Bool.and_eq_true] at h
  exact ⟨Loc.ok_sound h.1, Loc.inForce_sound h.2⟩

/-- The form a per-corpus theorem takes: every reference in the list is sound. -/
theorem Ref.all_sound {B : Type} {corpus : B → List Part} {rs : List (Ref B)}
    (h : rs.all (Ref.ok corpus) = true) :
    ∀ r ∈ rs, Has corpus r.src.body r.src.key r.src.path ∧ Live corpus r.dst.body r.dst.key r.dst.path :=
  fun r hr => Ref.ok_sound (List.all_eq_true.1 h r hr)

/-- A reference to a whole part (a chapter), by position. -/
structure PartRef (B : Type) where
  body : B
  part : Nat
  key : Nat
  deriving Repr

def PartRef.ok {B : Type} (corpus : B → List Part) (r : PartRef B) : Bool :=
  match nth (corpus r.body) r.part with
  | none => false
  | some pt => pt.key == r.key

theorem PartRef.ok_sound {B : Type} {corpus : B → List Part} {r : PartRef B}
    (h : r.ok corpus = true) : HasPart corpus r.body r.key := by
  unfold ok at h
  split at h
  · contradiction
  · rename_i pt hpt
    exact ⟨pt, mem_of_nth hpt, by simpa using h⟩

/-! ## Certificates of fault -/

/-- `key` names no part and no provision of body `b`: checked by searching
the whole body, since there is no position to point at. -/
def absent {B : Type} (corpus : B → List Part) (b : B) (key : Nat) : Bool :=
  (corpus b).all fun pt => pt.key != key && pt.provisions.all fun p => p.key != key

theorem absent_sound {B : Type} {corpus : B → List Part} {b : B} {key : Nat}
    (h : absent corpus b key = true) : ¬ Has corpus b key ∧ ¬ HasPart corpus b key := by
  unfold absent at h
  rw [List.all_eq_true] at h
  constructor
  · rintro ⟨pt, hpt, p, hp, hk, _⟩
    have h1 := h pt hpt
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h1
    exact h1.2 p hp hk
  · rintro ⟨pt, hpt, hk⟩
    have h1 := h pt hpt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    exact h1.1 hk

/-- One key at two different places of one body (two sections numbered alike). -/
structure Duplicate (B : Type) where
  first : Loc B
  second : Loc B
  deriving Repr

def Duplicate.ok {B : Type} (corpus : B → List Part) (d : Duplicate B) : Bool :=
  d.first.ok corpus && d.second.ok corpus && d.first.key == d.second.key
    && !(d.first.part == d.second.part && d.first.prov == d.second.prov)

theorem Duplicate.real {B : Type} {corpus : B → List Part} {d : Duplicate B}
    (h : d.ok corpus = true) :
    d.first.ok corpus = true ∧ d.second.ok corpus = true ∧ d.first.key = d.second.key ∧
      (d.first.part, d.first.prov) ≠ (d.second.part, d.second.prov) := by
  simp only [Duplicate.ok, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  intro he
  simp only [Prod.mk.injEq] at he
  rcases h4 with h4 | h4 <;> simp [he] at h4

end LawCore
