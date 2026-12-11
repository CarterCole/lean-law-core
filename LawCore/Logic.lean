import LawCore.Day

/-!
# Logic: when a body of rules is consistent and complete

Adapted from Lexifina's `Logic.Kernel.Law` and `Logic.Kernel.Time` in
`lean-us-law` (CC0), cut down to the definitions other corpora need to state
their own faults in the same terms.

A `Rule Case Out` covers some cases and yields an outcome for each. A `Law`
is a list of rules and a clash relation on outcomes. The law is
*consistent* when no case gets two clashing outcomes, and *complete* on a
domain when every case in it gets some outcome. A `Contradiction` or a
`Gap` is a certificate that it is not.
-/

namespace LawCore

structure Rule (Case Out : Type) where
  /-- The provision the rule comes from. -/
  cite : String
  covers : Case → Prop
  yields : Case → Out

structure Law (Case Out : Type) where
  rules : List (Rule Case Out)
  clash : Out → Out → Prop

namespace Law

variable {Case Out : Type} (L : Law Case Out)

def Yields (c : Case) (o : Out) : Prop := ∃ r ∈ L.rules, r.covers c ∧ r.yields c = o

def Consistent : Prop := ∀ c o₁ o₂, L.Yields c o₁ → L.Yields c o₂ → ¬ L.clash o₁ o₂

def Complete (dom : Case → Prop) : Prop := ∀ c, dom c → ∃ o, L.Yields c o

end Law

/-- Two rules give clashing outcomes in one case. -/
structure Contradiction {Case Out : Type} (L : Law Case Out) where
  case : Case
  r₁ : Rule Case Out
  r₂ : Rule Case Out
  mem₁ : r₁ ∈ L.rules
  mem₂ : r₂ ∈ L.rules
  cov₁ : r₁.covers case
  cov₂ : r₂.covers case
  clash : L.clash (r₁.yields case) (r₂.yields case)

theorem Contradiction.inconsistent {Case Out : Type} {L : Law Case Out} (x : Contradiction L) :
    ¬ L.Consistent :=
  fun h => h x.case _ _ ⟨x.r₁, x.mem₁, x.cov₁, rfl⟩ ⟨x.r₂, x.mem₂, x.cov₂, rfl⟩ x.clash

/-- A case in the domain that no rule covers. -/
structure Gap {Case Out : Type} (L : Law Case Out) (dom : Case → Prop) where
  case : Case
  inDom : dom case
  uncovered : ∀ r ∈ L.rules, ¬ r.covers case

theorem Gap.incomplete {Case Out : Type} {L : Law Case Out} {dom : Case → Prop} (x : Gap L dom) :
    ¬ L.Complete dom := by
  intro h
  obtain ⟨_, r, hr, hc, _⟩ := h x.case x.inDom
  exact x.uncovered r hr hc

/-- A rule that covers no case at all. -/
def Rule.Dead {Case Out : Type} (r : Rule Case Out) : Prop := ∀ c, ¬ r.covers c

/-! ## Law over time -/

/-- A rule with the period it is in force. -/
structure Versioned (Case Out : Type) where
  rule : Rule Case Out
  period : InForce

structure VLaw (Case Out : Type) where
  versions : List (Versioned Case Out)
  clash : Out → Out → Prop

/-- The law in force on day `d`: an ordinary `Law`, so everything above applies to it. -/
def VLaw.onDay {Case Out : Type} (L : VLaw Case Out) (d : Day) : Law Case Out where
  rules := (L.versions.filter fun v => v.period.on d).map (·.rule)
  clash := L.clash

theorem VLaw.onDay_mem {Case Out : Type} (L : VLaw Case Out) (d : Day) (r : Rule Case Out)
    (h : r ∈ (L.onDay d).rules) : ∃ v ∈ L.versions, v.period.on d = true ∧ v.rule = r := by
  simp only [onDay, List.mem_map, List.mem_filter] at h
  obtain ⟨v, ⟨hv, hf⟩, rfl⟩ := h
  exact ⟨v, hv, hf, rfl⟩

end LawCore
