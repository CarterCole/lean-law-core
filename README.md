![LEAN LAW CORE](.github/banner.png)

# lean-law-core

Shared Lean 4 definitions for formalizing a body of law: the structure of a
code, cross-references the kernel can check, the vocabulary of rules, exact
amounts and dates, and the faults these checks find. Core Lean only, no
Mathlib. Builds on Lean 4.23 through 4.36.

It grew out of comparing three projects that each built the same
foundations independently:

- [lexifina/lean-us-law](https://github.com/lexifina/lean-us-law): US federal
  law and state law (CC0). The method came from here first.
- [richardsondx/lean-canadian-law](https://github.com/richardsondx/lean-canadian-law):
  Canadian federal law, English and French (MIT).
- texas-law-lean: the Texas Constitution and codes, Harris County and
  Houston ordinances, and Texas cases.

Not legal advice.

## What is here

| Module | What it gives you | Comes from |
|---|---|---|
| `LawCore.Nth` | `nth`, lookup by position, and `mem_of_nth` | all three (the same function in each) |
| `LawCore.Label` | `keyOf`: a section label as one `Nat`, for fast kernel comparison | Texas |
| `LawCore.Status` | `inForce`, `repealed`, `reserved`, ... | US |
| `LawCore.Structure` | `Provision`, `Part`, `Loc`, `Ref`, `PartRef`; `absent` and `Duplicate` certificates; soundness theorems (`Ref.ok_sound`, `absent_sound`, ...) | all three, merged |
| `LawCore.Norm` | `Force` (must / must not / may / need not, and which clash), `Kind`, `OverrideKind`, `Norm` | US, Canada, Texas |
| `LawCore.Quantity` | `Cents`, and `Amount`, an exact rational | Texas, Canada |
| `LawCore.Day` | `date y m d` the kernel can compute with; weekdays; `InForce` periods | Texas |
| `LawCore.Logic` | `Rule`, `Law`, `Consistent`, `Complete`, `Contradiction`, `Gap`, law on a given day | US (adapted) |
| `LawCore.Held` | `Held.of`: how a cited provision stood on the day the citing words came into force (ended after, on or before that day, started later, never printed), as decidable propositions | Canada and Switzerland rechecks |
| `LawCore.CaseLaw` | `OpenQuestion`, opaque `Settled`, `Ruling`: questions the text leaves open and the courts' answers | Texas |
| `LawCore.Fault` | `FaultKind` and `FaultFamily`, for tagging results across jurisdictions | US (subset) |
| `LawCore.Example` | a toy two-code corpus checked end to end | |
| `LawCore.Verdict` | `Verdict` (yes / no / unknown, strong Kleene) and `Belnap` (adds `both`: an antinomy) | Indonesia, Japan tax; lean-lex |
| `LawCore.Default` | Catala's default calculus: `Default`, `Outcome` (value / empty / conflict), `Conflict` certificates; `Standing.Prevails` for lex superior, specialis, posterior | Catala; lean-lex; Lexifina |
| `LawCore.Reading` | `OpenTerm`: an open word as a parameter with named readings; `robust`, `Divergence`, and a `Verdict` across readings | leandro, konflikt-lesarten, Lexifina |
| `LawCore.Basis` | `Basis` (kernel / compiled / text / reading / precedent / fact / assumption), `Finding`, proved findings kept apart from read ones; Bommarito's `Level` | leandro; the Lean Law Map |
| `LawCore.Calc` | properties for every input: `Monotone`, `Cliff`, `NetMonotone`, `StepBounded`; differential checks (`agreeOn`, `Oracle`) | eu-law-lean, fr-law-formal, Lexifina tax models, uk-tax-lean |
| `LawCore.Interop` | the other libraries' core types, mirrored, with proved `Iso` / `Embed` / `Classify` maps | see below |
| `LawCore.Controls` | negative controls: each new check finds a planted fault and passes its repair | Wales; Lexifina `Logic/Controls.lean` |

## How the three compare

**The trick they share.** Every project checks a reference the same way: the
generator writes down the target's *position* in its list, and the kernel
checks the one entry there instead of searching. Searching runs the kernel
out of memory on a big code; Canada measured it on the Criminal Code. All
three wrote their own `nth` and their own proof that a hit at a position is
a member of the list. `LawCore.Structure` is that pattern, written once.

| | US | Canada | Texas |
|---|---|---|---|
| A provision | `Sec`: id, status, subdivision paths with status | `Section`: schedule context, label, subdivisions as `"kind:label"` strings | `Section`: numeric key, label, heading, subdivision count |
| Grouping | none: sections are found through a `Loc` | `Instr` (one Act or regulation), with its references inside | `Chapter`, with `Code` an inductive of the 31 codes |
| Label comparison | strings | strings | numbers (`keyOf`) |
| Reference | `Ref`: `Loc` to `Loc`, checked that the target exists *and is in force* | `(site, target, position)` triples in three lists (internal, external, definition) | `SecRef` and `ChapRef`: code, key, chapter and section positions |
| Fault certificates | rich `Evidence` per fault kind | lists of faults that should be empty | `Dangling` (absent everywhere) and `Duplicate` |
| Rule kinds | `NKind`, 14 | `RuleKind`, 9, plus `OverrideKind` | `Kind`, 30 (Harris County) |
| Amounts | strings | exact rationals | cents; typed `Qty` with units |
| Dates | `Nat` days | none | `Day`, computable calendar dates |
| Case law | holdings used as evidence of a fault | none | `OpenQuestion` / `Settled` / `Ruling` |
| Toolchain | 4.35 | 4.23 | 4.36 |

**Rule kinds.** `LawCore.Kind` is the union of the three, with duplicates
merged under one name:

| `LawCore.Kind` | US `NKind` | Canada `RuleKind` | Texas (Harris) `Kind` |
|---|---|---|---|
| `duty` | `duty` | `duty` | `obligation` |
| `prohibition` | `prohibition` | `prohibition` | `prohibition` |
| `permission` | `permission` | `permission` | `permission` |
| `exemption` | `exemption` | `exemption` | `exemption` |
| `power` | `power` | `power` | `power` |
| `right` | `right` | | |
| `definition` | `definition` | `definition` | `definition` |
| `construction` | | | `construction` |
| `scope` | | `applicationGate` | `scope` |
| `saving` | | `saving` | |
| `penalty` | `penalty` | `penalty` | `penalty` |
| `procedure` | `procedure` | | `procedure` |
| `deadline`, `fee`, `standard`, `eligibility`, `composition`, `liability` | | | same names |
| `establishment` | `establishment` | | `establishment` |
| `appropriation` | `appropriation` | | |
| `effect` | `effect` | | `effective`, `amendment`, `severability`, `validity` |
| `purpose` | `purpose` | | `purpose` |
| `other` | `other` | | the rest |

A project keeps its own finer kinds and maps them with a function
`MyKind → LawCore.Kind`, so counts line up across jurisdictions.

## Techniques taken from the Lean Law Map

The [Lean Law Map](https://lszoszk.github.io/lean-law-map/) catalogues
Lean projects for law by route (A reference, B executable, C reasoning, D
logic) and by technique. The modules added in this round take the best of
B and C:

* **Defeasibility** (`Default`). Rules and their exceptions are written as
  the statute writes them, with Catala's semantics. Two exceptions that both
  apply give a provable `Conflict` naming both provisions, not a silent
  first-match.
* **Explicit unknown** (`Verdict`, `Belnap`). Missing facts give `unknown`,
  and provisions that disagree give `both`.
* **Open texture** (`Reading`). An open word is a parameter. A result is
  stated as law only when it holds under every reading a court could
  adopt. Otherwise a `Divergence` names the two readings that split it.
* **Proved vs read** (`Basis`). Every finding says whether the kernel
  proved it or whether it rests on a reading, a precedent or a fact. A
  proved finding at Bommarito's L4 (judgment) is rejected as malformed.
* **Properties for all inputs** and **differential checks** (`Calc`).
  Monotonicity and no-cliff proofs, and agreement with a published table
  of an official calculator's outputs.
* **Deontic types with a semantics** (`Norm`). `Force.clash_iff` proves
  that two forces clash exactly when no lawful conduct satisfies both, so
  the clash table is derived rather than asserted.
* **Negative controls** (`Controls`). Every check is shown to fail on a
  planted fault before its passing results count.

Nothing here uses `native_decide`, and every theorem rests only on
`propext` and `Quot.sound`.

## Interop: equivalence classes with the other libraries

`LawCore.Interop` mirrors each library's core types (same constructors,
same order) and proves how they map to `LawCore`:

| Library | Its type | `LawCore` | Map |
|---|---|---|---|
| lexifina/lean-us-law | `Logic.Norm` | `Force` | `Iso`; clash tables equal |
| | `UsLaw.NKind` | `Kind` | `Embed` |
| richardsondx/lean-canadian-law | `RuleKind` | `Kind` | `Embed` (`applicationGate` is `scope`) |
| | `OverrideKind` | `OverrideKind` | `Iso` |
| | `Amount` | `Amount` | `Iso`; equality preserved |
| Flecart/deontic | `DeonticOp` × polarity | `Force` | `Classify`: `P`, `Pw`, `Ps` are one class |
| santiberis/lean-lex | `Belnap` | `Belnap` | `Iso`; `merge` preserved |
| | `NormRank` | `Standing.rank` | its `defeats` is `Standing.Prevails` |
| franklinbaldo/leandro | `PremiseKind` | `Basis` | `Classify` onto the non-mechanical bases |
| | `Stability` | `Stability` | `Iso` |
| Catala | default terms | `Default` | same semantics |

An `Iso` loses nothing either way, and an `Embed` is a sub-vocabulary. A
`Classify` is many-to-one: its equivalence classes are a core `Setoid`
(`Classify.setoid`), and what it forgets is stated. For example, Flecart's
weak and strong permissions ask the same of conduct and differ only in how
they were derived.

To connect your library, prove once that your type matches the mirror:
`def toMirror : MyLib.Norm → LawCore.Interop.Lexifina.Norm` by cases,
with `rfl` round trips. Every map above then applies.

`python3 tools/check_mirrors.py` refetches each upstream type and fails if
its constructors have changed.

## Using it

In your `lakefile.toml`:

```toml
[[require]]
name = "lean-law-core"
git = "https://github.com/CarterCole/lean-law-core"
rev = "main"
```

Then `import LawCore`. A corpus is a function from your type of code names
to `List Part`. A generator writes each reference as a `Ref` carrying
positions, and one theorem per shard closes it:

```lean
theorem refs_sound : myRefs.all (Ref.ok corpus) = true := by decide
-- then Ref.all_sound refs_sound : ∀ r ∈ myRefs, Has ... ∧ Live ...
```

See `LawCore/Example.lean`.

## What a proof here does and does not say

The kernel proves facts about the data: a citation names a section that is
in the data, a number appears twice, two encoded rules clash. It does not
prove that the data matches the official text (the generators and their
quote checks do that), or that a reading of a rule is the right one (a human
reader does that). Every project that uses this should say the same in its
own README.

## License

MIT. The parts adapted from `lean-us-law` were CC0 there.
