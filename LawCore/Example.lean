import LawCore.Structure

/-!
# A two-code toy corpus, checked the way the real ones are

Keys are written as literals here; a real generator computes them with
`keyOf` and writes the numbers into the data.
-/

namespace LawCore.Example

inductive Code where
  | PE | GV
  deriving DecidableEq, Repr

/-- Penal Code ch. 31: § 31.01 with (1) and (2), § 31.03 with (a) and (e)/(4). -/
def penal : List Part :=
  [{ key := 31, label := "31", title := "Theft",
     provisions := [
       { key := 3101, label := "31.01", subs := [("1", .inForce), ("2", .inForce)] },
       { key := 3102, label := "31.02", status := .repealed },
       { key := 3103, label := "31.03", subs := [("a", .inForce), ("e", .inForce), ("e/4", .inForce)] }] }]

def gov : List Part :=
  [{ key := 531, label := "531", provisions := [{ key := 531001, label := "531.001", status := .repealed }] }]

def corpus : Code → List Part
  | .PE => penal
  | .GV => gov

/-- § 31.03(e)(4) cites § 31.01(2): sound. -/
def good : Ref Code :=
  { src := { body := .PE, part := 0, prov := 2, key := 3103, sub := some (2, "e/4") },
    dst := { body := .PE, part := 0, prov := 0, key := 3101, sub := some (1, "2") } }

theorem good_ok : good.ok corpus = true := by decide

example : Has corpus .PE 3103 "e/4" ∧ Live corpus .PE 3101 "2" := Ref.ok_sound good_ok

/-- A citation to repealed § 31.02 exists but is not in force. -/
def toRepealed : Ref Code := { good with dst := { body := .PE, part := 0, prov := 1, key := 3102 } }

example : toRepealed.ok corpus = false := by decide

/-- Nothing in the Government Code is numbered 531.0204. -/
theorem stale : ¬ Has corpus .GV 5310204 ∧ ¬ HasPart corpus .GV 5310204 :=
  absent_sound (by decide)

end LawCore.Example
