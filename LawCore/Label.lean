/-!
# Labels as numbers

Section labels (`31.03`, `42A.054`, `90Q.1`) are strings, and the kernel
compares strings slowly. `keyOf` turns a label into one natural number, and
the kernel compares numbers fast (`Nat.beq` is backed by GMP).

`keyOf` is for the *generator*: it runs as compiled code (`#eval`, `#guard`)
and writes the resulting numbers into the data. The kernel never evaluates
`keyOf` itself (`String.toUpper` and `String.toUTF8` do not reduce there); it
only compares the numbers the generator wrote.
-/

namespace LawCore

/-- A label's key: its upper-cased UTF-8 bytes read as one big-endian number.
Case is folded on purpose: "42a.054" and "42A.054" name the same section in
every corpus seen so far. A corpus where case matters should key on the
label as printed. -/
def keyOf (label : String) : Nat :=
  label.toUpper.toUTF8.foldl (fun acc b => acc * 256 + b.toNat) 0

#guard keyOf "42a.054" == keyOf "42A.054"
#guard keyOf "31.03" != keyOf "31.04"
#guard keyOf "1" == 0x31

end LawCore
