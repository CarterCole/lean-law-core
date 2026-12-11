/-!
# Lookup by position

All three corpora this library grew out of (US, Canada, Texas) check a
reference the same way: the generator writes down *where* the target sits
(its position in a list), and the kernel checks the one entry at that
position instead of searching the list. On corpora of a hundred thousand
sections the search form runs the kernel out of memory; the position form
does not.

`nth` is that lookup, written by structural recursion so `decide` and
`#guard` evaluate it in the kernel without unfolding library lemmas.
-/

namespace LawCore

/-- The entry at position `i`, counted from 0. -/
def nth {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nth as n

theorem mem_of_nth {α : Type u} : ∀ {xs : List α} {i : Nat} {a : α}, nth xs i = some a → a ∈ xs
  | [], _, _, h => by simp [nth] at h
  | x :: _, 0, a, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
  | _ :: xs, i + 1, _, h => by
      simp only [nth] at h
      exact List.mem_cons_of_mem _ (mem_of_nth h)

end LawCore
