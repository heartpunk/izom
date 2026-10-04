import Izom.NativeTerm
namespace Izom.Plotkin

/-- Exact ordered disagreement columns, including the sort and whole subterms. -/
structure Column (sig : Signature) (V : sig.sort → Type) (count : Nat) where
  sort : sig.sort
  values : Fin count → Term sig V sort

/-- Matching a column reuses its ID; a new column gets the next fresh ID.
Computable equality is an explicit requirement, never Classical.decEq. -/
def memoize {sig : Signature} {V : sig.sort → Type} {count : Nat}
    [DecidableEq (Column sig V count)] (memo : List (Column sig V count))
    (column : Column sig V count) : List (Column sig V count) × Nat :=
  match memo.findIdx? (fun entry => decide (entry = column)) with
  | some id => (memo, id)
  | none => (memo ++ [column], memo.length)

theorem memoize_lookup {sig : Signature} {V : sig.sort → Type} {count : Nat}
    [DecidableEq (Column sig V count)] (memo : List (Column sig V count))
    (column : Column sig V count) :
    (memoize memo column).1[(memoize memo column).2]? = some column := by
  cases h : memo.findIdx? (fun entry => decide (entry = column)) with
  | none => simp [memoize, h]
  | some id =>
    have entry : ∀ (xs : List (Column sig V count)) (i : Nat),
        xs.findIdx? (fun e => decide (e = column)) = some i → xs[i]? = some column := by
      intro xs
      induction xs with
      | nil => intro i found; simp at found
      | cons head tail ih =>
        intro i found
        by_cases equal : head = column
        · subst head
          have zero : i = 0 := by simpa [List.findIdx?_cons] using found.symm
          subst i
          rfl
        · cases rest : tail.findIdx? (fun e => decide (e = column)) with
          | none => simp [List.findIdx?_cons, equal, rest] at found
          | some j =>
            have next : i = j + 1 := by
              simpa [List.findIdx?_cons, equal, rest] using found.symm
            subst i
            exact ih j rest
    simpa [memoize, h] using entry memo id h

/-- Runtime lookup reads the correct sample's subterm from an allocated column. -/
def memoBinding {sig : Signature} {V : sig.sort → Type} {count : Nat}
    [DecidableEq sig.sort] (memo : List (Column sig V count)) (sample : Fin count)
    (s : sig.sort) (id : Nat) : Option (Term sig V s) := do
  let column ← memo[id]?
  if h : column.sort = s then return h ▸ column.values sample else none

theorem memoBinding_reconstructs {sig : Signature} {V : sig.sort → Type} {count : Nat}
    [DecidableEq sig.sort] (memo : List (Column sig V count)) (id : Nat)
    (column : Column sig V count) (found : memo[id]? = some column)
    (sample : Fin count) :
    memoBinding memo sample column.sort id = some (column.values sample) := by
  simp [memoBinding, found]

end Izom.Plotkin
