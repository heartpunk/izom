namespace Izom.Plotkin

/-- A many-sorted operation signature; AU has no knowledge of the operators. -/
structure Signature where
  sort : Type
  operator : Type
  arity : operator → Nat
  domain : (op : operator) → Fin (arity op) → sort
  codomain : operator → sort

inductive Term (sig : Signature) (V : sig.sort → Type) : sig.sort → Type where
  | var {s} (name : V s) : Term sig V s
  | app (op : sig.operator) (args : (i : Fin (sig.arity op)) → Term sig V (sig.domain op i)) :
      Term sig V (sig.codomain op)

abbrev Substitution (sig : Signature) (V W : sig.sort → Type) :=
  (s : sig.sort) → V s → Term sig W s

def substitute {sig : Signature} {V W : sig.sort → Type}
    {s : sig.sort} (θ : Substitution sig V W) : Term sig V s → Term sig W s
  | .var x => θ _ x
  | .app op args => .app op (fun i => substitute θ (args i))

def identity {sig : Signature} {V : sig.sort → Type} : Substitution sig V V :=
  fun _ x => .var x

def compose {sig : Signature} {U V W : sig.sort → Type}
    (θ : Substitution sig U V) (ρ : Substitution sig V W) : Substitution sig U W :=
  fun s x => substitute ρ (θ s x)

@[simp] theorem substitute_identity {sig : Signature} {V : sig.sort → Type}
    {s : sig.sort} (t : Term sig V s) : substitute identity t = t := by
  induction t with
  | var => rfl
  | app op args ih => simp only [substitute, ih]

theorem substitute_compose {sig : Signature} {U V W : sig.sort → Type}
    (θ : Substitution sig U V) (ρ : Substitution sig V W) {s : sig.sort} (t : Term sig U s) :
    substitute ρ (substitute θ t) = substitute (compose θ ρ) t := by
  induction t with
  | var => rfl
  | app op args ih => simp only [substitute, ih]

/-- Primitive grounding is a parameter. Composite meaning is its term fold. -/
def interpret {sig : Signature} {V D : sig.sort → Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (environment : (s : sig.sort) → V s → D s) {s : sig.sort} :
    Term sig V s → D s
  | .var x => environment _ x
  | .app op args => primitive op (fun i => interpret primitive environment (args i))

theorem interpret_substitute {sig : Signature} {V W D : sig.sort → Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (environment : (s : sig.sort) → W s → D s)
    (θ : Substitution sig V W) {s : sig.sort} (t : Term sig V s) :
    interpret primitive environment (substitute θ t) =
      interpret primitive (fun s x => interpret primitive environment (θ s x)) t := by
  induction t with
  | var => rfl
  | app op args ih => simp only [substitute, interpret, ih]

/-- Substitution preserves a fixed operation and recursively specializes its operands. -/
@[simp] theorem substitute_app {sig : Signature} {V W : sig.sort → Type}
    (θ : Substitution sig V W) (op : sig.operator)
    (args : (i : Fin (sig.arity op)) → Term sig V (sig.domain op i)) :
    substitute θ (.app op args) = .app op (fun i => substitute θ (args i)) := rfl

end Izom.Plotkin
