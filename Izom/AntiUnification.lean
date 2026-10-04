import Izom.NativeTerm
namespace Izom.Plotkin
variable {sig : Signature} {V : sig.sort → Type} {s : sig.sort}

/-- `specific` is obtained by actual term substitution in `general`. -/
def InstanceOf (specific general : Term sig V s) : Prop :=
  ∃ θ : Substitution sig V V, substitute θ general = specific

def CommonGeneralization (samples : List (Term sig V s)) (candidate : Term sig V s) : Prop :=
  ∀ sample ∈ samples, InstanceOf sample candidate

def LeastGeneralGeneralization (samples : List (Term sig V s))
    (candidate : Term sig V s) : Prop :=
  CommonGeneralization samples candidate ∧
  ∀ other, CommonGeneralization samples other → InstanceOf candidate other

@[refl] theorem InstanceOf.refl (t : Term sig V s) : InstanceOf t t :=
  ⟨identity, substitute_identity t⟩

theorem InstanceOf.trans {a b c : Term sig V s}
    (ab : InstanceOf a b) (bc : InstanceOf b c) : InstanceOf a c := by
  obtain ⟨θ, hθ⟩ := ab
  obtain ⟨ρ, hρ⟩ := bc
  refine ⟨compose ρ θ, ?_⟩
  rw [← substitute_compose, hρ, hθ]

/-- Reconstruction uses the actual returned row at each original input index. -/
def Reconstructs (samples : List (Term sig V s)) (candidate : Term sig V s)
    (returned : List (Substitution sig V V)) : Prop :=
  returned.length = samples.length ∧
  ∀ (i : Nat) (θ : Substitution sig V V) (sample : Term sig V s), returned[i]? = some θ → samples[i]? = some sample →
    substitute θ candidate = sample

theorem reconstructs_common {samples : List (Term sig V s)} {candidate : Term sig V s}
    {returned : List (Substitution sig V V)} (roundTrip : Reconstructs samples candidate returned) :
    CommonGeneralization samples candidate := by
  intro sample member
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp member
  have bound : i < returned.length := by
    rw [roundTrip.1]
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hi
    exact bound
  exact ⟨returned[i], roundTrip.2 i returned[i] sample (by simp) hi⟩

/-- Leastness directly gives the substitution from any common comparison term. -/
theorem least_specializes_comparison {samples : List (Term sig V s)}
    {candidate comparison : Term sig V s}
    (least : LeastGeneralGeneralization samples candidate)
    (common : CommonGeneralization samples comparison) :
    ∃ θ : Substitution sig V V, substitute θ comparison = candidate := least.2 comparison common

/-- Every instance of the AU result is also an instance of any common generalizer. -/
theorem instance_preserves_comparison {samples : List (Term sig V s)}
    {candidate comparison instantiatedTerm : Term sig V s}
    (least : LeastGeneralGeneralization samples candidate)
    (common : CommonGeneralization samples comparison)
    (instantiated : InstanceOf instantiatedTerm candidate) : InstanceOf instantiatedTerm comparison :=
  instantiated.trans (least.2 comparison common)

/-- A proof-carrying result specification, not an assumed AU implementation.
A producer must establish both actual returned reconstruction and leastness. -/
structure AUResult (samples : List (Term sig V s)) where
  candidate : Term sig V s
  returned : List (Substitution sig V V)
  reconstructs : Reconstructs samples candidate returned
  least : LeastGeneralGeneralization samples candidate

end Izom.Plotkin

namespace Izom.Plotkin
variable {sig : Signature} {V : sig.sort → Type}

/-- Actual AU leastness preserves any fixed operation of a common generalizer.
There is no separate fixed-syntax assumption. -/
theorem least_preserves_operation (samples : List (Term sig V (sig.codomain op)))
    (candidate : Term sig V (sig.codomain op))
    (args : (i : Fin (sig.arity op)) → Term sig V (sig.domain op i))
    (least : LeastGeneralGeneralization samples candidate)
    (common : CommonGeneralization samples (.app op args)) :
    ∃ operands, candidate = .app op operands := by
  obtain ⟨θ, specializes⟩ := least_specializes_comparison least common
  exact ⟨fun i => Izom.Plotkin.substitute θ (args i), specializes.symm⟩

/-- Specialization commutes with the supplied primitive grounding. -/
theorem reconstructed_meaning {s : sig.sort} {W D : sig.sort → Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (environment : (s : sig.sort) → W s → D s)
    (candidate : Term sig V s) (record : Term sig W s)
    (θ : Substitution sig V W) (roundTrip : substitute θ candidate = record) :
    interpret primitive (fun s x => interpret primitive environment (θ s x)) candidate =
      interpret primitive environment record := by
  rw [← interpret_substitute, roundTrip]

end Izom.Plotkin

namespace Izom.Plotkin
variable {sig : Signature} {V : sig.sort → Type}

/-- An actual operation occurrence at an operand path in native term syntax. -/
inductive OperationAt : List Nat → sig.operator → {s : sig.sort} → Term sig V s → Prop where
  | root (op : sig.operator)
      (args : (i : Fin (sig.arity op)) → Term sig V (sig.domain op i)) :
      OperationAt [] op (.app op args)
  | child (parent : sig.operator)
      (args : (i : Fin (sig.arity parent)) → Term sig V (sig.domain parent i))
      (i : Fin (sig.arity parent)) {path : List Nat} {op : sig.operator}
      (atChild : OperationAt path op (args i)) :
      OperationAt (i.val :: path) op (.app parent args)

theorem OperationAt.substitute {path : List Nat} {op : sig.operator} {s : sig.sort}
    {t : Term sig V s} (atOp : OperationAt path op t)
    (θ : Substitution sig V V) : OperationAt path op (substitute θ t) := by
  induction atOp with
  | root op args => exact .root op (fun i => Izom.Plotkin.substitute θ (args i))
  | child parent args i atChild ih =>
    exact .child parent (fun i => Izom.Plotkin.substitute θ (args i)) i ih

/-- The existing fixed-syntax argument, generalized to whole native operation nodes. -/
theorem least_preserves_operation_at {s : sig.sort} {samples : List (Term sig V s)}
    {candidate comparison : Term sig V s} {path : List Nat} {op : sig.operator}
    (least : LeastGeneralGeneralization samples candidate)
    (common : CommonGeneralization samples comparison)
    (fixed : OperationAt path op comparison) : OperationAt path op candidate := by
  obtain ⟨θ, specializes⟩ := least_specializes_comparison least common
  rw [← specializes]
  exact fixed.substitute θ

theorem instance_preserves_operation_at {s : sig.sort} {samples : List (Term sig V s)}
    {candidate comparison record : Term sig V s} {path : List Nat} {op : sig.operator}
    (least : LeastGeneralGeneralization samples candidate)
    (common : CommonGeneralization samples comparison)
    (fixed : OperationAt path op comparison)
    (instantiated : InstanceOf record candidate) : OperationAt path op record := by
  obtain ⟨θ, specializes⟩ := instantiated
  rw [← specializes]
  exact (least_preserves_operation_at least common fixed).substitute θ

end Izom.Plotkin
