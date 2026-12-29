import Izom.NativeTerm
import Izom.Coverage

/-!
A Glarp is a callable with typed inputs and outputs, opaque at this level.
A Glorp enriches it with semantic observations without binding arguments.

A Flarp is trace evidence about Glarps, not yet a semantic description of how
their applications compose. A Florp supplies that description: it binds arguments
and composes applications of Glorps. Concrete and symbolic Florps use the same
callables. Flarp names the evidence here; it is not a Lean type in this module.

This module proves grounding and valuation correspondence. FlorpVoogd connects
the definitions to the Voogd algebra. FlorpRecoveryGoal proves `recover_florp`
under the stated reference, coverage, anti-unification, and replay premises.
-/
namespace ISARecovery.Explorp

structure Glarp (Kind : Type) (Value : Kind → Type) (Error : Type) where
  inputCount : Nat
  inputKind : Fin inputCount → Kind
  outputCount : Nat
  outputKind : Fin outputCount → Kind
  run : ((i : Fin inputCount) → Value (inputKind i)) →
    Except Error ((j : Fin outputCount) → Value (outputKind j))

abbrev Glarp.Inputs {Kind : Type} {Value : Kind → Type} {Error : Type}
    (g : Glarp Kind Value Error) := (i : Fin g.inputCount) → Value (g.inputKind i)
abbrev Glarp.Outputs {Kind : Type} {Value : Kind → Type} {Error : Type}
    (g : Glarp Kind Value Error) := (j : Fin g.outputCount) → Value (g.outputKind j)

structure Read (Kind : Type) (Value Cell : Kind → Type) where
  kind : Kind
  cell : Cell kind
  value : Value kind

structure Write (Kind : Type) (Value Cell : Kind → Type) where
  kind : Kind
  outputIndex : Nat
  cell : Cell kind
  value : Value kind

/-- Enrichment of the function, not a record of one execution. All observations
    take arguments when called; none of these fields fixes a particular value. -/
structure Glorp (Kind : Type) (Value Cell : Kind → Type) (Error : Type) where
  glarp : Glarp Kind Value Error
  testOutputs : List (Fin glarp.outputCount)
  branchInputs : List (Fin glarp.inputCount)
  observeReads : glarp.Inputs → List (Read Kind Value Cell)
  observeWrites : glarp.Inputs → glarp.Outputs → List (Write Kind Value Cell)
  branchDecision : Option (glarp.Inputs → glarp.Outputs → Bool)

structure Oracle (Kind : Type) (Value Cell : Kind → Type) (Error : Type) where
  enrich : Glarp Kind Value Error → Glorp Kind Value Cell Error
  preservesFunction : ∀ g, (enrich g).glarp = g

/-- No arguments, execution, or particular observations are needed to glorpify. -/
def glorpify {Kind : Type} {Value Cell : Kind → Type} {Error : Type}
    (oracle : Oracle Kind Value Cell Error) (g : Glarp Kind Value Error) :
    Glorp Kind Value Cell Error := oracle.enrich g

inductive Control (Location Exit : Type) where
  | next (location : Location)
  | exit (result : Exit)

structure Configuration (State Location Exit : Type) where
  state : State
  control : Control Location Exit

inductive Source {Kind : Type} (Cell : Kind → Type) (kind : Kind) where
  | state (cell : Cell kind)
  | result (producer outputIndex : Nat)
  | constant

structure TestLink where
  producer : Nat
  outputIndex : Nat
  consumerInputIndex : Nat

/-- Particular arguments, observations, destinations, and inter-application links
    belong to Florp. The operation is the same Glorp in concrete/symbolic uses. -/
structure Application (Kind : Type) (Value Argument Cell : Kind → Type)
    (Location Exit Error : Type) where
  operation : Glorp Kind Value Cell Error
  occurrence : Nat
  site : Location
  arguments : (i : Fin operation.glarp.inputCount) → Argument (operation.glarp.inputKind i)
  sources : (i : Fin operation.glarp.inputCount) → Source Cell (operation.glarp.inputKind i)
  expectedOutputs : (j : Fin operation.glarp.outputCount) → Argument (operation.glarp.outputKind j)
  destinations : (j : Fin operation.glarp.outputCount) → Option (Cell (operation.glarp.outputKind j))
  observedReads : List (Read Kind Argument Cell)
  observedWrites : List (Write Kind Argument Cell)
  links : List TestLink
  fallthrough : Location
  successors : List (Bool × Control Location Exit)
  outcome : Control Location Exit

inductive Florp (Kind : Type) (Value Argument Cell : Kind → Type)
    (Location Exit Error : Type) where
  | empty
  | step (application : Application Kind Value Argument Cell Location Exit Error)
  | seq (first second : Florp Kind Value Argument Cell Location Exit Error)
  | branch (application : Application Kind Value Argument Cell Location Exit Error)
      (suffix : Bool → Florp Kind Value Argument Cell Location Exit Error)

def Florp.applications {Kind : Type} {Value Argument Cell : Kind → Type}
    {Location Exit Error : Type} : Florp Kind Value Argument Cell Location Exit Error →
    List (Application Kind Value Argument Cell Location Exit Error)
  | .empty => []
  | .step a => [a]
  | .seq first second => first.applications ++ second.applications
  | .branch a suffix => a :: ((suffix false).applications ++ (suffix true).applications)

/-- Agreement concerns every callable in the representation, including both
branch suffixes. The chosen successor still depends on the particular inputs. -/
def Oracle.Agrees {Kind : Type} {Value Argument Cell : Kind → Type}
    {Location Exit Error : Type} (oracle : Oracle Kind Value Cell Error)
    (f : Florp Kind Value Argument Cell Location Exit Error) : Prop :=
  ∀ a ∈ f.applications, oracle.enrich a.operation.glarp = a.operation

section Mapping
variable {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}

def Application.map (values : (s : Kind) → A s → B s)
    (a : Application Kind Value A Cell Location Exit Error) :
    Application Kind Value B Cell Location Exit Error where
  operation := a.operation
  occurrence := a.occurrence
  site := a.site
  arguments := fun i => values _ (a.arguments i)
  sources := a.sources
  expectedOutputs := fun j => values _ (a.expectedOutputs j)
  destinations := a.destinations
  observedReads := a.observedReads.map fun r => ⟨r.kind, r.cell, values _ r.value⟩
  observedWrites := a.observedWrites.map fun w => ⟨w.kind, w.outputIndex, w.cell, values _ w.value⟩
  links := a.links
  fallthrough := a.fallthrough
  successors := a.successors
  outcome := a.outcome

def Florp.map (values : (s : Kind) → A s → B s) :
    Florp Kind Value A Cell Location Exit Error → Florp Kind Value B Cell Location Exit Error
  | .empty => .empty
  | .step a => .step (a.map values)
  | .seq first second => .seq (first.map values) (second.map values)
  | .branch a suffix => .branch (a.map values) (fun choice => (suffix choice).map values)
end Mapping

/-- Storage and function encoding are supplied by the lowest-level carrier. -/
structure Carrier (Kind : Type) (Value Cell : Kind → Type) (State Encoding Error : Type) where
  read : State → (s : Kind) → Cell s → Value s
  write : State → (s : Kind) → Cell s → Value s → State
  encode : Glarp Kind Value Error → Encoding
  decode : Encoding → Option (Glarp Kind Value Error)
  decodeEncode : ∀ g, decode (encode g) = some g

section ConcreteReplay
variable {Kind State Location Exit Encoding Error : Type} {Value Cell : Kind → Type}
local notation "App" => Application Kind Value Value Cell Location Exit Error
local notation "Concrete" => Florp Kind Value Value Cell Location Exit Error
local notation "Config" => Configuration State Location Exit

def updateOutputs (carrier : Carrier Kind Value Cell State Encoding Error)
    (a : App) (outputs : a.operation.glarp.Outputs) (state : State) : State :=
  (List.finRange a.operation.glarp.outputCount).foldl (fun current j =>
    match a.destinations j with
    | none => current
    | some cell => carrier.write current _ cell (outputs j)) state

/-- Expected outputs do NOT drive replay. The callable glarp computes outputs.
    Fault/missing-successor fallbacks are rejected by the admission condition. -/
def effect (carrier : Carrier Kind Value Cell State Encoding Error) (a : App) (s : Config) : Config :=
  match a.operation.glarp.run a.arguments with
  | .error _ => s
  | .ok outputs =>
    let control := match a.operation.branchDecision with
      | none => Control.next a.fallthrough
      | some decide =>
        match a.successors.find? (fun pair => pair.1 == decide a.arguments outputs) with
        | none => s.control
        | some pair => pair.2
    ⟨updateOutputs carrier a outputs s.state, control⟩

def resultSource (history : List App) (producer outputIndex : Nat) :
    Option ((s : Kind) × Value s) := do
  let a ← history[producer]?
  if h : outputIndex < a.operation.glarp.outputCount then
    some ⟨a.operation.glarp.outputKind ⟨outputIndex, h⟩, a.expectedOutputs ⟨outputIndex, h⟩⟩
  else none

def sourceAgrees (carrier : Carrier Kind Value Cell State Encoding Error)
    (history : List App) (state : State) (a : App) : Prop :=
  ∀ i, match a.sources i with
    | .constant => True
    | .state cell => a.arguments i = carrier.read state _ cell
    | .result producer outputIndex =>
      resultSource history producer outputIndex = some ⟨a.operation.glarp.inputKind i, a.arguments i⟩

def linkValid (history : List App) (consumer : App) (link : TestLink) : Prop :=
  ∃ producer, history[link.producer]? = some producer ∧
    producer.occurrence = link.producer ∧
    ∃ (output : Fin producer.operation.glarp.outputCount)
      (input : Fin consumer.operation.glarp.inputCount),
      output.val = link.outputIndex ∧ input.val = link.consumerInputIndex ∧
      output ∈ producer.operation.testOutputs ∧ input ∈ consumer.operation.branchInputs ∧
      consumer.sources input = .result link.producer link.outputIndex

def admitted (carrier : Carrier Kind Value Cell State Encoding Error)
    (history : List App) (a : App) (s : Config) : Prop :=
  a.occurrence = history.length ∧ s.control = .next a.site ∧
  sourceAgrees carrier history s.state a ∧
  (∀ link ∈ a.links, linkValid history a link) ∧
  ∃ outputs, a.operation.glarp.run a.arguments = .ok outputs ∧
    outputs = a.expectedOutputs ∧
    a.observedReads = a.operation.observeReads a.arguments ∧
    a.observedWrites = a.operation.observeWrites a.arguments outputs ∧
    (∀ r ∈ a.observedReads, r.value = carrier.read s.state r.kind r.cell) ∧
    (match a.operation.branchDecision with
      | none => a.outcome = .next a.fallthrough
      | some decide => (decide a.arguments outputs, a.outcome) ∈ a.successors) ∧
    (effect carrier a s).control = a.outcome

/-- Use the actual callable outputs to select the binary suffix. Admission
rejects faults and operations without a branch decision. -/
def branchChoice (a : App) : Bool :=
  match a.operation.glarp.run a.arguments, a.operation.branchDecision with
  | .ok outputs, some decide => decide a.arguments outputs
  | _, _ => false

def finalState (carrier : Carrier Kind Value Cell State Encoding Error) : Concrete → Config → Config
  | .empty, s => s
  | .step a, s => effect carrier a s
  | .seq first second, s => finalState carrier second (finalState carrier first s)
  | .branch a suffix, s => finalState carrier (suffix (branchChoice a)) (effect carrier a s)

/-- Applications on the selected path only; unselected suffixes never enter
execution history. -/
def executedApplications (carrier : Carrier Kind Value Cell State Encoding Error) :
    Concrete → Config → List App
  | .empty, _ => []
  | .step a, _ => [a]
  | .seq first second, s => executedApplications carrier first s ++
    executedApplications carrier second (finalState carrier first s)
  | .branch a suffix, s => a ::
    executedApplications carrier (suffix (branchChoice a)) (effect carrier a s)

/-- Finite conjunctions over callable results and test/branch links. No PC is
    stored in Glarp or Glorp; concrete and symbolic applications derive it. -/
def pc (carrier : Carrier Kind Value Cell State Encoding Error)
    (history : List App) : Concrete → Config → Prop
  | .empty, _ => True
  | .step a, s => admitted carrier history a s ∧ a.operation.branchDecision = none
  | .seq first second, s => pc carrier history first s ∧
    pc carrier (history ++ executedApplications carrier first s) second (finalState carrier first s)
  | .branch a suffix, s => admitted carrier history a s ∧
    (∃ decide, a.operation.branchDecision = some decide) ∧
    pc carrier (history ++ [a]) (suffix (branchChoice a)) (effect carrier a s)

def denotes (carrier : Carrier Kind Value Cell State Encoding Error)
    (history : List App) (f : Concrete) (initial final : Config) : Prop :=
  pc carrier history f initial ∧ finalState carrier f initial = final
end ConcreteReplay

section RecoveryInterface
variable {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
variable {State Location Exit Encoding Error : Type}

abbrev SymbolicFlorp (sig : Izom.Plotkin.Signature) (V D Cell : sig.sort → Type)
    (Location Exit Error : Type) :=
  Florp sig.sort D (Izom.Plotkin.Term sig V) Cell Location Exit Error
abbrev ConcreteFlorp (sig : Izom.Plotkin.Signature) (D Cell : sig.sort → Type)
    (Location Exit Error : Type) := Florp sig.sort D D Cell Location Exit Error

local notation "Symbolic" => SymbolicFlorp sig V D Cell Location Exit Error
local notation "Concrete" => ConcreteFlorp sig D Cell Location Exit Error
local notation "Config" => Configuration State Location Exit

def ground (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
    D (sig.codomain op)) (env : (s : sig.sort) → V s → D s) (f : Symbolic) : Concrete :=
  f.map (fun _ => Izom.Plotkin.interpret primitive env)
def specialize (θ : Izom.Plotkin.Substitution sig V V) (f : Symbolic) : Symbolic :=
  f.map (fun _ => Izom.Plotkin.substitute θ)

/-- AU variables receive the values of their corresponding reference expressions.
This constructs the candidate environment; it does not assert replay agreement. -/
def correspondingEnv
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) → D (sig.codomain op))
    (referenceEnv : (s : sig.sort) → V s → D s)
    (θ : Izom.Plotkin.Substitution sig V V) : (s : sig.sort) → V s → D s :=
  fun s x => Izom.Plotkin.interpret primitive referenceEnv (θ s x)

theorem Florp.map_map
    {Kind : Type} {Value A B C Cell : Kind → Type} {Location Exit Error : Type}
    (ab : (s : Kind) → A s → B s) (bc : (s : Kind) → B s → C s)
    (f : Florp Kind Value A Cell Location Exit Error) :
    (f.map ab).map bc = f.map (fun s x => bc s (ab s x)) := by
  induction f with
  | empty => rfl
  | step a =>
      simp only [Florp.map, Application.map, List.map_map]
      rfl
  | seq a b ihA ihB => simp only [Florp.map, ihA, ihB]
  | branch a suffix ih =>
      simp only [Florp.map, Application.map, List.map_map, ih]
      rfl

/-- Grounding a specialization and grounding its candidate in the corresponding
starting environment are the same construction, including all PC observations. -/
theorem ground_specialize
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) → D (sig.codomain op))
    (env : (s : sig.sort) → V s → D s)
    (θ : Izom.Plotkin.Substitution sig V V) (f : Symbolic) :
    ground primitive env (specialize θ f) =
      ground primitive (correspondingEnv primitive env θ) f := by
  unfold ground specialize
  rw [Florp.map_map]
  congr 1
  funext s t
  exact Izom.Plotkin.interpret_substitute primitive env θ t

/-- Structural shape erases values and retains Glorps, sources, destinations,
control locations, and combinators. It applies to concrete or symbolic Florps. -/
def Florp.shape
    {Kind : Type} {Value Argument Cell : Kind → Type} {Location Exit Error : Type}
    (f : Florp Kind Value Argument Cell Location Exit Error) :
    Florp Kind Value (fun _ => Unit) Cell Location Exit Error :=
  f.map (fun _ _ => ())

structure Reference where
  carrier : Carrier sig.sort D Cell State Encoding Error
  oracle : Oracle sig.sort D Cell Error
  primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) → D (sig.codomain op)
  inputEnv : Config → (s : sig.sort) → V s → D s
  /-- Source executions, independently of capture, class labels and AU. -/
  behavior : Concrete → Config → Config → Prop
  /-- Every source execution must already have the trusted enrichment. -/
  sound : ∀ f initial final, behavior f initial final →
    oracle.Agrees f ∧ denotes carrier [] f initial final
  /-- Once the source realizes a layout, replay must characterize it for
  *all* operands and configurations, including those never captured. -/
  completeOnLayout : ∀ g i j, behavior g i j → ∀ f initial final,
    f.shape = g.shape → oracle.Agrees f → denotes carrier [] f initial final →
    behavior f initial final
  encodeRecord : Concrete → Symbolic
  recordRoundTrip : ∀ f initial, ground primitive (inputEnv initial) (encodeRecord f) = f

structure CapturedExecution (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
    (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)) where
  initial : Config
  final : Config
  execution : Concrete
  source : ref.behavior execution initial final

namespace CapturedExecution
variable {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
    (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}

theorem feasible (cap : CapturedExecution ref) :
    denotes ref.carrier [] cap.execution cap.initial cap.final :=
  (ref.sound _ _ _ cap.source).2

theorem enriched (cap : CapturedExecution ref) : ref.oracle.Agrees cap.execution :=
  (ref.sound _ _ _ cap.source).1

end CapturedExecution

structure AUResult (samples : List Symbolic) where
  candidate : Symbolic
  returned : List (Izom.Plotkin.Substitution sig V V)
  length_eq : returned.length = samples.length
  reconstructs : ∀ (i : Nat) (θ : Izom.Plotkin.Substitution sig V V) (sample : Symbolic),
    returned[i]? = some θ → samples[i]? = some sample → specialize θ candidate = sample
  least : ∀ other : Symbolic, (∀ sample ∈ samples, ∃ θ, specialize θ other = sample) →
    ∃ θ, specialize θ other = candidate

/-- The supplied Plotkin substitutions reconstruct every sampled Florp. -/
theorem AUResult.sample_instance
    {samples : List Symbolic} (result : AUResult samples)
    (sample : Symbolic) (member : sample ∈ samples) :
    ∃ θ, specialize θ result.candidate = sample := by
  obtain ⟨i, atSample⟩ := List.mem_iff_getElem?.mp member
  have bound : i < result.returned.length := by
    rw [result.length_eq]
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atSample
    exact bound
  exact ⟨result.returned[i], result.reconstructs i result.returned[i] sample
    (by simp) atSample⟩

inductive ObservationSlot where
  | argument
  | output
  | read
  | write
inductive ObservationAspect where
  | term
  | operator

inductive Observation (sig : Izom.Plotkin.Signature) (V : sig.sort → Type) where
  | term : ((s : sig.sort) × Izom.Plotkin.Term sig V s) → Observation sig V
  | operator : sig.operator → Observation sig V

structure ObservationPosition where
  application : Nat
  slot : ObservationSlot
  index : Nat
  subtermPath : List Nat
  aspect : ObservationAspect := .term

def observeTermAt {s : sig.sort} (term : Izom.Plotkin.Term sig V s) (path : List Nat) :
    Option ((s : sig.sort) × Izom.Plotkin.Term sig V s) :=
  match path with
  | [] => some ⟨s, term⟩
  | n :: rest => match term with
    | .var _ => none
    | .app op args => if h : n < sig.arity op then observeTermAt (args ⟨n, h⟩) rest else none

def Application.observeValue
    {Kind : Type} {Value Argument Cell : Kind → Type} {Location Exit Error : Type}
    (a : Application Kind Value Argument Cell Location Exit Error)
    (slot : ObservationSlot) (index : Nat) : Option ((s : Kind) × Argument s) := do
  match slot with
  | .argument =>
    if h : index < a.operation.glarp.inputCount then
      some ⟨_, a.arguments ⟨index, h⟩⟩
    else none
  | .output =>
    if h : index < a.operation.glarp.outputCount then
      some ⟨_, a.expectedOutputs ⟨index, h⟩⟩
    else none
  | .read =>
    let r ← a.observedReads[index]?
    some ⟨_, r.value⟩
  | .write =>
    let w ← a.observedWrites[index]?
    some ⟨_, w.value⟩

def Florp.observeValue
    {Kind : Type} {Value Argument Cell : Kind → Type} {Location Exit Error : Type}
    (f : Florp Kind Value Argument Cell Location Exit Error)
    (position : ObservationPosition) : Option ((s : Kind) × Argument s) := do
  let a ← f.applications[position.application]?
  a.observeValue position.slot position.index

def observeRoot (f : Symbolic) (position : ObservationPosition) :
    Option ((s : sig.sort) × Izom.Plotkin.Term sig V s) :=
  f.observeValue position

def observeSubterm (f : Symbolic) (position : ObservationPosition) :
    Option ((s : sig.sort) × Izom.Plotkin.Term sig V s) := do
  let ⟨_, term⟩ ← observeRoot f position
  observeTermAt term position.subtermPath

def observeOperator : {s : sig.sort} → Izom.Plotkin.Term sig V s → Option sig.operator
  | _, .var _ => none
  | _, .app op _ => some op

/-- Observe either the whole expression or its operation name at the same
location. Coverage therefore preserves fixed operations independently of
whether their operands vary across executions. -/
def observe (f : Symbolic) (position : ObservationPosition) :
    Option (Observation sig V) := do
  let ⟨_, term⟩ ← observeSubterm f position
  match position.aspect with
  | .term => some (.term ⟨_, term⟩)
  | .operator => (observeOperator term).map Observation.operator

theorem Florp.shape_map
    {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}
    (values : (s : Kind) → A s → B s)
    (f : Florp Kind Value A Cell Location Exit Error) :
    (f.map values).shape = f.shape := by
  unfold Florp.shape
  rw [Florp.map_map]

/-- Symbolic layout is the same structural shape, not a second classification. -/
def layout (f : Symbolic) : Florp sig.sort D (fun _ => Unit) Cell Location Exit Error :=
  f.shape

/-- Grounding changes values only, so preserves structural shape. -/
theorem shape_ground
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) → D (sig.codomain op))
    (env : (s : sig.sort) → V s → D s) (f : Symbolic) :
    (ground primitive env f).shape = layout f := by
  exact Florp.shape_map _ f

/-- Encoding retains the shape of the concrete execution it records. -/
theorem Reference.layout_record
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    (f : Concrete) (initial : Config) : layout (ref.encodeRecord f) = f.shape := by
  rw [← shape_ground ref.primitive (ref.inputEnv initial) (ref.encodeRecord f), ref.recordRoundTrip]

/-- Plotkin substitution changes operands, not the operation/control layout. -/
theorem layout_specialize (θ : Izom.Plotkin.Substitution sig V V) (f : Symbolic) :
    layout (specialize θ f) = layout f := by
  exact Florp.shape_map _ f

structure CoveringExecutions (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
    (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)) where
  PathShape : Type
  /-- Class labels depend only on structural shape, never on operand values. -/
  classOfLayout : Florp sig.sort D (fun _ => Unit) Cell Location Exit Error → PathShape
  samples : PathShape → List (CapturedExecution ref)
  shapesAndControlsCovered : ∀ f initial final, ref.behavior f initial final →
    ∃ captured ∈ samples (classOfLayout f.shape), layout (ref.encodeRecord captured.execution) = layout (ref.encodeRecord f)
  separating : ∀ p, Izom.CoversClass observe layout
    (fun record => ∃ f initial final, ref.encodeRecord f = record ∧ ref.behavior f initial final)
    ((samples p).map fun captured => ref.encodeRecord captured.execution)
    (fun record => ∃ f initial final, classOfLayout f.shape = p ∧ ref.encodeRecord f = record ∧
      ref.behavior f initial final)

/-- The class of a concrete Florp is computed from its structural shape. -/
def CoveringExecutions.shape
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (f : Concrete) : covered.PathShape :=
  covered.classOfLayout f.shape

def sampleRecords {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
    (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (p : covered.PathShape) : List Symbolic :=
  (covered.samples p).map fun captured => ref.encodeRecord captured.execution

/-- Coverage extends the candidate's sampled operation/control layout to every
reference execution in the class. No whole-record reconstruction is required. -/
theorem CoveringExecutions.candidate_layout
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (p : covered.PathShape) (f : Concrete) (initial final : Config)
    (shapeEq : covered.shape f = p) (feasible : ref.behavior f initial final) :
    layout (au p).candidate = layout (ref.encodeRecord f) := by
  have coverage := covered.separating p
  obtain ⟨sample, member⟩ := List.exists_mem_of_ne_nil (sampleRecords covered p) coverage.nonempty
  obtain ⟨θ, reconstructed⟩ := (au p).sample_instance sample member
  have candidateLayout : layout (au p).candidate = layout sample := by
    rw [← layout_specialize θ, reconstructed]
  exact candidateLayout.trans (coverage.commonLayout sample
    (coverage.sampleMembership sample member) (ref.encodeRecord f)
      ⟨f, initial, final, shapeEq, rfl, feasible⟩)

/-- A candidate inherits an actual source layout by reconstruction of a
class member. The witness need not run on the candidate's current input. -/
theorem CoveringExecutions.candidate_source
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (p : covered.PathShape) :
    ∃ f i j, ref.behavior f i j ∧ covered.shape f = p ∧ layout (au p).candidate = f.shape := by
  have coverage := covered.separating p
  obtain ⟨sample, member⟩ := List.exists_mem_of_ne_nil (sampleRecords covered p) coverage.nonempty
  obtain ⟨f, i, j, shapeEq, _, feasible⟩ := coverage.sampleMembership sample member
  exact ⟨f, i, j, feasible, shapeEq,
    (covered.candidate_layout au p f i j shapeEq feasible).trans (ref.layout_record f i)⟩

/-- Every AU candidate has its supplied class index. -/
theorem CoveringExecutions.candidate_class
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (p : covered.PathShape) : covered.classOfLayout (layout (au p).candidate) = p := by
  obtain ⟨f, _, _, _, shapeEq, sameLayout⟩ := covered.candidate_source au p
  rw [sameLayout]
  exact shapeEq

/-- Any grounding of that candidate remains in the same class by construction. -/
theorem CoveringExecutions.candidate_shape
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (p : covered.PathShape) (env : (s : sig.sort) → V s → D s) :
    covered.shape (ground ref.primitive env (au p).candidate) = p := by
  unfold CoveringExecutions.shape
  rw [shape_ground]
  exact covered.candidate_class au p

/-- The exact full-class facts carried from separating coverage: fixed
observations and equality of observation columns, including unsampled executions.
These statements concern the reference class, not just the captured rows. -/
theorem CoveringExecutions.reference_constraints
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (p : covered.PathShape)
    (f : Concrete) (initial final : Config)
    (shapeEq : covered.shape f = p) (feasible : ref.behavior f initial final) :
    (∀ position value,
      Izom.ConstantOn observe (fun record => record ∈ sampleRecords covered p) position value →
      observe (ref.encodeRecord f) position = some value) ∧
    (∀ left right,
      Izom.EqualColumnsOn observe (fun record => record ∈ sampleRecords covered p) left right →
      observe (ref.encodeRecord f) left = observe (ref.encodeRecord f) right) := by
  have member : ∃ execution i j, covered.shape execution = p ∧
      ref.encodeRecord execution = ref.encodeRecord f ∧ ref.behavior execution i j :=
    ⟨f, initial, final, shapeEq, rfl, feasible⟩
  constructor
  · intro position value constant
    exact (covered.separating p).constants position value constant (ref.encodeRecord f) member
  · intro left right shared
    exact (covered.separating p).sharing left right shared (ref.encodeRecord f) member

/-- The reference and AU candidate have different variable names. Their initial
values are related by the AU substitution for the same reference execution.
Agreement is required only at variable occurrences in the candidate.
This specifies input binding only, not PC satisfaction or final-state recovery. -/
structure StartingEnvironments
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p)) where
  candidateEnv : covered.PathShape → Config → (s : sig.sort) → V s → D s
  corresponds : ∀ p θ f initial final,
    covered.shape f = p → ref.behavior f initial final →
    specialize θ (au p).candidate = ref.encodeRecord f →
    ∀ (position : ObservationPosition) (s : sig.sort) (x : V s),
      observeSubterm (au p).candidate position = some ⟨s, .var x⟩ →
      candidateEnv p initial s x =
        correspondingEnv ref.primitive (ref.inputEnv initial) θ s x


def RecoveryStatement (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
    (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (envs : StartingEnvironments ref covered au) : Prop :=
  ∀ p initial final,
    (∃ f, covered.shape f = p ∧ ref.behavior f initial final) ↔
    denotes ref.carrier []
      (ground ref.primitive (envs.candidateEnv p initial)
        (au p).candidate) initial final
end RecoveryInterface
end ISARecovery.Explorp
