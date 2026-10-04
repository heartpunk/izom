import Izom.VoogdAlgebra
import Izom.AntiUnification
import Izom.Coverage

/-!
Exploration of the conversation's ISARecovery sketch.

Typed opcode operands use Plotkin terms. Grounded replay, Voogd composition,
first-order state/control formulas, and specialization correspondence are checked.
Coverage is bundled with the opaque reference and observes actual native subterms.
The open class-wide AU obligation is in ISARecoveryGoal.lean.
PCs are derived by interpretation, never recorded in the native trace.
-/

namespace ISARecovery

class InstructionDecodable (Encoding Instr : Type) where
  decode : Encoding → Option Instr

class InstructionEncodable (Encoding Instr : Type) where
  encode : Instr → Encoding

class InstructionCodec (Encoding Instr : Type)
    extends InstructionDecodable Encoding Instr,
            InstructionEncodable Encoding Instr where
  decode_encode : ∀ i, decode (encode i) = some i

inductive Control (Location Exit : Type) where
  | next (location : Location)
  | exit (result : Exit)
  deriving DecidableEq

structure StepResult (State Location Exit : Type) where
  state : State
  control : Control Location Exit

class InstructionReplayable
    (Instr State Location Exit : Type) (Error : outParam Type) where
  replay : Instr → State → Except Error (StepResult State Location Exit)

structure Event (Instr Location Exit : Type) where
  location : Location
  instruction : Instr
  outcome : Control Location Exit

abbrev Trace (Instr Location Exit : Type) :=
  List (Event Instr Location Exit)

structure Configuration (State Location Exit : Type) where
  state : State
  control : Control Location Exit

inductive TraceError (Error : Type) where
  | fault (error : Error)
  | locationMismatch
  | outcomeMismatch

def replayTrace
    [InstructionReplayable Instr State Location Exit Error]
    [DecidableEq Location] [DecidableEq Exit] :
    Trace Instr Location Exit →
    Configuration State Location Exit →
    Except (TraceError Error) (Configuration State Location Exit)
  | [], config => .ok config
  | event :: rest, config =>
      if config.control = .next event.location then
        match InstructionReplayable.replay event.instruction config.state with
        | .error err => .error (.fault err)
        | .ok result =>
          if result.control = event.outcome then
            replayTrace rest ⟨result.state, result.control⟩
          else .error .outcomeMismatch
      else .error .locationMismatch

structure OpcodeSignature where
  sort : Type
  Opcode : Type
  arity : Opcode → Nat
  operandSort : (op : Opcode) → Fin (arity op) → sort

/-- Destinations, register names and immediates may all be sorted operands.
    Their meaning belongs to replay, not to the AU algorithm. -/
structure Instruction (ops : OpcodeSignature) (Operand : ops.sort → Type) where
  opcode : ops.Opcode
  operands : (i : Fin (ops.arity opcode)) → Operand (ops.operandSort opcode i)

def OpcodeSignature.ofSignature (sig : Izom.Plotkin.Signature) : OpcodeSignature where
  sort := sig.sort
  Opcode := sig.operator
  arity := sig.arity
  operandSort := sig.domain

def Instruction.map {ops : OpcodeSignature} {A B : ops.sort → Type}
    (f : (s : ops.sort) → A s → B s) (instruction : Instruction ops A) : Instruction ops B :=
  ⟨instruction.opcode, fun i => f _ (instruction.operands i)⟩

abbrev TermInstruction (sig : Izom.Plotkin.Signature) (V : sig.sort → Type) :=
  Instruction (.ofSignature sig) (Izom.Plotkin.Term sig V)

def substituteInstruction {sig : Izom.Plotkin.Signature} {V W : sig.sort → Type}
    (θ : Izom.Plotkin.Substitution sig V W) (instruction : TermInstruction sig V) :
    TermInstruction sig W :=
  instruction.map (fun _ => Izom.Plotkin.substitute θ)

def interpretInstruction {sig : Izom.Plotkin.Signature} {V D : sig.sort → Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (env : (s : sig.sort) → V s → D s)
    (instruction : TermInstruction sig V) : Instruction (.ofSignature sig) D :=
  instruction.map (fun _ => Izom.Plotkin.interpret primitive env)

/-- The operand bridge is inherited directly from native term interpretation. -/
theorem interpretInstruction_substitute
    {sig : Izom.Plotkin.Signature} {V W D : sig.sort → Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (env : (s : sig.sort) → W s → D s)
    (θ : Izom.Plotkin.Substitution sig V W) (instruction : TermInstruction sig V) :
    interpretInstruction primitive env (substituteInstruction θ instruction) =
      interpretInstruction primitive
        (fun s x => Izom.Plotkin.interpret primitive env (θ s x)) instruction := by
  cases instruction with
  | mk opcode operands =>
    simp only [interpretInstruction, substituteInstruction, Instruction.map]
    congr 1
    funext i
    exact Izom.Plotkin.interpret_substitute primitive env θ (operands i)

def Event.mapInstruction {A B Location Exit : Type} (f : A → B)
    (event : Event A Location Exit) : Event B Location Exit :=
  ⟨event.location, f event.instruction, event.outcome⟩

def interpretTrace {sig : Izom.Plotkin.Signature} {V D : sig.sort → Type}
    {Location Exit : Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (env : (s : sig.sort) → V s → D s)
    (trace : Trace (TermInstruction sig V) Location Exit) :
    Trace (Instruction (.ofSignature sig) D) Location Exit :=
  trace.map (Event.mapInstruction (interpretInstruction primitive env))

def substituteTrace {sig : Izom.Plotkin.Signature} {V W : sig.sort → Type}
    {Location Exit : Type} (θ : Izom.Plotkin.Substitution sig V W)
    (trace : Trace (TermInstruction sig V) Location Exit) :
    Trace (TermInstruction sig W) Location Exit :=
  trace.map (Event.mapInstruction (substituteInstruction θ))

/-- The fixed opcode/control skeleton, with no operand values discarded from
    the original records. Only this observation intentionally forgets operands. -/
def traceLayout {sig : Izom.Plotkin.Signature} {V : sig.sort → Type}
    {Location Exit : Type} (trace : Trace (TermInstruction sig V) Location Exit) :
    List (Location × sig.operator × Control Location Exit) :=
  trace.map (fun event => (event.location, event.instruction.opcode, event.outcome))

structure TracePosition where
  eventIndex : Nat
  operandIndex : Nat
  subtermPath : List Nat

/-- Native observations refer to actual typed subterms, not an arbitrary oracle. -/
def observeTerm {sig : Izom.Plotkin.Signature} {V : sig.sort → Type}
    {s : sig.sort} (term : Izom.Plotkin.Term sig V s) (path : List Nat) :
    Option ((s : sig.sort) × Izom.Plotkin.Term sig V s) :=
  match path with
  | [] => some ⟨s, term⟩
  | n :: rest =>
    match term with
    | .var _ => none
    | .app op args =>
      if h : n < sig.arity op then observeTerm (args ⟨n, h⟩) rest else none

def observeTrace {sig : Izom.Plotkin.Signature} {V : sig.sort → Type}
    {Location Exit : Type} (trace : Trace (TermInstruction sig V) Location Exit)
    (position : TracePosition) : Option ((s : sig.sort) × Izom.Plotkin.Term sig V s) := do
  let event ← trace[position.eventIndex]?
  if h : position.operandIndex < sig.arity event.instruction.opcode then
    observeTerm (event.instruction.operands ⟨position.operandIndex, h⟩) position.subtermPath
  else none

@[simp] theorem traceLayout_substitute
    {sig : Izom.Plotkin.Signature} {V W : sig.sort → Type} {Location Exit : Type}
    (θ : Izom.Plotkin.Substitution sig V W)
    (trace : Trace (TermInstruction sig V) Location Exit) :
    traceLayout (substituteTrace θ trace) = traceLayout trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    simp only [traceLayout, substituteTrace, List.map_cons] at ih ⊢
    rw [ih]
    rfl

theorem interpretTrace_substitute
    {sig : Izom.Plotkin.Signature} {V W D : sig.sort → Type}
    {Location Exit : Type}
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (env : (s : sig.sort) → W s → D s)
    (θ : Izom.Plotkin.Substitution sig V W)
    (trace : Trace (TermInstruction sig V) Location Exit) :
    interpretTrace primitive env (substituteTrace θ trace) =
      interpretTrace primitive
        (fun s x => Izom.Plotkin.interpret primitive env (θ s x)) trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    simp only [interpretTrace, substituteTrace, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    cases event
    simp only [Event.mapInstruction]
    rw [interpretInstruction_substitute]

section ReplayMeaning

variable {Instr State Location Exit Error : Type}
variable [InstructionReplayable Instr State Location Exit Error]
variable [DecidableEq Location] [DecidableEq Exit]

local notation "Config" => Configuration State Location Exit

/-- Total effect used by the symbolic algebra. A fault's fallback is irrelevant:
    the event PC rejects faults. This is not a claim that faults are executions. -/
def eventEffect (event : Event Instr Location Exit) (s : Config) : Config :=
  match (InstructionReplayable.replay event.instruction s.state :
      Except Error (StepResult State Location Exit)) with
  | .ok result => ⟨result.state, result.control⟩
  | .error _ => s

def eventAdmitted (event : Event Instr Location Exit) (s : Config) : Prop :=
  s.control = .next event.location ∧
    ∃ result : StepResult State Location Exit,
      InstructionReplayable.replay event.instruction s.state = .ok result ∧
      result.control = event.outcome

/-- Closed formula syntax over opaque replay operations. The native Event has
    no PC field. `lift` substitutes an accumulated state effect into a formula. -/
inductive ReplayPC (Instr State Location Exit : Type) where
  | truth
  | event (record : Event Instr Location Exit)
  | and (left right : ReplayPC Instr State Location Exit)
  | not (condition : ReplayPC Instr State Location Exit)
  | lift (effect : Configuration State Location Exit → Configuration State Location Exit)
      (condition : ReplayPC Instr State Location Exit)

def satisfies (s : Config) : ReplayPC Instr State Location Exit → Prop
  | .truth => True
  | .event record => eventAdmitted record s
  | .and p q => satisfies s p ∧ satisfies s q
  | .not p => ¬ satisfies s p
  | .lift effect p => satisfies (effect s) p

/-- Voogd algebra instantiated by opaque ISA replay, without BV assumptions. -/
def replayISA : Izom.Voogd.SymbolicISA
    (Config → Config) (ReplayPC Instr State Location Exit) Config where
  id_sub := id
  compose_sub := fun f g => g ∘ f
  eval_sub := fun f s => f s
  pc_true := .truth
  pc_and := .and
  pc_lift := .lift
  satisfies := satisfies
  eval_compose := by intros; rfl
  eval_id := by intros; rfl
  compose_id_left := by intros; rfl
  compose_id_right := by intros; rfl
  compose_assoc := by intros; rfl
  sat_true := by intros; trivial
  sat_and := by intros; rfl
  sat_lift := by intros; rfl
  pc_not := .not
  sat_not := by intros; rfl

def eventBranch (event : Event Instr Location Exit) :
    Izom.Voogd.Branch (Config → Config) (ReplayPC Instr State Location Exit) :=
  ⟨eventEffect event, .event event⟩

def compile : Trace Instr Location Exit →
    Izom.Voogd.Branch (Config → Config) (ReplayPC Instr State Location Exit)
  | [] => .skip replayISA
  | first :: rest => (eventBranch first).compose replayISA (compile rest)

/-- One recorded event's ground replay agrees with its derived guard and effect. -/
theorem replayTrace_cons_iff (event : Event Instr Location Exit)
    (rest : Trace Instr Location Exit) (s s' : Config) :
    replayTrace (event :: rest) s = .ok s' ↔
      eventAdmitted event s ∧ replayTrace rest (eventEffect event s) = .ok s' := by
  rw [replayTrace]
  unfold eventAdmitted eventEffect
  by_cases loc : s.control = .next event.location
  · cases run : (InstructionReplayable.replay event.instruction s.state :
        Except Error (StepResult State Location Exit)) with
    | error err => simp [loc]
    | ok result =>
      by_cases outcome : result.control = event.outcome
      · simp [loc, outcome]
      · simp [loc, outcome]
  · simp [loc]

/-- No recorded PC, no instruction recognition, and no BV theory are needed:
    the PC derived by composition characterizes ordered replay exactly. -/
theorem replay_iff_compile (t : Trace Instr Location Exit) (s s' : Config) :
    replayTrace t s = .ok s' ↔
      satisfies s (compile t).pc ∧ (compile t).sub s = s' := by
  induction t generalizing s with
  | nil => simp [replayTrace, compile, Izom.Voogd.Branch.skip, replayISA, satisfies]
  | cons event rest ih =>
    rw [replayTrace_cons_iff, ih]
    simp [compile, Izom.Voogd.Branch.compose, replayISA, eventBranch, satisfies,
      Function.comp_def, and_assoc]

/-- First-order syntax for composed opaque state-result applications.
    Unlike a function-valued substitution, this retains the expression tree. -/
inductive StateExpr (Instr : Type) where
  | input
  | replay (instruction : Instr) (previous : StateExpr Instr)

def evalState (initial : Config) : StateExpr Instr → Config
  | .input => initial
  | .replay instruction previous =>
    let s := evalState initial previous
    match (InstructionReplayable.replay instruction s.state :
        Except Error (StepResult State Location Exit)) with
    | .ok result => ⟨result.state, result.control⟩
    | .error _ => s

/-- Each atom expands to a location equality, defined replay, and an outcome
    equality. The replay operation remains opaque; no branch detection is needed. -/
inductive ClosedPC (Instr Location Exit : Type) where
  | truth
  | event (state : StateExpr Instr) (record : Event Instr Location Exit)
  | and (left right : ClosedPC Instr Location Exit)

def holds (initial : Config) : ClosedPC Instr Location Exit → Prop
  | .truth => True
  | .event state record => eventAdmitted record (evalState initial state)
  | .and p q => holds initial p ∧ holds initial q

structure ClosedBranch (Instr Location Exit : Type) where
  effect : StateExpr Instr
  pc : ClosedPC Instr Location Exit

def derive (state : StateExpr Instr) : Trace Instr Location Exit → ClosedBranch Instr Location Exit
  | [] => ⟨state, .truth⟩
  | event :: rest =>
    let tail := derive (.replay event.instruction state) rest
    ⟨tail.effect, .and (.event state event) tail.pc⟩

omit [DecidableEq Location] [DecidableEq Exit] in
theorem evalState_replay (initial : Config) (state : StateExpr Instr)
    (event : Event Instr Location Exit) :
    evalState initial (.replay event.instruction state) =
      eventEffect event (evalState initial state) := rfl

/-- The entirely first-order closed PC and effect characterize concrete replay. -/
theorem replay_iff_derive (t : Trace Instr Location Exit)
    (state : StateExpr Instr) (initial final : Config) :
    replayTrace t (evalState initial state) = .ok final ↔
      holds initial (derive state t).pc ∧
        evalState initial (derive state t).effect = final := by
  induction t generalizing state with
  | nil => simp [replayTrace, derive, holds]
  | cons event rest ih =>
    rw [replayTrace_cons_iff, ← evalState_replay, ih]
    simp [derive, holds, and_assoc]

/-- First-order derivation and the Voogd branch interpretation agree as relations. -/
theorem derive_iff_compile (t : Trace Instr Location Exit) (s s' : Config) :
    (holds s (derive .input t).pc ∧ evalState s (derive .input t).effect = s') ↔
      (satisfies s (compile t).pc ∧ (compile t).sub s = s') := by
  exact (replay_iff_derive t .input s s').symm.trans (replay_iff_compile t s s')

end ReplayMeaning

section Recovery

variable {sig : Izom.Plotkin.Signature} {V D : sig.sort → Type}
variable {State Location Exit Error Position Observation Layout : Type}
variable [InstructionReplayable (Instruction (.ofSignature sig) D) State Location Exit Error]
variable [DecidableEq Location] [DecidableEq Exit]

local notation "Record" => Trace (TermInstruction sig V) Location Exit
local notation "Config" => Configuration State Location Exit

/-- List-native AU contracts using the existing term substitution. This avoids
    assuming a not-yet-built whole-trace encoding into Plotkin.Term.
    Instruction opcodes, locations and outcomes are rigid within a path class. -/
structure TraceAUResult (samples : List Record) where
  candidate : Record
  returned : List (Izom.Plotkin.Substitution sig V V)
  length_eq : returned.length = samples.length
  reconstructs : ∀ (i : Nat) (θ : Izom.Plotkin.Substitution sig V V) (record : Record),
    returned[i]? = some θ → samples[i]? = some record →
      substituteTrace θ candidate = record
  least : ∀ other : Record,
    (∀ record ∈ samples, ∃ θ, substituteTrace θ other = record) →
      ∃ θ, substituteTrace θ other = candidate

omit [DecidableEq Location] [DecidableEq Exit] in
theorem TraceAUResult.common {samples : List Record} (result : TraceAUResult samples)
    (record : Record) (member : record ∈ samples) :
    ∃ θ, substituteTrace θ result.candidate = record := by
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
  have bound : i < result.returned.length := by
    rw [result.length_eq]
    exact (List.getElem?_eq_some_iff.mp found).1
  exact ⟨result.returned[i], result.reconstructs i result.returned[i] record (by simp) found⟩

omit [DecidableEq Location] [DecidableEq Exit] in
/-- A concrete link between native structural coverage and actual AU contracts:
    every full-class record has the candidate's locations/opcodes/outcomes. -/
theorem covered_layout
    {samples : List Record} {records : Record → Prop}
    {observe : Record → Position → Option Observation} {valid : Record → Prop}
    (coverage : Izom.CoversClass observe traceLayout valid samples records)
    (result : TraceAUResult samples) (record : Record) (member : records record) :
    traceLayout result.candidate = traceLayout record := by
  cases samples with
  | nil => exact False.elim (coverage.nonempty rfl)
  | cons sample rest =>
    obtain ⟨θ, roundTrip⟩ := result.common sample (by simp)
    have same : traceLayout result.candidate = traceLayout sample := by
      exact (traceLayout_substitute θ result.candidate).symm.trans
        (congrArg traceLayout roundTrip)
    exact same.trans (coverage.commonLayout sample
      (coverage.sampleMembership sample (by simp)) record member)

/-- The reference is opaque. Exhaustive capture is a trusted premise, not a
    verified instrumentation implementation. Coverage is constitutive here.
    No recovery conclusion or candidate-dependent coverage occurs in the fields. -/
structure CoveredReference where
  primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
    D (sig.codomain op)
  inputEnv : Config → (s : sig.sort) → V s → D s
  behavior : Config → Config → Prop
  Path : Type
  records : Path → Record → Prop
  samples : Path → List Record
  valid : Record → Prop
  coverage : ∀ p, Izom.CoversClass observeTrace traceLayout valid (samples p) (records p)
  capture : ∀ initial final,
    behavior initial final ↔
      ∃ p record, records p record ∧
        replayTrace (interpretTrace primitive (inputEnv initial) record) initial = .ok final

theorem CoveredReference.layout_matches
    (ref : CoveredReference (sig := sig) (V := V) (D := D)
      (State := State) (Location := Location) (Exit := Exit) (Error := Error))
    (results : ∀ p, TraceAUResult (ref.samples p))
    (p : ref.Path) (record : Record) (member : ref.records p record) :
    traceLayout (results p).candidate = traceLayout record :=
  covered_layout (ref.coverage p) (results p) record member

/-- Actual specialization gives semantic correspondence immediately, including
    the PC derived from control outcomes. No independent PC reconstruction law. -/
theorem reconstructed_replay
    (primitive : (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) →
      D (sig.codomain op)) (env : (s : sig.sort) → V s → D s)
    (θ : Izom.Plotkin.Substitution sig V V) (candidate record : Record)
    (roundTrip : substituteTrace θ candidate = record) (initial final : Config) :
    replayTrace (interpretTrace primitive env record) initial = .ok final ↔
      holds initial
        (derive .input (interpretTrace primitive
          (fun s x => Izom.Plotkin.interpret primitive env (θ s x)) candidate)).pc ∧
      evalState initial
        (derive .input (interpretTrace primitive
          (fun s x => Izom.Plotkin.interpret primitive env (θ s x)) candidate)).effect = final := by
  rw [← roundTrip, interpretTrace_substitute]
  exact replay_iff_derive _ .input initial final

/-- The remaining per-class proposition, NOT an assumed field.
    Coverage must connect returned sample environments to inputEnv for arbitrary
    executions; reconstruction alone only supplies specialized environments. -/
def PathRecovery
    (ref : CoveredReference (sig := sig) (V := V) (D := D)
      (State := State) (Location := Location) (Exit := Exit) (Error := Error))
    (results : ∀ p, TraceAUResult (ref.samples p)) : Prop :=
  ∀ p initial final,
    (∃ record, ref.records p record ∧
      replayTrace (interpretTrace ref.primitive (ref.inputEnv initial) record) initial = .ok final) ↔
    replayTrace (interpretTrace ref.primitive (ref.inputEnv initial) (results p).candidate)
      initial = .ok final

/-- The desired theorem statement over the opaque reference relation. -/
def RecoveryStatement
    (ref : CoveredReference (sig := sig) (V := V) (D := D)
      (State := State) (Location := Location) (Exit := Exit) (Error := Error))
    (results : ∀ p, TraceAUResult (ref.samples p)) : Prop :=
  ∀ initial final,
    ref.behavior initial final ↔
      ∃ p,
        holds initial
          (derive .input (interpretTrace ref.primitive (ref.inputEnv initial)
            (results p).candidate)).pc ∧
        evalState initial
          (derive .input (interpretTrace ref.primitive (ref.inputEnv initial)
            (results p).candidate)).effect = final

/-- Eliminate symbolic PCs/effects from the open recovery goal. What remains is
    solely the correspondence of native reference and generalized trace classes. -/
theorem recoveryStatement_iff_replay
    (ref : CoveredReference (sig := sig) (V := V) (D := D)
      (State := State) (Location := Location) (Exit := Exit) (Error := Error))
    (results : ∀ p, TraceAUResult (ref.samples p)) :
    RecoveryStatement ref results ↔
      ∀ initial final, ref.behavior initial final ↔
        ∃ p, replayTrace
          (interpretTrace ref.primitive (ref.inputEnv initial) (results p).candidate)
          initial = .ok final := by
  constructor
  · intro recovered initial final
    constructor
    · intro execution
      obtain ⟨p, admitted⟩ := (recovered initial final).mp execution
      exact ⟨p, (replay_iff_derive _ .input initial final).mpr admitted⟩
    · rintro ⟨p, execution⟩
      apply (recovered initial final).mpr
      exact ⟨p, (replay_iff_derive _ .input initial final).mp execution⟩
  · intro recovered initial final
    constructor
    · intro execution
      obtain ⟨p, replay⟩ := (recovered initial final).mp execution
      exact ⟨p, (replay_iff_derive _ .input initial final).mp replay⟩
    · rintro ⟨p, admitted⟩
      apply (recovered initial final).mpr
      exact ⟨p, (replay_iff_derive _ .input initial final).mpr admitted⟩

end Recovery

namespace Examples

/-- A tiny opaque carrier demonstrating effects before a control decision. -/
inductive Op where
  | add (amount : Nat)
  | decideZero

instance : InstructionReplayable Op Nat Nat Bool Unit where
  replay
    | .add amount, state => .ok ⟨state + amount, .next 1⟩
    | .decideZero, state => .ok ⟨state, .exit (state == 0)⟩

def nonzeroTrace : Trace Op Nat Bool :=
  [⟨0, .add 1, .next 1⟩, ⟨1, .decideZero, .exit false⟩]

def impossibleTrace : Trace Op Nat Bool :=
  [⟨0, .add 1, .next 1⟩, ⟨1, .decideZero, .exit true⟩]

example : replayTrace nonzeroTrace ⟨0, .next 0⟩ = .ok ⟨1, .exit false⟩ := by
  rfl

/-- PC tests the updated state rather than the initial zero value. -/
example : holds (⟨0, .next 0⟩ : Configuration Nat Nat Bool)
    (derive .input nonzeroTrace).pc := by
  exact ((replay_iff_derive nonzeroTrace .input ⟨0, .next 0⟩ ⟨1, .exit false⟩).mp
    (by rfl)).1

example : ¬ holds (⟨0, .next 0⟩ : Configuration Nat Nat Bool)
    (derive .input impossibleTrace).pc := by
  simp [holds, derive, impossibleTrace, eventAdmitted, evalState,
    InstructionReplayable.replay]

end Examples

end ISARecovery
