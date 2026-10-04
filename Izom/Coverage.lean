namespace Izom

/-- A fixed observation is constant throughout a behavior class. The observation
function and positions belong to native instrumentation, not to AU output. -/
def ConstantOn {Record Position Observation : Type}
    (observe : Record → Position → Option Observation) (domain : Record → Prop)
    (position : Position) (value : Observation) : Prop :=
  ∀ record, domain record → observe record position = some value

def EqualColumnsOn {Record Position Observation : Type}
    (observe : Record → Position → Option Observation) (domain : Record → Prop)
    (left right : Position) : Prop :=
  ∀ record, domain record → observe record left = observe record right

/-- Native adaptation of separating coverage: real samples, a common layout,
constant observations and shared observations extend to the behavior class.
No generalized candidate or semantic recovery conclusion occurs here.
`Observation` may be a typed whole subterm, not merely a scalar payload. -/
structure CoversClass {Record Position Observation Layout : Type}
    (observe : Record → Position → Option Observation) (layout : Record → Layout)
    (valid : Record → Prop) (samples : List Record) (behavior : Record → Prop) : Prop where
  nonempty : samples ≠ []
  sampleMembership : ∀ record ∈ samples, behavior record
  validBehavior : ∀ record, behavior record → valid record
  commonLayout : ∀ a, behavior a → ∀ b, behavior b → layout a = layout b
  constants : ∀ position value,
    ConstantOn observe (fun record => record ∈ samples) position value →
    ConstantOn observe behavior position value
  sharing : ∀ left right,
    EqualColumnsOn observe (fun record => record ∈ samples) left right →
    EqualColumnsOn observe behavior left right

variable {Record Position Observation Layout : Type}
    {observe : Record → Position → Option Observation} {layout : Record → Layout}
    {valid behavior : Record → Prop} {samples : List Record}

theorem CoversClass.constant_iff (coverage : CoversClass observe layout valid samples behavior)
    (position : Position) (value : Observation) :
    ConstantOn observe (fun record => record ∈ samples) position value ↔
    ConstantOn observe behavior position value := by
  constructor
  · exact coverage.constants position value
  · intro h record member
    exact h record (coverage.sampleMembership record member)

theorem CoversClass.sharing_iff (coverage : CoversClass observe layout valid samples behavior)
    (left right : Position) :
    EqualColumnsOn observe (fun record => record ∈ samples) left right ↔
    EqualColumnsOn observe behavior left right := by
  constructor
  · exact coverage.sharing left right
  · intro h record member
    exact h record (coverage.sampleMembership record member)

structure CoversBehavior {Path : Type}
    (observe : Record → Position → Option Observation) (layout : Record → Layout)
    (valid : Record → Prop) (samples : Path → List Record)
    (paths : Path → Record → Prop) (behavior : Record → Prop) : Prop where
  pathsExhaustive : ∀ record, behavior record → ∃ path, paths path record
  pathsSound : ∀ path record, paths path record → behavior record
  pathsCovered : ∀ path, (∃ record, paths path record) →
    CoversClass observe layout valid (samples path) (paths path)

end Izom
