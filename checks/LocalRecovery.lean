import Izom

namespace LocalCoverage
open Izom.SeparatingSamples

-- The first two rows disprove constancy. The third disproves sharing.
abbrev Row := Option Nat × Option Nat
def look (row : Row) (p : Bool) : Option Nat := if p then row.1 else row.2
def baseline : Row := (none, none)
def pool : List Row := [baseline, (some 1, some 1), (some 1, none)]
def pick := select id look baseline (scan id look baseline pool)
example : pick [false,true] = [(some 1, none), (some 1, some 1), baseline] := by decide
example : pick [] = [baseline] := by decide
example : pick [true,true] = [(some 1, some 1),baseline] := by decide
example : Izom.CoversClass look (fun _ => ()) (fun _ => True) (pick [false,true])
    (fun r => r ∈ pool) := by
  have equal := scan_exact id look baseline pool (fun r => r ∈ pool) [false,true] (by simp)
  have result := coversClass (valid := fun _ => True) (layout := fun _ => ())
    (by simp [pool]) [false,true] equal (fun p => by cases p <;> simp)
    (fun _ _ => trivial) (fun _ _ _ _ => rfl)
  simpa [pick] using result

end LocalCoverage

namespace GlobalCoverage
open ISARecovery.Explorp
variable {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Encoding Error : Type}
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))

/-- Both branch decisions are feasible for one Glarp. Layout agreement would
force the fixed enrichment oracle to supply both. -/
theorem no_coveringExecutions (s : State) (l : Location) (covered : CoveringExecutions ref) : False := by
  let g : Glarp sig.sort D Error :=
    ⟨0, Fin.elim0, 0, Fin.elim0, fun _ => .ok (fun j => Fin.elim0 j)⟩
  let op (b : Bool) : Glorp sig.sort D Cell Error :=
    ⟨g, [], [], fun _ => [], fun _ _ => [], some (fun _ _ => b)⟩
  let app (b : Bool) : Application sig.sort D D Cell Location Exit Error :=
    ⟨op b, 0, l, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), [], [], [], l, [(b, .next l)], .next l⟩
  let f (b : Bool) : ConcreteFlorp sig D Cell Location Exit Error :=
    .branch (app b) (fun _ => .empty)
  let initial : Configuration State Location Exit := ⟨s, .next l⟩
  have forces (b : Bool) : ref.oracle.enrich g = op b := by
    have feasible : ref.behavior (f b) initial (finalState ref.carrier (f b) initial) := by
      apply (ref.correspondence _ _ _).mpr
      refine ⟨?_, rfl⟩
      rw [show f b = Florp.branch (app b) (fun _ => .empty) from rfl, pc]
      refine ⟨?_, ⟨_, rfl⟩, by simp [pc]⟩
      refine ⟨rfl, rfl, (fun i => Fin.elim0 i), by simp [app], (fun i => Fin.elim0 i), rfl, rfl, rfl, rfl,
        by simp [app], ?_, ?_⟩
      · exact List.mem_cons_self
      · cases b <;> rfl
    obtain ⟨cap, _, eq⟩ := covered.shapesAndControlsCovered _ _ _ feasible
    rw [ref.layout_record _ initial, ref.layout_record _ initial] at eq
    have enrich : ∀ a ∈ cap.execution.shape.applications, ref.oracle.enrich a.operation.glarp = a.operation := by
      rw [Florp.shape, Florp.applications_map]
      intro a ha
      obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp ha
      exact cap.enriched orig horig
    rw [eq] at enrich
    exact enrich ((app b).map (fun _ _ => ())) List.mem_cons_self
  have absurd := (forces false).symm.trans (forces true)
  have eq := eq_of_heq (Glorp.mk.inj absurd).2.2.2.2.2
  have diff : (fun (_ : g.Inputs) (_ : g.Outputs) => false) = (fun _ _ => true) :=
    Option.some.inj eq
  exact Bool.false_ne_true (congrFun (congrFun diff (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i))
end GlobalCoverage
