import Izom.Coverage
import Izom.FlorpInstantiation

/-!
# Separating records for a single behavior class

Start with one capture. Introduce the unresolved positions one at a time.
If the new column agrees on our sample with any earlier column (including
a constant reference), all such matches are already equivalent on the class.
One counterexample against any representative therefore breaks every false
match. No candidate, anti-unifier or replay result enters the construction.
-/

namespace Izom.SeparatingSamples

variable {Capture Record Position Observation Layout : Type}
    (encode : Capture → Record) (observe : Record → Position → Option Observation)
    (base : Capture)

-- A missing *position* here means the fixed reference column for p.
-- Its value may itself be none, which participates in sharing.
def reference (p : Position) (q : Option Position) (r : Record) : Option Observation :=
  match q with
  | none => observe (encode base) p
  | some j => observe r j

/-- A single-column challenge. A successful search returns a real capture.
A negative answer must rule out disagreement over the whole behavior class. -/
def Exact (behavior : Record → Prop) (search : Position → Option Position → Option Capture)
    (positions : List Position) : Prop :=
  ∀ p ∈ positions, ∀ q ∈ none :: positions.map some, match search p q with
  | none => ∀ r, behavior r → observe r p = reference encode observe base p q r
  | some c => behavior (encode c) ∧
      observe (encode c) p ≠ reference encode observe base p q (encode c)

variable [DecidableEq Observation]

/-- A concrete implementation for an exhaustively enumerated class. -/
def scan (pool : List Capture) (p : Position) (q : Option Position) : Option Capture :=
  pool.find? fun c => decide (observe (encode c) p ≠ reference encode observe base p q (encode c))

theorem scan_exact (pool : List Capture) (behavior : Record → Prop) (ps : List Position)
    (complete : ∀ r, behavior r ↔ r ∈ pool.map encode) :
    Exact encode observe base behavior (scan encode observe base pool) ps := by
  intro p _ q _
  unfold scan
  split
  · rename_i h
    intro r hr
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp ((complete r).mp hr)
    simpa using List.find?_eq_none.mp h c mem
  · rename_i c h
    have ok := List.find?_some h
    exact ⟨(complete _).mpr (List.mem_map_of_mem (List.mem_of_find?_eq_some h)),
      of_decide_eq_true ok⟩

variable (search : Position → Option Position → Option Capture)

private def matchesOn (rows : List Capture) (p : Position) (q : Option Position) : Bool :=
  rows.all fun c => decide (observe (encode c) p = reference encode observe base p q (encode c))

private def extra (rows : List Capture) (p : Position) (ps : List Position) : Option Capture :=
  match (none :: ps.map some).find? (matchesOn encode observe base rows p) with
  | none => none
  | some q => search p q

/-- At most one search and one extra capture per listed position.
The tail is processed first. Repeated positions are allowed. -/
def select : List Position → List Capture
  | [] => [base]
  | p :: ps =>
    let rows := select ps
    (extra encode observe base search rows p ps).toList ++ rows

theorem length_le (ps : List Position) :
    (select encode observe base search ps).length ≤ ps.length + 1 := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [select, List.length_append, List.length_cons]
    cases extra encode observe base search (select encode observe base search ps) p ps <;>
      simp only [Option.toList, List.length_cons, List.length_nil] <;> omega

private def Known (behavior : Record → Prop) (ps : List Position)
    (f : Record → Option Observation) : Prop :=
  (∃ p ∈ ps, f = fun r => observe r p) ∨ ∃ v, ∀ r, behavior r → f r = v

private def Separates (behavior : Record → Prop) (ps : List Position) (rows : List Capture) : Prop :=
  ∀ f g, Known observe behavior ps f → Known observe behavior ps g →
    (∀ c ∈ rows, f (encode c) = g (encode c)) → ∀ r, behavior r → f r = g r

variable {encode observe base search} {behavior : Record → Prop}

private theorem extend {rows : List Capture} {ps : List Position} (p : Position)
    (hb : behavior (encode base)) (mem : base ∈ rows)
    (real : ∀ c ∈ rows, behavior (encode c))
    (prev : Separates encode observe behavior ps rows)
    (exactSearch : Exact encode observe base behavior search (p :: ps)) :
    let add := extra encode observe base search rows p ps
    (∀ c ∈ add.toList, behavior (encode c)) ∧
    ∀ g, Known observe behavior ps g →
      (∀ c ∈ add.toList ++ rows, observe (encode c) p = g (encode c)) →
      ∀ r, behavior r → observe r p = g r := by
  let pool := none :: ps.map some
  let test := matchesOn encode observe base rows p
  have qualifies (q : Option Position) : test q = true ↔
      ∀ c ∈ rows, observe (encode c) p = reference encode observe base p q (encode c) := by
    simp [test, matchesOn]
  dsimp only [extra]
  cases found : pool.find? test with
  | none =>
    have missing := List.find?_eq_none.mp found
    simp only []
    refine ⟨by simp, ?_⟩
    intro g hg same
    have agree (c) (hc : c ∈ rows) := same c (List.mem_append_right _ hc)
    exfalso
    rcases hg with ⟨j, hj, rfl⟩ | ⟨v, hv⟩
    · exact missing (some j) (by simp [pool, hj]) ((qualifies _).mpr agree)
    · apply missing none (by simp [pool])
      apply (qualifies _).mpr
      intro c hc
      exact ((agree c hc).trans (hv _ (real c hc))).trans
        ((agree base mem).trans (hv _ hb)).symm
  | some q =>
    have member := List.mem_of_find?_eq_some found
    have agrees := (qualifies q).mp (List.find?_some found)
    have known : Known observe behavior ps (reference encode observe base p q) := by
      cases q with
      | none => exact .inr ⟨_, fun _ _ => rfl⟩
      | some j => exact .inl ⟨j, by simpa [pool] using member, rfl⟩
    simp only []
    have cert := exactSearch p (by simp) q (by
      rcases List.mem_cons.mp member with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    cases answer : search p q with
    | none =>
      rw [answer] at cert
      refine ⟨by simp, ?_⟩
      intro g hg same r hr
      exact (cert r hr).trans (prev _ g known hg
        (fun c hc => (agrees c hc).symm.trans (same c (List.mem_append_right _ hc))) r hr)
    | some witness =>
      rw [answer] at cert
      obtain ⟨valid, diff⟩ := cert
      refine ⟨by simpa using valid, ?_⟩
      intro g hg same
      have eq := prev _ g known hg
        (fun c hc => (agrees c hc).symm.trans (same c (List.mem_append_right _ hc)))
      exact (diff ((same witness (by simp)).trans (eq _ valid).symm)).elim

private theorem invariant (hb : behavior (encode base))
    (ps : List Position) (exactSearch : Exact encode observe base behavior search ps) :
    let rows := select encode observe base search ps
    base ∈ rows ∧ (∀ c ∈ rows, behavior (encode c)) ∧ Separates encode observe behavior ps rows := by
  induction ps with
  | nil =>
    refine ⟨by simp [select], by simpa [select] using hb, ?_⟩
    intro f g hf hg same r hr
    obtain ⟨v, hv⟩ := hf.resolve_left (by simp)
    obtain ⟨w, hw⟩ := hg.resolve_left (by simp)
    rw [hv r hr, hw r hr, ← hv _ hb, ← hw _ hb]
    exact same base (by simp [select])
  | cons p ps ih =>
    have tail : Exact encode observe base behavior search ps := by
      intro i hi q hq
      apply exactSearch i (List.mem_cons_of_mem _ hi) q
      rcases List.mem_cons.mp hq with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    obtain ⟨mem, real, prev⟩ := ih tail
    obtain ⟨added, new⟩ := extend p hb mem real prev exactSearch
    rw [select]
    refine ⟨List.mem_append_right _ mem, ?_, ?_⟩
    · intro c hc
      exact (List.mem_append.mp hc).elim (added c) (real c)
    · intro f g hf hg same
      have splitKnown (k) (h : Known observe behavior (p :: ps) k) :
          k = (fun r => observe r p) ∨ Known observe behavior ps k := by
        rcases h with ⟨j, hj, rfl⟩ | fixed
        · rcases List.mem_cons.mp hj with rfl | mem'
          · exact .inl rfl
          · exact .inr (.inl ⟨_, mem', rfl⟩)
        · exact .inr (.inr fixed)
      rcases splitKnown f hf with rfl | oldF <;> rcases splitKnown g hg with rfl | oldG
      · exact fun _ _ => rfl
      · exact new g oldG same
      · exact fun r hr => (new f oldF (fun c h => (same c h).symm) r hr).symm
      · exact prev f g oldF oldG (fun c h => same c (List.mem_append_right _ h))

/-- The selected captures, once encoded, meet the original coverage contract.
Positions outside the list must be stable, including permanently absent ones.
Common layout alone need not bound the varying subterm paths. -/
theorem coversClass {layout : Record → Layout} {valid : Record → Prop}
    (hb : behavior (encode base)) (ps : List Position)
    (exactSearch : Exact encode observe base behavior search ps)
    (stable : ∀ p, p ∈ ps ∨ ∀ r, behavior r → observe r p = observe (encode base) p)
    (validBehavior : ∀ r, behavior r → valid r)
    (commonLayout : ∀ a, behavior a → ∀ b, behavior b → layout a = layout b) :
    CoversClass observe layout valid ((select encode observe base search ps).map encode) behavior := by
  obtain ⟨mem, real, sep⟩ := invariant hb ps exactSearch
  have known (p : Position) : Known observe behavior ps (fun r => observe r p) := by
    rcases stable p with h | h
    · exact .inl ⟨p, h, rfl⟩
    · exact .inr ⟨_, h⟩
  refine ⟨?_, ?_, validBehavior, commonLayout, ?_, ?_⟩
  · exact List.ne_nil_of_mem (List.mem_map_of_mem (f := encode) mem)
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact real c hc
  · intro p v same
    exact sep _ (fun _ => some v) (known p) (.inr ⟨_, fun _ _ => rfl⟩)
      (fun c hc => same _ (List.mem_map_of_mem hc))
  · intro p q same
    exact sep _ _ (known p) (known q) (fun c hc => same _ (List.mem_map_of_mem hc))

end Izom.SeparatingSamples

namespace ISARecovery.Explorp
open Izom.SeparatingSamples

/-- Local use of the selected rows. No global collection of covered shapes is
needed. The final existence step uses the existing occurrence substitution. -/
theorem AUResult.selected_instance
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {Location Exit Error Capture : Type} [DecidableEq (Observation sig V)]
    {encode : Capture → SymbolicFlorp sig V D Cell Location Exit Error}
    {behavior : SymbolicFlorp sig V D Cell Location Exit Error → Prop}
    {base : Capture} {ps : List ObservationPosition}
    {search : ObservationPosition → Option ObservationPosition → Option Capture}
    (result : AUResult ((select encode observe base search ps).map encode))
    (hb : behavior (encode base)) (exactSearch : Exact encode observe base behavior search ps)
    (stable : ∀ p, p ∈ ps ∨ ∀ r, behavior r → observe r p = observe (encode base) p)
    (common : ∀ a, behavior a → ∀ b, behavior b → layout a = layout b)
    (target : SymbolicFlorp sig V D Cell Location Exit Error) (ht : behavior target) :
    ∃ θ, specialize θ result.candidate = target := by
  have coverage := coversClass hb ps exactSearch stable (fun _ h => h) common
  obtain ⟨row, mem⟩ := List.exists_mem_of_ne_nil _ coverage.nonempty
  obtain ⟨θ, eq⟩ := result.sample_instance row mem
  apply result.covered_instance target
  · exact fun p v same => coverage.constants p v same target ht
  · exact fun p q same => coverage.sharing p q same target ht
  · rw [← layout_specialize θ, eq]
    exact common row (coverage.sampleMembership _ mem) target ht

end ISARecovery.Explorp
