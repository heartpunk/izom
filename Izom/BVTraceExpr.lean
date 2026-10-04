import Izom.VoogdAlgebra

namespace Izom.BVTrace
abbrev Width := {w : Nat // 0 < w}
def byteWidth : Width := ⟨8, by decide⟩
def extendWidth (w : Width) (extra : Nat) : Width := ⟨w.val + extra, by have := w.property; omega⟩
inductive BSort where
  | bool
  | bv (width : Width)
  | memory (addressWidth : Width)
  deriving DecidableEq

abbrev Val : BSort → Type
  | .bool => Bool
  | .bv w => BitVec w.val
  | .memory aw => BitVec aw.val → BitVec 8

/-- The existing arithmetic fragment plus Boolean PC connectives.
Widths/extension indices follow the SMT-LIB signatures; memory is operational. -/
inductive Prim where
  | add (w : Width)
  | mul (w : Width)
  | eq (w : Width)
  | not
  | and
  | zeroExt (w : Width) (extra : Nat)
  | signExt (w : Width) (extra : Nat)
  deriving DecidableEq

abbrev Prim.arity : Prim → Nat
  | .add _ | .mul _ | .eq _ | .and => 2
  | .not | .zeroExt .. | .signExt .. => 1

abbrev Prim.domain : (op : Prim) → Fin op.arity → BSort
  | .add w, _ | .mul w, _ | .eq w, _ | .zeroExt w _, _ | .signExt w _, _ => .bv w
  | .not, _ | .and, _ => .bool

abbrev Prim.codomain : Prim → BSort
  | .add w | .mul w => .bv w
  | .eq _ | .not | .and => .bool
  | .zeroExt w n | .signExt w n => .bv (extendWidth w n)

def Prim.eval : (op : Prim) → ((i : Fin op.arity) → Val (op.domain i)) → Val op.codomain
  | .add _, args => args 0 + args 1
  | .mul _, args => args 0 * args 1
  | .eq _, args => args 0 == args 1
  | .not, args => !(args 0)
  | .and, args => args 0 && args 1
  | .zeroExt w n, args => (args 0).zeroExtend (w.val+n)
  | .signExt w n, args => (args 0).signExtend (w.val+n)

inductive Expr (X : BSort → Type) : BSort → Type where
  | var {s} (x : X s) : Expr X s
  | boolLit (value : Bool) : Expr X .bool
  | bvLit (w : Width) (value : BitVec w.val) : Expr X (.bv w)
  | app (op : Prim) (args : (i : Fin op.arity) → Expr X (op.domain i)) : Expr X op.codomain
  | readByte {aw} (memory : Expr X (.memory aw)) (address : Expr X (.bv aw)) : Expr X (.bv byteWidth)
  | writeByte {aw} (memory : Expr X (.memory aw)) (address : Expr X (.bv aw))
      (value : Expr X (.bv byteWidth)) : Expr X (.memory aw)

abbrev State (X : BSort → Type) := (s : BSort) → X s → Val s
abbrev Sub (X : BSort → Type) := (s : BSort) → X s → Expr X s
abbrev PC (X : BSort → Type) := Expr X .bool

def eval (state : State X) : Expr X s → Val s
  | .var x => state _ x
  | .boolLit b => b
  | .bvLit _ v => v
  | .app op args => op.eval (fun i => eval state (args i))
  | .readByte mem addr => eval state mem (eval state addr)
  | .writeByte mem addr value => fun a => if a = eval state addr then eval state value else eval state mem a

def subst (σ : Sub X) : Expr X s → Expr X s
  | .var x => σ _ x
  | .boolLit b => .boolLit b
  | .bvLit w v => .bvLit w v
  | .app op args => .app op (fun i => subst σ (args i))
  | .readByte mem addr => .readByte (subst σ mem) (subst σ addr)
  | .writeByte mem addr value => .writeByte (subst σ mem) (subst σ addr) (subst σ value)

def idSub : Sub X := fun _ x => .var x
def evalSub (σ : Sub X) (state : State X) : State X := fun _ x => eval state (σ _ x)
def composeSub (σ τ : Sub X) : Sub X := fun _ x => subst σ (τ _ x)

@[simp] theorem evalSub_id (state : State X) : evalSub idSub state = state := rfl

theorem eval_subst (σ : Sub X) (state : State X) (e : Expr X s) :
    eval state (subst σ e) = eval (evalSub σ state) e := by
  induction e with
  | var => rfl
  | boolLit => rfl
  | bvLit => rfl
  | app op args ih => simp only [subst, eval, ih]
  | readByte mem addr ihm iha => simp only [subst, eval, ihm, iha]; rfl
  | writeByte mem addr value ihm iha ihv => simp only [subst, eval, ihm, iha, ihv]

theorem subst_id (e : Expr X s) : subst idSub e = e := by
  induction e with
  | var => rfl
  | boolLit => rfl
  | bvLit => rfl
  | app op args ih => simp only [subst, ih]
  | readByte mem addr ihm iha => simp only [subst, ihm, iha]
  | writeByte mem addr value ihm iha ihv => simp only [subst, ihm, iha, ihv]

theorem subst_compose (σ τ : Sub X) (e : Expr X s) :
    subst σ (subst τ e) = subst (composeSub σ τ) e := by
  induction e with
  | var => rfl
  | boolLit => rfl
  | bvLit => rfl
  | app op args ih => simp only [subst, ih]
  | readByte mem addr ihm iha => simp only [subst, ihm, iha]
  | writeByte mem addr value ihm iha ihv => simp only [subst, ihm, iha, ihv]

def pcAnd (p q : PC X) : PC X := .app .and (fun i => if i.val = 0 then p else q)
def pcNot (p : PC X) : PC X := .app .not (fun _ => p)
def outcomePC (p : PC X) (taken : Bool) : PC X := if taken then p else pcNot p

def bvISA : Voogd.SymbolicISA (Sub X) (PC X) (State X) where
  id_sub := idSub
  compose_sub := composeSub
  eval_sub := evalSub
  pc_true := .boolLit true
  pc_and := pcAnd
  pc_lift := subst
  satisfies := fun s p => eval s p = true
  eval_compose := by intros; funext sort x; exact eval_subst _ _ _
  eval_id := by intros; rfl
  compose_id_left := by intro σ; funext sort x; exact subst_id _
  compose_id_right := by intro σ; rfl
  compose_assoc := by intros; funext sort x; exact subst_compose _ _ _
  sat_true := by intro s; rfl
  sat_and := by intros; simp [pcAnd, eval, Prim.eval]
  sat_lift := by intros; rw [eval_subst]
  pc_not := pcNot
  sat_not := by intros; simp [pcNot, eval, Prim.eval]
end Izom.BVTrace
