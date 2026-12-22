import Harness.Proofs.ToolsInstall

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open ToolsEffects
open _root_.JobChannel.Harness
open JobChannel.Controller (word)

inductive FileOp where
  | opening
  | writing (offset : Nat)
  | closing (result : BitVec 64)
  | mode

def FileOp.operation (op : FileOp) (e : Entry) (amount : Nat) : Workspace.Op :=
  match op with
  | .opening => .openFile 2 (Workspace.work e.path) Workspace.replaceFlags e.mode
  | .writing offset => .write 2 (e.file.data.drop offset) amount
  | .closing _ => .close 2
  | .mode => .chmod (Workspace.work e.path) e.mode

def FileOp.attempt (op : FileOp) (e : Entry) (code : BitVec 64) : Workspace.Attempt :=
  ⟨op.operation e (if code.msb then 0 else code.toNat), !code.msb⟩

def FileOp.valid (op : FileOp) (e : Entry) (code : BitVec 64) : Prop :=
  match op with
  | .opening => code.msb = false → code.toNat = 2
  | .writing offset => code ≠ 0xfffffffffffffff5 ∧ (code.msb = false →
      0 < code.toNat ∧ code.toNat ≤ count (e.file.data.drop offset))
  | .closing _ | .mode => True

def FileOp.inRange (op : FileOp) (e : Entry) : Prop :=
  match op with
  | .writing offset => offset < e.size
  | _ => True

def FileOp.after (op : FileOp) (e : Entry) (code : BitVec 64) : Sum Bool FileOp :=
  match op with
  | .opening => if code.msb then .inl false else .inr (.writing 0)
  | .writing offset =>
    if code.msb then .inr (.closing code)
    else if offset + code.toNat = e.size then .inr (.closing (word e.size))
    else .inr (.writing (offset + code.toNat))
  | .closing prev => if prev.msb || code.msb then .inl false else .inr .mode
  | .mode => .inl (!code.msb)

end JobChannel.HTTPS.Agent.ProcessTools.Main
