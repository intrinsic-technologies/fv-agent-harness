import Kernel.Proofs.UserInstrOpcode
import Kernel.Proofs.UserInstrPaths

namespace Kernel.Proofs.Direct.UserInstr

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def tablesEscape : List (BitVec 8) := [0x00,0x01,0x02,0x03]
def tablesPrimary : List (BitVec 8) := [0x8c,0x8e]

inductive TableOp where
  | group6 | group7 | lar | lsl | fromSeg | toSeg

def TableOp.escape : TableOp → Bool
  | .fromSeg | .toSeg => false
  | _ => true

def TableOp.code : TableOp → BitVec 8
  | .group6 => 0
  | .group7 => 1
  | .lar => 2
  | .lsl => 3
  | .fromSeg => 0x8c
  | .toSeg => 0x8e

variable {esc : Bool} {x : BitVec 8}

theorem TableOp.of_mem (h : x ∈ (if esc then tablesEscape else tablesPrimary)) :
    ∃ g : TableOp, esc = g.escape ∧ x = g.code := by
  cases esc
  · simp only [Bool.false_eq_true,↓reduceIte,tablesPrimary,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨.fromSeg,rfl,rfl⟩
    · exact ⟨.toSeg,rfl,rfl⟩
  · simp only [↓reduceIte,tablesEscape,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨.group6,rfl,rfl⟩
    · exact ⟨.group7,rfl,rfl⟩
    · exact ⟨.lar,rfl,rfl⟩
    · exact ⟨.lsl,rfl,rfl⟩

variable [inst : Bindings] {s t z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {i : Fin 16} {n j k : Nat} {keep : Bool} {m : BitVec 8} {g : TableOp}

def TableOp.body (g : TableOp) (ip : Addr) (c : Instruction_Context) : Prefix.SM Unit :=
  match g with
  | .group6 => Decode_Legacy_1_Opcode_00 ip c
  | .group7 => Decode_Legacy_1_Opcode_01 ip c
  | .lar => Decode_Legacy_1_Opcode_02 ip c
  | .lsl => Decode_Legacy_1_Opcode_03 ip c
  | .fromSeg => Decode_Legacy_0_Opcode_8C ip c
  | .toSeg => Decode_Legacy_0_Opcode_8E ip c

theorem TableOp.dispatch (g : TableOp) (rex : c.rex2_prefix_present = false)
    (fetch : (Mem_Fetch ip 8).run s = (.ok g.code,t)) (mode : In64BitMode t) :
    (decoder g.escape ip c).run s = some ((g.body ip c).run t) := by
  cases g
  all_goals
    simp only [TableOp.escape,decoder,Bool.false_eq_true,↓reduceIte]
    first | unfold Decode_Legacy_1 | unfold Decode_Legacy_0
    rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
    rw [partialSpecM_liftTotal_bind_run _ _ fetch,partialSpecM_liftTotal_bind_run _ _ mode]
    rfl

theorem TableOp.modrm_error (g : TableOp) (c : Instruction_Context) {e : Prefix.Error}
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.error e,t)) :
    (g.body ip c).run s = (.error e,t) := by
  cases g
  all_goals
    simp only [TableOp.body]
    first
    | unfold Decode_Legacy_1_Opcode_00
    | unfold Decode_Legacy_1_Opcode_01
    | unfold Decode_Legacy_1_Opcode_02
    | unfold Decode_Legacy_1_Opcode_03
    | unfold Decode_Legacy_0_Opcode_8C
    | unfold Decode_Legacy_0_Opcode_8E
    spec_bind_rfl
    exact specM_bind_run_error _ _ read

structure TableCase (i : Fin 16) (s : BusCpu) (g : TableOp) (c : Instruction_Context)
    (ip : Addr) (m : BitVec 8) (n j k : Nat) (keep : Bool) : Prop where
  op : Opcode i s g.escape c ip g.code n j keep
  read : ∀ z, Prefix.Variant i s z →
    (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (.ok m,afterFetches z k)

theorem TableCase.dispatch (h : TableCase i s g c ip m n j k keep)
    (mode : Prefix.Mode s) (v : Prefix.Variant i s z) :
    (decoder g.escape ip c).run (afterFetches z n) = some ((g.body ip c).run (afterFetches z j)) :=
  g.dispatch h.op.legacy.1.1.2.1 (h.op.read z v) (mode.after v j)

theorem Opcode.tableCase (op : Opcode i s esc c ip x n j keep)
    (h : FullReady s) (mode : Prefix.Mode s) (mem : Prefix.Bytes i s)
    (member : x ∈ (if esc then tablesEscape else tablesPrimary)) :
    FullReplay i s ∨ ∃ g m k, TableCase i s g c ip m n j k keep := by
  obtain ⟨g,rfl,rfl⟩ := TableOp.of_mem member
  obtain ⟨r,k,f,read⟩ := mem.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok m => exact .inr ⟨g,m,k,op,read⟩
  | error err =>
    obtain ⟨info,rfl,vector⟩ := f err rfl
    refine .inl (.fault h k info (vector.imp_right Or.inl) ?_)
    intro z v
    apply op.error v
    rw [g.dispatch op.legacy.1.1.2.1 (op.read z v) (mode.after v j)]
    exact congrArg some (g.modrm_error c (read z v))

end Kernel.Proofs.Direct.UserInstr
