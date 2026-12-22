import Kernel.Proofs.UserInstrOpcode

namespace Kernel.Proofs.Direct.UserInstr.SystemOp
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def moves : List (BitVec 8) := [0x20,0x21,0x22,0x23]

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {x : BitVec 8} {n j k : Nat} {keep : Bool}

def action (x : BitVec 8) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  let next := BitVec.add ip 2#64
  let reg := b[5:3]
  let rm := b[2:0]
  if x == 0x20 then Instructions.MOV_CR_GPR64_CR next c reg rm
  else if x == 0x21 then Instructions.MOV_DR_GPR64_DR next c reg rm
  else if x == 0x22 then Instructions.MOV_CR_CR_GPR64 next c reg rm
  else Instructions.MOV_DR_DR_GPR64 next c reg rm

def issue (x : BitVec 8) (ip : Addr) (c : Instruction_Context)
    (r : Result (BitVec 8)) (t : BusCpu) : Result Unit × BusCpu :=
  match r with
  | .error e => (.error e,t)
  | .ok b => (action x ip c b).run t

set_option hygiene false in
local macro "mov_select" dec:ident : tactic => `(tactic| (
  change some (($dec ip c).run (afterFetches z j)) = _
  apply congrArg some
  unfold $dec
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) (t := afterFetches z j)
    (value := BitVec.add ip 1#64) rfl).trans ?_
  cases r with
  | error e => exact specM_bind_run_error _ _ read
  | ok b =>
    rw [specM_bind_run _ _ read,specM_bind_run _ _ (mode.after v k)]
    spec_bind_rfl!
    spec_bind_rfl
    exact specM_bind_pure_unit_run _ (afterFetches z k)))

theorem decodeMove (op : Opcode i s true c ip x n j keep) (member : x ∈ moves)
    (mode : Prefix.Mode s) (v : Prefix.Variant i s z) {r : Result (BitVec 8)}
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (r,afterFetches z k)) :
    (decoder true ip c).run (afterFetches z n) = some (issue x ip c r (afterFetches z k)) := by
  have rex := op.legacy.1.1.2.1
  change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v),
      partialSpecM_liftTotal_bind_run _ _ (mode.after v j)]
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · mov_select Decode_Legacy_1_Opcode_20
  · mov_select Decode_Legacy_1_Opcode_21
  · mov_select Decode_Legacy_1_Opcode_22
  · mov_select Decode_Legacy_1_Opcode_23

end Kernel.Proofs.Direct.UserInstr.SystemOp
