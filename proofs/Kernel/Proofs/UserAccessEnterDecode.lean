import Kernel.Proofs.UserAccessEnter
import X86Proofs.Instructions.Enter.Generated.Frame.Decode
import Kernel.Proofs.UserAccessStackDecode

namespace Kernel.Proofs.Direct.UserAccess.Enter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {c : Instruction_Context}
  {ip : Addr} {n : Nat}

private def operands (a : Addr) (c : Instruction_Context) (width : Int) :
    UserInstr.Prefix.SM Unit := do
  let alloc ← Mem_Fetch a 16
  let level ← Mem_Fetch (← Std.Bits.Add_int (n := 64) a 2) 8
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  Next_IP.assign (← Std.Bits.Add_int (n := 64) a 3)
  Instructions.Operations.ENTER width 64 alloc level

private theorem runOperands (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (c : Instruction_Context) {w : Nat} (size : StackSize w) (low : ip.toNat < 2^46) :
    StackStep i s n (operands (ip + 1#64) c w) := by
  unfold operands
  refine StackStep.bind (d.fetch _ 16 (by decide)) ?_
  intro alloc j
  refine StackStep.bind (.done _ ((ip + 1#64) + 2#64) (fun _ => rfl)) ?_
  intro a k
  refine StackStep.bind (d.fetch a 8 (by decide)) ?_
  intro level l
  let next := ip + BitVec.ofNat 64 4
  have h : Ready inst i {afterFetches s l with Next_IP := next} :=
    ⟨((d.stackReady extra).after l).next next,extra.rawStack d.ready⟩
  refine StackStep.form (UserInstr.Canonical.next low (k := 4) (by decide))
    (StackForm.ofRun c.lock_prefix_present ?_ (operation h size alloc level))
  intro z _
  rw [show ip + BitVec.ofNat 64 4 = (ip + 1#64) + 3#64 by rw [BitVec.add_assoc]; rfl]
  cases c.lock_prefix_present <;> rfl

theorem form (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (mode : c.is_mode64 = true) (low : ip.toNat < 2^46) :
    StackStep i s n (Instructions.ENTER_IMMw_IMMb (ip + 1#64) c) := by
  obtain ⟨w,size,eq⟩ := stackSize mode
  have step := runOperands (n := n) d extra c size low
  rw [← eq] at step
  refine step.lift ?_
  intro z hz
  have ss : (afterFetches z n).SS.is_stack = some true := by
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact d.ready.fields.stack
  unfold Instructions.ENTER_IMMw_IMMb
  spec_bind_with (get_run _)
  spec_bind_with (stackAddressSize_run_of_stack _ _ ss (d.mode.after hz n))
  rfl

end Kernel.Proofs.Direct.UserAccess.Enter

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem Opcode.enter [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {n j : Nat} {keep : Bool} (op : Opcode i s false c ip 0xc8 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : FullReplay i s := by
  refine op.stackStep d (UserAccess.Enter.form d extra op.legacy.1.1.1 (op.low d)) ?_
  intro z hz
  have mode := d.mode.after hz j
  rw [decodeLegacy0_run_of_opcodeC8 _ _ _ _ op.legacy.1.1.2.1 (op.read z hz) mode,
    decodeLegacy0OpcodeC8_run_of_enter _ _ _ mode (features d.hardware.machine.env _)]
  rfl

end Kernel.Proofs.Direct.UserInstr
