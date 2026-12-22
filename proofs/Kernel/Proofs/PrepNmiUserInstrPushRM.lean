import Kernel.Proofs.PrepNmiUserInstrAccess
import Kernel.Proofs.PrepNmiUserInstrIndirect
import Kernel.Proofs.UserAccessStackDecode

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j k size : Nat} {keep : Bool} {mr : BitVec 8}

theorem pushRegister (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (byte : ModRM i s ip j k mr) (modEq : mr.extractLsb' 6 2 = 3)
    (sel : mr.extractLsb' 3 3 = 6) : PathReplay i s := by
  have step := StackStep.form (n := k) (Canonical.next (k := 2) (op.low d) (by decide))
    (pushRegForm ((d.stackReady extra).after k) op.legacy.1.1.1 (BitVec.add ip 2#64) mr)
  apply FullReplay.path
  refine op.stackStep d (act := Decode_Legacy_0_Opcode_FF ip c) (step.lift ?_) ?_
  · intro z v
    exact decodeLegacy0OpcodeFF_run_of_push_register _ _ _ _ _ modEq sel (d.mode.after v k)
      (features d.hardware.machine.env _) (byte z v)
  · intro z v
    exact decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)

theorem Before.replayPush (b : Before) (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (canon : Canonical b.endIP)
    (x : BitVec size) (width : StackSize size)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.Operations.PUSH size x).run (b.start z))) :
    PathReplay i s := by
  apply FullReplay.path
  rcases pushOp (b.access d) d.ready.fields.stack extra.cs x width with
    ⟨e,bits,err,fail⟩ | ⟨ops,conf,ok⟩
  · refine op.memoryFault d (b.stay s) (.refl _) (b.fault bits) (fun _ h => by cases h) err ?_
    intro z v
    have eq := fail _ (b.variant v)
    rw [b.missed v] at eq
    exact (run z v).trans (congrArg some eq)
  · refine op.memory d {b.stay s with regs := pushRegs (b.start s) size} (.refl _)
      (b.pushed ops) conf (.straight rfl canon) ?_
    intro z v
    have eq := ok _ (b.variant v)
    rw [b.stackCpu v] at eq
    exact (run z v).trans (congrArg some eq)

def pushTarget (x : BitVec size) : MemBody := fun _ _ endIP => do
  modify ({ · with Next_IP := endIP })
  X86.Instructions.Operations.PUSH size x

theorem selectPush (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (byte : ModRM i s ip j k mr) (modNe : mr.extractLsb' 6 2 ≠ 3)
    (sel : mr.extractLsb' 3 3 = 6) (eq : stackWidth c = size) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((addressed c (BitVec.add ip 2#64) mr (readAt size pushTarget)).run
        (afterFetches z k)) := by
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  have h : (Decode_Legacy_0_Opcode_FF ip c).run (afterFetches z j) =
      (addressed c (BitVec.add ip 2#64) mr (operandBody (stackWidth c)
        (X86.Instructions.Operations.PUSH (stackWidth c)))).run (afterFetches z k) :=
    decodeLegacy0OpcodeFF_run_of_push_memory _ _ _ _ _ modNe sel (d.mode.after v k)
      (features d.hardware.machine.env _) (byte z v)
  rw [eq] at h
  exact h

theorem pushRM (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (byte : ModRM i s ip j k mr) (sel : mr.extractLsb' 3 3 = 6) : PathReplay i s := by
  by_cases md : mr.extractLsb' 6 2 = 3
  · exact pushRegister op d extra byte md sel
  obtain ⟨w,width,eq⟩ := stackSize op.legacy.1.1.1
  have valid : Width w := by unfold Width; unfold StackSize at width; omega
  refine readReplay (k := k) op d extra md valid pushTarget
    (fun _ v => selectPush op d byte md sel eq v) ?_
  intro l x seg ea endIP _ canon run
  apply (Before.loaded s l endIP).replayPush op d extra canon x width
  intro z v
  refine (run z v).trans (congrArg some ?_)
  rw [← Before.load_start v]
  exact nextStep (dataAccess (afterFetches z l) "load") endIP (X86.Instructions.Operations.PUSH w x)

end Kernel.Proofs.Direct.UserInstr.Branch
