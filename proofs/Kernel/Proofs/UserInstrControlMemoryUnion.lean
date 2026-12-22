import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserInstrControlMemoryMask
import Kernel.Proofs.UserInstrControlMemoryExchange
import Kernel.Proofs.UserInstrControlMemoryRestore
import Kernel.Proofs.UserInstrControlMemorySave

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem Opcode.stateGroup [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xae]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst hit
  rcases FxMove.csModAE op d with done | ⟨b,k,read⟩
  · exact done
  · exact FxMove.csMoveAEWith op d extra read
      (fun _ m rm hm => FxMove.rsRestoreForm op d extra m rm hm)
      (fun _ m rm hm => FxMove.rsRestore64Form op d extra m rm hm)
      (fun _ m rm hm => FxMove.svSaveForm op d extra m rm hm)
      (fun _ m rm hm => FxMove.svSave64Form op d extra m rm hm)

theorem Opcode.controlMemory [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (_gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0xae,0xc7,0xf7]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact Opcode.stateGroup op d extra (by simp)
  · exact Opcode.groupExchange op d extra (by simp)
  · exact Opcode.maskStore op d extra (by simp)

end Kernel.Proofs.Direct.UserInstr
