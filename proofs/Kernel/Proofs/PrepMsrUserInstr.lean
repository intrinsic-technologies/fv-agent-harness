import Kernel.Proofs.UserInstrLive
import Kernel.Proofs.PrepMsrUserInstrMoves
import Kernel.Proofs.PrepMsrUserInstrQuery

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def systemEscape : List (BitVec 8) :=
  [0x07,0x08,0x09,0x20,0x21,0x22,0x23,0x30,0x31,0x32,0xa2]

variable {x : BitVec 8} {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool}

private theorem systemCases (member : x ∈ systemEscape) :
    x = 0x07 ∨ x ∈ [0x08,0x09,0x30,0x32] ∨ x ∈ SystemOp.moves ∨ x = 0x31 ∨ x = 0xa2 := by
  simp only [systemEscape,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Opcode.system [inst : Bindings] (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ systemEscape) : PathReplay i s := by
  have hw := d.hardware.machine
  rcases systemCases member with rfl|cache|move|rfl|rfl
  · exact op.sysret d.ready d.mode d.syscall.sce
  · exact (op.cacheMsr d.ready d.mode d.vm cache).path
  · exact (op.moveSystem d.ready d.mode d.vm hw.cr4 d.bytes move).path
  · obtain ⟨tick,read⟩ := d.time
    exact op.rdtsc d.ready d.mode d.vm hw.cr4 read (op.low d)
  · exact op.cpuid d.ready d.mode hw.env d.vm (op.low d)

end Kernel.Proofs.Direct.UserInstr
