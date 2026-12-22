import Kernel.Proofs.ConsoleRunSend

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Tx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b : PlatformState} {i entry offset size : Nat} {m : Ram}
  {report : List Uart.Write} {bytes : List UInt8}

def loopPc (offset size : Nat) : Addr := if offset = size then 0x20a462 else 0x20a440

theorem Sending.next (he : EnvValid c6iMetalLayout e)
    (h : Sending dest w e sig b₀ entry report m offset size bytes i b)
    (pc : (view b).pc = 0x20a45a) (lt : offset < size) (bound : size ≤ 280) :
    Resume.PlanCost e sig (ReportStep dest w e sig b₀) 3 i b (fun j c =>
      Sending dest w e sig b₀ entry report m (offset+1) size bytes j c ∧
        (view c).pc = loopPc (offset+1) size) := by
  have cert := advance pc h.regs.index h.regs.len lt bound
  have plan := h.pos.follow (dest := dest) he cert (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]; exact Frame.refl _)
  apply plan.weaken
  intro j c out
  have fr := out.unchanged (fun _ result => result.2.2.2)
  obtain ⟨y,⟨target,index,keep,_⟩,mt,_⟩ := out.final
  refine ⟨⟨out.pos,h.cursor.through out.le out.silent,
    h.frame.trans (fr.mono fun _ hp => hp.1.1),?_,out.latch.trans h.latch⟩,mt.pc.trans target⟩
  constructor
  · rw [mt.regs,keep 4 (by decide) (by decide),h.regs.sp]
  · rw [mt.regs,keep 5 (by decide) (by decide),h.regs.base]
  · rw [mt.regs,index]
  · rw [mt.regs,keep 12 (by decide) (by decide),h.regs.len]
  · rw [mt.regs,keep 13 (by decide) (by decide),h.regs.port]

end Kernel.Proofs.Direct.Console.Tx
