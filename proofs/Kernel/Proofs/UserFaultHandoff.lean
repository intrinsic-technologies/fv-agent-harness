import Kernel.Proofs.UserFaultLanding
import Kernel.Proofs.SlotModelUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserFault (Hardware index)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l : Nat}
  {b d : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v}

namespace FaultExit
variable (h : FaultExit w e sig l i v hv b d)
include h

theorem context : Context w e d := by
  obtain ⟨_,_,p⟩ := h.path
  exact p.context

theorem owner : Owner i d := by
  obtain ⟨_,_,p⟩ := h.path
  exact p.owner

theorem arguments :
    d.cpu.RIP = 0x200f70 ∧ d.cpu.GPR[4] = 0x123ff28 ∧ d.cpu.GPR[3] = 0x123ff50 ∧
    d.cpu.GPR[7] = entryAddr i ∧ d.cpu.GPR[6] = signal v.toNat ∧
    memLoad d.cpu.external 0x123ff28 64 = 0x200d7d ∧
    memLoad d.cpu.external 0x123ff48 64 = 0x20749b := by
  obtain ⟨_,_,p⟩ := h.path
  exact ⟨p.run.pc,p.run.sp,p.run.bx,p.run.proc,p.run.si,p.run.fetch,p.run.ret⟩

theorem push :
    Trap.Cert 6 (view d) (ProcessRun.ExitPushed (view d) 0x123ff00 0x200d7d) := by
  obtain ⟨_,_,p⟩ := h.path
  exact p.run.push

theorem kept : Kept b d := by
  obtain ⟨_,entry,p⟩ := h.path
  exact entry.kept.trans p.kept

end FaultExit

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
