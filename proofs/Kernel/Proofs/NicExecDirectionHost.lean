import Kernel.Proofs.NicExecDirectionRx
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.FlowCertProtectedCalls
import Kernel.Proofs.NicExecDirectionBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

nic_direction FlowCert.hostPath
end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {sig : SignalSchedule}
variable {i : Nat}

theorem hostSetupString (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cold : DmaCold.Ready b) (back : DmaBacked b.cpu.external)
    (pc : b.cpu.RIP = 0x2098e2) (sp : b.cpu.GPR[4] = 0x123fd60)
    (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 208 i b (fun _ c => StringStep b c ∧ HostEntry w e b c) := by
  have init : Reset b b := ⟨cold,rfl,rfl⟩
  apply (StringStep.flow (sig := sig) (i := i) (reset w b) he h init back
    (LoaderBoundary.Direction.Checked.FlowCert.hostPath (x := view b) h.cpu.code pc sp bp).direction).weaken
  rintro _ c ⟨step,live,next,back',y,done,hc,kept⟩
  have result : Reset b c := next
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨step,live,result.ready,back',result.nic,result.cursor,hc.pc.trans done.pc,
    by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    by rw [regs]; exact done.dx,by rw [regs]; exact done.cx,
    by rw [regs]; exact done.regs,?_,?_,?_,?_⟩
  · apply done.cmd.frame hc.mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · apply done.ret.frame hc.mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact done.host.frame (kept.mono fun _ hp => AdminInput.scratch (.inr (.inr hp)))
  · exact fun p hp => (kept p hp.1).trans (done.frame p hp.2)

end Kernel.Proofs.Direct.FlowCert
