import Kernel.Proofs.NicExecDirectionQueue
import Kernel.Proofs.NicExecSubmitNext
import Kernel.Proofs.EntryRestoreStringQueue
import Kernel.Proofs.NicExecEnterRoles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i n : Nat} {r : Regs} {cmd : ByteArray} {ret : Addr}

theorem enterAdminString (he : EnvValid c6iMetalLayout e)
    (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ NextCall w e cmd ret b c)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (n+10) i b
      (fun _ c => StringStep b c ∧ AdminCall w e cmd ret b c) := by
  refine plan.bind ?_
  rintro k a ⟨fields,next⟩
  obtain ⟨_,entry⟩ := next.called
  apply (StringStep.submitEnter he entry).weaken
  exact fun start => ⟨fields.trans start.1,a,next,start.2⟩

theorem firstAdminString (he : EnvValid c6iMetalLayout e) (out : Attributes.Exit w e a b)
    (pc : b.cpu.RIP = 0x208f24) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 26 i b
      (fun _ c => StringStep b c ∧ AdminCall w e FlowCert.txCqBytes 0x208f91 b c) := by
  apply enterAdminString (n := 16) he
  apply (firstCallString he out.ready pc out.sp out.bp).weaken
  rintro _ _ ⟨fields,entry⟩
  exact ⟨fields,⟨b,entry⟩,entry.regs,entry.frame⟩

end Kernel.Proofs.Direct.NicExec.Queue
