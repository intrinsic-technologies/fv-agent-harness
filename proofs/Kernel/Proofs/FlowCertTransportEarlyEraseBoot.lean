import Kernel.Proofs.FlowCertTransportEarlyFinalXor
import Kernel.Proofs.FlowCertTransportEarlyMacBytes
import Kernel.Proofs.ConsoleRunInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Kernel.Proofs.Registry Console Console.Payload
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {z b a c t f : PlatformState} {i j k l r s n count : Nat} {up : Bool}
  {d : ByteArray} {R : Resume.Post}

theorem wipeStaging (h : BeforeStage w e sig i b up j a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Kept (Wipe.Checked w e sig .boot)) 2048 j a
      (AfterStage w e sig i b up) := by
  have run := Wipe.plan (k := j) (sig := sig) he h.ready h.cur
  exact (run.map (Q := Kept (Wipe.Checked w e sig .boot))
    (fun _ _ _ _ _ g => repBudget g)).weaken fun post => afterStage h post

theorem installCopy (path : Resume.PlanCost e sig (Kept (CopyCheck w e sig)) n i b R) :
    Resume.PlanCost e sig (Kept (InstallCheck w e sig)) n i b R :=
  path.map fun _ _ _ _ _ h => h.relabel (.inl h.logged.1)

theorem eraseBoot (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) :
    Resume.PlanCost e sig (Kept (InstallCheck w e sig)) (stageCost+2048) i b
      (AfterStage w e sig i b up) := by
  apply (installCopy (stageEntry he head dma fields)).bind (m := 2048)
  intro j a stage
  exact (wipeStaging stage he).map fun _ _ _ _ _ h => h.relabel (.inr h.logged.1)

theorem installBody (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) :
    Resume.PlanCost e sig (Kept (InstallCheck w e sig)) installCost i b
      (Installed w e sig i b up) := by
  apply (eraseBoot he head dma fields).history.bind (m := 9)
  rintro j a ⟨path,_,h⟩
  have regs := eraseRegs (sig := sig) (i := j) he h.ready h.pc
  exact (installCopy (copyRead regs)).weaken fun post => Console.Payload.installed path h post

end Kernel.Proofs.Direct.NetRun.Early.Install
