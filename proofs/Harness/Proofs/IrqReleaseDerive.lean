import Harness.Proofs.SyscallRules
import Harness.Proofs.BootStorage
import Harness.Proofs.BootLayout
import Harness.Proofs.IrqPipeReplay
import Harness.Proofs.IrqDerive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000000

namespace JobChannel.HTTPS.Agent

namespace Low.Irq.Release
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform
open JobChannel.HTTPS.Agent.Low (Cell Space)

def PageBank (v : View) (k : Nat) (sp : Word) :=
  Low.Sched.Bank v k ∧ Low.Sched.Room sp 56

theorem PageBank.entry {v : View} {k : Nat} {sp : Word} (bank : PageBank v k sp)
    (_top : Cell (v.state k).cpu.external sp) (_room : Space (v.state k).cpu.external sp 7) :
    Low.Sched.Bank v k ∧ Low.Sched.Room sp 56 := bank

end Low.Irq.Release

derive_irq Release.syscallNr_covered, Release.syscallWord_covered
derive_irq Release.KernelTransition.casesOn, Release.KernelTrace, Unified.Lifecycle.run
derive_irq Release.execAccess, Release.inodeAllocCb, Release.resolveUserCb, Release.dirHasChildrenCb,
  Release.NetworkAccess.done, Release.NetworkAccess.admin, Release.NetworkAccess.filter,
  Release.NetworkAccess.budget, Release.NetworkAccess.ingress, Release.MutationAccess.scan,
  Release.MutationAccess.path, Release.MutationAccess.release, Release.MutationAccess.allocation
derive_irq Release.bootLayout, Release.wiredExecFromMemory, Low.Channel.ofilePutNonPipe_discharged
derive_irq Release.StorageBootCall.bootStorage, Release.StorageBootCall.links
derive_irq Low.sysPoll_net, Low.PollNetResult.step, Low.PollNetResult.preserves, Low.sysPoll_scan_net,
  Low.PollResultWith.returned, Low.PollResultWith.copy, Low.PollSamples.rxTime, Low.PollSamples.rxCall,
  Low.PollSamples.txTime, Low.PollSamples.txCall, Low.PollSamples.done, Low.Transfer.CopyContext.span
derive_irq Low.ExcEntry.Returned.user, Low.ExcEntry.Returned.mode, Low.ExcEntry.Returned.rax,
  Low.Trap.UserLanded.cpl3, Low.Trap.UserLanded.cr3, Low.Trap.UserLanded.order

end JobChannel.HTTPS.Agent
