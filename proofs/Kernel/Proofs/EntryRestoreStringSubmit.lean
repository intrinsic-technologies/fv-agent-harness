import Kernel.Proofs.EntryRestoreStringQueue
import Kernel.Proofs.NicExecDirectionBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction FlowCert.submitCq
boundary_direction FlowCert.submitTxSq
boundary_direction FlowCert.submitFailed
boundary_direction FlowCert.submitRssReturn

end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Registry FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i n : Nat} {a b c : PlatformState} {cmd : ByteArray} {m : Ram}
variable {r : Regs} {ret value : Addr}

theorem submitExit (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (proof : LoaderBoundary.Direction.Guard n (view b) (SubmitExit r ret value (view b))) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ SubmitResult w e r ret value b c) := by
  apply (guarded (sig := sig) (i := i) he h.toReady proof.direction).history.weaken
  rintro j c ⟨path,_,step,live,y,done,hc,kept⟩
  exact ⟨step,SubmitResult.ofExit h
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept⟩

theorem submitFailed (h : SubmitResume w e cmd r ret b) (he : EnvValid c6iMetalLayout e)
    (ax : b.cpu.GPR[0].setWidth 32 = 0) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 9 i b
      (fun _ c => StringStep b c ∧ SubmitResult w e r ret 0 b c) :=
  submitExit he h.ready
    (LoaderBoundary.Direction.Checked.FlowCert.submitFailed (x := view b) h.pc h.sp ax h.saved low)

theorem submitCq (tx : Bool)
    (h : SubmitResume w e (if tx then txCqBytes else rxCqBytes) r ret b)
    (he : EnvValid c6iMetalLayout e) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : CqReply (if tx then 5 else 7) (if tx then 0 else 1) m)
    (copy : QueueCopy (if tx then 5 else 7) m b.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 18 i b (fun _ c =>
      StringStep b c ∧ SubmitResult w e r ret 1 b c ∧ CqStack (if tx then 0 else 1) c.cpu.external) := by
  have stack : CqStack (if tx then 0 else 1) b.cpu.external := by
    cases tx <;> exact reply.stack copy (by decide)
  apply (submitExit (i := i) (sig := sig) he h.ready
    (LoaderBoundary.Direction.Checked.FlowCert.submitCq (x := view b) tx h.pc h.sp h.r14 h.bx ax h.reads stack
      h.saved low)).weaken
  exact fun done => ⟨done.1,done.2,done.2.cq stack⟩

theorem submitTxSq (h : SubmitResume w e txSqBytes r ret b) (he : EnvValid c6iMetalLayout e)
    (ax : b.cpu.GPR[0].setWidth 32 ≠ 0) (reply : SqReply 6 0x1040 m)
    (copy : QueueCopy 6 m b.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 19 i b
      (fun _ c => StringStep b c ∧ SubmitResult w e r ret 1 b c) :=
  submitExit he h.ready
    (LoaderBoundary.Direction.Checked.FlowCert.submitTxSq (x := view b) h.pc h.sp h.r14 h.bx ax h.reads
      (reply.stack copy (by decide)) h.saved low)

theorem submitRssReturn (rss : SubmitRss w e r ret a b) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e c) (pc : c.cpu.RIP = 0x20a044) (sp : c.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) b.cpu.external c.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 9 i c
      (fun _ d => StringStep c d ∧ SubmitResult w e r ret (if c.cpu.GPR[0].setWidth 32 = 0 then 0 else 1) c d) :=
  submitExit he ready
    (LoaderBoundary.Direction.Checked.FlowCert.submitRssReturn (x := view c) pc sp (rss.saved.frame kept) low)

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
