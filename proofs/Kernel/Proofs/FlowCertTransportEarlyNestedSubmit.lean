import Kernel.Proofs.FlowCertTransportEarlyQueueSetup
import Kernel.Proofs.EntryRestoreStringSubmit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open FlowCert (SubmitStart SubmitInput rxSqBytes txSqBytes SqStack SubmitRx SubmitExit SubmitResult
  SubmitResume txCqBytes rxCqBytes CqReply QueueCopy CqStack SqReply SubmitRss)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitCq
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitEnter
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitFailed
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitRssReturn
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitRxSq
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitTxSq

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r regs : Regs} {ret prior base value : Addr} {cmd : ByteArray} {m : Ram}

theorem submitEnterKept (he : EnvValid c6iMetalLayout e)
    (entry : NicExec.Queue.Entry w e cmd ret a b) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 10 i b
      (fun _ c => StringStep b c ∧ SubmitStart w e cmd ret b c) := by
  have h := entry.ready
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitEnter (x := view b) entry.pc entry.sp entry.rdi entry.rsi
  apply (pcHistory (guarded (sig := sig) (i := i) he h.toReady cert.direction)).weaken
  rintro j c ⟨path,_,step,live,y,done,hc,kept⟩
  exact ⟨step,SubmitStart.ofEntry entry
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept⟩

theorem submitRxKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x209f53) (base : b.cpu.GPR[14] = 0x123ff60)
    (bx : b.cpu.GPR[3] = 0x123fed8) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (cmd : SubmitInput rxSqBytes b.cpu.external) (reply : SqStack 0x1044 b.cpu.external) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 14 i b (fun _ c => StringStep b c ∧ SubmitRx w e b c) := by
  have proof := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitRxSq (x := view b) ip base bx ax cmd reply
  apply (pcHistory (guarded (sig := sig) (i := i) he h.toReady proof.direction)).weaken
  rintro j c ⟨path,_,step,live,y,done,hc,kept⟩
  exact ⟨step,SubmitRx.ofRoute h
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept⟩

theorem submitExitKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (proof : DirGuard n (view b) (SubmitExit r ret value (view b))) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ SubmitResult w e r ret value b c) := by
  apply (pcHistory (guarded (sig := sig) (i := i) he h.toReady proof.direction)).weaken
  rintro j c ⟨path,_,step,live,y,done,hc,kept⟩
  exact ⟨step,SubmitResult.ofExit h
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept⟩

theorem submitFailedKept (h : SubmitResume w e cmd r ret b) (he : EnvValid c6iMetalLayout e)
    (ax : b.cpu.GPR[0].setWidth 32 = 0) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 9 i b
      (fun _ c => StringStep b c ∧ SubmitResult w e r ret 0 b c) :=
  submitExitKept he h.ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitFailed (x := view b) h.pc h.sp ax h.saved low)

theorem submitCqKept (tx : Bool)
    (h : SubmitResume w e (if tx then txCqBytes else rxCqBytes) r ret b)
    (he : EnvValid c6iMetalLayout e) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : CqReply (if tx then 5 else 7) (if tx then 0 else 1) m)
    (copy : QueueCopy (if tx then 5 else 7) m b.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 18 i b (fun _ c =>
      StringStep b c ∧ SubmitResult w e r ret 1 b c ∧ CqStack (if tx then 0 else 1) c.cpu.external) := by
  have stack : CqStack (if tx then 0 else 1) b.cpu.external := by
    cases tx <;> exact reply.stack copy (by decide)
  apply (submitExitKept (i := i) (sig := sig) he h.ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitCq (x := view b) tx h.pc h.sp h.r14 h.bx ax h.reads stack
      h.saved low)).weaken
  exact fun done => ⟨done.1,done.2,done.2.cq stack⟩

theorem submitTxSqKept (h : SubmitResume w e txSqBytes r ret b) (he : EnvValid c6iMetalLayout e)
    (ax : b.cpu.GPR[0].setWidth 32 ≠ 0) (reply : SqReply 6 0x1040 m)
    (copy : QueueCopy 6 m b.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 19 i b
      (fun _ c => StringStep b c ∧ SubmitResult w e r ret 1 b c) :=
  submitExitKept he h.ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitTxSq (x := view b) h.pc h.sp h.r14 h.bx ax h.reads
      (reply.stack copy (by decide)) h.saved low)

theorem submitRssReturnKept (rss : SubmitRss w e r ret a b) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e c) (pc : c.cpu.RIP = 0x20a044) (sp : c.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) b.cpu.external c.cpu.external) (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 9 i c
      (fun _ d => StringStep c d ∧ SubmitResult w e r ret (if c.cpu.GPR[0].setWidth 32 = 0 then 0 else 1) c d) :=
  submitExitKept he ready
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.submitRssReturn (x := view c) pc sp (rss.saved.frame kept) low)

end Kernel.Proofs.Direct.NetRun.Early
