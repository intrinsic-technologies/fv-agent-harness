import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.RoleLoaderJournalDirection
import Kernel.Proofs.FlowCertSubmitResume
import Kernel.Proofs.EntryRestoreStringAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction FlowCert.submitEnter
boundary_direction FlowCert.submitRxSq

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
variable {i : Nat} {a b : PlatformState} {cmd : ByteArray} {m : Ram}
variable {r : Regs} {ret : Addr}

theorem submitEnter (he : EnvValid c6iMetalLayout e)
    (entry : NicExec.Queue.Entry w e cmd ret a b) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 10 i b
      (fun _ c => StringStep b c ∧ SubmitStart w e cmd ret b c) := by
  have h := entry.ready
  have cert := LoaderBoundary.Direction.Checked.FlowCert.submitEnter (x := view b) entry.pc entry.sp entry.rdi entry.rsi
  apply (guarded (sig := sig) (i := i) he h.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,step,live,y,done,hc,kept⟩
  exact ⟨step,SubmitStart.ofEntry entry
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept⟩

theorem submitRx (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x209f53) (base : b.cpu.GPR[14] = 0x123ff60)
    (bx : b.cpu.GPR[3] = 0x123fed8) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (cmd : SubmitInput rxSqBytes b.cpu.external) (reply : SqStack 0x1044 b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 14 i b (fun _ c => StringStep b c ∧ SubmitRx w e b c) := by
  have proof := LoaderBoundary.Direction.Checked.FlowCert.submitRxSq (x := view b) ip base bx ax cmd reply
  apply (guarded (sig := sig) (i := i) he h.toReady proof.direction).history.weaken
  rintro j c ⟨path,_,step,live,y,done,hc,kept⟩
  exact ⟨step,SubmitRx.ofRoute h
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept⟩

theorem submitRxSq (h : SubmitResume w e rxSqBytes r ret b) (he : EnvValid c6iMetalLayout e)
    (quiet : AdminQuiet b) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0) (reply : SqReply 8 0x1044 m)
    (copy : QueueCopy 8 m b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) (14+(4*128+19)) i b
      (fun j c => StringStep b c ∧ ∃ k d, Span e sig (PC.protect (NicExec.Guarded w e sig)) i b k d ∧
        SubmitRx w e b d ∧ Span e sig (PC.protect (FlowCert.Guarded w e sig)) k d j c ∧
        SubmitRss w e r ret d c) := by
  have rx := submitRx (i := i) (sig := sig) he h.ready h.pc h.r14 h.bx ax h.reads
    (reply.stack copy (by decide))
  apply (rx.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inl g.1,g.2⟩)).bind (m := 4*128+19)
  rintro k d ⟨pre,_,step,route⟩
  have rss := route.rssPlan (i := k) (sig := sig) he (quiet.afterGuarded pre) h.sp h.bp h.saved
  apply (rss.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inr (.inl g.1),g.2⟩)).weaken
  rintro j c ⟨post,_,entry⟩
  obtain ⟨_,clear,call,_⟩ := entry.entry
  have finish := queue (post.map fun _ _ _ _ _ g => g.1) clear call
  exact ⟨step.trans finish,k,d,pre,route,post,entry⟩

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
