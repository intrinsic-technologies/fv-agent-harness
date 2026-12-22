import Kernel.Proofs.FlowCertTransportEarlyEraseBoot
import Kernel.Proofs.ConsoleRunFromEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Console Console.Payload
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ z b a c : PlatformState} {i j k s n count : Nat} {up : Bool} {o : StepObs} {R : Resume.Post}

theorem bodyTicks (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external)
    (hm : restricted w b.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b₀)) installCost i b
      (fun j c => Span e sig (BootPair.Paired w e sig (PC.framed (InstallCheck w e sig))) i b j c ∧
        i+installCost ≤ j ∧ Installed w e sig i b up j c ∧ restricted w c.cpu.external) := by
  have body := installBody he head dma fields
  have both := BootPair.costPaired body hm fun step mem =>
    ⟨step.logged.1.modelReplay mem,step.logged.1.retain mem⟩
  apply (both.history.map (Q := Kept (Assembly.Tick w e sig b₀))
    (fun _ _ _ _ _ chk => chk.1.relabel (chk.1.logged.1.tick chk.2))).weaken
  rintro j c ⟨path,elapsed,out⟩
  refine ⟨?_,elapsed,out⟩
  exact path.map fun _ _ _ _ _ step =>
    ⟨⟨⟨step.1.logged.1,step.1.logged.1.tables⟩,step.1.logged.2⟩,step.2⟩

theorem runEntry (he : EnvValid c6iMetalLayout e) (pre : HighCert.Ready w e z)
    (start : traceWith e sig b₀ s = z) (cov : CoveredPrefix e sig b₀ s)
    (online : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) s up)
    (fields : Report.Fields w.deviceMac up count z.cpu.external) (hm : restricted w z.cpu.external)
    (entry : Span e sig (Handoff.FramedEntry w e sig) s z i b)
    (head : Handoff.Entered w e sig s z i b) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b₀)) installCost i b
      (AtScrub w e sig b₀ s z i b up) := by
  have atI := entry.traced start cov
  have data := fields.frame head.nicFields
  have dma := Console.Payload.carry entry (fun step => step.1.1.1.replays) pre.backed
  have mem := entry.fold (fun _ a => restricted w a.cpu.external) hm
    (fun _ _ _ _ cur _ step =>
      cur.frame (step.1.1.1.tracked.frame.mono fun _ hp => .inr (.inr hp)))
  have first := head.status online start cov pre.dma
    (entry.map fun _ _ _ _ _ step => ⟨step.1.1.1,step.1.2⟩)
  apply (bodyTicks (b₀ := b₀) he head dma data mem).weaken
  rintro j c ⟨path,_,out,domain⟩
  have atJ := path.traced atI.2.1 atI.1
  exact ⟨start,entry,head,path,out,out.status first atI.2.1 atI.1 head.ready.dma path,
    atJ.2.1,atJ.1,domain⟩

end Kernel.Proofs.Direct.NetRun.Early.Install
