import Kernel.Proofs.ConsoleRunInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ z b c : PlatformState} {s i j : Nat} {up : Bool}

structure AtScrub (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (s : Nat) (z : PlatformState) (i : Nat) (b : PlatformState)
    (up : Bool) (j : Nat) (c : PlatformState) : Prop where
  start : traceWith e sig b₀ s = z
  entry : Span e sig (Handoff.FramedEntry w e sig) s z i b
  head : Handoff.Entered w e sig s z i b
  path : Span e sig (BootPair.Paired w e sig (PC.framed (InstallCheck w e sig))) i b j c
  done : Installed w e sig i b up j c
  online : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j up
  state : traceWith e sig b₀ j = c
  covered : CoveredPrefix e sig b₀ j
  domain : restricted w c.cpu.external

theorem fromEntry (he : EnvValid c6iMetalLayout e) (pre : HighCert.Ready w e z)
    (start : traceWith e sig b₀ s = z) (cov : CoveredPrefix e sig b₀ s)
    (online : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) s up)
    (hist : MacLog.At w e sig b₀ s) (hm : restricted w z.cpu.external)
    (entry : Span e sig (Handoff.FramedEntry w e sig) s z i b)
    (head : Handoff.Entered w e sig s z i b) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b₀) installCost i b
      (AtScrub w e sig b₀ s z i b up) := by
  have atI := entry.traced start cov
  have data := head.fields start online.published hist
  have dma := carry entry (fun step => step.1.1.1.replays) pre.backed
  have mem := entry.fold (fun _ a => restricted w a.cpu.external) hm
    (fun _ _ _ _ cur _ step =>
      cur.frame (step.1.1.1.tracked.frame.mono fun _ hp => .inr (.inr hp)))
  have first := head.status online start cov pre.dma
    (entry.map fun _ _ _ _ _ step => ⟨step.1.1.1,step.1.2⟩)
  apply (installTicks (b₀ := b₀) he head dma data mem).weaken
  rintro j c ⟨path,_,out,domain⟩
  have atJ := path.traced atI.2.1 atI.1
  exact ⟨start,entry,head,path,out,out.status first atI.2.1 atI.1 head.ready.dma path,
    atJ.2.1,atJ.1,domain⟩

namespace AtScrub
variable (h : AtScrub w e sig b₀ s z i b up j c)
include h

theorem entryCovered : CoveredPrefix e sig b₀ s := by
  have le := h.entry.fold (fun k _ => s ≤ k) (Nat.le_refl s)
    (fun _ _ _ _ prior _ _ => Nat.le.step prior)
  exact h.covered.mono (h.path.fold (fun k _ => s ≤ k) le
    (fun _ _ _ _ prior _ _ => Nat.le.step prior))

theorem before (pre : PC.Before (traceWith e sig b₀) s) :
    PC.Before (traceWith e sig b₀) j := by
  have atI := h.entry.traced h.start h.entryCovered
  have beforeI := pre.through h.start h.entryCovered (h.entry.map
    (Q := PC.framed (Handoff.EntryCheck w e sig)) fun _ _ _ _ _ step => step.1)
  exact beforeI.through atI.2.1 atI.1
    (h.path.map (Q := PC.framed (InstallCheck w e sig)) fun _ _ _ _ _ step => step.1)

theorem tables (pre : UserRun.TableFrame b₀ z) : UserRun.TableFrame b₀ c := by
  have first := h.entry.fold (fun _ a => UserRun.TableFrame b₀ a) pre
    (fun _ _ _ _ old _ step => old.trans step.1.1.2)
  exact h.path.fold (fun _ a => UserRun.TableFrame b₀ a) first
    (fun _ _ _ _ old _ step => old.trans step.1.1.2)

theorem timing : Rep.Wipe.Timing sig s (Resume.Pending z) (516+installCost) j :=
  h.head.timing.append h.done.timing (by decide) h.head.clear

end AtScrub
end Kernel.Proofs.Direct.Console.Payload
