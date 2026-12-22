import Kernel.Proofs.ConsoleRunInstallFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep Kernel.Proofs.Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a z b c : PlatformState} {s i j k : Nat} {up : Bool} {x : View} {o : StepObs}

def CallCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v r => Handoff.FramedEntry w e sig k u v r ∨
    BootPair.Paired w e sig (PC.framed (InstallCheck w e sig)) k u v r

namespace CallCheck
variable (step : CallCheck w e sig k a c o)
include step

theorem raw : Handoff.EntryCheck w e sig k a c o ∨ InstallCheck w e sig k a c o :=
  step.elim (fun h => .inl h.1.1.1) (fun h => .inr h.1.1.1)

theorem tick : Assembly.Tick w e sig b₀ k a c o :=
  step.elim Handoff.FramedEntry.tick (fun h => h.1.1.1.tick h.2)

theorem mac : RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] :=
  step.elim Handoff.FramedEntry.mac (fun h => h.1.1.1.mac)

end CallCheck

theorem checkedEntry (he : EnvValid c6iMetalLayout e) (pre : HighCert.Ready w e z)
    (start : traceWith e sig b₀ s = z) (cov : CoveredPrefix e sig b₀ s)
    (online : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) s up)
    (hist : MacLog.At w e sig b₀ s) (hm : restricted w z.cpu.external)
    (entry : Span e sig (Handoff.FramedEntry w e sig) s z i b)
    (head : Handoff.Entered w e sig s z i b) :
    Resume.PlanCost e sig (BootPair.Paired w e sig (PC.framed (InstallCheck w e sig)))
      installCost i b (AtScrub w e sig b₀ s z i b up) := by
  have atI := entry.traced start cov
  have data := head.fields start online.published hist
  have dma := carry entry (fun step => step.1.1.1.replays) pre.backed
  have mem := entry.fold (fun _ u => restricted w u.cpu.external) hm
    (fun _ _ _ _ cur _ step =>
      cur.frame (step.1.1.1.tracked.frame.mono fun _ hp => .inr (.inr hp)))
  have first := head.status online start cov pre.dma
    (entry.map fun _ _ _ _ _ step => ⟨step.1.1.1,step.1.2⟩)
  apply (InstallCheck.paired (install he head dma data) mem).history.weaken
  rintro j c ⟨path,_,out,domain⟩
  have atJ := path.traced atI.2.1 atI.1
  exact ⟨start,entry,head,path,out,out.status first atI.2.1 atI.1 head.ready.dma path,
    atJ.2.1,atJ.1,domain⟩

theorem checkedCall (hb : Booted pin w e b₀)
    (arr : LoaderBoundary.Arrival w e a (fun y =>
      RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
        Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) z)
    (start : traceWith e sig b₀ s = z) (cov : CoveredPrefix e sig b₀ s)
    (online : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) s up)
    (hist : MacLog.At w e sig b₀ s) (hm : restricted w z.cpu.external) :
    Resume.PlanCost e sig (CallCheck w e sig) (516+installCost) s z
      (fun j c => ∃ i b, AtScrub w e sig b₀ s z i b up j c ∧
        ServiceInput c.cpu.external ∧ c.cpu.GPR[5] = x.regs[5]) := by
  have enter := Handoff.enterFramed (sig := sig) (i := s) hb.2.1 arr.2 arr.1
  apply (enter.history.map (Q := CallCheck w e sig) (fun _ _ _ _ _ hit => .inl hit)).bind
    (m := installCost)
  rintro i b ⟨entry,_,head,service,bp⟩
  have logged := checkedEntry hb.2.1 arr.1.1.toHigh start cov online hist hm entry head
  apply (logged.map (Q := CallCheck w e sig) (fun _ _ _ _ _ hit => .inr hit)).weaken
  intro j c h
  exact ⟨i,b,h,h.done.service service,(h.done.keep 5 (by decide) (by decide)).trans bp⟩

end Kernel.Proofs.Direct.Console.Payload
