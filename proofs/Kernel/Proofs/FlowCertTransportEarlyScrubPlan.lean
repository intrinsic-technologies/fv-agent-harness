import Kernel.Proofs.FlowCertTransportEarlyBodyTicks
import Kernel.Proofs.FlowCertTransportEarlyInstallCall
import Kernel.Proofs.FlowCertTransportEarlyConsoleEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Install
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Rep Console.Payload
open Kernel.Proofs.Direct.EntryRestore
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c d a : PlatformState} {i j k l : Nat} {up : Bool}

theorem scrubPlan (call : Assembly.Slice.InstallCall w e sig model up i b j c) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig model)) 2618 j c
      (LoaderBoundary.ScrubInput w e sig model j c up) := by
  have h := call.hand
  have pre := call.key.call
  have hb := pre.boot
  obtain ⟨x,_,bp,arr⟩ := h.handoff.parent h.console
  obtain ⟨_,fields⟩ := pre.nic
  obtain ⟨init,_,files⟩ := h.console.consoleInitial
  have first := entryPlan (sig := sig) (k := j) hb arr
  have ticks := first.map (Q := Kept (Assembly.Tick w e sig model))
    (fun _ _ _ _ _ step => step.relabel step.logged.1.tick)
  have run : Resume.PlanCost e sig (Kept (Assembly.Tick w e sig model)) (516+installCost) j c
      (LoaderBoundary.ScrubInput w e sig model j c up) := by
    apply ticks.bind (m := installCost)
    rintro k a ⟨entry,head,service,reg⟩
    apply (runEntry hb.2.1 pre.ready h.state h.covered call.key.status fields h.domain
      entry head).weaken
    intro l d scrub
    have fr := LoaderBoundary.installedFrame scrub
    exact ⟨⟨k,a,scrub⟩,scrub.done.service service,
      (scrub.done.keep 5 (by decide) (by decide)).trans (reg.trans bp),
      LoaderBoundary.installedParent scrub,fr,init.console hb.1 fr,
      LoaderBoundary.handoffTables files hb.1 fr,scrub.before h.before,scrub.tables h.tables⟩
  rw [installCost_eq] at run
  exact run

end Kernel.Proofs.Direct.NetRun.Early.Install
