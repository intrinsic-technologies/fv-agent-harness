import Kernel.Proofs.BootContinuationAttempt
import Kernel.Proofs.LiveSampleWitness
import Kernel.Proofs.BootPrefixReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
  {start model b d c : PlatformState} {sig : SignalSchedule} {k i j : Nat}
  {o r : StepObs} {pc : Addr} {op : Form} {P : Check} {Z : Resume.Post}

theorem ModelReplay.cold (check : ReplayCheck w tail (raiseSignal (sig k) b)) :
    ModelReplay w tail sig k b := by
  intro s source start model J x h
  have ctx : Context w s source tail start model sig (fun _ _ _ => True) k x b :=
    ⟨h.suffix,h.boot,h.covered,h.modelCovered,h.left,h.right,h.rel,trivial,h.cfg,h.index,h.clock⟩
  obtain ⟨u,v,pair⟩ := ctx.checkedRetirement check
  exact .inr ⟨u,v,pair.left,pair.right,pair.bus,pair.mmio⟩

theorem ModelReplay.ordinary (site : Site pc op) (h : Live.Witness w tail sig pc op k b c o) :
    ModelReplay w tail sig k b :=
  ModelReplay.site h.ready.cpu h.clear site h.ip h.guard

theorem ModelReplay.liveInterrupt (trip : Nmi.LiveRoundTrip w tail sig k b d c o r) :
    ModelReplay w tail sig k b ∧ ModelReplay w tail sig (k+1) d := by
  refine ⟨?_,ModelReplay.restore trip.paused⟩
  intro s source start model J x h
  obtain ⟨u,left,right,bus,mmio⟩ := h.enter trip.raised trip.raisedContext trip.eligible.1
  exact .inr ⟨u,_,left,right,bus,fun _ => mmio⟩

end Kernel.Proofs.Direct.BootPair
