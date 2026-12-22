import Kernel.Proofs.FlowCertTransportEarlySafe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

theorem finishSafe (strings : StringReady b) (mt : LoaderBoundary.Matches x (view b))
    (path : Resume.PlanCost e sig (Early.SafeKept (ColdEvidence.controlled w e sig)) n i b
      (fun _ c => Joined w e b (KeepsDirection x Q) c)) :
    Resume.PlanCost e sig (Early.SafeKept (ColdEvidence.controlled w e sig)) n i b (fun _ c => Arrival w e b Q c) := by
  apply path.history.weaken
  rintro _ c ⟨span,_,post⟩
  exact arriveCold strings mt (pcES (w := w) (span.map fun _ _ _ _ _ s => s.logged.1.1.1)) post

theorem lowSafe (he : EnvValid c6iMetalLayout e) (h : Linked w e b)
    (strings : StringReady b) (proof : LowGuard n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (Early.SafeKept (ColdEvidence.controlled w e sig)) n i b (fun _ c => Arrival w e b Q c) :=
  (low (sig := sig) (i := i) he h strings proof mt fr).map fun _ _ _ _ _ step => step.toSafe

theorem appendSafe
    (first : Resume.Plan e sig (Early.SafeKept (ColdEvidence.controlled w e sig)) i b (fun _ c => Arrival w e b Q c))
    (next : ∀ {k u y}, Linked w e u → StringReady u → Q y → LoaderBoundary.Matches y (view u) →
      Frame (Resume.StableByte w) y.ram u.cpu.external →
      Resume.Plan e sig (Early.SafeKept (ColdEvidence.controlled w e sig)) k u (fun _ c => Arrival w e u R c)) :
    Resume.Plan e sig (Early.SafeKept (ColdEvidence.controlled w e sig)) i b (fun _ c => Arrival w e b R c) := by
  apply first.bind
  rintro k u ⟨prior,strings⟩
  obtain ⟨y,post,mt,fr⟩ := prior.2.2
  exact (next prior.1 strings post mt fr).weaken fun later => ⟨prior.trans later.1,later.2⟩

end Kernel.Proofs.Direct.NetRun.Early.Cold
