import Kernel.Proofs.FlowCertTransportEarlyColdStep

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

theorem finish (strings : StringReady b) (mt : LoaderBoundary.Matches x (view b))
    (path : Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) n i b
      (fun _ c => Joined w e b (KeepsDirection x Q) c)) :
    Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) n i b (fun _ c => Arrival w e b Q c) := by
  apply path.history.weaken
  rintro _ c ⟨span,_,post⟩
  exact arriveCold strings mt (pcES (w := w) (span.map fun _ _ _ _ _ s => s.logged.1.1.1)) post

theorem low (he : EnvValid c6iMetalLayout e) (h : Linked w e b)
    (strings : StringReady b) (proof : LowGuard n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) n i b (fun _ c => Arrival w e b Q c) := by
  have start : Cursor w e b (KeepsDirection x Q) n i b :=
    ⟨h.low,.refl _,x,LowGuard.keep proof,mt,fr⟩
  apply finish strings mt
  refine .segment (Inv := Cursor w e b (KeepsDirection x Q)) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start
    normal (pauses he)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,kept,y,fin,matchY,frame⟩
  cases fin with
  | done result => exact ⟨h.afterLow kept post,kept.modules,y,result,matchY,frame⟩

theorem appendCost
    (first : Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) n i b (fun _ c => Arrival w e b Q c))
    (next : ∀ {k u y}, Linked w e u → StringReady u → Q y → LoaderBoundary.Matches y (view u) →
      Frame (Resume.StableByte w) y.ram u.cpu.external →
      Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) m k u (fun _ c => Arrival w e u R c)) :
    Resume.PlanCost e sig (Early.Kept (ColdEvidence.controlled w e sig)) (n+m) i b (fun _ c => Arrival w e b R c) := by
  apply first.bind
  rintro k u ⟨prior,strings⟩
  obtain ⟨y,post,mt,fr⟩ := prior.2.2
  exact (next prior.1 strings post mt fr).weaken fun later => ⟨prior.trans later.1,later.2⟩

end Kernel.Proofs.Direct.NetRun.Early.Cold
