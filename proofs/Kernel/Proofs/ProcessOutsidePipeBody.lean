import Kernel.Proofs.ProcessOutsidePipeStores
import Kernel.Proofs.ProcessOutsidePipeCopy
import Kernel.Proofs.VisitDescriptorPipe2PhysicalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Leaf)
open SlotModel.VisitDescriptor
open RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

abbrev Body (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) := WithMetadata (Pipe2Physical.Pipe2Tick U w e sig b)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {l t : Nat} {U : Fin 4 → Prop} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem input (p : Addr) (h : Release U p) : Inputs p := by
  rcases h with ((r | f) | pas) | file
  · exact r.input
  · unfold Window at f
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  · exact pas.input
  exact FsRun.Records.input (FsRun.TableBytes.records (.inl file))

theorem leaf (s : Avoid.OtherStep (Release U) w e sig t h c o) :
    Leaf (fun p => SlotModel.FsRecovery.Close.ReleaseP U p ∨ Window 0x62a9c0 22 p) w e sig t h c o := by
  exact ⟨⟨s.1.1.mono (fun _ hp => .inl hp),s.1.2⟩,s.2⟩

theorem follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Avoid.OtherCert (Release U) n x Q) :
    Resume.PlanCost e sig (Body U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Avoid.followOther (sig := sig) (i := l) input (SlotModel.kernelHandler he)
    rd kc cert mt).history
  refine (plan.map (Q := Body U w e sig b) fun _ _ _ _ _ s =>
    ⟨⟨.inr (Pipe2Physical.leafRelease (leaf s)),.inl ⟨_,fun _ hp => .inr hp,fun _ hp => .inl hp,leaf s⟩⟩,
      s.1.1.frame.mono fun _ hp => .inr hp⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨Pipe2Physical.Pipe2Seg.ofLeaf (span.map fun _ _ _ _ _ s => leaf s) rd rd2 kc2 kp2 dk2,y,hy,my⟩

theorem followAll {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Avoid.OtherCert All n x Q) :
    Resume.PlanCost e sig (Body U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  follow he rd kc mt (cert.mono fun _ hp => allOf hp)

theorem widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Body U w e sig b) n l h (fun l2 c =>
      Pipe2Physical.Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.history.map (Q := Body U w e sig b) fun _ _ _ _ _ s =>
    ⟨⟨.inl s.1.1,.inr s.1.2⟩,s.2⟩).weaken ?_
  rintro l2 c ⟨span,_,seg,r⟩
  exact ⟨Pipe2Physical.Pipe2Seg.ofOrig (RunGuardCold.Fresh.Pipe2Seg.ofSeg seg)
    (span.map fun _ _ _ _ _ s => ⟨.inl s.1.1,.inr s.1.2⟩),r⟩

end Kernel.Proofs.Direct.ProcessOutside.Pipe

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.OutsidePipe [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Pipe.extend,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.Keep,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Tick =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.Body,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.TameW =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.Copy,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Seg.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.follow,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Seg.followAll =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.followAll,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.Pipe2Seg.widen =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.widen,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2TrackSeg =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.track,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2StackSeg =>
    Kernel.Proofs.Direct.ProcessOutside.Pipe.stackSeg
] in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pipe2Body
