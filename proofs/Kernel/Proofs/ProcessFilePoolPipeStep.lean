import Kernel.Proofs.ProcessFilePoolPipeFrame
import Kernel.Proofs.ProcessFilePoolPipeCopy
import Kernel.Proofs.VisitDescriptorPipe2PhysicalRow

namespace Kernel.Proofs.Direct.ProcessFilePool.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.VisitDescriptor
open SlotModel.FsRun.Pipe2.Pool (Region Used)
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option pp.structureInstances false
open Kernel.Proofs.Registry.PC

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {l t : Nat} {U : Fin 4 → Prop} {o : StepObs}
  {m : Ram}

def Shield (m : Ram) (p : Addr) : Prop := FsRun.Metadata p ∨ Used m p

def Step (m : Ram) : Check := fun _ a c _ =>
  a.cpu.CPL = 0 ∧ Frame (Shield m) a.cpu.external c.cpu.external

theorem asTable {p : Addr} (hp : Shield m p) : FsRun.TableBytes p := by
  rcases hp with md | ⟨f,_,cell⟩ | ⟨j,_,row⟩
  · exact .inl md
  · exact .inr (.inl ⟨1,by
      change Window (0x20d210 + 912 + 776) 128 p
      unfold Window at cell ⊢
      omega⟩)
  exact .inr (.inr (.inl ⟨j,row⟩))

theorem input (p : Addr) (hp : Region m U p) : Inputs p :=
  hp.elim (ProcessOutside.Pipe.input p)
    (fun h => Registry.PC.Journal.kept_input (.inr h.headers.files))

variable [Kernel.Proofs.NetworkConfig]

theorem leaf (s : Avoid.OtherStep (Region m U) w e sig t h c o) :
    NetRun.DenialVisit.Leaf (fun p => SlotModel.FsRecovery.Close.ReleaseP U p ∨ Window 0x62a9c0 22 p)
      w e sig t h c o :=
  ProcessOutside.Pipe.leaf ⟨⟨s.1.1.mono (fun _ hp => .inl hp),s.1.2⟩,s.2⟩

theorem follow {n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (mt : Matches x (view h))
    (cert : Avoid.OtherCert (Region m U) n x Q) :
    Resume.PlanCost e sig (Step m) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := (Avoid.followOther (sig := sig) (i := l) (input (m := m) (U := U))
    (SlotModel.kernelHandler he) rd kc cert mt).history
  refine (plan.map (Q := Step m) fun _ _ _ _ _ s =>
    ⟨s.1.1.kernel.priv.1,s.1.1.frame.mono fun _ hp =>
      hp.elim (fun md => .inl (.inr md)) Or.inr⟩).weaken ?_
  rintro l2 c ⟨span,_,rd2,kc2,kp2,dk2,_,y,hy,my⟩
  exact ⟨DescriptorPhysical.segOrig (Pipe2Physical.Pipe2Seg.ofLeaf
    (span.map fun _ _ _ _ _ s => leaf s) rd rd2 kc2 kp2 dk2),y,hy,my⟩

theorem widen {n : Nat} {R : Nat → PlatformState → Prop}
    (plan : Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c =>
      SegEnd w e sig b l h l2 c ∧ R l2 c)) :
    Resume.PlanCost e sig (Step m) n l h (fun l2 c =>
      Pipe2Seg U w e sig b l h l2 c ∧ R l2 c) := by
  refine (plan.map (Q := Step m) fun _ _ _ _ _ s =>
    ⟨s.2.1,s.2.2.mono fun _ h => asTable h⟩).weaken ?_
  rintro l2 c ⟨seg,r⟩
  exact ⟨Pipe2Seg.ofSeg seg,r⟩

end Kernel.Proofs.Direct.ProcessFilePool.Pipe
