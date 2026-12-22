import Kernel.Proofs.RunGuardFreshTick
import Kernel.Proofs.AssemblyStrongKernel
import Kernel.Proofs.SysTransitionKernelPark
import Kernel.Proofs.SlotTrackRandom
import Kernel.Proofs.HighCertSession

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (TameKernel StrongTick)
open Kernel.Proofs.Direct.SlotModel.SysTransition (kernel_step)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k j l : Nat} {a c d : PlatformState} {o : StepObs}

abbrev CopyTick := TameKernel StackCopy.TimeKeep (fun _ _ => False)
abbrev WalkTick := Registry.PC.Avoid.Step Registry.PC.Journal.kept

theorem copyFreshTick (base : PlatformState) (hw : valid w)
    (hit : CopyTick w e sig k a c o) (hm : restricted w a.cpu.external) :
    RunGuardCold.Fresh.Tick w e sig base k a c o := by
  have strong := TameKernel.strong hit (hit.1.1.modelReplay hm) (fun _ hp => .inl hp) base
  obtain ⟨⟨trace,⟨⟨live,_⟩,avoid⟩,skip,mx⟩,_⟩ := hit
  have step := kernel_step (base := base) (D := fun _ => False) (J := fun _ _ => False)
    ⟨trace,live⟩ hw (fun p v mem hp => avoid p v mem (.inl hp)) skip mx
    (fun _ _ no => no.elim) (fun _ _ no => no.elim)
  exact .inr (.inr ⟨⟨strong.1.1,step.rest,step.roles,step.skip,step.cpu,step.channel⟩,strong.2⟩)

theorem walkFreshTick (base : PlatformState) (hw : valid w)
    (hit : WalkTick w e sig k a c o) :
    RunGuardCold.Fresh.Tick w e sig base k a c o := by
  have sub : ∀ p, Direct.ProcessRun.RoleBytes p → Registry.PC.Journal.kept p := fun _ hp => .inl hp
  have strong := StrongTick.avoid hit sub base
  exact .inr (.inr ⟨⟨strong.1.1,strong.1.2,Direct.ProcessRun.RoleStep.frame (hit.1.frame.mono sub),
    hit.2,(RunGuardCold.Altered.Step.ofAvoid hit sub).guarded hw,
    Direct.FsRun.ChannelEdge.of_frame hit.2 (hit.1.frame.mono fun _ hp => .inr hp)⟩,strong.2⟩)

theorem resolveTicks (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (copy : Span e sig (CopyTick w e sig) k a j c)
    (walk : Span e sig (WalkTick w e sig) j c l d) :
    Span e sig (RunGuardCold.Fresh.Tick w e sig base) k a l d := by
  have front := copy.fold (fun t z =>
    Span e sig (RunGuardCold.Fresh.Tick w e sig base) k a t z ∧ restricted w z.cpu.external)
    ⟨.zero _ _,hm⟩ (fun _ _ _ _ prev edge hit =>
      ⟨.snoc prev.1 edge (copyFreshTick base hw hit prev.2),hit.1.1.retain prev.2⟩)
  exact front.1.trans (walk.map fun _ _ _ _ _ hit => walkFreshTick base hw hit)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
