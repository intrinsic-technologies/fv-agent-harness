import Kernel.Proofs.FamilyFilesStatTransfer
import Kernel.Proofs.AssemblyStrongService
import Kernel.Proofs.SysTransitionReadTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice (TameKernel)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd TickOf)
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a c : PlatformState} {k l n : Nat} {o : StepObs} {B : Check} {Q : View → Prop}

abbrev OutStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  WithRx (TameKernel PhysKeep (UserCopy.Bulk.slotStores true i) w e sig)

abbrev OutRaw (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  WithRx (TameKernel.Service (i ≠ 0) PhysKeep (UserCopy.Bulk.slotStores true i) w e sig)

def OutRoot (i : Fin 16) (a : PlatformState) :=
  i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0

theorem outPause (pause : HighCert.KernelPauseStep w e sig k a c o) :
    HighCert.StoresAvoid PhysKeep e sig k a := by
  intro q v mem hp
  have h := pause.high.stores q v mem
  rw [InterruptFrame.inside] at h
  have := hp.bounds
  omega

theorem outPromote (hit : OutRaw w e sig i k a c o) (root : OutRoot i a) :
    OutStep w e sig i k a c o := by
  by_cases zero : i = 0
  · exact ⟨TameKernel.Service.promote hit.1 (root zero),hit.2⟩
  obtain ⟨⟨⟨trace,⟨⟨live,reads⟩,avoid⟩,skip,mx⟩,ctrl⟩,rx⟩ := hit
  exact ⟨⟨⟨trace,⟨⟨live,fun _ => reads zero⟩,avoid⟩,skip,mx⟩,ctrl⟩,rx⟩

theorem outPaired (base : PlatformState) (hw : valid w)
    (hit : OutStep w e sig i k a c o) (hm : restricted w a.cpu.external) :
    RunGuardCold.StrongParkTick w e sig base k a c o := by
  have strong := TameKernel.strong hit.1 (hit.1.1.1.modelReplay hm) (fun _ hp => .inl hp) base
  obtain ⟨⟨⟨trace,⟨⟨live,_⟩,avoid⟩,skip,mx⟩,_⟩,_⟩ := hit
  have step := SysTransition.kernel_step (base := base) (D := fun _ => False)
    (J := UserCopy.Bulk.slotStores true i) ⟨trace,live⟩ hw
    (fun p v mem hp => avoid p v mem (.inl hp)) skip mx
    SysTransition.slotStores_dma (SysTransition.slotStores_nic hw)
  exact ⟨⟨strong.1.1,step.rest,step.roles,step.skip,step.cpu,step.channel⟩,strong.2⟩

theorem outSeg (base : PlatformState)
    (raw : Span e sig (OutRaw w e sig i) k a l c)
    (body : Span e sig (RunGuardCold.Fresh.Tick w e sig base) k a l c)
    (res : HighCert.KernelResult (fun _ => False) w e a Q c) :
    SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Matches z (view c) := by
  obtain ⟨rd,kc,kp,dk,z,post,mt,_⟩ := res
  have trace := raw.map (Q := HighCert.KernelTrace (fun _ => False)
    (UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  have back : Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    trace.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev _ hit p hp => hit.trace.present (prev p hp)
  have tables := HighCert.KernelTrace.tables trace
  refine ⟨⟨body,rd.toReady,kc,kp,dk,back,tables,?_,?_,?_⟩,z,post,mt.direct⟩
  · intro old
    exact ⟨old.holes.slot kp.tables,old.installed.frame tables.fields,
      fun p hp => back p (old.trap p hp),fun p hp => back p (old.nmi p hp),
      fun t p hp => back p (old.slots t p hp)⟩
  · intro old
    exact trace.fold (UserRun.Prior sig) old fun _ _ _ _ _ _ hit => hit.prior
  · exact Trap.MxKeeps.along raw fun hit => hit.1.1.2.2.2

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
