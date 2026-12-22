import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitRandomCallLocalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {t : Nat} {o : StepObs}

theorem CallTick.guarded (hw : valid w) (hit : CallTick i w e sig b t x y o) :
    RunService.GuardedCpu w e sig t x y o := by
  rcases hit with pre | ⟨⟨_,sp⟩,_⟩
  · exact (Prefix.passive (b := b) hw pre).1
  · exact sp.1.2.2.2.2.1

theorem randomQueue : QueueRow (fun r _ _ _ => r = 33) Assembly.Slice.AnswerStop := by
  intro w e sig b k i n ip entry call ok src
  have nr : regRax (traceWith e sig b k).cpu = 33 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have hw : valid w := entry.here.boot.1
  have ventry := entry.backedVisit.forgetBacking
  obtain ⟨m,pos,path⟩ := randomTypedLocal ventry call nr
  refine ⟨m,pos,(liftCall ventry call nr path.history).history.weaken ?_⟩
  rintro l d ⟨span,_,typed,_,r,cost,cpos,pk,ures,keep,filter⟩
  have priv := pk.post.answer.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec pk.post.runnable)
  have fr : Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b k).cpu.external d.cpu.external :=
    keep.mono fun _ hp => hp.1
  exact ⟨⟨r,pk.ready cpos ures⟩,
    transferHeld ventry.src (by rw [nr]; decide) (ventry.cut span).actual priv
      ((FreshKeep.guards keep).mono fun _ h => .inr h) (fun _ ne => FreshKeep.held keep ne),
    entry.freshLocal span priv run fr filter,
    src.fresh entry typed (fun hit => (CallTick.guarded hw hit).toQuietCpu) fr⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
