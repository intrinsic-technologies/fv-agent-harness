import Kernel.Proofs.ProcessSwitchImageVmFront
import Kernel.Proofs.AssemblyExecImage
import Kernel.Proofs.AssemblyExecSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.ProcessRun.Family
open SlotModel.UserAlloc.Vm.Peer (Step mapSlot plain)
open SlotModel.FsRecovery.Close (UsedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i v : Fin 16} {j k l t n : Nat} {ip p : Addr} {o : StepObs}

def Sweep : Prop :=
  ∀ {i U w e sig k a c o}, ExecSweepTickS i U w e sig k a c o →
    ∀ p, UsedAt a.cpu.external p → Frame (BootRow p) a.cpu.external c.cpu.external

theorem leafStep (i : Fin 16) (hw : valid w) (h : ExecLeafTick w e sig t a c o) :
    Step i t a c o :=
  fileStep i hw h.1.1.kernel (h.1.1.frame.mono fun _ hp => .inl (.inr hp))

theorem sweepStep (sweep : Sweep) (hw : valid w)
    (h : ExecImageTickS i w e sig t a c o) : Step i t a c o := by
  rcases h with leaf | ⟨U,s⟩
  · exact leafStep i hw leaf
  exact kernelStep i hw s.1.kernel ⟨s.1.kernel.priv.1,sweep s⟩

theorem segmentStep (i : Fin 16) (hw : valid w) (h : ExecSegmentTick w e sig t a c o) :
    Step i t a c o := by
  have tick : Tick t a c o := .files h.1.1.1.priv.1 h.1.1.2.files
  rcases h.1.1.1.launch with ker | ctl
  · exact kernelStep i hw ker tick
  have stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external :=
    ctl.frame.mono fun _ hp => hp.2
  exact ⟨tick,.stable hw stable,fun v _ =>
    stable.mono fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1⟩

theorem bodyStep (hw : valid w) (edge : Edge e sig t a c o)
    (h : ExecBodyStep w e sig b i t a c o) : Step i t a c o := by
  rcases h with unmap | (leaf | ⟨_,_,page⟩) | ((leaf | copy) | seg)
  · exact plain i hw edge (SlotModel.UserAlloc.Vm.PLogR.vm (model := b) unmap)
  · exact leafStep i hw leaf
  · exact .ofMap hw (SlotModel.UserAlloc.Vm.mapPhysEdge hw page) (fun _ ne => mapSlot hw page ne)
  · exact leafStep i hw leaf
  · exact copyStep hw copy
  exact segmentStep i hw seg

theorem withReads {Q : Resume.Post} (hw : valid w)
    (plan : Resume.PlanCost e sig (ExecBodyStep w e sig b i) n j a (fun l c =>
      Q l c ∧ Frame (Pages i) a.cpu.external c.cpu.external)) :
    Resume.Plan e sig Tick j a (fun l c => Q l c ∧ Reads i a c) := by
  refine (plan.history.plan.map (Q := Tick) fun _ _ _ _ edge h => (bodyStep hw edge h).tick).weaken ?_
  rintro l c ⟨path,_,out,fr⟩
  exact ⟨out,stepReads (path.map fun _ _ _ _ edge h => bodyStep hw edge h) fr⟩

theorem image (sweep : Sweep) (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n)
    (ordinary : n ≠ 2) :
    Resume.Plan e sig Tick j a (fun l c =>
      ExecImageVisit w e sig b k i j a n l c ∧ Reads i a c) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hw := here.boot.1
  have plan := cut.imageRouteS other src ordinary
  refine (plan.history.plan.map (Q := Tick) fun _ _ _ _ _ h => (sweepStep sweep hw h).tick).weaken ?_
  rintro l c ⟨path,_,out,call⟩
  refine ⟨out,stepReads (path.map fun _ _ _ _ _ h => sweepStep sweep hw h) ?_⟩
  exact call.callerFrame.mono fun _ hp => .inr (.inr (.inr (.inl hp.area)))

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
