import Kernel.Proofs.ProcessOutScheduleInstallLog

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Schedule (Logged)
open SlotModel (KernelChecked KernelState KernelHandler KernelInterruption)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

-- Match the calling convention of the replayed installation effects.
def Effect [Kernel.Proofs.NetworkConfig] (_ : PlatformEnv) (_ : SignalSchedule) (_ : Nat)
    (x y : PlatformState) (_ : StepObs) : Prop := Frame High x.cpu.external y.cpu.external

def Tick (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k x y o => Logged e sig P k x y o ∧ Effect e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k n : Nat}
  {b x y : PlatformState} {o : StepObs} {a : View} {post : View → Prop}

theorem pause (hw : valid w) (s : KernelInterruption w e sig k x y o)
    (_ : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : Effect e sig k x y o :=
  s.stable.mono fun _ hp => Inputs.stable hw (highInput hp)

theorem clean (ha : SlotModel.Ready w e x)
    (_ : ¬ Resume.Pending (raiseSignal (sig k) x)) (_ : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external)
    (_ : storesAt e (raiseSignal (sig k) x) = []) : Effect e sig k x y o :=
  fr.mono fun _ hp => Inputs.stable ha.world (highInput hp)

theorem save {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b c : PlatformState} {i : Fin 16} {o : StepObs}
    (ha : SlotModel.Ready w e b) (_ : ¬ Resume.Pending (raiseSignal (sig k) b))
    (_ : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (_ : FxState.SaveLive w e sig k b c o i)
    (foot : Frame (fun p => Resume.StableByte w p ∧ ¬ FxState.Save.region i p)
      b.cpu.external c.cpu.external) : Effect e sig k b c o := by
  apply foot.mono
  intro p hp
  refine ⟨Inputs.stable ha.world (highInput hp),?_⟩
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  unfold High at hp
  omega

theorem follow (handler : KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (s : KernelState b)
    (proof : Cert n a post) (mt : Matches a (view b)) :
    Resume.PlanCost e sig (Tick e sig (KernelChecked w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, post y ∧ Matches y (view c)) := by
  have plan := RunGuardCold.ScanLog.followKernel (k := i) handler h s inputs proof mt
  have step {l u v r} (t : RunGuardCold.ScanLog.KernelTick Bytes w e sig l u v r) :
      Tick e sig (KernelChecked w e sig) l u v r :=
    ⟨Logged.ordinary ⟨⟨t.kernel,t.safe,
      t.frame.mono (fun _ hp => .inl (.inl hp)),t.frame.mono (fun _ hp => .inl (.inr hp)),
      t.mxcsr,t.control⟩,t.skip⟩,t.frame.mono (fun _ hp => .inr hp)⟩
  apply (plan.map (Q := Tick e sig (KernelChecked w e sig))
    fun _ _ _ _ _ t => step t).weaken
  rintro _ _ ⟨ready,kernel,keep,data,_,out⟩
  exact ⟨ready,kernel,keep,data,out⟩

theorem followScan (handler : KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (s : KernelState b)
    (proof : RunGuardCold.ScanLog.Cert n a post) (mt : Matches a (view b)) :
    Resume.PlanCost e sig (Tick e sig (KernelChecked w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, post y ∧ Matches y (view c)) :=
  follow handler h s (scan proof) mt

omit [Kernel.Proofs.NetworkConfig] in
theorem currentFrame {m n : Ram} {i : Fin 16}
    (fr : Frame Inputs (SlotModel.Schedule.setCurrent m i) n) : Frame High m n := by
  refine Frame.trans ?_ (fr.mono fun _ hp => highInput hp)
  unfold SlotModel.Schedule.setCurrent
  apply Frame.afterWrite _ _ _ (.refl _) (by decide)
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold High at hp
  omega

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
copy_replay Kernel.Proofs.ProcessOutScheduleKernel [
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallEffect => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Effect,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallTick => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Tick,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallEffect.pause => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.pause
] in Kernel.Proofs.Direct.RunGuardCold.parkInstallIssue
