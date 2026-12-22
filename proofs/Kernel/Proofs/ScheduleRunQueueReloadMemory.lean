import Kernel.Proofs.ScheduleRunParkLocalLoad
import Kernel.Proofs.RunGuardPhysicalReturnLocal
import Kernel.Proofs.RunServiceTxFrame
import Kernel.Proofs.EgressRunRank

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {dest : Option (Fin 16)} {ret : Addr} {k l : Nat} {v : Fin 16}

abbrev ReloadFrame (x y : PlatformState) : Prop :=
  Frame (fun p => RunService.DriverWord p ∨ EgressRun.TxIndices p) x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem reloadRange {p : Addr} (hp : RunService.DriverWord p ∨ EgressRun.TxIndices p) :
    0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  rcases hp with h | h
  · exact h.range
  unfold EgressRun.TxIndices Window at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem reloadScan {p : Addr} (hp : RunService.DriverWord p ∨ EgressRun.TxIndices p) :
    ScanLog.kept p := by
  have := reloadRange hp
  right
  omega

theorem queueScanFrame (hw : valid w)
    (span : Span e sig (ParkScanTick w e sig dest) k x l y) : ReloadFrame x y :=
  span.fold (fun _ c => ReloadFrame x c) (Frame.refl _)
    fun _ _ _ _ prev _ s => Frame.trans prev ((s.frame hw).mono fun _ hp => reloadScan hp)

theorem queueKernelFrame (span : Span e sig (ScanLog.KernelTick ScanLog.kept w e sig) k x l y) :
    ReloadFrame x y :=
  span.fold (fun _ c => ReloadFrame x c) (Frame.refl _)
    fun _ _ _ _ prev _ s => Frame.trans prev (s.frame.mono fun _ hp => reloadScan hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem queueChangeFrame (fr : Frame (SlotModel.Schedule.ChangeBytes v) x.cpu.external y.cpu.external) :
    ReloadFrame x y := by
  apply fr.mono
  intro p hp
  have := reloadRange hp
  refine ⟨ScanLog.input (reloadScan hp),?_,?_,?_,?_⟩
  · unfold Window; omega
  · unfold Window; omega
  · unfold Window; omega
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

theorem queueFreshFrame {i : Fin 16} {ip sp : Addr} (hw : valid w)
    (out : ReturnLog.TransferVisit w e sig i ret ip sp k x l y) : ReloadFrame x y := by
  obtain ⟨_,_,r,_,_,_,restore,pop,mt,_,entry,_⟩ := out
  intro p hp
  have input := ScanLog.input (reloadScan hp)
  have := reloadRange hp
  have outside : SlotModel.Schedule.OutsideRestore i p := by
    unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Window Schedule.stackTF
    rw [SlotModel.Schedule.mode_nat]
    simp only [BitVec.reduceToNat]
    omega
  have flags : Frame (fun q => ¬ Window 0x123ffe8 8 q) r.ram (SlotModel.Schedule.flagsRam r.ram) :=
    Frame.afterWrite r.ram 0x123ffe8 (SysTransition.sanitize (memLoad r.ram 0x123ffe8 64))
      (.refl _) (by decide) fun _ safe lo hi => safe ⟨lo,hi⟩
  have copied := mt.mem p input
  rw [pop.ram] at copied
  exact (entry.stable p (Inputs.stable hw input)).trans (copied.trans
    ((flags p (by unfold Window; omega)).trans (restore.frame p outside)))

end Kernel.Proofs.Direct.RunGuardCold
