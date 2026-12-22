import Kernel.Proofs.EgressRunRank
import Kernel.Proofs.RunGuardPhysicalTrapHistory
import Kernel.Proofs.UserFaultLeafLoadLocal

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.ProcessRun (releaseFixed OrphanEntry)
open SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open SlotModel.Schedule (OutsideRestore mode_nat OutsideScan)
open SlotModel.SysTransition (AtBadExit)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 390000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {i : Fin 16} {k l n : Nat} {a ret p : Addr} {r : Ram}
  {code : BitVec 32} {v : Int} {hv : Hardware v}

def FaultQueueBytes (p : Addr) : Prop := RunService.DriverWord p ∨ EgressRun.TxIndices p

theorem FaultQueueBytes.range (h : FaultQueueBytes p) :
    0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  rcases h with hp | hp
  · exact hp.range
  unfold EgressRun.TxIndices Window at hp
  omega

theorem FaultQueueBytes.kept (h : FaultQueueBytes p) : ScanLog.kept p := by
  have := h.range
  right
  omega

theorem FaultQueueBytes.input (h : FaultQueueBytes p) : Inputs p :=
  ScanLog.input h.kept

theorem FaultQueueBytes.park (h : FaultQueueBytes p) : ParkOutside p := by
  have := h.range
  exact ⟨h.input,by unfold Window; omega⟩

theorem FaultQueueBytes.scan (h : FaultQueueBytes p) : OutsideScan p := by
  have := h.range
  exact ⟨h.input,by unfold Window; omega⟩

theorem FaultQueueBytes.restore (h : FaultQueueBytes p) (i : Fin 16) : OutsideRestore i p := by
  have := h.range
  refine ⟨?_,?_⟩
  · change ¬ Window 0x123ff50 176 p
    unfold Window
    omega
  unfold Window
  rw [mode_nat]
  omega

theorem rejectedQueueFrame {u : View} (bad : AtBadExit i ret (view x) u)
    (mt : Matches u (view y)) : Frame FaultQueueBytes x.cpu.external y.cpu.external := by
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro q hp
  have := hp.range
  have away : ¬ Window 0x123ff28 40 q := by unfold Window; omega
  exact (mt.mem q hp.input).trans ((stack q away).trans (restore.frame q (hp.restore i)))

variable [Kernel.Proofs.NetworkConfig]

theorem orphanQueueFrame (ha : ExitStack a) (out : OrphanEntry w e i a ret x y)
    (mem : Frame Inputs (result y.cpu.external i code) r) :
    Frame FaultQueueBytes x.cpu.external r := by
  obtain ⟨_,entry,clean⟩ := out.cleanup
  obtain ⟨_,rel,mt⟩ := entry.release
  refine Frame.trans ((rel.frame ha).mono ?_) (Frame.trans
    (mt.mem.mono fun _ hp => FaultQueueBytes.input hp) (Frame.trans (clean.effect.frame.mono ?_)
      (Frame.trans ((result_fixed _ i code).mono ?_) (mem.mono fun _ hp => FaultQueueBytes.input hp))))
  · intro q hp
    have := ha.lo
    have := ha.word
    have := hp.range
    unfold releaseFixed SlotModel.FsRecovery.Close.OutsideTable Window
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro q hp
    have := ha.lo
    have := ha.bottom
    have := UserMap.count_nat i
    have := (SlotInit.bounds i 3 (by decide)).1
    have := hp.range
    refine ⟨hp.input,?_⟩
    unfold UserMap.leaves Window
    omega
  intro q hp
  have := hp.range
  unfold fixed Window
  exact ⟨fun _ => by omega,by omega⟩

theorem RejectedPick.queueFrame (pick : RejectedPick w e sig b i ret k x n l y) :
    Frame FaultQueueBytes x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,orphan,_,_,_,_,mem,pop,_⟩ := pick.history
  obtain ⟨_,_,_,_,ex,_,_,_,_,out,_⟩ := orphan.history
  obtain ⟨_,bad,mt⟩ := ex.restore
  exact (rejectedQueueFrame bad mt).trans
    (orphanQueueFrame ⟨by decide,by decide⟩ out (mem.trans pop))

theorem TrapExit.queueFrame (exit : TrapExit w e sig b k x y i v hv l d) :
    Frame FaultQueueBytes y.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,_,dispatched,_,_,ex⟩ := exit.history
  refine (dispatched.arrived.frame.mono (Q := FaultQueueBytes) ?_).trans (ex.run.frame.mono ?_)
  · intro q hp
    have := hp.range
    exact ⟨hp.input,by unfold Window; omega⟩
  intro q hp
  have := hp.range
  exact ⟨.inl hp.input,by unfold Window; omega⟩

theorem FaultDecision.queueFrame (h : FaultDecision w e sig b k x y i n l d) :
    Frame FaultQueueBytes y.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,_,round,_,_,_,last⟩ := h.history
  obtain ⟨_,_,_,pick,_,_,_,_,_,_,fr⟩ := round.history
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,exit,_,_,orphan,_,_,_,after,_⟩ := pick.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have mem := after.mem.trans (after.sched.run.frame.mono fun _ hp => .inl hp)
  exact ((exit.queueFrame.trans (orphanQueueFrame stack orphan.out mem)).trans
    (fr.mono fun _ hp => hp.scan)).trans (last.frame.mono fun _ hp => hp.input)

end Kernel.Proofs.Direct.RunGuardCold
