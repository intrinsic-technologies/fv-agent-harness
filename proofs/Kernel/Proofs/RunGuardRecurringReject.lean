import Kernel.Proofs.AssemblySliceLayoutReturn
import Kernel.Proofs.RunGuardRecurringOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick PeerReply)
open BootLayout (FromFirst ExitBytes)
open Schedule (OutsideTF stackTF)
open SlotModel (KernelChecked)
open SlotModel.Schedule (OutsideRestore mode_nat)
open SlotModel.SysTransition (FastSelection BadStart AtBadExit CanResume)
open SlotModel.FaultDispatch (Resources)
open ProcessRun (fieldAddr lm)
open UserMap (cr3Addr cr3_nat)
open FsRun (Records TableBytes)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {i : Fin 16} {ret : Addr} {z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem rejectFrame (bad : AtBadExit i ret (view x) z) (mt : Matches z (view y)) :
    Frame (fun p => Records p ∧ OutsideRestore i p) x.cpu.external y.cpu.external := by
  obtain ⟨a,c,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro p hp
  have hi := hp.1.2
  have away : ¬ Window 0x123ff28 40 p := by unfold Window; omega
  exact (mt.mem p hp.1.input).trans ((stack p away).trans (restore.frame p hp.2))

omit [Kernel.Proofs.NetworkConfig] in
theorem rejectRoot (bad : AtBadExit i ret (view x) z) (mt : Matches z (view y)) :
    memLoad y.cpu.external (cr3Addr i) 64 = memLoad x.cpu.external (cr3Addr i) 64 := by
  apply (rejectFrame bad mt).load
  unfold Inside
  rw [cr3_nat]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  unfold Records OutsideRestore OutsideTF stackTF Window
  rw [mode_nat]
  simp only [BitVec.reduceToNat]
  omega

structure RejectedExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr)
    (k : Nat) (x : PlatformState) (l : Nat) (y : PlatformState) : Prop where
  history : Span e sig (KernelChecked w e sig) k x l y
  elapsed : k+150 ≤ l
  selected : SlotModel.Selected w e i y
  kept : SlotModel.Kept x y
  data : SlotModel.DataKept x y
  restore : ∃ z, AtBadExit i ret (view x) z ∧ Matches z (view y)
  exit : BadStart i (view x) (view y)
  root : memLoad y.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i
  resources : Resources i y.cpu.external
  registered : RunService.Registration e sig b l y
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = y

end Kernel.Proofs.Direct.RunGuardCold
