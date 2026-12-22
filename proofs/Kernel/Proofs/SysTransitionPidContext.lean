import Kernel.Proofs.ScheduleRunBootPick
import Kernel.Proofs.SysTransitionPidReturn
import Kernel.Proofs.SysTransitionArrival
import Kernel.Proofs.SlotModelRejection
import Kernel.Proofs.ScheduleRunParked
import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.SlotModelRequest
import Kernel.Proofs.SysTransitionQueued

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field fieldAddr field_load field_nat field_workspace)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {s : TraceStates} {j : Nat} {d : PlatformState}
  {i v : Fin 16} {r entry sp : Addr}

theorem Queued.owner (q : Queued w e s j i r d) :
    Schedule.owner d.cpu.external = Schedule.owner (s j).cpu.external := by
  apply q.frame.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨(fpuOwner.2.2 p lo hi).input,?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem Queued.currentWord (q : Queued w e s j i r d) :
    Schedule.current d.cpu.external = (slotNum i).setWidth 32 := by
  rw [Schedule.current,current_load,q.current]
  exact (by decide +kernel : ∀ v : Fin 16,
    v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i

theorem Queued.runWord (q : Queued w e s j i r d) (run : field (s j) v lm.procStateOff = 1) :
    memLoad d.cpu.external (fieldAddr v 688) 32 = 1 :=
  (field_load d v (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec ((q.state v).trans run))

theorem Queued.firstTasks (q : Queued w e s j 0 (pidValue (s j) 0) d)
    (pid : field (s j) 0 lm.procPidOff = 1)
    (run : field (s j) 1 lm.procStateOff = 1) :
    field d 0 lm.procPidOff = 1 ∧
    memLoad d.cpu.external (fieldAddr 1 688) 32 = 1 ∧
    memLoad d.cpu.external (Direct.Schedule.procTF 0 + 112) 64 = 1 := by
  refine ⟨(q.pid 0).trans pid, q.runWord run, q.answer.words.result.read.trans ?_⟩
  exact congrArg (fun x : UInt32 => x.toBitVec.setWidth 64) pid

theorem Queued.fx (q : Queued w e s j i r d) (v : Fin 16) :
    Frame (FxState.Save.region v) (s j).cpu.external d.cpu.external := by
  apply q.frame.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases h : i.val ≤ v.val <;> omega

theorem Queued.controlWord (q : Queued w e s j i r d) (v : Fin 16)
    (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr v off) 64 =
      memLoad (s j).cpu.external (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply q.frame.load
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  refine ⟨.inl (rd.2.2 a lo hi),?_⟩
  rw [field_nat v (by omega : off ≤ 912)] at lo hi
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases h : i.val ≤ v.val <;> omega

theorem Queued.context (q : Queued w e s j i r d) (ne : v ≠ i)
    (old : RoleLoader.Context (s j).cpu.external v entry sp) :
    RoleLoader.Context d.cpu.external v entry sp := by
  apply old.frame
  apply q.frame.mono
  intro p hp
  have different : v.val ≠ i.val := fun h => ne (Fin.ext h)
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [RoleLoader.proc_nat] at hp
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem Queued.successorContext (q : Queued w e s j i r d)
    (old : RoleLoader.Context (s j).cpu.external (successor i) entry sp) :
    RoleLoader.Context d.cpu.external (successor i) entry sp ∧
    FxState.ValidSlot d.cpu.external (successor i) ∧
    memLoad d.cpu.external (fieldAddr (successor i) 728) 64 =
      c6iMetalLayout.slotPml4 (successor i) ∧
    memLoad d.cpu.external (fieldAddr (successor i) 736) 64 = 0 := by
  have ne := (by decide +kernel : ∀ u : Fin 16, successor u ≠ u) i
  have saved := q.context ne old
  exact ⟨saved,FxState.valid_loaded saved.fx,saved.root,saved.fs⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
