import Kernel.Proofs.FsRunReply
import Kernel.Proofs.NanoTimePickDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open X86 Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF procTF_nat stackTF)
open Kernel.Proofs.Direct.ProcessRun (field fieldAddr field_load role_inside RoleBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : TraceStates} {j k n : Nat} {i : Fin 16} {ip r : Addr}
  {a b c d : PlatformState} {x y z : View} {m t : Ram} {p : Addr}
open Kernel.Proofs.Direct.SlotModel.Schedule
  (current successor Parked ParkedBytes HeldBytes NextSelection OutsideScan modeAddr)

omit [Kernel.Proofs.NetworkConfig] in
theorem Records.scan (h : Records p) : OutsideScan p :=
  ⟨h.input,by have := h.2; unfold Window; omega⟩

structure PickedAnswer (w : InitialWorld) (e : PlatformEnv) (s : TraceStates)
    (j : Nat) (i : Fin 16) (r : Addr) (b c : PlatformState) : Prop where
  selected : SlotModel.Selected w e i c
  step : NextSelection i (view b) (view c)
  kept : SlotModel.Kept b c
  data : SlotModel.DataKept b c
  preserved : ∀ u, SlotModel.Schedule.Preserved u b.cpu.external c.cpu.external
  frame : Frame OutsideScan b.cpu.external c.cpu.external
  words : AnswerWords i (view (s (j+1))) r c.cpu.external
  fields : Frame TableBytes (s j).cpu.external c.cpu.external
  files : RuntimeTables w c.cpu.external
  same : SameChannels (s j).cpu.external c.cpu.external

theorem PickedAnswer.getpid
    (h : PickedAnswer w e s j i ((field (s j) i lm.procPidOff).toBitVec.setWidth 64) b c)
    (q : Queued w e s j i ((field (s j) i lm.procPidOff).toBitVec.setWidth 64) b) :
    memLoad c.cpu.external (procTF i + 112) 64 =
      (memLoad c.cpu.external (fieldAddr i 692) 32).setWidth 64 ∧
    memLoad c.cpu.external (procTF i + 112) 64 =
      (field (s j) i lm.procPidOff).toBitVec.setWidth 64 := by
  have region := (ParkedBytes.processId i).mono (Q := HeldBytes i) fun _ hp => HeldBytes.ofParked hp
  have pid := ((h.preserved i).held.load (n := 32) region).trans
    ((field_load b i (off := 692) (by decide)).trans (congrArg UInt32.toBitVec (q.pid i)))
  exact ⟨h.words.result.read.trans (congrArg (BitVec.setWidth 64) pid.symm),h.words.result.read⟩

end Kernel.Proofs.Direct.FsRun
