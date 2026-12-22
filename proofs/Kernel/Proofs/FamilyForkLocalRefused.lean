import Kernel.Proofs.FamilyForkDriverReplay
import Kernel.Proofs.VisitRefusal
import Kernel.Proofs.AssemblyLocalRow

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall Queued AtDispatchEntry
  GuardBytes)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (fdBytes)
open RunGuardCold (ParkLocal)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {k l n m : Nat} {i v : Fin 16} {ip r : Addr}

theorem queued_fds (ne : v ≠ i) {q : Addr} (hq : fdBytes v q) : Inputs q ∧ OutsideCall i q := by
  have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  unfold fdBytes Window at hq
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases lt : i.val ≤ v.val <;> omega

theorem queued_driver {q : Addr} (hq : RunService.DriverWord q) : Inputs q ∧ OutsideCall i q := by
  have rg := hq.range
  refine ⟨hq.input,?_⟩
  have := i.isLt
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem queued_filter {q : Addr} (hq : Window 0x62a9c0 22 q) : Inputs q ∧ OutsideCall i q := by
  have := i.isLt
  unfold Window at hq
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem queuedLocal (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y)
    (q : Queued w e (traceWith e sig b) k i r y) (priv : y.cpu.CPL = 0) :
    ParkLocal (traceWith e sig b) l y := by
  have fr := q.frame
  exact entry.answerLocal path priv
    ((ProcessRun.field_load y i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec q.runnable))
    (fr.mono fun _ hp => ⟨GuardBytes.input (.inr hp),GuardBytes.outside (.inr hp) i⟩)
    (fun _ ne => SlotModel.SysTransition.History.queuedHeld q ne)
    (fun _ ne => fr.mono fun _ hp => queued_fds ne hp)
    (fr.mono fun _ hp => queued_driver hp) (fr.mono fun _ hp => queued_filter hp)

end Kernel.Proofs.Direct.NetRun.DenialVisit
