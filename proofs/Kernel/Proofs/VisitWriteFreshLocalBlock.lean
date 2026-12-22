import Kernel.Proofs.VisitWriteFreshBlock
import Kernel.Proofs.AssemblyServiceRows
import Kernel.Proofs.ScheduleRunParkLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.Kill (fieldEq)
open SlotModel.ProcessRun (fdBytes same_entry)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (stateCell raxCell state_field rax_field procWord BlockedAt)
open Assembly.Slice (ParkStop RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j n l t : Nat} {i : Fin 16} {ip : Addr}

theorem blockEndpoint (p : Blocked.Ready w e sig b i j l c)
    (raw : Span e sig (Blocked.Tick w e sig) l c t d)
    (blocked : BlockedAt i c d) : ParkEndpoint c d := by
  have outside := Blocked.blockOutside blocked.stored
  have cpu := raw.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ hit => hit.guarded p.boot.1
  refine ParkEndpoint.guarded cpu p.selected.ready.dma
    (outside.mono fun _ hp => parkFilterWake i hp) ?_
  have files := raw.fold (fun _ x => Frame Registry.fileBytes c.cpu.external x.cpu.external)
    (.refl _) fun _ _ _ _ old _ hit => old.trans hit.files
  have fds (v : Fin 16) : Frame (fdBytes v) c.cpu.external d.cpu.external :=
    files.mono fun _ hp => .inl ⟨v,hp⟩
  have two : SlotModel.Kill.stateWord d.cpu.external i = 2 :=
    (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec blocked.state)
  intro before v dead f
  have ne : v ≠ i := by
    rintro rfl
    rw [two] at dead
    exact (by decide : ¬ ((2 : BitVec 32) = 0 ∨ (2 : BitVec 32) = 3)) dead
  have same : SlotModel.Kill.stateWord d.cpu.external v = SlotModel.Kill.stateWord c.cpu.external v :=
    (ParkWake.other outside ne).state
  rw [same] at dead
  rw [← FsRecovery.entry_number,same_entry (fds v) f,FsRecovery.entry_number]
  exact before v dead f

theorem blockWait (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l c)
    (p : Blocked.Ready w e sig b i j l c) (prior : ServiceWait (traceWith e sig b) l)
    (tail : Span e sig (PhysicalTick VisitInvariant w e sig b) l c t d)
    (priv : d.cpu.CPL = 0) (blocked : BlockedAt i c d) :
    ServiceWait (traceWith e sig b) t := by
  by_cases zero : i = 0
  · subst i
    have o := call.start.origin
    have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
    have full := path.trans tail
    have lt : j < t := SlotModel.FaultDispatch.RolesCut.span_le full
    obtain ⟨_,atD,steps⟩ := full.traced rfl call.covered
    apply ServiceWait.entered o.entered svc lt
    · intro q lo hi user
      rcases Nat.eq_or_lt_of_le hi with rfl | less
      · rw [atD,priv] at user
        contradiction
      rw [(steps q lo less).priv] at user
      contradiction
    rw [atD]
    exact p.retry.toRetryWords.frame (blocked.savedFrame 0)
  apply prior.kernel p.covered p.actual tail priv
  exact (ParkSlot.held (x := c) (y := d)
    (ParkWake.other (Blocked.blockOutside blocked.stored) (Ne.symm zero)).held).service

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
