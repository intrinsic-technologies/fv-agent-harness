import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.ProcessOutsideForkPlan
import Kernel.Proofs.FamilyForkLocalScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.routeFork
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.tail20836e
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route fork_route
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.check_runnable
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.check_block
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.unwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.result_store
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.Reply.nonblocking
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route Safe.Rejected.answer
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkCompareSafe
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkDenySafe
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkPidSafe
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkStartSafe
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkFullSafe
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkDeniedAnswer
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed
  Kernel.Proofs.Direct.ProcessOutside.Fork.Route forkFullAnswer

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem entry {j n : Nat} {i : Fin 16} {ip : Addr} {b : PlatformState}
    (h : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      Cost e sig (SlotModel.TrapLanding.Debug.Visits.DriverPC.Guard e sig (SlotModel.TrapLanding.Debug.Logged.Checked w e sig))
        cost (j+1) (traceWith e sig b (j+1)) (AtDispatchEntry w e sig b j i ip) := by
  obtain ⟨cost,sz,p⟩ := h.entryDriverChecked
  exact ⟨cost,sz,p.map fun _ _ _ _ edge s => ⟨s,ofFrame edge
    ((Driver.Framed.entryFrame s).mono fun _ hp => Save.Words.input _ (.inr hp.meta))⟩⟩

theorem follow {a : PlatformState} {i : Fin 16} {k n : Nat} {x : View} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Save.Safe.Proof n x Q) (mt : Matches x (view a)) :
    Cost e sig (Driver.Framed.Step w e sig) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) :=
  (Save.follow he sel proof mt).map fun _ _ _ _ edge s =>
    ⟨s.1,ofFrame edge (s.2.mono fun _ hp => hp.meta)⟩

theorem full {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 22)
    (can : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procCanForkOff ≠ 0)
    (limit : SlotModel.ProcessRun.pidFull (traceWith e sig b j).cpu.external) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Assembly.Slice.AnswerStop w e sig b j i) := by
  have cert : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Save.Safe.Proof 203 (view a) (Answer i (view a) 0xfffffffffffffff5) := by
    intro k a src
    apply Route.forkFullAnswer src.origin nr can
    unfold SlotModel.ProcessRun.pidFull at *
    have eq : memLoad (view a).ram 0x20d1f4 32 =
        memLoad (traceWith e sig b j).cpu.external 0x20d1f4 32 :=
      src.frame.load (n := 32) (by direct_bounds)
    rw [eq]
    exact limit
  obtain ⟨m,sz,plan⟩ :=
    Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedPidAnswer
      call fun src =>
        Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedAnswerPlan
          src call.env ((cert src).mono Save.sub)
  refine (plan.toPrefix.map (Q := FileTick) ?_).weaken ?_
  · rintro k a c o _ (early|later)
    · exact fileTickOfPid ent.here.boot.1 (.inl early.1.1)
        ((Driver.Framed.entryFrame early).mono fun _ hp => Save.Words.input _ (.inr hp))
    exact fileTickOfPid ent.here.boot.1 (.inr later.1.1.1) (later.2.1.mono fun _ hp => .inr hp)
  rintro l d ⟨path,lo,_,_,out⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call ent.here.boot ent.src.user chk ent.src.registered path
  have post : RunGuardCold.AnswerPost w e sig b j i 0xfffffffffffffff5 m l d :=
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path ent.src.user.system.fixed⟩,
      svc.registration,History.queuedPeer ent.src.peers out.queued⟩
  exact ⟨_,RunGuardCold.refusedReady ent.here ent.src call (by omega) post⟩

end Kernel.Proofs.Direct.ProcessOutside.Fork
