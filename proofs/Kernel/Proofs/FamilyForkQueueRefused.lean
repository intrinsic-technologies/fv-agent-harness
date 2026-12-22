import Kernel.Proofs.FamilyForkLocalRefused
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.ProcessDescriptorsPid

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall Queued AtDispatchEntry)
open Kernel.Proofs.Direct.EgressRun (TxIndices)
open RunGuardCold (ParkLocal)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {k l n m : Nat} {i v : Fin 16} {ip r : Addr} {q : Addr}

theorem queued_indices (hq : TxIndices q) : Inputs q ∧ OutsideCall i q := by
  have := i.isLt
  unfold TxIndices Window at hq
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem kernel_driver (hq : RunService.DriverWord q) :
    c6iMetalLayout.kernelCode.contains q := by
  have := hq.range
  change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
  omega

theorem kernel_indices (hq : TxIndices q) : c6iMetalLayout.kernelCode.contains q := by
  unfold TxIndices Window at hq
  change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem queueOf (qcut : QueueCut e sig b k (traceWith e sig b k))
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l y)
    (driver : Frame RunService.DriverWord (traceWith e sig b k).cpu.external y.cpu.external)
    (indices : Frame TxIndices (traceWith e sig b k).cpu.external y.cpu.external) :
    QueueCut e sig b l y :=
  (qcut.entry entry).quiet entry.here.boot path (fun s => s.toQuietCpu)
    (fun p hp => (driver p hp).trans (entry.log.frame p (.inl (kernel_driver hp))).symm)
    (fun p hp => (indices p hp).trans (entry.log.frame p (.inl (kernel_indices hp))).symm)

theorem forkRefusedQueue (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : regRax (traceWith e sig b k).cpu = 22)
    (cut : QueueCut e sig b k (traceWith e sig b k))
    (pos : 0 < m)
    (cert : ∀ {k' a}, AtDispatchEntry w e sig b k i ip k' a →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof m (view a)
        (SlotModel.SysTransition.Answer i (view a) r)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      AnswerStop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call fun ent =>
    SlotModel.SysTransition.History.framedAnswerPlan ent call.env (cert ent)
  have ent := entry.backedVisit.forgetBacking
  have hb := ent.here.boot
  have db : DebugProtection w e sig b := fun act d en pre =>
    NetRun.debugDeliveryProtected hb act d en pre
  have phys := ordinaryCallPlan ent db plan.history fun s => .inl s
  refine ⟨cost,by omega,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,tspan,_,pids,lo,k',a,out⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have peers := SlotModel.SysTransition.History.queuedPeer ent.src.peers out.queued
  have post : RunGuardCold.AnswerPost w e sig b k i r cost l d :=
    ⟨pids,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,
        svc.finish (out.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,peers⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call (by omega) post
  have priv := ready.selected.ready.core.priv
  have fr := out.queued.frame
  have queue : QueueCut e sig b l d :=
    queueOf cut entry
      (tspan.map fun _ _ _ _ _ s =>
        (SlotModel.SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 s).1)
      (fr.mono fun _ hp => queued_driver hp) (fr.mono fun _ hp => queued_indices hp)
  refine ⟨⟨r,ready⟩,VisitRefusal.transferQueued ent.src out.queued peers ready.runnable
    (fun raw => ?_) (ent.cut span).actual priv,queuedLocal entry span out.queued priv,queue⟩
  exfalso
  rw [nr] at raw; exact absurd raw (by decide)

theorem forkDeniedQueue (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : regRax (traceWith e sig b k).cpu = 22)
    (cut : QueueCut e sig b k (traceWith e sig b k))
    (closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      AnswerStop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) :=
  forkRefusedQueue (m := 201) entry call nr cut (by decide) fun ent =>
    SlotModel.ProcessRun.ForkFramed.forkDeniedAnswer ent.origin nr closed

theorem forkFullQueue (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip) (nr : regRax (traceWith e sig b k).cpu = 22)
    (cut : QueueCut e sig b k (traceWith e sig b k))
    (can : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff ≠ 0)
    (full : SlotModel.ProcessRun.pidFull (traceWith e sig b k).cpu.external) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      AnswerStop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) (k+1) (traceWith e sig b (k+1)) :=
  forkRefusedQueue (m := 203) entry call nr cut (by decide) fun {_ a} ent =>
    SlotModel.ProcessRun.ForkFramed.forkFullAnswer ent.origin nr can (by
      unfold SlotModel.ProcessRun.pidFull at *
      have h : memLoad (view a).ram 0x20d1f4 32 =
          memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
        ent.frame.load (n := 32) (by direct_bounds)
      rw [h]
      exact full)

end Kernel.Proofs.Direct.NetRun.DenialVisit
