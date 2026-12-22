import Kernel.Proofs.VisitPidLocal
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit (PhysicalEntry PhysicalPlan VisitInvariant ServiceVisits DebugProtection
  QueueRow QueueCut)
open RunGuardCold (ParkLocal)
open RunGuardCold.Fresh (FreshKeepW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n m cost : Nat} {i : Fin 16} {ip r : Addr}

theorem framedAnswerQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (db : DebugProtection w e sig b) (call : IssuedCall w e sig b j i n ip)
    (deny : ((regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) ∨
      regRax (traceWith e sig b j).cpu = 36) →
      r = SlotModel.SysTransition.denied)
    (pos : 0 < cost) (qc : QueueCut e sig b j (traceWith e sig b j))
    (plan : Resume.PlanCost e sig (Driver.Framed.Prefix w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ∃ k a, History.Scheduled w e sig b j i ip k a m r l d)) :
    PhysicalPlan VisitInvariant w e sig b
      (fun l y => AnswerStop w e sig b j i l y ∧ NetRun.DenialVisit.Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (j+1) (traceWith e sig b (j+1)) := by
  have ent := entry.backedVisit.forgetBacking
  have phys := NetRun.DenialVisit.ordinaryCallPlan ent db plan fun s => .inl s
  refine ⟨cost,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,path,lo,k,a,out⟩
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  have ready : RunGuardCold.AnswerReady w e sig b (UserResources w) i r l d :=
    RunGuardCold.refusedReady p src call pos
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
      svc.registration,History.queuedPeer src.peers out.queued⟩
  have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
  have priv : d.cpu.CPL = 0 := out.queued.selected.ready.core.priv
  have fresh : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    outer.mono fun _ hp => ⟨hp.1.2.1,hp.1.1⟩
  have filter : Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external :=
    outer.mono fun _ hp => filterCall hp
  have run := out.queued.runWord out.entry.origin.runnable
  refine ⟨⟨r,ready⟩,NetRun.DenialVisit.VisitRefusal.transferQueued src out.queued
    (History.queuedPeer src.peers out.queued) run deny (ent.cut span).actual priv,
    entry.freshLocal span priv run fresh filter,?_⟩
  exact qc.fresh entry path (fun s => (s.guarded p.boot.1).toQuietCpu) fresh

theorem getpidQueue : QueueRow (fun r _ _ _ => r = 31) AnswerStop := by
  intro w e sig b j i n ip entry call ok qc
  have nr : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq (by simpa using ok)
  obtain ⟨cost,sz,plan⟩ := History.framedPidAnswer call
    fun ent => History.framedAnswerPlan ent call.env (Framed.getpidAnswer ent.origin nr)
  exact framedAnswerQueue entry (debugProtection entry.here.boot) call
    (fun raw => by rw [nr] at raw; exact absurd raw (by decide)) (by omega) qc plan

end Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow
