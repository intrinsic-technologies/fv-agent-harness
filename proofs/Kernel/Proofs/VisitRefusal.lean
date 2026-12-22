import Kernel.Proofs.VisitRefusalFramed
import Kernel.Proofs.SlotAnswerFramed
import Kernel.Proofs.AssemblyVisitPrefix
import Kernel.Proofs.AssemblyPhysicalHeads
import Kernel.Proofs.AssemblyStrongFirst
import Kernel.Proofs.RoleLoaderDebugProtected
import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.ProcessRunExecService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitRefusal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.Assembly.Slice (Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k n m : Nat} {a b : PlatformState} {i : Fin 16} {ip r : Addr}

theorem refusalPlan (call : IssuedCall w e sig b j i n ip)
    (h : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j) :
    ∃ r m cost, 0 < cost ∧
      (((regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) ∨
        regRax (traceWith e sig b j).cpu = 36) →
        r = denied) ∧
      Resume.PlanCost e sig (Driver.Framed.Prefix w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ∃ k a, Scheduled w e sig b j i ip k a m r l d) := by
  rcases h with nr | ⟨raw,other⟩
  · obtain ⟨cost,sz,plan⟩ := framedPidAnswer call fun ent => framedAnswerPlan ent call.env
      (Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed.Safe.Origin.unknown_answer ent.origin nr)
    refine ⟨_,_,cost,by omega,fun raw => ?_,plan⟩
    exfalso
    rcases raw with (eq|eq)|eq <;> rw [eq] at nr <;> exact absurd nr (by decide)
  · have raw' := Kernel.Proofs.Direct.SlotModel.SysTransition.ServiceNumber.of_toNat raw
    obtain ⟨cost,sz,plan⟩ := framedPidAnswer call fun ent => framedAnswerPlan ent call.env
      (Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed.Safe.Origin.deny_answer ent.origin other raw')
    exact ⟨_,_,cost,by omega,fun _ => rfl,plan⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitRefusal

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem transferQueued {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b d : PlatformState} {i : Fin 16} {j l : Nat} {r : Addr}
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (q : Kernel.Proofs.Direct.SlotModel.SysTransition.Queued w e (traceWith e sig b) j i r d)
    (peers : PeerState i d)
    (run : Kernel.Proofs.Direct.SlotModel.Schedule.stateWord d.cpu.external i = 1)
    (deny : ((regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) ∨
        regRax (traceWith e sig b j).cpu = 36) →
      r = Kernel.Proofs.Direct.SlotModel.SysTransition.denied)
    (atL : traceWith e sig b l = d) (priv : d.cpu.CPL = 0) :
    Transfer (traceWith e sig b) j l := by
  have quiet : ∀ v, ¬ UsingSlot d v := by
    intro v u
    have bad := u.1
    rw [priv] at bad
    contradiction
  rintro v (refused | ⟨wait,other⟩) _
  · obtain rfl := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans refused.1.2.1)
    obtain rfl := deny refused.2.2
    rw [atL]
    exact ⟨fun u => (quiet _ u).elim,
      fun _ => ⟨run,Kernel.Proofs.Direct.SlotModel.NetRun.Denial.queued_pending q peers⟩⟩
  have ne : v ≠ i := by
    intro eq
    subst v
    exact other ⟨src.user.cpu.ready.slot.user.cpl,src.user.cpu.ready.slot.active⟩
  rw [atL]
  refine ⟨fun u => (quiet v u).elim,
    fun _ => ⟨?_,wait.2.held (Kernel.Proofs.Direct.SlotModel.SysTransition.History.queuedHeld q ne)⟩⟩
  refine (Kernel.Proofs.Direct.ProcessRun.field_load _ v (off := 688) (by decide)).trans ?_
  refine (congrArg UInt32.toBitVec (q.toScheduledAnswer.state v)).trans ?_
  exact (Kernel.Proofs.Direct.ProcessRun.field_load _ v (off := 688) (by decide)).symm.trans wait.1

end Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal
