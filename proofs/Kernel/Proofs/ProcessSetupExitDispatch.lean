import Kernel.Proofs.ProcessSetupExitClock
import Kernel.Proofs.ProcessSetupExitRandom
import Kernel.Proofs.ProcessSetupExitGroup
import Kernel.Proofs.ProcessSetupExitFault
import Kernel.Proofs.ProcessSetupExitKill
import Kernel.Proofs.ProcessSetupExitSimple
import Kernel.Proofs.ProcessSetupNetSpec
import Kernel.Proofs.ProcessSetupVectorSpec
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.VisitTokenFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (VisitInvariant PhysicalTick)
open ProcessSwitch (handlerEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

namespace Exit

theorem finish (reply : ServiceNonblocking) {w e sig b k j l n ip cost}
    (h : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost
      (j+1) (traceWith e sig b (j+1)) (Nonblocking w e sig b j 0 ip)) :
    ServiceCut w e sig b j l := by
  obtain ⟨t,c,long,hi,_,actual,rp,value,fr⟩ :=
    ProcessSwitch.byUser plan (fun step => step.priv) rfl h.entry.here.covered h.lt h.user.1
  have init := h.initial.metadata (fr.mono fun _ hp => .inl hp)
  exact reply h call rp value init actual (by omega) hi

theorem clock (reply : ServiceNonblocking) : ServiceCase (fun nr => nr = 32) := by
  intro w e sig b k j l n ip h call num
  have nr : regRax (traceWith e sig b j).cpu = 32 := BitVec.eq_of_toNat_eq (by simpa using num)
  have entry := handlerEntry h.entry
  obtain ⟨_,pos,plan⟩ := SlotModel.ClockRow.clockTables entry call nr
  exact finish reply h call pos (SlotModel.ClockRow.liftCall entry call nr plan)

theorem random (reply : ServiceNonblocking) : ServiceCase (fun nr => nr = 33) := by
  intro w e sig b k j l n ip h call num
  have nr : regRax (traceWith e sig b j).cpu = 33 := BitVec.eq_of_toNat_eq (by simpa using num)
  have entry := handlerEntry h.entry
  obtain ⟨_,pos,plan⟩ := SlotModel.RandomRow.randomTables entry call nr
  exact finish reply h call pos (SlotModel.RandomRow.liftCall entry call nr plan)

theorem token : ServiceCase (fun nr => nr = 36) := by
  intro w e sig b k j l n ip h call num
  have o := call.start.origin
  have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
  obtain ⟨_,plan⟩ := ProcessFiles.Token.plan h.entry call (BitVec.eq_of_toNat_eq num) svc
  obtain ⟨t,c,lo,hi,_,_,out⟩ :=
    ProcessSwitch.byUser plan (fun step => step.priv) rfl h.entry.here.covered h.lt h.user.1
  exact ⟨t,c,by omega,hi,h.initial.metadata (out.records.mono fun _ hp =>
    ⟨FsRun.TableBytes.records (.inl hp),ProcessFiles.metaOut hp⟩),
    (out.held 1 (by decide)).mono fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp,
    .inl out.stop⟩

end Exit

theorem serviceExitOf (reply : ServiceNonblocking) (net : ServiceNet) : ServiceExit := by
  intro w e sig b k j l n ip h call num
  let nr := (regRax (traceWith e sig b j).cpu).toNat
  change nr = 25 ∨ nr = 26 ∨ 31 ≤ nr at num
  rcases num with ex | kill | high
  · exact Exit.group h call ex
  · exact Exit.kill h call kill
  rcases (show nr = 31 ∨ nr = 32 ∨ nr = 33 ∨ (nr = 34 ∨ nr = 35) ∨ nr = 36 ∨ 37 ≤ nr by omega)
    with pid | clock | rand | network | token | bad
  · exact Exit.pid h call pid
  · exact Exit.clock reply h call clock
  · exact Exit.random reply h call rand
  · exact net h call network
  · exact Exit.token h call token
  exact Exit.unknown h call bad

end Kernel.Proofs.Direct.ProcessSetup
