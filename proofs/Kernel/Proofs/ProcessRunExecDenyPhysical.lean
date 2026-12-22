import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.ProcessRunExecDenyFramed
import Kernel.Proofs.ProcessRunExecReady
import Kernel.Proofs.ProcessRunExecResources
import Kernel.Proofs.ProcessRunExecChecked
import Kernel.Proofs.AssemblyFamilyPlan

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked exec_answer_closed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyChecked Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed exec_answer_closed

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem role_exec (p : Fin 16) {q : Addr} (hq : RoleBytes q) : outsideExec p q ∧ Inputs q := by
  obtain ⟨k,win⟩ := hq
  have tf := Direct.Schedule.procTF_nat p
  have pp := p.isLt
  have kk := k.isLt
  unfold Window at win
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  all_goals (try unfold Direct.Schedule.OutsideTF)
  all_goals (try unfold Window)
  all_goals omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem execDeniedTyped (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 23)
    (closed : field (traceWith e sig b j) i lm.procFsCapOff = 0) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (ExecVisit w e sig b j n i ip) := by
  have he := call.env
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0 + 217,by omega,?_⟩
  refine (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he ent.selected
    (DenyFramed.exec_answer_closed ent.origin nr closed) (.refl _)).history.map
    (Q := OrdinaryCall w e sig) fun _ _ _ _ _ t => .inl (.inr t)).weaken
  rintro l d ⟨hist,hi,sel,_,data,v,out,mt⟩
  have path := SysTransition.Driver.Framed.Step.path hist
  have atSched := out.serviced ent.origin mt
  have answer : ScheduledAnswer w e (traceWith e sig b) j i 0xfffffffffffffff3 d := by
    refine ⟨sel,data.ordinary ent.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro t ht
    have word := atSched.words t ht
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  obtain ⟨cov,eq,_⟩ := path.traced ent.state ent.covered
  refine ⟨call,nr,closed,by omega,cov,eq,?_,answer,SysTransition.History.Step.conditions path
    ent.conditions sel.ready sel.kernel,?_,?_⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (ent.frame p hp.2))
  · exact dispatch_reads he sel.ready.world (pre0.map fun _ _ _ _ _ hit => hit.1.1.1.1.1) path

end Kernel.Proofs.Direct.SlotModel.ProcessRun
