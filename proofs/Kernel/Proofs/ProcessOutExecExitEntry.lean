import Kernel.Proofs.ProcessOutsideAnswer
import Kernel.Proofs.VisitExitGroup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits OrdinaryCall)
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.ProcessExit (AtExit ExitDispatch)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed
  Kernel.Proofs.Direct.ProcessOutside.Exec.Group Safe.tail_call
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed
  Kernel.Proofs.Direct.ProcessOutside.Exec.Group Safe.routeExitGroup
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed
  Kernel.Proofs.Direct.ProcessOutside.Exec.Group Safe.tail2084e6
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed
  Kernel.Proofs.Direct.ProcessOutside.Exec.Group exit_route
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed
  Kernel.Proofs.Direct.ProcessOutside.Exec.Group exit_enter_keeps
outside_driver_in Kernel.Proofs.Direct.SlotModel.ProcessExit.Framed
  Kernel.Proofs.Direct.ProcessOutside.Exec.Group exit_call_full

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {j l n : Nat}

theorem exitEntry (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 25) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (WithMetadata (OrdinaryCall w e sig)) cost (j+1)
      (traceWith e sig b (j+1))
      (fun l d => AtExit w e sig b j n i ip l d ∧ ExitDispatch i (view d)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0+188,by omega,?_⟩
  apply (first.history.map (Q := WithMetadata (OrdinaryCall w e sig))
    fun _ _ _ _ _ hit => ⟨.inl (Or.inl hit),
      (SlotModel.SysTransition.Driver.Framed.entryFrame hit).mono fun _ hp => Save.Words.input _ (.inr hp)⟩).bind
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have plan := Save.follow (k := k) (sig := sig) call.env ent.selected
    (Group.exit_call_full ent.origin nr) (.refl _)
  apply (plan.history.map (Q := WithMetadata (OrdinaryCall w e sig))
    fun _ _ _ _ _ t => ⟨.inl (.inr t.1),t.2⟩).weaken
  rintro l d ⟨hist,_,sel,_,_,v,⟨out,disp⟩,mt⟩
  have path := SlotModel.SysTransition.Driver.Framed.Step.path
    (hist.map (Q := SlotModel.SysTransition.Driver.Framed.Step w e sig) fun _ _ _ _ _ t => t.1)
  obtain ⟨cov,eq,_⟩ := path.traced ent.state ent.covered
  have regs : (view d).regs = v.regs := mt.regs
  refine ⟨⟨call,cov,eq,?_,by omega,sel,SlotModel.SysTransition.History.Step.conditions path ent.conditions
    sel.ready sel.kernel,mt.pc.trans out.pc,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
  · change (view d).regs[4] = _
    rw [regs]
    exact out.sp
  · change (view d).regs[7] = _
    rw [regs]
    exact out.arg
  · exact (mt.mem.load SlotModel.ProcessExit.stackInside).trans out.ret
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (ent.frame p hp.2))
  · rw [regs]
    exact disp.bx
  · rw [regs]
    exact disp.stride
  · exact (mt.mem.load (SlotModel.ProcessExit.wordInside (by decide) (by decide))).trans disp.back
  · exact (mt.mem.load (SlotModel.ProcessExit.wordInside (by decide) (by decide))).trans disp.outer

end Kernel.Proofs.Direct.ProcessOutside.Exec
