import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.ProcessRunExitFramed
import Kernel.Proofs.ProcessRunExitWaiting
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {j l n : Nat}

theorem exitTyped (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 25) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1))
      (fun l d => AtExit w e sig b j n i ip l d ∧ ExitDispatch i (view d)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0+188,by omega,?_⟩
  apply (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have plan := SysTransition.Driver.Framed.follow (k := k) (sig := sig) call.env ent.selected
    (ProcessExit.Framed.exit_call_full ent.origin nr) (.refl _)
  apply (plan.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ t => .inl (.inr t)).weaken
  rintro l d ⟨hist,_,sel,_,_,v,⟨out,disp⟩,mt⟩
  have path := SysTransition.Driver.Framed.Step.path hist
  obtain ⟨cov,eq,_⟩ := path.traced ent.state ent.covered
  have regs : (view d).regs = v.regs := mt.regs
  refine ⟨⟨call,cov,eq,?_,by omega,sel,SysTransition.History.Step.conditions path ent.conditions
    sel.ready sel.kernel,mt.pc.trans out.pc,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
  · change (view d).regs[4] = _
    rw [regs]
    exact out.sp
  · change (view d).regs[7] = _
    rw [regs]
    exact out.arg
  · exact (mt.mem.load ProcessExit.stackInside).trans out.ret
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (ent.frame p hp.2))
  · rw [regs]
    exact disp.bx
  · rw [regs]
    exact disp.stride
  · exact (mt.mem.load (ProcessExit.wordInside (by decide) (by decide))).trans disp.back
  · exact (mt.mem.load (ProcessExit.wordInside (by decide) (by decide))).trans disp.outer

theorem exitRoles (h : AtExit w e sig b j n i ip l d) :
    Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨⟨SysTransition.GuardBytes.outside (.inr hp) i,?_⟩,?_⟩
  · obtain ⟨t,win⟩ := hp
    have tt := t.isLt
    unfold Window at win ⊢
    omega
  · obtain ⟨t,win⟩ := hp
    have tt := t.isLt
    unfold Window at win
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem exitVisit :
    PhysicalRow VisitInvariant (fun r _ _ _ => r = 25) Assembly.Slice.ExitStop := by
  intro w e sig b j i n ip entry call ok
  have nr : regRax (traceWith e sig b j).cpu = 25 := BitVec.eq_of_toNat_eq (by simpa using ok)
  obtain ⟨m,pos,path⟩ := exitTyped call nr
  have db : DebugProtection w e sig b := fun actual dbg ent pre =>
    NetRun.debugDeliveryProtected entry.here.boot actual dbg ent pre
  have phys := ordinaryCallPlan entry db path fun s => s
  refine ⟨m,pos,phys.history.weaken ?_⟩
  rintro l d ⟨_,_,ex,disp⟩
  exact ⟨⟨⟨entry.here,entry.src,entry.log,n,ip,ex⟩,disp⟩,
    transferHeld entry.src (by rw [nr]; decide) ex.state ex.selected.ready.core.priv
      (exitRoles ex) (fun v ne => ex.held v ne)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
