import Kernel.Proofs.UserCopyDriverEntry
import Kernel.Proofs.UserCopyDriverPlan
import Kernel.Proofs.UserCopyDispatchOrdinary
import Kernel.Proofs.UserCopyPhysical
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (Fresh PidStep AtDispatchEntry IssuedCall)
open NetRun.DenialVisit (PhysicalEntry VisitInvariant OrdinaryCall)
open RunGuardCold.Fresh (HistKept Tick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n cost : Nat} {i : Fin 16} {ip : Addr}

theorem frontPlanOf (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat < 34 ∧
      cost = Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat) :
    ∃ c0, Resume.PlanCost e sig (WithBoundary e sig b (OrdinaryCall w e sig)) (c0 + cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c => Active (traceWith e sig b) i l ∧ ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) k a l c ∧
        k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧ ∃ x y, Fresh i (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  obtain ⟨small,rfl⟩ := nr
  obtain ⟨c0,_,first⟩ := entryDriverChecked call
  refine ⟨c0,(first.history.map (Q := WithBoundary e sig b (OrdinaryCall w e sig))
    fun _ _ _ _ _ hit => ⟨.inl (Or.inl hit.1),hit.2⟩).bind ?_⟩
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1.1
  have plan := Dispatch.dispatch
    (n := Dispatch.cost (regRax (traceWith e sig b j).cpu).toNat)
    (R := fun y => SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae)
    ent call.env (by
      intro y fresh
      have saved := (fresh.user _ ent.origin.regs).1
      rw [← saved]
      exact Dispatch.ordinary fresh.toCaller (by rw [saved]; exact small))
  have wide := plan.map (Q := WithBoundary e sig b (NetRun.DenialVisit.Leaf HistKept w e sig))
    fun _ _ _ _ _ hit => ⟨hit.1.leaf (fun _ h => .inl h),hit.2⟩
  apply (wide.history.map (Q := WithBoundary e sig b (OrdinaryCall w e sig))
    (fun _ _ _ _ _ s => ⟨.inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed (P := HistKept) s.1),s.2⟩)).weaken
  rintro l c ⟨span,lo,active,sel,kp,dk,u,⟨y,fresh,hd⟩,mt⟩
  exact ⟨active,k,a,pre,ent,span.map (fun _ _ _ _ _ s => s.1),lo,sel.ready,sel.kernel,
    kp,dk,u,y,fresh,hd,mt⟩

theorem entryPlan (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SlotModel.SysTransition.IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat < 34 ∧
      cost = Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat) :
    ∃ c0, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c => Active (traceWith e sig b) i l ∧
        (i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l
          (regRax (traceWith e sig b j).cpu).toNat) ∧ restricted w c.cpu.external ∧
        ∃ k a, Span e sig (SlotModel.SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        SlotModel.SysTransition.AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c ∧ k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
          SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  obtain ⟨c0,path⟩ := frontPlanOf call nr
  have hb := entry.here.boot
  have phys := SlotModel.FsRun.FamilyFiles.FstatVisit.ordinaryCallPlanKeep entry
    (fun act db ent pr => NetRun.debugDeliveryProtected hb act db ent pr) path (fun s => s.1)
  refine ⟨c0,(phys.map (Q := PhysicalTick VisitInvariant w e sig b)
    (fun _ _ _ _ _ s => ⟨s.1,s.2.2⟩)).weaken ?_⟩
  rintro l c ⟨live,k,a,pre,ent,wide,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have hist := wide.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => NetRun.DenialVisit.Leaf.original hit
  have trace := (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
    (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have hm := trace.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨live,RunGuardCold.Fresh.VisitRead.dispatchRequest ent hist,hm,
    k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩

end Kernel.Proofs.Direct.CopyGuard
