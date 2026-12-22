import Kernel.Proofs.UserCopyNetworkPrefix
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.VisitTxSendPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {x y : View}

theorem dispatchTypedCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34) :
    ∃ cost, (cost = 195 ∨ cost = 208) ∧
      Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (Prefix w e sig)) cost (j+1) (traceWith e sig b (j+1))
        (fun i a => CopyGuard.Active (traceWith e sig b) 0 i ∧ Dispatch w e sig b j ip i a) := by
  have mem := call.call.callMemory ent.tr (UserRun.at_prefix ent.start) ent.src.user.cpu
  obtain ⟨cost,len,first⟩ := CopyGuard.entryDriverChecked call
  refine ⟨cost+195,by omega,?_⟩
  apply (first.history.map (Q := CopyGuard.WithBoundary e sig b (Prefix w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩).bind (m := 195)
  rintro k c ⟨before,_,atD⟩
  apply ((CopyGuard.networkPrefix atD call.env svc (.inl nr)).map
    (Q := CopyGuard.WithBoundary e sig b (Prefix w e sig)) fun _ _ _ _ _ s => ⟨.inr s.1,s.2⟩).weaken
  rintro i a ⟨active,after,lo,sel,kp,dk,x,⟨y,fresh,hd,proc,ptr,size⟩,mt⟩
  have span := (before.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inl u.1).trans
    (after.map (Q := Prefix w e sig) fun _ _ _ _ _ u => .inr u)
  have steps := after.map (Q := RequestStep w e sig) fun _ _ _ _ _ s => s.1.1.1.request
  have data := (atD.memory mem).kernel (RequestStep.path steps)
    atD.selected.ready sel.ready (RequestStep.tables steps)
  have req := RequestStep.advance steps (atD.memory mem) (atD.request svc)
  have orig := atD.origin
  have args := fresh.authorizedAt orig hd proc ptr size mt
  have perm := (permitted_iff orig.roles orig.entered orig.runnable orig.current
    (orig.guards.trans fresh.guards)).mpr svc
  have eq : (regRax (traceWith e sig b j).cpu).toNat = 34 := by rw [nr]; rfl
  rw [eq] at hd req
  exact ⟨active,span,req,sel,data,k,c,atD,lo,
    before.map (fun _ _ _ _ _ s => .inl s.1.1.1),Driver.Framed.Step.path after,kp,dk,
    args,y,x,fresh,hd,perm,mt⟩

theorem dispatchPlanCopy (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (fun i a =>
      CopyGuard.Active (traceWith e sig b) 0 i ∧ Dispatch w e sig b j ip i a ∧
      AtCut VisitInvariant w e sig b j i a) (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨cost,len,path⟩ := dispatchTypedCopy ent call svc nr
  have hb := ent.here.boot
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := ent.src.user.system.device.covered hb chk ent.here.covered ent.src.registered
  have phys := CopyGuard.passivePlan (H := VisitInvariant) hb ent.here.covered dev reg
    ent.balance ent.calibrated ent.current.1 path
    (fun pre => ⟨(Prefix.passive (b := b) hb.1 pre).2.1,(Prefix.passive (b := b) hb.1 pre).1⟩)
    (fun _ _ edge pre => prefixVisitEffects hb (debugProtection hb) edge pre)
  refine ⟨cost,by omega,phys.history.weaken ?_⟩
  rintro l y ⟨span,_,active,route⟩
  exact ⟨active,route,ent.cut (span.map fun _ _ _ _ _ s => s.1)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
