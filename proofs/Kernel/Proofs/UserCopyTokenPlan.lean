import Kernel.Proofs.VisitTokenPlan

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (Fresh PidStep AtDispatchEntry IssuedCall)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

theorem tokenEntry [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {ip : Addr}
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j) :
    ∃ c0, TraceCost e sig b (Prefix w e sig) (c0+197) (j+1)
      (traceWith e sig b (j+1))
      (SlotModel.TokenRow.Started w e sig b j ip (Active (traceWith e sig b) 0) c0) := by
  obtain ⟨c0,_,first⟩ := entryDriverChecked call
  refine ⟨c0,(first.history.map (Q := WithBoundary e sig b (Prefix w e sig))
    fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩).bind ?_⟩
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1.1
  have plan := Dispatch.dispatch (n := 35)
    (R := fun _ => SlotModel.SysTransition.Token.Call (view a) (regRdi (traceWith e sig b j).cpu))
    ent call.env (fun fresh => Dispatch.tokenBegin ent.origin svc nr fresh)
  apply (plan.history.map (Q := WithBoundary e sig b (Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inr s.1.1,s.2⟩)).weaken
  rintro l c ⟨hist,lo,live,sel,kp,dk,x,⟨_,_,run⟩,mt⟩
  exact ⟨live,k,a,pre,lo0,ent,
    SlotModel.SysTransition.Driver.Framed.Step.path (hist.map fun _ _ _ _ _ h => h.1.1),
    lo,sel,kp,dk,x,run,mt⟩

end Kernel.Proofs.Direct.CopyGuard

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CodeCheck)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}


open RandomRow (CallTick)
variable [Kernel.Proofs.NetworkConfig]

theorem tokenTypedLocalU (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j) :
    ∃ m, 0 < m ∧ CopyGuard.TraceCost e sig b (CallTick 0 w e sig b)
      m (j+1) (traceWith e sig b (j+1))
      (fun l d => ∃ r cost, 0 < cost ∧ Pick w e sig b j n 0 ip r cost l d ∧
        UserResources w d ∧ Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) := by
  have path := savedPlan entry call (fun t _ _ _ => CopyGuard.Boundary e sig b t)
    (CopyGuard.Active (traceWith e sig b) 0) (CopyGuard.tokenEntry call nr svc)
    (fun atL cv active raw =>
      CopyGuard.TraceCost.checked (i := 0)
        (P := fun t a d o => BodyStep _ w e sig t a d o ∧ StrongParkTick w e sig b t a d o)
        (raw.map fun _ _ _ _ _ h => ⟨h,h.1.site⟩) atL cv active
        (fun h => (SysTransition.CodeCheck.control h.1.checked.1).1.priv.1))
    (fun at2 cv2 rp long value => CopyGuard.TraceCost.away
      (Kernel.Proofs.CopyTimedReply.Kernel.Proofs.Direct.SlotModel.RandomRow.Replied.answerFramed
        call.env entry.here entry.src (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
        call rp long value) at2 cv2)
  obtain ⟨m,pos,plan⟩ := path
  refine ⟨m,pos,Resume.PlanCost.weaken plan ?_⟩
  rintro _ _ ⟨r,cost,hc,pick,res,keep,filter,_⟩
  exact ⟨r,cost,hc,pick,res,keep,filter⟩

end Kernel.Proofs.Direct.SlotModel.TokenRow
