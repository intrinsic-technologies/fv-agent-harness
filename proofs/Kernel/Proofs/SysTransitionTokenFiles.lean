import Kernel.Proofs.SysTransitionTokenDispatch
import Kernel.Proofs.SysTransitionTokenFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Direct.CopyGuard.Dispatch (protectedFramed sameMx)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

copy_replay Kernel.Proofs.FileRoutes [
  Kernel.Proofs.Direct.CopyGuard.Dispatch.BodySite =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.CopyGuard.Dispatch.BodySite.mk =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.check
] in Kernel.Proofs.Direct.CopyGuard.Dispatch.tokenBegin

theorem tokenCall [Kernel.Proofs.NetworkConfig] {s : TraceStates} {j : Nat} {i : Fin 16}
    {x : View} {ip : Addr} (src : Origin s j i ip x)
    (svc : Transport.service KernelLinkMap.pinned s j) (nr : regRax (s j).cpu = 36) :
    Proof 197 x (Token.Call x (regRdi (s j).cpu)) := by
  have slot : i = 0 := Option.some.inj (src.entered.2.1.symm.trans svc.2.1)
  subst i
  apply AvoidCert.bind (k := 35)
    (Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin src)
  intro y fresh
  obtain ⟨m,eq,F,one,tail⟩ :=
    Kernel.Proofs.FileRoutes.Kernel.Proofs.Direct.CopyGuard.Dispatch.tokenBegin src svc nr fresh
  rw [eq,Nat.add_comm 1]
  cases one with
  | issue site pc guard avoid cont =>
    obtain ⟨rfl,rfl⟩ := site
    refine .issue (check ip208280 rfl sameMx) pc guard
      (fun q => (avoid q).mono protectedFramed) ?_
    intro q
    cases cont q with
    | done h => exact (tail _ h).mono protectedFramed

theorem other {n : Nat} {x : View} {Q : View → Prop} (h : Proof n x Q) :
    ProcessFiles.Ordinary.OtherCert Framed.Protected n x Q := by
  induction h with
  | done p => exact .done p
  | issue site pc g safe _ ih =>
    exact .issue ⟨⟨⟨site.1.1.original,site.1.1.mxcsr⟩,site.1.1.skip⟩,site.2⟩ pc g safe ih

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC

namespace Kernel.Proofs.Direct.ProcessFiles.Ordinary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.SysTransition
set_option autoImplicit false

theorem tokenCall [Kernel.Proofs.NetworkConfig] {s : TraceStates} {j : Nat} {i : Fin 16}
    {x : View} {ip : Addr} (src : Origin s j i ip x)
    (svc : Transport.service KernelLinkMap.pinned s j) (nr : regRax (s j).cpu = 36) :
    OtherCert Driver.Framed.Protected 197 x (Token.Call x (regRdi (s j).cpu)) :=
  Driver.Framed.FilePC.other (Driver.Framed.FilePC.tokenCall src svc nr)

end Kernel.Proofs.Direct.ProcessFiles.Ordinary
