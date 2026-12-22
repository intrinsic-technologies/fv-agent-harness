import Kernel.Proofs.VisitTokenKeep
import Kernel.Proofs.SysTransitionTokenFiles
import Kernel.Proofs.VisitRandomCallAnswer
import Kernel.Proofs.ProcessOutsideCost
import Kernel.Proofs.ProcessOutsideFollow
import Kernel.Proofs.ProcessFilePoolReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SysTransition.Driver
open RunGuardCold.Fresh (FreshKeep Replied Pick)
open ProcessOutside (WithMetadata)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option pp.structureInstances false

-- Carry the metadata frame through the same saved-register and service checks.
copy_replay Kernel.Proofs.OutsideFiles [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Proof,
  Kernel.Proofs.Direct.CopyGuard.Dispatch.protectedFramed =>
    Kernel.Proofs.Direct.ProcessOutside.Save.inside,
  Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin =>
    Kernel.Proofs.OutsideDriver.Kernel.Proofs.Direct.ProcessOutside.Save.LoaderBoundary.protectedOrigin
] in Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.tokenCall

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {ip : Addr}

theorem entryMetadata (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j) :
    ∃ c0, Resume.PlanCost e sig (WithMetadata (Framed.Prefix w e sig)) (c0+197) (j+1)
      (traceWith e sig b (j+1)) (fun l c => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j 0 ip k a ∧
        Span e sig (SysTransition.History.Step w e sig) k a l c ∧ k+197 ≤ l ∧
        SlotModel.Selected w e 0 c ∧ Kept a c ∧ DataKept a c ∧
        ∃ x, SysTransition.Token.Call (view a) (regRdi (traceWith e sig b j).cpu) x ∧
          Matches x (view c)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0,(first.history.map (Q := WithMetadata (Framed.Prefix w e sig))
    fun _ _ _ _ _ hit => ⟨.inl hit,(Framed.entryFrame hit).mono
      fun p hp => ProcessOutside.Save.Words.input p (.inr hp)⟩).bind ?_⟩
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have cert :=
    Kernel.Proofs.OutsideFiles.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.tokenCall
      ent.origin svc nr
  have path := ProcessOutside.Save.fileFollow (k := k) (sig := sig) call.env ent.selected cert (.refl _)
  apply (path.history.map (Q := WithMetadata (Framed.Prefix w e sig))
    fun _ _ _ _ _ hit => ⟨.inr hit.1.1,hit.2⟩).weaken
  rintro l c ⟨hist,lo,sel,kp,dk,x,run,mt⟩
  have framed := hist.map (Q := Framed.Step w e sig) fun _ _ _ _ _ hit => hit.1.1
  exact ⟨k,a,pre,lo0,ent,Framed.Step.path framed,lo,sel,kp,dk,x,run,mt⟩

-- The reply writes the saved return register and preserves filesystem metadata.
outside_cost Kernel.Proofs.TokenReply [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Save.follow,
  Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking =>
    Kernel.Proofs.PoolReturn.Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking
] in Kernel.Proofs.Direct.SlotModel.RandomRow.Replied.answerFramed

theorem answerMetadata (he : EnvValid c6iMetalLayout e)
    (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) 0)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (rp : Replied w e sig b j 0 ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (WithMetadata (Framed.Step w e sig)) 14 l c (fun l' d =>
      Pick w e sig b j n 0 ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
        Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external) :=
  Kernel.Proofs.TokenReply.Kernel.Proofs.Direct.SlotModel.RandomRow.Replied.answerFramed
    he p src chk call rp long value

end Kernel.Proofs.Direct.SlotModel.TokenRow
