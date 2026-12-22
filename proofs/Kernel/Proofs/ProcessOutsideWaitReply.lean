import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.ProcessOutsideEnter
import Kernel.Proofs.VisitWaitFreshAnswer

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (Widen LeafCert)
open RunGuardCold.Fresh.VisitWait (ReplyCost ReplyPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem replyLeaf {n : Nat} {x : View} {Q : View → Prop} (proof : Save.Safe.Proof n x Q) :
    LeafCert Keep n x Q := by
  have sub : ∀ p, Widen Keep p → Save.Protected p := by
    rintro p ((hist|metaBytes)|extra)
    · exact .inl (.inl (.inl hist))
    · exact .inr metaBytes
    left
    rcases SlotModel.SysTransition.Driver.Framed.fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

theorem savedReply [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {l : Nat} {R : Resume.Post}
    (p : ReplyCost e sig w b 14 l a R) :
    Resume.PlanCost e sig FileTick 14 l a R := by
  obtain ⟨i,_,env,rep,top,run,nb,rd,kc,post⟩ := p
  have cert := replyLeaf (Reject.Safe.Reply.nonblocking rep top run nb)
  have path := Registry.PC.Avoid.followOther (i := l) (sig := sig) (Widen.input Keep.input)
    (SlotModel.kernelHandler env) rd kc cert (.refl _)
  apply (path.history.map (Q := FileTick) (fun _ _ _ _ _ hit =>
    ⟨hit.1.1.kernel.priv.1,
      hit.1.1.frame.mono fun _ hp => .inl ((tableSplit hp).elim Or.inr fun f => .inl (.inr f)),
      (SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono fun _ hp =>
        ProcessFiles.poolOutside rd.world hp⟩)).weaken
  rintro t c ⟨history,lo,rd',kc',kp,dk,_,z,⟨atS,tram⟩,mt⟩
  exact post ⟨history.map (fun _ _ _ _ _ hit => leafHistory hit),lo,rd',kc',kp,dk,z,atS,tram,mt⟩

end Kernel.Proofs.Direct.ProcessOutside
