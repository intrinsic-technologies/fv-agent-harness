import Kernel.Proofs.ProcessOutsideFcntlStores
import Kernel.Proofs.ProcessOutsidePlan

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.OutsideFlags [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes => Kernel.Proofs.Direct.ProcessOutside.Flags.Extra,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Flags.Region,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input => Kernel.Proofs.Direct.ProcessOutside.Flags.input,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.roles => Kernel.Proofs.Direct.ProcessOutside.Flags.roles,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Prefix =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.Entry,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read => Kernel.Proofs.Direct.ProcessOutside.Flags.Read,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read.mk =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.Read.mk,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read.site =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.Read.site,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read.quiet =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.Read.quiet,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.avoidWord =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.avoidWord,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.avoidFlag =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.avoidFlag,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.avoidCount =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.avoidCount,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.avoidPush =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.avoidPush,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.replyLeaf =>
    Kernel.Proofs.Direct.ProcessOutside.Flags.answer
] in Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody.bodyPlanKeep

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem fcntlRow (route : Route) : Row (fun r => r = 29) := by
  intro w e sig b j i n ip t ent call nr _ lt
  change (regRax (traceWith e sig b j).cpu).toNat = 29 at nr
  have raw : regRax (traceWith e sig b j).cpu = 29 := BitVec.eq_of_toNat_eq nr
  let kept : Check := fun _ a c _ => Frame FsRun.Metadata a.cpu.external c.cpu.external
  refine fromPlan (P := kept) (R := Assembly.Slice.AnswerStop w e sig b j i)
    ent lt ?_ (Preserves.of_step fun _ h => metadata h) (fun _ done => .answer done)
  apply ((route call nr (by decide)).map (Q := kept) (fun _ _ _ _ _ h => h.2)).bind
  rintro l d ⟨k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.OutsideFlags.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody.bodyPlanKeep
      call ent.src pre src hist sel kp dk fresh hd mt raw
  apply (plan.toPrefix.map (Q := kept) (fun _ _ _ _ _ hit => by
    rcases hit with first | ⟨_,leaf⟩
    · exact first.2
    exact leaf.1.1.1.frame.mono fun _ hp => .inr (.inr hp))).weaken
  rintro m c ⟨⟨r,post,res,_,_⟩,_⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m c :=
    ⟨ent.here,ent.src,chk,call,post⟩
  exact ⟨r,pick.ready (by decide) res⟩

end Kernel.Proofs.Direct.ProcessOutside
