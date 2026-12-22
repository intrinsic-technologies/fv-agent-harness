import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutsideVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (HistKeptF FilterBytes)
open RunGuardCold.Fresh (RepliedW WidePick FreshKeepW)
open NetRun.DenialVisit (Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem wideReply (answer :
    ∀ {w e sig b j i n ip l c cost}, EnvValid c6iMetalLayout e →
      Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)) →
      Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
      UserRun.Checked w e sig b j (traceWith e sig b j) i →
      IssuedCall w e sig b j i n ip → RepliedW w e sig b j i ip l c →
      j+1+cost ≤ l → (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock →
      Resume.PlanCost e sig (fun k x y obs => Leaf HistKeptF w e sig k x y obs ∧
        Frame FsRun.TableBytes x.cpu.external y.cpu.external ∧
        Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) 14 l c (fun m d =>
        (WidePick w e sig b j n i ip (view c).regs[0] cost m d ∧ Assembly.Slice.UserResources w d) ∧
          SlotModel.Ready w e d ∧
          Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external ∧
          ProcessRun.field d i ProcessRun.lm.procStateOff = 1 ∧
          Frame FilterBytes c.cpu.external d.cpu.external)) : WideReply := by
  intro w e sig b j i n ip l t ent call rp nb long le keep
  have cov : CoveredPrefix e sig b l := by
    obtain ⟨k,a,_,src,body,_⟩ := rp.route
    exact (body.traced src.state src.covered).1
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan := answer (cost := 1) call.env ent.here ent.src chk call rp long nb
  rcases toPoint rfl cov le plan.toPrefix
      (Preserves.of_step fun _ step => metadata (step.2.1.mono fun _ hp => .inl hp)) with
    done | ⟨m,lo,hi,mid,⟨pick,res⟩,_⟩
  · exact .inl (keep.trans done)
  exact .inr ⟨m,_,by omega,(Nat.le_of_lt hi),rfl,keep.trans mid,
    .answer ⟨_,pick.ready (by decide) res⟩⟩

end Kernel.Proofs.Direct.ProcessOutside
