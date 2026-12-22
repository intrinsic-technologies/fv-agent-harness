import Kernel.Proofs.ProcessOutsideCwdBody
import Kernel.Proofs.ProcessOutsideCwdReply
import Kernel.Proofs.ProcessOutVectorFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem chdirRow (enter : Enter) (reply : WideReply) (resolve : ResolvePrefix) :
    Row (fun r => r = 16) := by
  intro w e sig b j i n ip t physical call num cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 16 at num
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · have nr : regRax (traceWith e sig b j).cpu = 16 :=
      BitVec.eq_of_toNat_eq (by rw [num]; rfl)
    exact ofFilePlan physical lt (answerPlan (r := 0xfffffffffffffff3)
      (cost := 162 + ((9 + 10) + (2 + (4 + 14)))) physical call (by decide)
      (fun o => Cwd.Change.closed o nr cap))
  rcases enter physical call num (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry physical.src src fresh hd mt cap
  obtain ⟨_,plan⟩ := Cwd.Change.body resolve physical.src call pre src hist fresh hd mt
    allowed rd kc hm
  rcases toPoint rfl (cov.mono (Nat.le_of_lt hl)) (Nat.le_of_lt hl) plan.toPrefix
      (Preserves.of_step fun _ hit => hit) with
    done | ⟨r,lo,hi,after,out,nb⟩
  · exact .inl (before.trans done)
  have last : (view (traceWith e sig b r)).pc = 0x200cae := out.elim (·.pc) (·.pc)
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x204d20 := mt.pc.trans hd.pc
    rw [eq,last] at first
    contradiction
  have long : j+1+1 ≤ r := by omega
  rcases out with ordinary | changed
  · have rp := finishAt physical.src call pre src hist rd kp dk fresh hd mt ordinary
    exact reply physical call (widenWrite physical call rp) nb long (Nat.le_of_lt hi)
      (before.trans after)
  have rp := finishAtCwd physical.src call pre src hist rd kp dk fresh hd mt changed
  have chk := (physical.log.user physical.src.user.cpu.ready.slot.user.cpl).1
  have ans :=
    Kernel.Proofs.OutsideCwdReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd
      (cost := 1) call.env physical.here physical.src chk call rp long nb
  rcases toPoint rfl (cov.mono (Nat.le_of_lt hi)) (Nat.le_of_lt hi) ans.toPrefix
      (Preserves.of_step fun _ hit =>
        metadata (hit.1.1.frame.mono fun _ hp => .inl (.inr hp))) with
    done | ⟨m,lower,upper,part,pick,res,_⟩
  · exact .inl ((before.trans after).trans done)
  exact .inr ⟨m,_,by omega,Nat.le_of_lt upper,rfl,(before.trans after).trans part,
    .answer ⟨_,pick.ready (by decide) res⟩⟩

end Kernel.Proofs.Direct.ProcessOutside
