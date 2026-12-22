import Kernel.Proofs.ProcessOutsideWaitFresh
import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.ProcessOutVectorFinish
import Kernel.Proofs.ProcessSwitchWaitRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open RunGuardCold.Fresh
open ScheduleProof.Wait (freshPlan freshPaired)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

theorem waitRow (enter : Enter) : Row (fun r => r = 24) := by
  intro w e sig b j i n ip t ent call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 24 at nr
  rcases enter ent call nr (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have visit : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      ent).backedVisit.forgetBacking
  have start := VisitWait.handler visit call pre src hist rd kc kp fresh hd mt
  obtain ⟨m,pos,plan⟩ := freshPlan start
  have cv := cov.mono (Nat.le_of_lt hl)
  rcases toPoint rfl cv (Nat.le_of_lt hl) plan.history.toPrefix
      (Preserves.of_step fun _ hit => metadata ((ScheduleProof.Wait.frame rd.world hit).2.1.mono
        fun _ hp => .inl (.inl hp))) with
    done | ⟨r,_,hi,after,path,len,⟨_,res⟩,cc⟩
  · exact .inl (before.trans done)
  have long : j+1+1 ≤ r := by omega
  have rootAt : c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b l).cpu.CR3 = some i := by
    rw [kp.root,src.selected.root,Kernel.Proofs.Direct.Schedule.active_slot]
  have pair := freshPaired b rd.world hm rootAt path
  have body := pair.map (Q := Tick w e sig b)
    fun _ _ _ _ _ hit => Or.inr (Or.inr ⟨hit.1.tick,hit.2⟩)
  have secure := path.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  have mx := SlotModel.SysTransition.ParkRich.mxcsr
    (pair.map (fun _ _ _ _ _ hit => hit.1))
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  by_cases bl : (view (traceWith e sig b r)).regs[0] = KernelObjects.Dispatch.kBlock
  · obtain ⟨r1,r2,r3,r4,r5,r6,yv,⟨z,done,shz⟩,rel,st⟩ := res
    have bd := waitBlockedDone start.world start.word done shz rel.regs bl
    have res' : SlotModel.HighCert.TrapResult (fun _ => False) w e (traceWith e sig b l)
        (fun y => BodyDone w (view (traceWith e sig b l)) y) (traceWith e sig b r) :=
      ⟨r1,r2,r3,r4,r5,r6,yv,bd,rel,st⟩
    have rp := finishOf ent.src call pre src hist rd kc kp dk fresh hd mt body secure mx res'
      (fun _ q => q) cc
    have raw : regRax (traceWith e sig b j).cpu = 24 := BitVec.eq_of_toNat_eq nr
    exact Park.cut (rp.blocked ent.here ent.src chk call (cost := 1) (by decide) long
      (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide) bl) long (Nat.le_of_lt hi) (before.trans after)
  have answer := savedReply (VisitWait.waitAnswer call.env ent.here ent.src chk call pre src hist
    rd kc kp dk fresh hd mt body secure mx res cc bl)
  rcases toPoint rfl (cov.mono (Nat.le_of_lt hi)) (Nat.le_of_lt hi) answer.toPrefix
      (Preserves.of_step fun _ hit => metadata (inodeTick hit).2.1) with
    partialCut | ⟨u,_,ut,tail,out⟩
  · exact .inl ((before.trans after).trans partialCut)
  exact .inr ⟨u,_,by omega,(Nat.le_of_lt ut),rfl,(before.trans after).trans tail,.answer out⟩

end Kernel.Proofs.Direct.ProcessOutside
