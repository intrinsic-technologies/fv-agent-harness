import Kernel.Proofs.ProcessFileBytesWaitReply
import Kernel.Proofs.ProcessFileBytesIssued
import Kernel.Proofs.ProcessFileBytesPlans
import Kernel.Proofs.ProcessOutsideWaitRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open RunGuardCold.Fresh
open ProcessOutside.ScheduleProof.Wait (freshPlan freshPaired)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

theorem waitRow (history : UserScans) (schedule : ScanBound) :
    NonWriteRow (fun r => r = 24) := by
  intro w e sig b j i n ip l ent call num cov adj
  obtain ⟨k,h,_,le,arrived,lo,actual,front⟩ := KeyHandoff.before_user
    (issuedArrival (num := 24) ent call num (by decide)) rfl call.covered
    (fun hit => hit.2.1) adj.order adj.later
  subst h
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  have visit : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      ent).backedVisit.forgetBacking
  have start := VisitWait.handler visit call pre src hist rd kc kp fresh hd mt
  obtain ⟨m,pos,plan⟩ := freshPlan start
  obtain ⟨r,c,long,hi,keep,path,⟨_,res⟩,cc⟩ :=
    Preserves.callback plan rfl (cov.mono le) le adj.later fun hit =>
      let fr := ProcessOutside.ScheduleProof.Wait.frame rd.world hit
      ⟨fr.1,fr.2.1.mono fun _ hp => .inl (.inl hp),fr.2.2⟩
  have atR := (path.traced rfl (cov.mono le)).2.1
  subst c
  have first : Throughout (traceWith e sig b) (j+1) k :=
    fun p jp pk => front p (Nat.le_of_lt jp) pk
  refine ((first.preserves lo).trans keep (by omega) (entryInvariant ent)).2.trans ?_ hi
  have rootAt : c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b k).cpu.CR3 = some i := by
    rw [kp.root,src.selected.root,Kernel.Proofs.Direct.Schedule.active_slot]
  have pair := freshPaired b rd.world hm rootAt path
  have body := pair.map (Q := Tick w e sig b)
    fun _ _ _ _ _ hit => Or.inr (Or.inr ⟨hit.1.tick,hit.2⟩)
  have secure := path.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  have mx := SlotModel.SysTransition.ParkRich.mxcsr (pair.map fun _ _ _ _ _ hit => hit.1)
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  by_cases block : (view (traceWith e sig b r)).regs[0] = KernelObjects.Dispatch.kBlock
  · obtain ⟨r1,r2,r3,r4,r5,r6,yv,⟨z,done,shz⟩,rel,st⟩ := res
    have bd := waitBlockedDone start.world start.word done shz rel.regs block
    have res' : SlotModel.HighCert.TrapResult (fun _ => False) w e (traceWith e sig b k)
        (fun y => BodyDone w (view (traceWith e sig b k)) y) (traceWith e sig b r) :=
      ⟨r1,r2,r3,r4,r5,r6,yv,bd,rel,st⟩
    have rp := finishOf ent.src call pre src hist rd kc kp dk fresh hd mt body secure mx res'
      (fun _ q => q) cc
    have ax : regRax (traceWith e sig b j).cpu = 24 := BitVec.eq_of_toNat_eq num
    have park := rp.blocked ent.here ent.src chk call (cost := 1) (by decide) (by omega)
      (by rw [ax]; unfold Assembly.Slice.RetryNumber; decide) block
    exact afterPark history schedule ent call (ProcessOutside.widenWrite ent call rp) park
      (fun h => False.elim ((by decide : 24 ∉ ([1,3] : List Nat)) (num ▸ h)))
      (by omega) cov adj hi
  have answer := VisitWait.waitAnswer call.env ent.here ent.src chk call pre src hist
    rd kc kp dk fresh hd mt body secure mx res cc block
  obtain ⟨saved,stride⟩ := ProcessSwitch.waitStored call src fresh hd mt res
  have before : Frame (FreshKeep i) (traceWith e sig b j).cpu.external
      (traceWith e sig b k).cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans
      ((toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  exact afterWait history schedule ent before res saved stride answer (by omega) hi cov adj

end Kernel.Proofs.Direct.ProcessFileBytes
