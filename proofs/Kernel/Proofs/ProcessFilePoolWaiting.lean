import Kernel.Proofs.ProcessFilePoolFresh
import Kernel.Proofs.ProcessOutsidePollRow
import Kernel.Proofs.ProcessOutsideWaitFresh
import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.ProcessSwitchWaitRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open ProcessOutside.ScheduleProof
open RunGuardCold.Fresh (finishOf BodyDone waitBlockedDone)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

theorem pollRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    Row (fun r => r = 30) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o inode held
  obtain ⟨l,jl,le,head,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 30) ent call nr (by decide) part
  have cv := cov.mono le
  have nz := (ProcessBoundary.family.work.physical.cut ent.here.boot cv
    ⟨j,Nat.le_of_lt jl,ent.src.user.cpu.ready.slot.user.cpl⟩).2.1.1.1.calibrated.nonzero
  have start := Poll.prepareAtRate ent.src call rd.world nz hm pre src hist rd kc kp fresh hd mt
  obtain ⟨_,plan⟩ := Poll.freshBody (sig := sig) (l := l) b call.env rd.world start
  obtain ⟨r,c,path,hi,_,len,stage⟩ := KeyHandoff.before_user plan.history.toPrefix
    rfl cv (fun hit => hit.2.1) le part.user
  obtain ⟨_,actual,ticks⟩ := path.traced rfl cv
  subst c
  have kept : Keeps (traceWith e sig b) l r := keepsOfFrames fun k lo high =>
    (ticks k lo high).2.2.1.mono fun _ hp => .inl (tableBytes hp)
  have rp := RunGuardCold.Fresh.VisitPoll.replyOf ent.src call pre src hist rd kc kp dk
    fresh hd mt (path.map (fun _ _ _ _ _ hit => hit.1)) stage
  have ne : l ≠ r := by
    intro eq
    have first := start.args.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have raw : regRax (traceWith e sig b j).cpu = 30 := BitVec.eq_of_toNat_eq nr
  have tail : Keeps (traceWith e sig b) r t := wideResponse occ schedule ent call rp
    (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi cov part
  exact head.trans (kept.trans tail (by omega)) jl held

theorem waitRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    Row (fun r => r = 24) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o inode held
  obtain ⟨l,jl,le,head,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 24) ent call nr (by decide) part
  have visit : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      ent).backedVisit.forgetBacking
  have start := RunGuardCold.Fresh.VisitWait.handler visit call pre src hist rd kc kp fresh hd mt
  obtain ⟨m,pos,plan⟩ := Wait.freshPlan start
  have cv := cov.mono le
  obtain ⟨r,c,path,hi,_,len,⟨_,res⟩,cc⟩ := KeyHandoff.before_user plan.history.toPrefix
    rfl cv (fun hit => (Wait.frame rd.world hit).1) le part.user
  obtain ⟨_,actual,ticks⟩ := path.traced rfl cv
  subst c
  have kept : Keeps (traceWith e sig b) l r := keepsOfFrames fun k lo high =>
    (Wait.frame rd.world (ticks k lo high)).2.1.mono fun _ hp => .inl (tableBytes hp)
  refine head.trans (kept.trans ?_ (by omega)) jl held
  intro f desc node current
  have rootAt : c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b l).cpu.CR3 = some i := by
    rw [kp.root,src.selected.root,Kernel.Proofs.Direct.Schedule.active_slot]
  have pair := Wait.freshPaired b rd.world hm rootAt path
  have body := pair.map (Q := RunGuardCold.Fresh.Tick w e sig b)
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
    exact retryResponse occ schedule ent call rp
      (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi cov part current
  have answer := ProcessOutside.savedReply (RunGuardCold.Fresh.VisitWait.waitAnswer call.env
    ent.here ent.src chk call pre src hist rd kc kp dk fresh hd mt body secure mx res cc bl)
  obtain ⟨u,d,reply,bound,_,duration,out⟩ := KeyHandoff.before_user answer.history.toPrefix
    rfl (cov.mono hi) (fun hit => hit.1) hi part.user
  obtain ⟨_,atD,edges⟩ := reply.traced rfl (cov.mono hi)
  have keepReply : Keeps (traceWith e sig b) r u := keepsOfFrames fun k lo high =>
    (edges k lo high).2.1.mono fun _ hp => tableBytes hp
  exact keepReply.trans (fromScheduled occ schedule ent (.answer out) atD cov (by omega) bound
    (fun a lo high => part.quiet a (by omega) high) part.user
    (fun a lo high => part.live a (by omega) high)) (by omega) current

end Kernel.Proofs.Direct.ProcessFilePool
