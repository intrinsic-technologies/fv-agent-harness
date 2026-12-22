import Kernel.Proofs.ProcessFileBytesIO
import Kernel.Proofs.ProcessFileBytesPlans
import Kernel.Proofs.ProcessOutsidePollRow
import Kernel.Proofs.ProcessFilePoolAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessOutside.ScheduleProof.Poll (prepareAtRate freshBody)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem pollRow (history : UserScans) (schedule : ScanBound) :
    NonWriteRow (fun r => r = 30) := by
  intro w e sig b j i n ip l ent call num cov adj
  obtain ⟨k,a,_,le,arrived,lo,actual,front⟩ := KeyHandoff.before_user
    (issuedArrival (num := 30) ent call num (by decide)) rfl call.covered
    (fun hit => hit.2.1) adj.order adj.later
  subst a
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  have cv := cov.mono le
  have nz := (ProcessBoundary.family.work.physical.cut ent.here.boot cv
    ⟨j,Nat.le_of_lt lo,ent.src.user.cpu.ready.slot.user.cpl⟩).2.1.1.1.calibrated.nonzero
  have start := prepareAtRate ent.src call rd.world nz hm pre src hist rd kc kp fresh hd mt
  obtain ⟨cost,plan⟩ := freshBody (sig := sig) (l := k) b call.env rd.world start
  obtain ⟨r,c,long,hi,keep,path,stage⟩ :=
    Preserves.callback plan rfl cv le adj.later fun hit =>
      ⟨hit.2.1,hit.2.2.1.mono fun _ hp => .inl (.inl hp),hit.2.2.2⟩
  have atR := (path.traced rfl cv).2.1
  subst c
  have rp := RunGuardCold.Fresh.VisitPoll.replyOf ent.src call pre src hist rd kc kp dk fresh hd mt
    (path.map (fun _ _ _ _ _ hit => hit.1)) stage
  have ne : k ≠ r := by
    intro eq
    have first := start.args.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have ax : regRax (traceWith e sig b j).cpu = 30 := BitVec.eq_of_toNat_eq num
  have tail := afterIO ProcessFilePool.wideAnswer history schedule ent call rp
    (by rw [ax]; unfold Assembly.Slice.RetryNumber; decide)
    (fun h => False.elim ((by decide : 30 ∉ ([1,3] : List Nat)) (num ▸ h)))
    (by omega) cov adj hi
  have first : Throughout (traceWith e sig b) (j+1) k :=
    fun p jp pk => front p (Nat.le_of_lt jp) pk
  exact ((first.preserves lo).trans keep (by omega) (entryInvariant ent)).2.trans tail hi

end Kernel.Proofs.Direct.ProcessFileBytes
