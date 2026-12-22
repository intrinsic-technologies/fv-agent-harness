import Kernel.Proofs.ProcessFileBytesForkPool
import Kernel.Proofs.ProcessFileBytesForkReturn
import Kernel.Proofs.FamilyForkNoMemFacts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Proofs.OutsideForkChosen.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (forkChosenLocal)
open Kernel.Proofs.OutsideForkSuccess.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (forkSuccessQueue)
open SlotModel.SysTransition (OutsideFork ForkNM SuccNM)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false

theorem forkRow (history : UserScans) (schedule : ScanBound) : NonWriteRow (fun r => r = 22) := by
  intro w e sig b k i n ip t ent call acc cov adj
  have nr : regRax (traceWith e sig b k).cpu = 22 := BitVec.eq_of_toNat_eq acc
  by_cases closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0
  · exact filePlan (resumeAnswer history schedule) ent cov adj (ProcessOutside.answerWithPeers (r := 0xffffffffffffffff) (cost := 201) ent call
      (by decide) fun src => ProcessOutside.Fork.Route.forkDeniedAnswer src nr closed)
  by_cases full : SlotModel.ProcessRun.pidFull (traceWith e sig b k).cpu.external
  · exact filePlan (resumeAnswer history schedule) ent cov adj (ProcessOutside.Fork.fullWithPeers ent call nr closed full)
  have bound : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      ent.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have next := ent.pid.bound
    unfold Direct.LoaderBoundary.PidBound at next ⊢
    rw [same] at next
    exact next
  have hw := ent.here.boot.1
  obtain ⟨_,_,scan⟩ := forkChosenLocal ent.here ent.src ent.log call nr closed full bound
  have guarded := Resume.PlanCost.map scan (Q := Fork.Tick) fun _ _ _ _ edge hit =>
    Fork.combine edge hit.2 (Fork.runPool hw hit.1)
      (NetRun.DenialVisit.ForkRunL.checked call.env hw edge hit.1).2.priv
  obtain ⟨l,f,lo,hi,path,actual,out⟩ :=
    ProcessSwitch.byUser guarded (fun h => h.1) rfl ent.here.covered adj.order adj.later
  have head := (path.traced rfl ent.here.covered).2.2
  have kept : Protected (traceWith e sig b) (k+1) l :=
    fun u _ r kr rl => (head r kr rl).2 u
  rcases out with ⟨ready,_,fr⟩ | ⟨ready,_,fr⟩ | hand
  · exact fromAnswer (resumeAnswer history schedule) ent cov adj (by omega) hi actual
      ⟨⟨_,ready⟩,fun _ ne => (OutsideFork.held fr ne).mono fun _ hp => hp.held⟩ kept
  · exact fromAnswer (resumeAnswer history schedule) ent cov adj (by omega) hi actual
      ⟨⟨_,ready⟩,fun _ ne => (ForkNM.held fr ne).mono fun _ hp => hp.held⟩ kept
  have dormant := ent.prior.2.1.1.1.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨c,_,_,_,_,_,finish⟩ := forkSuccessQueue ent.here ent.src ent.log call dormant hand
  have copy := Resume.PlanCost.map finish (Q := Fork.Tick) fun _ _ _ _ edge hit =>
    Fork.combine edge hit.2 (Fork.successPool hw hit.1) hit.1.cpu.priv
  obtain ⟨q,d,after,le,body,state,ready,_,_,⟨_,live⟩,fr⟩ :=
    ProcessSwitch.byUser copy (fun h => h.1) actual (cov.mono hi) hi adj.later
  have tail := (body.traced actual (cov.mono hi)).2.2
  have all : Protected (traceWith e sig b) (k+1) q := by
    intro u _ r kr rq
    rcases Nat.lt_or_ge r l with rl | lr
    · exact (head r kr rl).2 u
    exact (tail r lr rq).2 u
  refine (all.backward (entryInvariant ent)).trans
    (resumeBlocked history schedule ent ⟨_,ready⟩ state cov (by omega) le adj ?_) le
  intro v ne wait
  have child := Fork.childRunnable ready live
  have nc : v ≠ c := by
    rintro rfl
    exact absurd (child.symm.trans wait.1) (by decide)
  exact (SuccNM.survivor fr ne nc).mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp

end Kernel.Proofs.Direct.ProcessFileBytes
