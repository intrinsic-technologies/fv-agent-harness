import Kernel.Proofs.AssemblyMatchedLanding
import Kernel.Proofs.AssemblyRxLive
import Kernel.Proofs.VisitTokenQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure MatchedFamily : Prop where
  exec : LiveQueueRow (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k) ExecStop
  tx : LiveQueueRow (fun r _ s k => r = 34 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem MatchedRow.fromLive {test : RowTest} {stop : RowPost}
    (head : MatchedRow test stop) (tail : LiveQueueTail stop)
    {i n ip} (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (ok : test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) :=
  head.arrive tail
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry)
    call ok (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry)

theorem MatchedFamily.call (f : MatchedFamily) {i : Fin 16} {n : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b k i) (call : IssuedCall w e sig b k i n ip) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have answer : LiveQueueTail AnswerStop := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueTail.answer
  have blocking : LiveQueueTail MayPark := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueTail.blocking answer
  have exec : LiveQueueTail ExecStop := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueTail.exec answer
  have exitTail : LiveQueueTail ExitStop := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueTail.exit
  rcases syscallRanges (regRax (traceWith e sig b k).cpu).toNat with
    r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  · rcases Nat.eq_zero_or_pos (regRax (traceWith e sig b k).cpu).toNat with zero | pos
    · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 0) (stop := MayPark)
        (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.readQueue ent req ok q).matched) blocking entry call zero
    exact MatchedRow.fromLive (test := fun r _ _ _ => r = 1) (stop := MayPark)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.writeQueue ent req ok q).matched) blocking entry call (by omega)
  · rcases r with rd | wr | poll
    · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 2) (stop := MayPark)
        (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit.readvQueue ent req ok q).matched) blocking entry call rd
    · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 3) (stop := MayPark)
        (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit.writevQueue ent req ok q).matched) blocking entry call wr
    exact MatchedRow.fromLive (test := fun r _ _ _ => r = 30) (stop := MayPark)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.pollQueue ent req ok q).matched) blocking entry call poll
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 4 ∨ 7 ≤ r ∧ r ≤ 11) (stop := AnswerStop)
      (fun ent req ok q =>
        ((LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.queueFilesOfOpen
          LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.openQueue) ent req ok q).matched) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 5 ∨ r = 6) (stop := AnswerStop)
      (fun ent req ok q => ok.elim
        (fun nr => (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.closeQueue ent req nr q).matched)
        (fun nr => (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.seekQueue ent req nr q).matched)) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => 12 ≤ r ∧ r ≤ 15) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.queuePaths ent req ok q).matched) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 16 ∨ r = 17) (stop := AnswerStop)
      (fun ent req ok q => ok.elim
        (fun nr => (LiveReplay.Checked.Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitChdir.chdirQueue ent req nr q).matched)
        (fun nr => (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.getcwdQueue ent req nr q).matched)) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => 18 ≤ r ∧ r ≤ 20) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.memoryQueueRow ent req ok q).matched) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 21) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.SysArch.archQueue ent req ok q).matched) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 22) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.forkQueue ent req ok q).matched) answer entry call r
  · by_cases closed : ExecClosed i (traceWith e sig b) k
    · exact MatchedRow.fromLive (test := fun r i s k => r = 23 ∧ ExecClosed i s k) (stop := AnswerStop)
        (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.execDeniedQueue ent req ok q).matched) answer entry call ⟨r,closed⟩
    exact MatchedRow.fromLive (test := fun r i s k => r = 23 ∧ ¬ ExecClosed i s k) (stop := ExecStop)
      (fun ent req ok q =>
        (f.exec ent req ok q).matched) exec entry call ⟨r,closed⟩
  · have which : (regRax (traceWith e sig b k).cpu).toNat = 24 ∨
        (regRax (traceWith e sig b k).cpu).toNat = 25 ∨
        (regRax (traceWith e sig b k).cpu).toNat = 26 := by omega
    rcases which with wait | leave | kill
    · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 24) (stop := MayPark)
        (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.waitQueue ent req ok q).matched) blocking entry call wait
    · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 25) (stop := ExitStop)
        (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.exitQueue ent req ok q).matched) exitTail entry call leave
    exact MatchedRow.fromLive (test := fun r _ _ _ => r = 26) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.ProcessKill.killQueueAll ent req ok q).matched) answer entry call kill
  · exact MatchedRow.fromLive (test := fun r _ _ _ => 27 ≤ r ∧ r ≤ 29) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.descriptorsQueue ent req ok q).matched) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 31) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.getpidQueue ent req ok q).matched) answer entry call r
  · exact MatchedRow.fromLive (test := fun r _ _ _ => r = 32 ∨ r = 33) (stop := AnswerStop)
      (fun ent req ok q => ok.elim
        (fun nr => (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.ClockRow.clockQueue ent req nr q).matched)
        (fun nr => (LiveReplay.Checked.Kernel.Proofs.Direct.SlotModel.RandomRow.randomQueue ent req nr q).matched)) answer entry call r
  · by_cases service : Transport.service KernelLinkMap.pinned (traceWith e sig b) k
    · rcases r with net | token
      · exact MatchedRow.fromLive (test := fun r _ s k => (r = 34 ∨ r = 35) ∧ Transport.service KernelLinkMap.pinned s k) (stop := AnswerStop)
          (fun ent req ok q => ok.1.elim
            (fun nr => (f.tx ent req ⟨nr,ok.2⟩ q).matched)
            (fun nr => rxLive ent req ⟨nr,ok.2⟩ q)) answer entry call ⟨net,service⟩
      exact MatchedRow.fromLive
        (test := fun r _ s k => r = 36 ∧ Transport.service KernelLinkMap.pinned s k)
        (stop := AnswerStop) (fun ent req ok q => (SlotModel.TokenRow.tokenLive ent req ok q).matched)
        answer entry call ⟨token,service⟩
    exact MatchedRow.fromLive (test := fun r _ s k => Refused r s k) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal.refusedQueue ent req ok q).matched) answer entry call (.inr ⟨r,service⟩)
  · exact MatchedRow.fromLive (test := fun r _ s k => Refused r s k) (stop := AnswerStop)
      (fun ent req ok q =>
        (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal.refusedQueue ent req ok q).matched) answer entry call (.inl r)

theorem matchedFault {v : Fin 16}
    (ent : PhysicalEntry LiveQueueVisits w e sig b k v)
    (trap : UserRun.AtTrap w sig (k+1) v (traceWith e sig b (k+1))) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      Arrived w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1)) := by
  have start := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry ent
  exact (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.finishScanQueue
    (fun h => start.backedVisit.forgetBacking.cut h)
    (LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.userFaultQueueTrap start trap
      (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue ent))).matched

theorem MatchedFamily.work (f : MatchedFamily) : MatchedWork liveQueuePoll LiveQueueVisits where
  initial := LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.queueVisitsStart.initial
  user := LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.queueVisitsStart.user
  iret := LiveReplay.Checked.Kernel.Proofs.Direct.RunGuardCold.queueVisitsStart.iret
  fault := fun ent trap => MatchedPlan.queueLanding ent.here.covered (matchedFault ent trap)
  call := fun ent call => MatchedPlan.queueLanding ent.here.covered (f.call ent call)
  idle := by
    intro w e sig b k hb cov priv pc poll bal clock pid held prev
    obtain ⟨n,pos,path⟩ := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.queueIdle
      hb cov priv pc poll bal clock pid held prev
    exact ⟨n,pos,path.map (fun _ _ _ _ _ tick => tick.matched)⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
