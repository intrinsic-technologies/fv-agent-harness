import Kernel.Proofs.RestartFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch hiding Frames Restart
open SlotModel.Schedule (stateWord RoundEntry)
open SlotModel.FaultDispatch (RestorePoint)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

namespace Restart
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l m t : Nat} {i : Fin 16} {ret : Addr}

def RescanBeforeUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (t : Nat) : Prop :=
  ∃ d y, k < d ∧ d < t ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
    RoundEntry 0x2071d0 (view y) ∧ Frames x y

theorem RescanBeforeUser.earlier (h : RescanBeforeUser w e sig b l y t) (le : k ≤ l) (fr : AllFrames x y) :
    RescanBeforeUser w e sig b k x t := by
  obtain ⟨d,c,lo,hi,scan,start,kept⟩ := h
  exact ⟨d,c,Nat.lt_of_le_of_lt le lo,hi,scan,start,kept.prepend fr⟩

private theorem kernelBeforeUser (reads : RejectionReads)
    (p : ParkLanding w e sig b i ret k x) (bad : InvalidReply i x)
    (le : k ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    RescanBeforeUser w e sig b k x t := by
  have answer := p.saved bad.1
  obtain ⟨cost,pos,plan⟩ := answer.reclaimOccupied p.resources bad.2
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨d,c,lo,hi,_,_,out⟩ := beforeUser plan (fun h => h.1.kernelEnd)
    atX cov p.selected.ready.core.priv le user
  exact ⟨d,c,by omega,hi,reclaimedScan answer out,out.pick.start,rejectedFrames reads out.pick⟩

private theorem trapBeforeUser (reads : RejectionReads)
    (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external i = 1) (bad : InvalidReply i x)
    (le : k ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    RescanBeforeUser w e sig b k x t := by
  have loaded := p.reached.loaded
  have plan := loaded.richBadReturnPhys (l := k) (sig := sig) h.boot.2.1 allowed p.word
    bad.1.mode bad.2
  obtain ⟨r,g,_,upper,steps,act,path,bound,gctx,root,keep,data,out⟩ :=
    beforeUser plan (fun step => richEnd step) p.actual p.covered loaded.ctx.ready.core.priv le user
  have tf := RunGuardCold.RestorePoint.failure p h run (path.map fun _ _ _ _ _ s => s.1)
    bound gctx root keep data out
  obtain ⟨n,_,reap⟩ := tf.roundOccupied
  obtain ⟨d,c,_,hi,_,_,q,y,done,_,scan,_⟩ :=
    beforeUser reap (fun step => step.1.kernelEnd) act (steps.traced p.actual p.covered).1
      gctx.ready.core.priv (Nat.le_of_lt upper) user
  obtain ⟨_,_,_,_,sweep,_,lo,_,_,endTime,_⟩ := done.history
  obtain ⟨_,_,_,rel,_,_,_,_,clean⟩ := sweep.history
  exact ⟨q,y,by omega,by omega,tf.scan done,done.entry,trapFrames reads tf done⟩

def BlockedFrames (x y : PlatformState) : Prop :=
  ∀ v, stateWord y.cpu.external v = 2 →
    Frame (IssueBytes v) x.cpu.external y.cpu.external ∧
    Frame (UserState.Reads v) x.cpu.external y.cpu.external

theorem arrived (boot : Booted pin w e b)
    (cov : Execution.CoveredPrefix e sig b t)
    (inside : ∀ r, k ≤ r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3)
    (le : k ≤ l) (fr : AllFrames x y) (hit : PeerArrival w e sig b i l y t) :
    BlockedFrames x (traceWith e sig b t) := by
  obtain ⟨d,c,lo,hi,act,cpu,kept,reads⟩ := hit
  have eq : d = t := (Nat.eq_or_lt_of_le hi).resolve_right fun lt =>
    inside d (by omega) lt (by rw [act]; exact cpu.ready.slot.user.cpl)
  subst d
  have sim := ProcessBoundary.replay (sig := sig) boot
  have spec : ProcessView.User (Execution.traceWith e sig b) t i := by
    unfold ProcessView.User
    rw [sim.state cov,act]
    exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
  have runnable := (ProcessBoundary.visit boot cov spec).2.user.runnable
  have run : stateWord (traceWith e sig b t).cpu.external i = 1 :=
    (ProcessRun.field_load _ i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec runnable)
  rw [act] at run ⊢
  intro v blocked
  have ne : v ≠ i := by
    intro same
    subst v
    exact absurd (blocked.symm.trans run) (by decide)
  exact ⟨(fr v).1.trans ((kept v ne).held.mono fun _ hp => IssueBytes.held hp),
    (fr v).2.trans (reads v)⟩

theorem byUserSelection {u : Option (Fin 16)} (reads : RejectionReads)
    (p : ParkFacts w e sig b u ret false k x)
    (pick : ParkChoice i ret (view x)) (run : stateWord x.cpu.external i = 1)
    (le : k ≤ t) (inside : ∀ r, k ≤ r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3)
    (cov : Execution.CoveredPrefix e sig b t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    RescanBeforeUser w e sig b k x t ∨ BlockedFrames x (traceWith e sig b t) := by
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,d,c,lo,hi,path,inst⟩ :=
      installByUser p kernel (allowed.imp_right And.right) pick run le user
    have fr := AllFrames.installed inst path
    rcases peerLanding inst.landing (Nat.le_of_lt hi) user with hit | bad
    · exact .inr (arrived p.boot cov inside (Nat.le_of_lt lo) fr hit)
    exact .inl ((kernelBeforeUser reads inst.landing bad (Nat.le_of_lt hi) user).earlier
      (Nat.le_of_lt lo) fr)
  obtain ⟨q,z,d,c,lo,bound,hi,scan,word,point,kept⟩ :=
    trapInstallByUser p allowed ctx pick run le user
  have fr := AllFrames.preserved kept
  have peer := (trapPreserved p.boot.1 point).peer i
  have status := (scan.runnablePeer word).2.frame peer
  have current : stateWord c.cpu.external i = 1 := peer.state.trans word
  rcases peerTrapLanding point scan allowed current status (Nat.le_of_lt hi) user with hit | bad
  · exact .inr (arrived p.boot cov inside (by omega) fr hit)
  exact .inl ((trapBeforeUser reads point scan allowed word bad (Nat.le_of_lt hi) user).earlier
    (by omega) fr)
end Restart

theorem restartByUserOf (release : Restart.ReleaseCounts) (reads : Restart.RejectionReads) :
    RestartByUser := by
  intro w e sig b u ret l x i t facts pick run le inside cov user
  have covered : Execution.CoveredPrefix e sig b t :=
    (ProcessBoundary.replay (sig := sig) facts.boot).covered.mpr cov
  by_cases quiet : Restart.Quiet (Execution.traceWith e sig b) l t
  · rcases Restart.byUserSelection reads facts pick run le inside covered user with
      ⟨d,y,lo,hi,scan,entry,fr⟩ | blocked
    · exact .inl ⟨d,y,lo,hi,scan,entry,fr,quiet.shorten (Nat.le_of_lt hi)⟩
    exact .inr ⟨quiet,blocked⟩
  obtain ⟨r,lo,lt,a,p,wr,xs,first,hit⟩ := Restart.earlierHit quiet
  have earlier : Inside e sig b l r :=
    ⟨lo,fun j lower upper => inside j lower (Nat.lt_of_le_of_lt upper lt)⟩
  obtain ⟨d,y,ld,dr,scan,entry,kept,before⟩ :=
    restartWithFramesOf release reads facts pick run earlier first (covered.mono lt) hit
  exact .inl ⟨d,y,ld,Nat.lt_of_le_of_lt dr lt,scan,entry,kept,before⟩

end Kernel.Proofs.Direct.ProcessPipeVisit
