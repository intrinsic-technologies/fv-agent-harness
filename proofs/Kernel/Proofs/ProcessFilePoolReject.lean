import Kernel.Proofs.ProcessFilePoolRejectSweep
import Kernel.Proofs.ProcessFilePoolGeneration
import Kernel.Proofs.ProcessFilePoolScheduler
import Kernel.Proofs.FsRunRefs

namespace Kernel.Proofs.Direct.ProcessFilePool.Rejection
open ProcessOutside.ScheduleProof
open ProcessOutside.Release.Live (ExitRelease Put)
open ProcessOutside.Exec (CleanupMeta)
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (CheckedTick)
open ProcessSwitch (beforeUser InvalidReply reclaimedScan)
open SlotModel.Schedule (stateWord)
open SlotModel.FaultDispatch (RestorePoint)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {k l t : Nat} {i : Fin 16} {ret : Addr}

private theorem positions : PositionLaw Surviving := by
  intro s k frame
  exact tableLaw (s := s) (k := k) (frame.mono fun _ hp => .inl (.inl hp))

private theorem priorBalance {s : TraceStates} {j d : Nat} (tail : PositionSpan s j d)
    (le : j ≤ d) (bal : FsRun.Balanced (s d).cpu.external) :
    FsRun.Balanced (s j).cpu.external := by
  induction le with
  | refl => exact bal
  | @step d le ih =>
    have fr : Frame FsRun.TableBytes (s d).cpu.external (s (d+1)).cpu.external :=
      (tail d le (Nat.lt_succ_self d)).mono fun _ hp => .inl (.inl hp)
    have channels := FsRun.TableBytes.channels fr
    apply ih (fun t lo hi => tail t lo (by omega))
    apply bal.frame
    · intro v f
      rw [FsRun.fd_low,FsRun.fd_low,channels.fd v f]
    exact fun o => (channels.refs o).symm

variable [Kernel.Proofs.NetworkConfig]

private theorem restart {j d : Nat} {y : PlatformState} (kl : k ≤ l) (lj : l ≤ j) (jd : j ≤ d)
    (scan : WaitingScan w e sig b d y none 0x2071d0)
    (survivor : Transport.live ProcessView.link y 1 → 1 ≠ i)
    (left : PositionSpan (traceWith e sig b) k l)
    (desc : i ≠ 1 → ReleasePath (traceWith e sig b) l j)
    (along : ProcessOutside.Release.Along (traceWith e sig b) l j)
    (right : PositionSpan (traceWith e sig b) j d) :
    Surviving (traceWith e sig b) k d := by
  intro live fd o inode held
  have endLive := live d (Nat.le_trans kl (Nat.le_trans lj jd)) (Nat.le_refl _)
  rw [scan.actual] at endLive
  have bal : FsRun.Balanced (traceWith e sig b d).cpu.external := by
    rw [scan.actual]
    exact scan.resources.tables.balanced
  have peer : i ≠ 1 := Ne.symm (survivor endLive)
  have mid := Surviving.ofRelease ((desc peer).descriptions lj (priorBalance right jd bal))
    (generations along)
  exact Surviving.trans kl (Nat.le_trans lj jd) (left.applyLaw kl relation positions)
    (Surviving.trans lj jd mid (right.applyLaw jd relation positions)) live held

theorem ordinary (release : ExitRelease) (put : Put) (cleanup : CleanupMeta)
    (p : ParkLanding w e sig b i ret k x) (bad : InvalidReply i x)
    (cov : CoveredPrefix e sig b t) (le : k ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    RestartCutOf Surviving w e sig b k t := by
  have answer := p.saved bad.1
  obtain ⟨cv,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨r,g,kr,rt,head,atG,exit,ex⟩ := beforeUser
    (Reject.invalid answer p.resources bad.2) (fun hit => hit.kernel.priv.2)
    atX cv p.selected.ready.core.priv le user
  obtain ⟨j,m,a,rj,jm,mt,atA,body,sweep,_,desc,along,post⟩ :=
    completed release put cleanup p.boot ex.exit (.ofSlot ex.selected)
      ex.resources ex.root atG ex.covered (Nat.le_of_lt rt) user
  have checked := head.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => (ReclaimTick.journal (b := b) (i := i) (ReturnLog.journal hit)).checked
  obtain ⟨_,_,h,s⟩ := Reject.ordinarySweep p.boot ex sweep (checked.trans body)
  have cm := cov.mono (Nat.le_of_lt mt)
  obtain ⟨d,y,md,dt,tail,_,out,_⟩ := beforeUser
    (Reject.recover s answer p.resources exit ex h) (fun hit => hit.2.2)
    atA cm sweep.out.machine.ready.core.priv (Nat.le_of_lt mt) user
  have left := Reject.positionSpan head atX cv (fun hit => Reject.kernelPositions p.boot.1 hit)
  have right := Reject.positionSpan tail atA cm (fun hit => hit.2.1)
  have again := reclaimedScan answer out
  refine .inr ⟨d,y,by omega,dt,?_,again,out.pick.start⟩
  exact restart (i := i) (by omega) rj (by omega) again
    (fun live => ((out.pick.survivors 1).mp live).1) left desc along (post.trans right)

theorem fault (release : ExitRelease) (put : Put) (cleanup : CleanupMeta)
    (p : RestorePoint w e sig b l z i ret k x) (scan : WaitingScan w e sig b l z none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (run : stateWord z.cpu.external i = 1)
    (bad : InvalidReply i x) (cov : CoveredPrefix e sig b t) (le : k ≤ t)
    (user : (traceWith e sig b t).cpu.CPL = 3) : RestartCutOf Surviving w e sig b k t := by
  obtain ⟨r,g,kr,rt,head,atG,tf⟩ := beforeUser (Reject.failure p scan allowed run bad)
    (fun hit => hit.control.1.1.1.1.priv.2) p.actual p.covered
    p.reached.loaded.ctx.ready.core.priv le user
  obtain ⟨j,m,a,rj,jm,mt,atA,_,sweep,_,desc,along,post⟩ :=
    completed release put cleanup scan.boot tf.exit tf.selected tf.releaseInput tf.field
      atG (cov.mono (Nat.le_of_lt rt)) (Nat.le_of_lt rt) user
  rcases Reject.faultTail tf sweep atA cov (Nat.le_of_lt mt) with
    ⟨_,priv⟩ | ⟨d,y,md,dt,_,right,out⟩
  · rw [priv] at user
    contradiction
  have left := Reject.positionSpan head p.actual p.covered (fun hit => Reject.trapPositions scan.boot.1 hit)
  have again := tf.scan out
  refine .inr ⟨d,y,by omega,dt,?_,again,out.entry⟩
  exact restart (i := i) (by omega) rj (by omega) again
    (fun live => ((out.live 1).mp live).1) left desc along (post.trans right)

theorem cuts (release : ExitRelease) (put : Put) (cleanup : CleanupMeta) :
    RejectCutsOf Surviving atUser := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ p bad cov le _ user
    exact ordinary release put cleanup p bad cov le user
  intro _ _ _ _ _ _ _ _ _ _ _ p scan allowed run bad cov le _ user
  exact fault release put cleanup p scan allowed run bad cov le user

end Kernel.Proofs.Direct.ProcessFilePool.Rejection
