import Kernel.Proofs.ProcessOutsideReject
import Kernel.Proofs.ProcessOutsideRescanSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (CheckedTick)
open ProcessSwitch (beforeUser InvalidReply IssueBytes rejectedSurvivor trapSurvivor reclaimedScan)
open SlotModel.Schedule (stateWord)
open SlotModel.FaultDispatch (RestorePoint)
open SlotModel.ProcessRun.Orphan (frame_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {k l t : Nat} {i : Fin 16} {ret : Addr}

theorem Reject.ordinaryByUser (release : Exec.ReleaseAlong) (cleanup : Exec.CleanupMeta)
    (p : ParkLanding w e sig b i ret k x) (bad : InvalidReply i x)
    (cov : CoveredPrefix e sig b t) (le : k ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    Rescan w e sig b i k x t := by
  have answer := p.saved bad.1
  obtain ⟨cv,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨r,g,kr,rt,head,atG,exit,ex⟩ := beforeUser
    (Reject.invalid answer p.resources bad.2) (fun hit => hit.kernel.priv.2)
    atX cv p.selected.ready.core.priv le user
  obtain ⟨j,m,a,rj,jm,mt,atA,body,sweep,visit,along,post⟩ :=
    Reject.completedSweep release cleanup p.boot ex.exit (.ofSlot ex.selected)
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
  refine ⟨d,y,by omega,dt,reclaimedScan answer out,out.pick.start,?_,
    r,j,by omega,rj,by omega,left,visit,along,post.trans right⟩
  intro v blocked
  have live := (frame_live (c := y) (.refl _) v).mpr (.inr blocked)
  obtain ⟨ne,old⟩ := (out.pick.survivors v).mp live
  exact (rejectedSurvivor out.pick ne old).mono fun _ hp => IssueBytes.survivor hp

theorem Reject.faultByUser (release : Exec.ReleaseAlong) (cleanup : Exec.CleanupMeta)
    (p : RestorePoint w e sig b l z i ret k x) (scan : WaitingScan w e sig b l z none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (run : stateWord z.cpu.external i = 1)
    (bad : InvalidReply i x) (cov : CoveredPrefix e sig b t) (le : k ≤ t)
    (user : (traceWith e sig b t).cpu.CPL = 3) : Rescan w e sig b i k x t := by
  obtain ⟨r,g,kr,rt,head,atG,tf⟩ := beforeUser (Reject.failure p scan allowed run bad)
    (fun hit => hit.control.1.1.1.1.priv.2) p.actual p.covered
    p.reached.loaded.ctx.ready.core.priv le user
  obtain ⟨j,m,a,rj,jm,mt,atA,_,sweep,visit,along,post⟩ :=
    Reject.completedSweep release cleanup scan.boot tf.exit tf.selected tf.releaseInput tf.field
      atG (cov.mono (Nat.le_of_lt rt)) (Nat.le_of_lt rt) user
  rcases Reject.faultTail tf sweep atA cov (Nat.le_of_lt mt) with
    ⟨_,priv⟩ | ⟨d,y,md,dt,_,right,out⟩
  · rw [priv] at user
    contradiction
  have left := Reject.positionSpan head p.actual p.covered (fun hit => Reject.trapPositions scan.boot.1 hit)
  refine ⟨d,y,by omega,dt,tf.scan out,out.entry,?_,
    r,j,by omega,rj,by omega,left,visit,along,post.trans right⟩
  intro v blocked
  have live := (frame_live (c := y) (.refl _) v).mpr (.inr blocked)
  obtain ⟨ne,old⟩ := (out.live v).mp live
  exact (trapSurvivor tf out ne (tf.original v old)).mono fun _ hp => IssueBytes.survivor hp

theorem rejectByUser (release : Exec.ReleaseAlong) (cleanup : Exec.CleanupMeta) :
    RejectByUser := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ p bad cov le _ user
    exact Reject.ordinaryByUser release cleanup p bad cov le user
  intro _ _ _ _ _ _ _ _ _ _ _ p scan allowed run bad cov le _ user
  exact Reject.faultByUser release cleanup p scan allowed run bad cov le user

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
