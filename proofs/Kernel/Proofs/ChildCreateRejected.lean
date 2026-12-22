import Kernel.Proofs.ChildCreateRejectSpec
import Kernel.Proofs.ChildCreateLanding

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open SlotModel.FaultDispatch (SurvivorBytes RestorePoint)
open SlotModel.ProcessRun (same_entry)
open SlotModel.ProcessRun.Orphan (identity_state frame_live)
open ProcessSwitch (Approach beforeUser InvalidReply rejectedSurvivor trapSurvivor reclaimedScan
  scanRound)
open FsRun (RuntimeTables)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i p : Fin 16} {k l m : Nat} {ret : Addr} {P : PlatformState → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Survives.frame (h : Survives x y p)
    (before : RuntimeTables w x.cpu.external) (after : RuntimeTables w y.cpu.external) :
    SlotFrame x y p := by
  apply SlotFrame.release before.balanced after h.2
  intro f
  exact (FsRecovery.entry_number _ _ _).symm.trans
    ((congrArg FsRecovery.number (same_entry h.1 f)).trans (FsRecovery.entry_number _ _ _))

theorem RejectKeeps.slot (cells : RejectionCells) (old : PlatformState) (p : Fin 16) :
    RejectKeeps p (fun z => SlotFrame old z p) := by
  constructor
  · intro w e sig b i ret k x m l y pick ne before after keep
    exact keep.trans ((cells.saved pick ne).frame before after)
  intro w e sig b x i ret l f m g q d tf out ne before after keep
  exact keep.trans ((cells.trap tf out ne).frame before after)

omit [Kernel.Proofs.NetworkConfig] in
private theorem stillReady (h : Frame (SurvivorBytes p) x.cpu.external y.cpu.external)
    (one : stateWord x.cpu.external p = 1) : stateWord y.cpu.external p = 1 :=
  (identity_state (t := p) (h.mono fun _ hp => .inr hp)).trans one

def Again (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (p : Fin 16) (P : PlatformState → Prop) (k l : Nat) : Prop :=
  ∃ d y, k < d ∧ d ≤ l ∧ Approach w e sig b d y ∧ stateWord y.cpu.external p = 1 ∧ P y

theorem RejectKeeps.restart (guard : RejectKeeps p P)
    (point : ParkLanding w e sig b i ret k x) (bad : InvalidReply i x)
    (one : stateWord x.cpu.external p = 1) (old : P x)
    (live : ∀ d, k ≤ d → d ≤ l → Transport.live ProcessRun.lm (traceWith e sig b d) p)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) : Again w e sig b p P k l := by
  have answer := point.saved bad.1
  obtain ⟨cost,pos,plan⟩ := answer.reclaimOccupied point.resources bad.2
  obtain ⟨cov,atX,_⟩ := point.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨d,c,lo,hi,_,act,out⟩ := beforeUser plan (fun h => h.1.kernelEnd)
    atX cov point.selected.ready.core.priv le user
  have alive := live d (by omega) (Nat.le_of_lt hi)
  rw [act] at alive
  obtain ⟨ne,prior⟩ := (out.pick.survivors p).mp alive
  have scan := reclaimedScan answer out
  have facts := scan.parkFacts (fun _ no => nomatch no)
  exact ⟨d,c,by omega,Nat.le_of_lt hi,⟨_,_,facts,.inl (scanRound facts out.pick.start)⟩,
    stillReady (x := x) (y := c) (rejectedSurvivor out.pick ne prior) one,
    guard.saved out.pick ne point.resources.tables scan.resources.tables old⟩

theorem RejectKeeps.trapRestart (guard : RejectKeeps p P)
    (point : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external i = 1) (bad : InvalidReply i x)
    (one : stateWord x.cpu.external p = 1) (old : P x)
    (live : ∀ d, k ≤ d → d ≤ l → Transport.live ProcessRun.lm (traceWith e sig b d) p)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) : Again w e sig b p P k l := by
  have loaded := point.reached.loaded
  have plan := loaded.richBadReturnPhys (l := k) (sig := sig) h.boot.2.1 allowed point.word
    bad.1.mode bad.2
  obtain ⟨r,g,_,upper,steps,act,path,bound,gctx,root,keep,data,out⟩ :=
    beforeUser plan (fun step => richEnd step) point.actual point.covered loaded.ctx.ready.core.priv le user
  have tf := RunGuardCold.RestorePoint.failure point h run (path.map fun _ _ _ _ _ s => s.1)
    bound gctx root keep data out
  obtain ⟨n,pos,reap⟩ := tf.roundOccupied
  obtain ⟨d,c,_,hi,_,_,t,y,done,_,_,_⟩ :=
    beforeUser reap (fun step => step.1.kernelEnd) act (steps.traced point.actual point.covered).1
      gctx.ready.core.priv (Nat.le_of_lt upper) user
  obtain ⟨_,_,_,_,sweep,_,lo,_,_,endTime,_⟩ := done.history
  obtain ⟨_,_,_,rel,_,_,_,_,clean⟩ := sweep.history
  have scan := tf.scan done
  have alive := live t (by omega) (by omega)
  rw [scan.actual] at alive
  have ne := ((done.live p).mp alive).1
  have prior := (frame_live (c := x) (.refl _) p).mpr (.inl one)
  have facts := scan.parkFacts (fun _ no => nomatch no)
  exact ⟨t,y,by omega,by omega,⟨_,_,facts,.inl (scanRound facts done.entry)⟩,
    stillReady (x := x) (y := y) (trapSurvivor tf done ne prior) one,
    guard.trap tf done ne tf.src.resources.tables scan.resources.tables old⟩

end Kernel.Proofs.Direct.ChildCreate
