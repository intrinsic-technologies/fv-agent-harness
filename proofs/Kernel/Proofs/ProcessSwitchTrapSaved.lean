import Kernel.Proofs.ProcessSwitchTrapInstall
import Kernel.Proofs.RunGuardPhysicalTrapOccupied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord modeAddr)
open SlotModel.FaultDispatch (RestorePoint idle_scan)
open SlotModel.SysTransition (CanResume)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {ret ip result : Addr} {j k l m q : Nat} {i : Fin 16}
  {u : Option (Fin 16)}

theorem trapRejected (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external i = 1) (mode : memLoad x.cpu.external (modeAddr i) 32 = 0)
    (bad : ¬ CanResume i x.cpu.external) (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d, k < d ∧ d < l ∧ ¬ Transport.live ProcessRun.lm (traceWith e sig b d) i := by
  have loaded := p.reached.loaded
  have plan := loaded.richBadReturnPhys (l := k) (sig := sig) h.boot.2.1 allowed p.word mode bad
  obtain ⟨r,g,_,upper,steps,act,path,bound,gctx,root,keep,data,out⟩ :=
    beforeUser plan (fun step => richEnd step) p.actual p.covered loaded.ctx.ready.core.priv le user
  have tf := RunGuardCold.RestorePoint.failure p h run (path.map fun _ _ _ _ _ s => s.1)
    bound gctx root keep data out
  obtain ⟨n,pos,reap⟩ := tf.roundOccupied
  obtain ⟨d,c,lo,hi,_,actual,_,_,dead,_,_,_,_,_,_,fr,_⟩ :=
    beforeUser reap (fun step => step.1.kernelEnd) act (steps.traced p.actual p.covered).1
      gctx.ready.core.priv (Nat.le_of_lt upper) user
  refine ⟨d,by omega,hi,?_⟩
  rw [actual]
  have peer := ParkOutside.peer (fr.mono fun _ hp => idle_scan (ParkOutside.idle hp)) i
  exact fun live => ((dead.live i).mp (peer.live live)).1 rfl

theorem Waiting.trapLand (s : Waiting w e sig b j i ip result 1 q x)
    (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external i = 1) (lo : j ≤ k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ∃ c, Returned w e sig b j i ip result l c ∧ Frames i x c ∧
      Frame (UserState.Reads i) (traceWith e sig b q).cpu.external c.cpu.external ∧ FetchClear c := by
  have user := (ProcessBoundary.visit h.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  have ok : CanResume i x.cpu.external := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,lower,upper,dead⟩ := trapRejected p h allowed run s.saved.mode bad hi user
    exact dead (nextLive h.boot cov next d (by omega) (by omega))
  obtain ⟨d,c,lower,upper,returned,fr,read,_,clear⟩ := s.restoreState p h allowed ok hi user
  have eq : d = l := by
    apply (Nat.eq_or_lt_of_le upper).resolve_right
    intro early
    apply next.away d (by omega) early
    unfold ProcessView.User
    rw [(ProcessBoundary.replay (sig := sig) h.boot).state (cov.mono upper),returned.actual]
    exact ⟨returned.user.ready.slot.user.cpl,returned.user.ready.slot.active⟩
  subst d
  exact ⟨c,returned,fr,read,clear⟩

theorem Waiting.chosen (s : Waiting w e sig b j i ip result 1 q x)
    (p : ParkFacts w e sig b u ret false k x) (pick : ParkChoice i ret (view x))
    (lo : j ≤ k) (hi : k ≤ l) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ∃ c, Returned w e sig b j i ip result l c ∧ Frames i x c ∧
      Frame (UserState.Reads i) (traceWith e sig b q).cpu.external c.cpu.external ∧ FetchClear c := by
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · exact s.select p kernel (allowed.imp_right And.right) pick lo hi cov next
  have user := (ProcessBoundary.visit p.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨t,a,d,c,lower,bound,upper,scan,run,point,kept⟩ :=
    trapInstallByUser p allowed ctx pick s.saved.state hi user
  have wait : Waiting w e sig b j i ip result 1 q c :=
    ⟨s.saved.held (kept.peer i).held,s.reads.trans (kept.reads i)⟩
  obtain ⟨y,returned,fr,read,clear⟩ :=
    wait.trapLand point scan allowed run (by omega) (by omega) cov next
  exact ⟨y,returned,(kept.frames i).trans fr,read,clear⟩

open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

theorem Waiting.wakeChosen {first n t r : Nat} {idle flag : Bool} {a y : PlatformState}
    (s : Waiting w e sig b j (roundSlot first n) ip result 2 q x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m r y)
    (answer : y.cpu.GPR[0] ≠ kBlock) (lo : j ≤ r) (hi : r ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) (roundSlot first n) j l) :
    ∃ z, r < l ∧ Returned w e sig b j (roundSlot first n) ip y.cpu.GPR[0] l z ∧
      Frames (roundSlot first n) y z ∧ FetchClear z := by
  have user := (ProcessBoundary.visit h.facts.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨d,c,lower,upper,fr,last⟩ :=
    s.retryScan h prev out (fun eq => (answer eq).elim) hi user
  rw [ite_eq_right answer] at last
  obtain ⟨facts,pick,waiting⟩ := last
  obtain ⟨z,returned,keep,_,clear⟩ := waiting.chosen facts pick (by omega) upper cov next
  exact ⟨z,by omega,returned,fr.trans keep,clear⟩

end Kernel.Proofs.Direct.ProcessSwitch
