import Kernel.Proofs.ProcessSwitchRestart
import Kernel.Proofs.ProcessSwitchSurvivorReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord RoundEntry)
open SlotModel.FaultDispatch (SurvivorBytes RestorePoint)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {k l m : Nat} {i : Fin 16} {ret : Addr}

def RestartReads (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (x : PlatformState) (l : Nat) : Prop :=
  ∃ d y, k < d ∧ d < l ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
    RoundEntry 0x2071d0 (view y) ∧
    ∀ v, v ≠ i → Transport.live ProcessRun.lm x v →
      Frame (SurvivorBytes v) x.cpu.external y.cpu.external ∧
      Frame (UserState.Reads v) x.cpu.external y.cpu.external

theorem restartReads (p : ParkLanding w e sig b i ret k x) (bad : InvalidReply i x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    RestartReads w e sig b i k x l := by
  have answer := p.saved bad.1
  obtain ⟨cost,pos,plan⟩ := answer.reclaimOccupied p.resources bad.2
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨d,c,lo,hi,_,_,out⟩ := beforeUser plan (fun h => h.1.kernelEnd)
    atX cov p.selected.ready.core.priv le user
  exact ⟨d,c,by omega,hi,reclaimedScan answer out,out.pick.start,
    fun _ ne live => ⟨rejectedSurvivor out.pick ne live,rejectedReads out.pick ne⟩⟩

theorem trapRestartReads (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external i = 1) (bad : InvalidReply i x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    RestartReads w e sig b i k x l := by
  have loaded := p.reached.loaded
  have plan := loaded.richBadReturnPhys (l := k) (sig := sig) h.boot.2.1 allowed p.word
    bad.1.mode bad.2
  obtain ⟨r,g,_,upper,steps,act,path,bound,gctx,root,keep,data,out⟩ :=
    beforeUser plan (fun step => richEnd step) p.actual p.covered loaded.ctx.ready.core.priv le user
  have tf := RunGuardCold.RestorePoint.failure p h run (path.map fun _ _ _ _ _ s => s.1)
    bound gctx root keep data out
  obtain ⟨n,pos,reap⟩ := tf.roundOccupied
  obtain ⟨d,c,_,hi,_,_,t,y,done,_,scan,_⟩ :=
    beforeUser reap (fun step => step.1.kernelEnd) act (steps.traced p.actual p.covered).1
      gctx.ready.core.priv (Nat.le_of_lt upper) user
  obtain ⟨_,_,_,_,sweep,_,lo,_,_,endTime,_⟩ := done.history
  obtain ⟨_,_,_,rel,_,_,_,_,clean⟩ := sweep.history
  exact ⟨t,y,by omega,by omega,tf.scan done,done.entry,
    fun _ ne live => ⟨trapSurvivor tf done ne live,trapSurvivorReads tf done ne⟩⟩

end Kernel.Proofs.Direct.ProcessSwitch
