import Kernel.Proofs.ProcessSwitchReturnQuiet
import Kernel.Proofs.ProcessSwitchRestart
import Kernel.Proofs.RunGuardPhysicalEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord RoundEntry)
open SlotModel.FaultDispatch (RestorePoint SurvivorBytes)
open SlotModel.ProcessRun.Orphan (frame_live identity_state)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {i v : Fin 16} {k l m : Nat} {ret : Addr}

def Rescan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (k l : Nat) : Prop :=
  ∃ t c, k < t ∧ t < l ∧ WaitingScan w e sig b t c none 0x2071d0 ∧
    RoundEntry 0x2071d0 (view c) ∧ stateWord c.cpu.external i = 1 ∧ NoDoorbell e sig b k t

omit [Kernel.Proofs.NetworkConfig] in
private theorem survivor {a c : Ram} (fr : Frame (SurvivorBytes i) a c)
    (run : stateWord a i = 1) : stateWord c i = 1 := by
  have held := fr.mono (Q := SlotModel.ProcessRun.Orphan.identity i) fun _ hp => .inr hp
  exact (identity_state held).trans run

theorem reject (p : ParkLanding w e sig b v ret k x) (bad : InvalidReply v x)
    (ready : stateWord x.cpu.external i = 1)
    (alive : ∀ r, k < r → r < l → Transport.live ProcessRun.lm (traceWith e sig b r) i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    Rescan w e sig b i k l := by
  have answer := p.saved bad.1
  obtain ⟨cost,pos,plan⟩ := answer.reclaimOccupied p.resources bad.2
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨d,c,lo,hi,path,actual,out⟩ := beforeUser plan (fun h => h.1.kernelEnd)
    atX cov p.selected.ready.core.priv le user
  have live := alive d (by omega) hi
  rw [actual] at live
  have ne := ((out.pick.survivors i).mp live).1
  have fr := rejectedSurvivor out.pick ne ((frame_live (c := x) (.refl _) i).mpr (.inl ready))
  have checked := path.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ edge s => (s.1.checks (b := b) p.boot.1 edge).2
  exact ⟨d,c,by omega,hi,reclaimedScan answer out,out.pick.start,survivor fr ready,
    ofSpan checked (fun s => s.empty) atX cov⟩

theorem trapReject (p : RestorePoint w e sig b m z v ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord z.cpu.external v = 1) (bad : InvalidReply v x)
    (ready : stateWord x.cpu.external i = 1)
    (alive : ∀ r, k < r → r < l → Transport.live ProcessRun.lm (traceWith e sig b r) i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    Rescan w e sig b i k l := by
  have loaded := p.reached.loaded
  have plan := loaded.richBadReturnPhys (l := k) (sig := sig) h.boot.2.1 allowed p.word
    bad.1.mode bad.2
  obtain ⟨r,g,lower,upper,steps,act,path,bound,gctx,root,keep,data,out⟩ :=
    beforeUser plan (fun step => richEnd step) p.actual p.covered loaded.ctx.ready.core.priv le user
  have tf := RunGuardCold.RestorePoint.failure p h run (path.map fun _ _ _ _ _ s => s.1)
    bound gctx root keep data out
  obtain ⟨n,pos,reap⟩ := tf.roundOccupied
  have cov := (steps.traced p.actual p.covered).1
  obtain ⟨d,c,_,hi,cleanup,_,t,a,done,_,scan,_⟩ :=
    beforeUser reap (fun step => step.1.kernelEnd) act cov
      gctx.ready.core.priv (Nat.le_of_lt upper) user
  obtain ⟨_,_,_,_,sweep,_,lo,_,_,endTime,_⟩ := done.history
  obtain ⟨_,_,_,rel,_,_,_,_,clean⟩ := sweep.history
  have next := tf.scan done
  have live := alive t (by omega) (by omega)
  rw [next.actual] at live
  have ne := ((done.live i).mp live).1
  have fr := trapSurvivor tf done ne ((frame_live (c := x) (.refl _) i).mpr (.inl ready))
  have quiet := ofSpan steps
    (fun s => ((FaultTick.rich (b := b) s.1).guarded h.boot.1).empty) p.actual p.covered
  have checked := cleanup.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ edge s => (s.1.checks (b := b) h.boot.1 edge).2
  have whole := NoDoorbell.trans (by omega) quiet (ofSpan checked (fun s => s.empty) act cov)
  exact ⟨t,a,by omega,by omega,next,done.entry,survivor fr ready,
    fun j kj jt priv => whole j kj (by omega) priv⟩

end Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
