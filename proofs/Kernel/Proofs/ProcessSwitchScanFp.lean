import Kernel.Proofs.ProcessSwitchRetryFp
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot owner stateWord Rechecked WakeOutside wake_outside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {first n k j l m : Nat} {i : Fin 16}

theorem FpHeld.scan (held : FpHeld i z x)
    (path : Span e sig (ParkScanTick w e sig u) k x l y)
    (fr : Frame ParkOutside x.cpu.external y.cpu.external) : FpHeld i z y :=
  held.move (simdSpan path fun edge step => trapSwitchSimd step.root.1.1.1 edge)
    (ParkOutside.ownerWord fr) (ParkOutside.peer fr i).image

private theorem afterRetryFp
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag
      (SlotModel.SysTransition.procWord (roundSlot first n) x.cpu.external 14) j a m l y) :
    ParkTraceCosted (roundSlot first n) w e sig (fun r c =>
      ParkFacts w e sig b u ret false r c ∧ Rechecked idle first n ret 0x2085f0 (view c) ∧
      NoRunBefore first n c.cpu.external ∧ owner c.cpu.external = owner y.cpu.external ∧
      ∀ p, Frame (FxState.Save.region p) y.cpu.external c.cpu.external) l y := by
  have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro r d ⟨path,_,restore,facts,_,_,_⟩
  have outside : Frame ParkOutside y.cpu.external d.cpu.external :=
    restore.frame.mono fun _ hp => ParkOutside.retry idle hp
  have kept := Frames.scan h.facts.boot.1 path outside (roundSlot first n)
  refine ⟨_,(facts.checkWakeTrace restore.cursor restore.pc restore.sp).history.weaken ?_⟩
  rintro s c ⟨tail,_,after,fr,hit⟩
  have write : Frame (WakeOutside (roundSlot first n)) d.cpu.external c.cpu.external := by
    split at fr
    · exact wake_outside fr
    exact fr.mono fun _ hp => hp.1
  have moved : Frames (roundSlot first n) d c :=
    ⟨fun _ ne => (ParkWake.other write ne).held,advanceReads facts.boot.1 tail write⟩
  exact ⟨after,hit,beforeRescan h prev out (kept.trans moved),
    (ParkWake.owned write).trans (ParkOutside.ownerWord outside),
    fun p => (ParkOutside.peer outside p).image.trans (ParkWake.fx write p)⟩

theorem FpHeld.rescan (held : FpHeld i z x)
    (entry : ParkEntry w e sig b u ret idle first n flag k x)
    (prev : ParkPrefix first n x.cpu.external)
    (live : Transport.live ProcessRun.lm x i)
    (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t c, k < t ∧ t ≤ l ∧ FpHeld i z c ∧ ParkFacts w e sig b u ret false t c ∧
      ScanPlan w e sig b u ret t c := by
  obtain ⟨j,a,m,r,y,kj,jr,rl,h,out,old⟩ := held.retry entry live hi user
  obtain ⟨_,pos,plan⟩ := afterRetryFp h prev out
  obtain ⟨t,c,lo,tl,path,_,facts,hit,prior,owned,fr⟩ := byUser plan
    (fun step => (step.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered rl user
  have sim : Simd y c := by
    apply simdSpan path
    rintro _ _ _ _ edge (⟨_,scan⟩ | wake)
    · exact trapSwitchSimd scan.root.1.1.1 edge
    exact wake.step.1.simd
  exact ⟨t,c,by omega,tl,old.move sim owned (fr i),facts,scanAgain facts h.entry.lt prior hit⟩

def FpChoice (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (z : PlatformState) (k l : Nat) : Prop :=
  ∃ t y u ret v, k ≤ t ∧ t ≤ l ∧ FpHeld i z y ∧ ParkFacts w e sig b u ret false t y ∧
    stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y)

theorem FpHeld.choose (held : FpHeld i z x) (app : Approach w e sig b k x)
    (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) :
    FpChoice w e sig b i z k l := by
  suffices ∀ fuel : Nat, l < k + fuel → FpChoice w e sig b i z k l from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨u,ret,p,start⟩ := app
    rcases start with plan | ⟨v,run,pick⟩
    · obtain ⟨t,c,kt,tl,path,cut,fr⟩ := plan.byUser p.actual p.covered hi user
      have atCut := held.scan path fr
      have follow {r d} (tr : t ≤ r) (rl : r ≤ l) (pending : FpHeld i z d)
          (again : Approach w e sig b r d) : FpChoice w e sig b i z k l := by
        obtain ⟨s,y,u',ret',v,rs,sl,data,facts,run,pick⟩ :=
          ih pending again rl (fun q rq ql => live q (by omega) ql) (by omega)
        exact ⟨s,y,u',ret',v,by omega,sl,data,facts,run,pick⟩
      rcases cut with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,facts,run,pick⟩
      · exact follow (Nat.le_refl _) tl atCut ⟨u,ret,
          idle.scan.parkFacts (fun v eq => (idle.sleeper (idle.active v eq)).2.2.1),
          .inl (scanIdle idle)⟩
      · have alive := live t (Nat.le_of_lt kt) tl
        rw [entry.facts.actual] at alive
        obtain ⟨r,d,tr,rl,next,after,scan⟩ := atCut.rescan entry prev alive tl user
        exact follow (Nat.le_of_lt tr) rl next ⟨u,ret,after,.inl scan⟩
      exact ⟨t,c,u,ret,v,Nat.le_of_lt kt,tl,atCut,facts,run,pick⟩
    exact ⟨k,x,u,ret,v,Nat.le_refl _,hi,held,p,run,pick⟩

end Kernel.Proofs.Direct.ProcessSwitch
