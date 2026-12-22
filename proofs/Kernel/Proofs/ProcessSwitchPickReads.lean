import Kernel.Proofs.ProcessSwitchRetryReads
import Kernel.Proofs.ProcessSwitchReadyPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord roundSlot)
open Assembly.Slice (PeerFrame UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret result : Addr} {k l : Nat} {i : Fin 16}

def PickedReads (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (u : Option (Fin 16)) (ret : Addr) (k : Nat) (x : PlatformState) (l : Nat) : Prop :=
  ∃ t y v, k < t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t y ∧
    stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y) ∧
    NoDoorbell e sig b k t ∧
    ∀ p, stateWord x.cpu.external p = 1 → PeerFrame p x.cpu.external y.cpu.external ∧
      Frame (UserState.Reads p) x.cpu.external y.cpu.external

theorem readyPickReads (hw : valid w) (user : (traceWith e sig b l).cpu.CPL = 3)
    (scan : ScanPlan w e sig b u ret k x)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (run : stateWord x.cpu.external i = 1) (le : k ≤ l) :
    PickedReads w e sig b u ret k x l := by
  suffices ∀ fuel : Nat, l < k + fuel → PickedReads w e sig b u ret k x l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨d,a,lo,hi,path,stop,fr⟩ := scan.byUser actual cov le user
    have quiet := NoDoorbell.scan hw path actual cov
    have before (p : Fin 16) (r : stateWord x.cpu.external p = 1) :
        stateWord a.cpu.external p = 1 := (ParkOutside.peer fr p).state.trans r
    rcases stop with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,atPick,word,choice⟩
    · exact (idle.parked i (before i run)).elim
    · obtain ⟨j,c,m,r,z,dj,jr,rl,h,out,silent,reads⟩ := retryPeerByUser entry hi user
      obtain ⟨cost,pos,plan⟩ := advancePeers h prev out
      obtain ⟨q,y,rq,ql,advance,act,facts,hit,prior,moved,others⟩ :=
        byUser plan (fun s => (s.checks (b := b) hw).2.priv)
          out.facts.actual out.facts.covered rl user
      have keep (p : Fin 16) (r : stateWord x.cpu.external p = 1) :
          PeerFrame p x.cpu.external y.cpu.external ∧
          Frame (UserState.Reads p) x.cpu.external y.cpu.external := by
        have ne : p ≠ roundSlot first n := by
          intro eq
          subst p
          exact absurd ((before _ r).symm.trans entry.blocked) (by decide)
        exact ⟨((ParkOutside.peer fr p).trans (retryPeerFrame h out (.inl (before p r)))).trans
          (others p ne),((Frames.scan hw path fr p).reads p).trans
            ((reads p ne).trans (moved.reads p))⟩
      have atQ : stateWord y.cpu.external i = 1 := (keep i run).1.state.trans run
      obtain ⟨t,s,v,qt,tl,pick,word,choice,tail,held⟩ :=
        ih (scanAgain facts entry.lt prior hit) act facts.covered atQ ql (by omega)
      have back := NoDoorbell.advance hw advance out.facts.actual out.facts.covered
      refine ⟨t,s,v,by omega,tl,pick,word,choice,?_,?_⟩
      · exact NoDoorbell.trans (Nat.le_of_lt lo) quiet (NoDoorbell.trans (by omega) silent
          (NoDoorbell.trans (by omega) back tail))
      intro p live
      obtain ⟨peer,mem⟩ := keep p live
      obtain ⟨peer',mem'⟩ := held p (peer.state.trans live)
      exact ⟨peer.trans peer',mem.trans mem'⟩
    exact ⟨d,a,v,lo,hi,atPick,word,choice,quiet,fun p _ =>
      ⟨ParkOutside.peer fr p,(Frames.scan hw path fr p).reads p⟩⟩

end Kernel.Proofs.Direct.ProcessSwitch
