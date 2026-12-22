import Kernel.Proofs.ProcessSwitchRescanQuiet
import Kernel.Proofs.ProcessSwitchReadyPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord ChangeBytes HeldBytes ParkedBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k j l : Nat} {i v : Fin 16} {u : Option (Fin 16)}
  {ret result : Addr}

private theorem precede (lo : j ≤ k) (quiet : NoDoorbell e sig b j k)
    (tail : NoDoorbell e sig b k l ∨ Rescan w e sig b i k l) :
    NoDoorbell e sig b j l ∨ Rescan w e sig b i j l := by
  rcases tail with done | ⟨d,c,lt,hi,scan,round,word,last⟩
  · exact .inl (NoDoorbell.trans lo quiet done)
  exact .inr ⟨d,c,by omega,hi,scan,round,word,NoDoorbell.trans lo quiet last⟩

theorem selected (p : ParkFacts w e sig b u ret false k x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (ready : stateWord x.cpu.external i = 1)
    (alive : ∀ r, k < r → r < l → Transport.live ProcessRun.lm (traceWith e sig b r) i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    NoDoorbell e sig b k l ∨ Rescan w e sig b i k l := by
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,d,c,lo,hi,path,inst⟩ :=
      installByUser p kernel (allowed.imp_right And.right) pick run le user
    apply precede (Nat.le_of_lt lo) (NoDoorbell.install p.boot path p.actual p.covered)
    have held := inst.frame.mono (Q := HeldBytes i) fun _ hp => ChangeBytes.held o hp
    have kept : stateWord c.cpu.external i = 1 :=
      (held.load (n := 32) ((ParkedBytes.state i).mono fun _ hp => HeldBytes.ofParked hp)).trans ready
    exact (landing inst.landing (Nat.le_of_lt hi) user).imp_right fun bad =>
      reject inst.landing bad kept (fun r dr => alive r (by omega)) (Nat.le_of_lt hi) user
  obtain ⟨n,cost,plan⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  have log := plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ s => .inl s
  obtain ⟨q,z,lo,hi,path,_,pre,ctx',loc,word,active,_⟩ :=
    byUser log (fun tick => tick.root.1.1.1.priv.1) p.actual p.covered le user
  obtain ⟨d,c,bound,lt,point⟩ := trapInstall pre.state ctx' loc word active hi user
  have prep := NoDoorbell.scan p.boot.1 path p.actual p.covered
  have change := ofSpan point.typed
    (fun s => ((FaultTick.install (b := b) s).guarded p.boot.1).empty)
    pre.state.actual pre.state.covered
  apply precede (by omega : k ≤ d) (NoDoorbell.trans (by omega) prep change)
  have frame := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
  have peer (a : Fin 16) := (ParkOutside.peer frame a).trans ((trapPreserved p.boot.1 point).peer a)
  have live := (frame_live (c := x) (.refl _) v).mpr (.inl run)
  have status := (p.peers v live).2.frame (peer v)
  have current : stateWord c.cpu.external v = 1 := (peer v).state.trans run
  exact (trapLanding point pre.state allowed current status (Nat.le_of_lt lt) user).imp_right
    fun bad => trapReject point pre.state allowed active bad ((peer i).state.trans ready)
      (fun r dr => alive r (by omega)) (Nat.le_of_lt lt) user

theorem picked (user : (traceWith e sig b l).cpu.CPL = 3)
    (ready : stateWord x.cpu.external i = 1)
    (alive : ∀ r, k < r → r < l → Transport.live ProcessRun.lm (traceWith e sig b r) i)
    (choice : Picked w e sig b u ret k x l) : NoDoorbell e sig b k l := by
  suffices ∀ fuel : Nat, l < k + fuel → NoDoorbell e sig b k l from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x u ret with
  | zero =>
    intro bound
    obtain ⟨_,_,_,kt,tl,_⟩ := choice
    omega
  | succ fuel ih =>
    intro bound
    obtain ⟨t,y,v,kt,tl,facts,run,pick,silent,fr⟩ := choice
    apply NoDoorbell.trans (Nat.le_of_lt kt) silent
    have current : stateWord y.cpu.external i = 1 := (fr i ready).state.trans ready
    rcases selected facts pick run current (fun r tr => alive r (by omega)) tl user with
      done | ⟨q,c,tq,ql,wait,round,word,path⟩
    · exact done
    have restart := wait.parkFacts (fun _ no => nomatch no)
    have again := readyPick wait.boot.1 user (scanRound restart round) wait.actual
      wait.covered word (Nat.le_of_lt ql)
    exact NoDoorbell.trans (Nat.le_of_lt tq) path
      (ih word (fun r qr => alive r (by omega)) again (by omega))

theorem answer (p : AnswerReady w e sig b (UserResources w) i result k x)
    (lo : j < k) (le : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    NoDoorbell e sig b k l := by
  have user := (ProcessBoundary.visit p.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  exact picked user p.runnable (fun r kr rl => nextLive p.boot cov next r (by omega) (by omega))
    (answerPick p le user)

end Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
