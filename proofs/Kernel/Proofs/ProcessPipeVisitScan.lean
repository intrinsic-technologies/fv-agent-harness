import Kernel.Proofs.ProcessPipeVisitSilent
import Kernel.Proofs.ProcessPipeVisitTrace
import Kernel.Proofs.RestartFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open PipeRetry ProcessSwitch RunGuardCold
open SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l t L : Nat} {p : Rings.Pipe} {wr : Bool}
  {xs : List UInt8} {u : Option Slot} {ret : Addr} {i : Slot}

private theorem restartSleeping (restart : RestartWithFrames) (silent : SilentCarries)
    (facts : ParkFacts w e sig b u ret false l x) (pick : ParkChoice i ret (view x))
    (run : stateWord x.cpu.external i = 1)
    (old : Sleepers w e sig b l x) (inside : Inside e sig b l t)
    (start : FirstUser (Execution.traceWith e sig b) k)
    (cov : Execution.CoveredPrefix e sig b (t+1))
    (event : Commit (Execution.traceWith e sig b) k t p wr xs) :
    ∃ d y, l < d ∧ d ≤ t ∧ traceWith e sig b d = y ∧ CoveredPrefix e sig b d ∧
      ScanPlan w e sig b none 0x2071d0 d y ∧ Sleepers w e sig b d y := by
  obtain ⟨d,y,lo,hi,wait,round,frames,quiet⟩ := restart facts pick run inside start cov event
  have fresh := wait.parkFacts (fun _ h => nomatch h)
  exact ⟨d,y,lo,hi,wait.actual,wait.covered,scanRound fresh round,
    silent old (Nat.le_of_lt lo) (fun r a c => inside.2 r a (by omega)) frames quiet⟩

private theorem scanThrough (retry : CallbackAtTransfer) (scans : ScanCarries)
    (advance : AdvanceCarries) (restart : RestartWithFrames) (silent : SilentCarries)
    (boot : Booted pin w e b) (start : FirstUser (Execution.traceWith e sig b) k)
    (cov : Execution.CoveredPrefix e sig b L) (lt : t < L)
    (event : Commit (Execution.traceWith e sig b) k t p wr xs)
    (inside : Inside e sig b l t)
    (act : traceWith e sig b l = x) (pre : CoveredPrefix e sig b l)
    (scan : ScanPlan w e sig b u ret l x) (old : Sleepers w e sig b l x) :
    AttributedThrough (Execution.traceWith e sig b) k t p wr xs L := by
  have change := countChanged boot (cov.mono lt) event
  suffices ∀ fuel : Nat, t < l + fuel →
      AttributedThrough (Execution.traceWith e sig b) k t p wr xs L from this (t+1) (by omega)
  intro fuel
  induction fuel generalizing l x u ret with
  | zero => have := inside.1; omega
  | succ fuel ih =>
    intro bound
    obtain ⟨_,pos,plan⟩ := scan
    obtain ⟨d,c,lo,hi,actual,covered,path,_,stop,frame⟩ :=
      beforeChange plan.history (fun step => scanFrame boot.1 step) act pre inside.1 change
    have later : l < d := by omega
    have saved := scans old boot act pre path frame
    have gap := inside.later (Nat.le_of_lt later) hi
    rcases stop with polling | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,facts,run,pick⟩
    · exact ih gap actual covered (scanIdle polling) saved (by omega)
    · obtain ⟨_,minimum,dispatch⟩ := entry.handlerCutTrace
      obtain ⟨r,z,dr,rt,_,_,_,h,cut⟩ := beforeChange dispatch
        (fun hit => scanFrame boot.1 (parkDispatchScan hit)) actual covered hi change
      rcases retry h saved prev cut (gap.later (by omega) rt) start cov lt event with
        given | ⟨_,q,y,_,rq,qt,out,body⟩
      · exact given
      obtain ⟨_,positive,wake⟩ := advance h saved prev cut out body
      obtain ⟨m,s,qm,mt,atM,covM,_,again,pending⟩ := beforeChange wake
        (fun step => advanceFrame boot.1 step) out.facts.actual out.facts.covered qt change
      exact ih (inside.later (by omega) mt) atM covM again pending (by omega)
    obtain ⟨m,s,dm,mt,atM,covM,again,pending⟩ :=
      restartSleeping restart silent facts pick run saved gap start (cov.mono lt) event
    exact ih (inside.later (by omega) mt) atM covM again pending (by omega)

theorem approachThrough (retry : CallbackAtTransfer) (scans : ScanCarries)
    (advance : AdvanceCarries) (restart : RestartWithFrames) (silent : SilentCarries) :
    ApproachThrough := by
  intro w e sig b d x k t p wr xs L reached old inside start cov lt event
  obtain ⟨u,ret,facts,route⟩ := reached
  rcases route with scan | ⟨v,run,pick⟩
  · exact scanThrough retry scans advance restart silent facts.boot start cov lt event
      inside facts.actual facts.covered scan old
  obtain ⟨m,s,dm,mt,atM,covM,again,pending⟩ :=
    restartSleeping restart silent facts pick run old inside start (cov.mono lt) event
  exact scanThrough retry scans advance restart silent facts.boot start cov lt event
    (inside.later (Nat.le_of_lt dm) mt) atM covM again pending

end Kernel.Proofs.Direct.ProcessPipeVisit
